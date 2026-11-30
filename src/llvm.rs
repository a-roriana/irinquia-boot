//! A small LLVM backend for the current high-level IR.
//!
//! This is intentionally conservative: it lowers the scalar/core subset that
//! the IR can already describe, and reports [`LlvmError::Unsupported`] for
//! constructs whose lowering is not defined yet (vtables, slices, and some
//! reference projections).  It is a bootstrap backend: it must keep the
//! self-hosted compiler buildable, not implement every IR nuance.
//!
//! Closures (`InstrKind::Closure`) and local calls (`Callee::Local`) are
//! lowered by outlining the block graph reachable from the entry block as one
//! LLVM function.  A closure is a `{ typed_fn, env }` struct on the stack; the
//! environment is an ordinary struct of the captured values.  Because the IR
//! guarantees that such blocks do not escape, the backend does not need a heap
//! representation for the closure itself.
//!
//! Effects are lowered from the region tree: `Terminator::Perform` looks up the
//! innermost enclosing [`RegionKind::Handler`] region for its effect, outlines
//! that region's blocks as a `noreturn` function, and calls it with
//! `(op, effect args..., continuation)`.  The continuation is a pointer to a
//! runtime context saved at the perform site, and `Terminator::Resume` hands a
//! value back through it.  Handlers must resume, so there is no abort path: the
//! handler call is `noreturn`, and the perform site's continuation is a block
//! entered by `irq_resume`.
//!
//! Type-width information is not part of `DataKind` yet.  The backend uses
//! `i64` for `Int`, `f64` for `Float`, `i1` for `Bool`, and `i8` for `Unit`.
//! Attributes can later override these choices.

use std::{
    collections::{BTreeSet, HashMap, HashSet},
    fmt,
    path::Path,
};

use inkwell::{
    AddressSpace, FloatPredicate, IntPredicate, OptimizationLevel,
    attributes::{Attribute, AttributeLoc},
    basic_block::BasicBlock,
    builder::{Builder, BuilderError},
    context::Context,
    module::Module,
    passes::PassBuilderOptions,
    targets::{
        CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetData, TargetMachine,
    },
    types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum},
    values::{
        BasicMetadataValueEnum, BasicValueEnum, FunctionValue, IntValue, PhiValue, PointerValue,
        ValueKind,
    },
};

use crate::{
    ir::{
        AccessMode, Backend, BackendError, BlockId, BrKind, Callee, CallArg, CaptureArg, CastKind,
        ConstKind, DataKind, DataKindCons, FieldDef, FnBlock, FuncDef, FuncSpace, Instr, InstrKind,
        IrMod, KindDef, ModItem, NamedKind, NominalPrim, PureKind, RefKind,
        TargetDest, Terminator, ValueId, ValuePath,
    },
    util::{ConsVal, Symbol, SymbolCons},
};

#[derive(Debug)]
pub enum LlvmError {
    Invalid(String),
    Unsupported(String),
    Build(String),
}

impl fmt::Display for LlvmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LlvmError::Invalid(s) => write!(f, "invalid IR: {s}"),
            LlvmError::Unsupported(s) => write!(f, "unsupported IR: {s}"),
            LlvmError::Build(s) => write!(f, "LLVM error: {s}"),
        }
    }
}

impl std::error::Error for LlvmError {}

impl From<BuilderError> for LlvmError {
    fn from(value: BuilderError) -> Self {
        LlvmError::Build(value.to_string())
    }
}

/// A backend-local value kind.
///
/// Most values are described by an interned [`DataKind`], but allocations and
/// continuations produce raw pointers that have no `DataKind` of their own.
#[derive(Clone, Copy, PartialEq)]
enum VKind {
    Data(ConsVal<DataKind>),
    Ptr,
}

/// A module sink that keeps IR and lowers it to one LLVM module on demand.
///
/// The current `Backend` trait is deliberately a sink: it has no compile/load
/// lifecycle.  This backend therefore stores the modules and provides
/// [`LlvmBackend::emit_ir`] / [`LlvmBackend::write_bitcode`] as explicit
/// compilation steps.
///
/// `DataKind`s are interned by the frontend, so the backend needs the same
/// interner to inspect the types it is given.
pub struct LlvmBackend {
    symbols: SymbolCons,
    kinds: DataKindCons,
    modules: Vec<(ValuePath, IrMod)>,
}

impl LlvmBackend {
    pub fn new(symbols: SymbolCons, kinds: DataKindCons) -> Self {
        Self { symbols, kinds, modules: Vec::new() }
    }

    pub fn modules(&self) -> &[(ValuePath, IrMod)] {
        &self.modules
    }

    /// Lower all accepted modules into the given LLVM module.
    fn lower_all<'ctx>(
        &self,
        context: &'ctx Context,
        module: &Module<'ctx>,
        builder: &Builder<'ctx>,
    ) -> Result<(), LlvmError> {
        let defs = collect_kinds(&self.modules);
        let mut functions = HashMap::new();
        for (path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, path)?;
            let mut types = TypeResolver::new(
                context,
                &self.kinds,
                &defs,
                &self.symbols,
                module_target_data(module)?,
            );
            declare_module(module, &self.symbols, ir, &prefix, &mut types, &mut functions)?;
        }

        let mut effects = HashMap::new();
        for (path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, path)?;
            collect_effects(&self.symbols, ir, &prefix, &mut effects)?;
        }

        for (path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, path)?;
            let types = TypeResolver::new(
                context,
                &self.kinds,
                &defs,
                &self.symbols,
                module_target_data(module)?,
            );
            let mut lower = Lower {
                context,
                module,
                builder,
                symbols: &self.symbols,
                types,
                functions: &mut functions,
                effects: &effects,
                prefix,
            };
            lower.compile_module(ir)?;
        }

        if std::env::var("IRQ_DUMP_IR").is_ok() {
            eprintln!("{}", module.print_to_string().to_string());
        }
        let verify = std::env::var("IRQ_SKIP_VERIFY").is_err();
        if verify {
            module.verify().map_err(|err| {
                if std::env::var("IRQ_DUMP_IR").is_ok() {
                    eprintln!("{}", module.print_to_string().to_string());
                }
                LlvmError::Invalid(err.to_string())
            })?;
        }
        Ok(())
    }

    /// Lower all accepted modules into a single LLVM module and return textual IR.
    pub fn emit_ir(&self) -> Result<String, LlvmError> {
        let context = Context::create();
        let module = context.create_module("irinquia");
        configure_target(&module)?;
        let builder = context.create_builder();
        self.lower_all(&context, &module, &builder)?;
        Ok(module.print_to_string().to_string())
    }

    pub fn write_bitcode(&self, path: impl AsRef<Path>) -> Result<(), LlvmError> {
        let context = Context::create();
        let module = context.create_module("irinquia");
        configure_target(&module)?;
        let builder = context.create_builder();
        self.lower_all(&context, &module, &builder)?;
        let machine = target_machine(&module)?;
        optimize_module(&machine, &module)?;
        if !module.write_bitcode_to_path(path.as_ref()) {
            return Err(LlvmError::Build("failed to write bitcode".to_string()));
        }
        Ok(())
    }

    /// Emit a native object file ready to be linked with the C runtime.
    pub fn write_object(&self, path: impl AsRef<Path>) -> Result<(), LlvmError> {
        let context = Context::create();
        let module = context.create_module("irinquia");
        configure_target(&module)?;
        let builder = context.create_builder();
        self.lower_all(&context, &module, &builder)?;
        let machine = target_machine(&module)?;
        optimize_module(&machine, &module)?;
        machine
            .write_to_file(&module, FileType::Object, path.as_ref())
            .map_err(|err| LlvmError::Build(err.to_string()))?;
        Ok(())
    }
}

/// Run the optimization pipeline over a fully lowered module.
///
/// Stage 0 lowers into mostly-unoptimized IR: every temporary of a by-value
/// record (notably the 132-pointer `Prog` struct the self-hosted elaborator
/// threads through every helper) stays in memory, so an unoptimized `stage1`
/// gives `elab-type`/`elab-loop`/`elab-app-expr` frames of hundreds of KB and
/// the self-compile blows the default 8 MB stack.  `default<O1>` promotes the
/// scalar allocas (`mem2reg`/`sroa`), folds the resulting chains and runs the
/// safe tail-call pass, which shrinks those frames by orders of magnitude.
///
/// It is safe around the effect machinery: `_setjmp` is declared
/// `returns_twice`, so LLVM keeps its call, the branch on its result and every
/// value live across it intact; `with-alg` escape frames and `irq_resume`
/// contexts are address-taken allocas passed to the runtime, which pins them
/// in memory across the passes.
fn optimize_module(machine: &TargetMachine, module: &Module<'_>) -> Result<(), LlvmError> {
    module
        .run_passes("default<O1>", machine, PassBuilderOptions::create())
        .map_err(|err| LlvmError::Build(err.to_string()))?;
    module.verify().map_err(|err| LlvmError::Invalid(err.to_string()))?;
    Ok(())
}

impl Backend for LlvmBackend {
    fn mk_mod(&mut self, path: ValuePath, module: IrMod) -> Result<(), BackendError> {
        if self.modules.iter().any(|(existing, _)| existing == &path) {
            return Err(BackendError::DupDefinition);
        }
        self.modules.push((path, module));
        Ok(())
    }

    fn upd_elem(&mut self, path: ValuePath, elem: ModItem) -> Result<(), BackendError> {
        let Some((name, module_path)) = path.split_last() else {
            return Err(BackendError::NotFound);
        };
        let Some((_, module)) = self.modules.iter_mut().find(|(p, _)| p == module_path) else {
            return Err(BackendError::NotFound);
        };
        let Some(item) = module.ctnt.iter_mut().find(|item| &item.name == name) else {
            return Err(BackendError::NotFound);
        };
        item.item = elem;
        Ok(())
    }
}

fn configure_target(module: &Module<'_>) -> Result<(), LlvmError> {
    Target::initialize_all(&InitializationConfig::default());
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple)
        .map_err(|err| LlvmError::Build(format!("unknown target triple: {err}")))?;
    let machine = target
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::None,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .ok_or_else(|| LlvmError::Build("failed to create target machine".to_string()))?;
    module.set_triple(&triple);
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    Ok(())
}

fn target_machine(_module: &Module<'_>) -> Result<TargetMachine, LlvmError> {
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple)
        .map_err(|err| LlvmError::Build(format!("unknown target triple: {err}")))?;
    target
        .create_target_machine(
            &triple,
            "generic",
            "",
            // `default<O1>` above leaves the IR in good shape, but the code
            // generator still needs a non-None level to allocate the promoted
            // scalars into registers instead of one stack slot per SSA value.
            OptimizationLevel::Less,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .ok_or_else(|| LlvmError::Build("failed to create target machine".to_string()))
}

fn module_target_data(module: &Module<'_>) -> Result<TargetData, LlvmError> {
    let layout = module.get_data_layout();
    let layout = layout
        .as_str()
        .to_str()
        .map_err(|_| LlvmError::Invalid("module data layout is not UTF-8".to_string()))?;
    Ok(TargetData::create(layout))
}

// ---------------------------------------------------------------------------
// Module / function declaration
// ---------------------------------------------------------------------------

/// Collect every named kind reachable from the accepted modules.
///
/// `NamedKind::path` is an absolute module path, so the collected list can be
/// used to resolve nominal types across module boundaries.
fn collect_kinds(modules: &[(ValuePath, IrMod)]) -> Vec<NamedKind> {
    fn walk(ir: &IrMod, out: &mut Vec<NamedKind>) {
        out.extend(ir.kinds.iter().cloned());
        for item in &ir.ctnt {
            if let ModItem::Sub(sub) = &item.item {
                walk(sub, out);
            }
        }
    }

    let mut out = Vec::new();
    for (_, ir) in modules {
        walk(ir, &mut out);
    }
    out
}

fn declare_module<'ctx>(
    module: &Module<'ctx>,
    symbols: &SymbolCons,
    ir: &IrMod,
    prefix: &str,
    types: &mut TypeResolver<'ctx, '_>,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
) -> Result<(), LlvmError> {
    for item in &ir.ctnt {
        match &item.item {
            ModItem::Value(def) | ModItem::Func(def) => {
                let fname = function_name(symbols, prefix, item.name)?;
                if module.get_function(&fname).is_some() {
                    continue;
                }
                declare_thunk(module, types, &fname, def, functions)?;
            }
            ModItem::Sub(sub) => {
                let sub_prefix = join_symbol(symbols, prefix, item.name)?;
                declare_module(module, symbols, sub, &sub_prefix, types, functions)?;
            }
            ModItem::Data(_) | ModItem::Kind(_) | ModItem::Effect { .. } => {}
        }
    }

    Ok(())
}

/// Declare a `Func` or a module-level `Value` thunk.
fn declare_thunk<'ctx>(
    module: &Module<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    fname: &str,
    def: &FuncDef,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
) -> Result<(), LlvmError> {
    let entry = def
        .blocks
        .first()
        .ok_or_else(|| LlvmError::Invalid(format!("function {fname} has no blocks")))?;

    let mut params = Vec::with_capacity(entry.args.len());
    for arg in &entry.args {
        params.push(BasicMetadataTypeEnum::from(types.resolve(arg.kind)?));
    }

    let fn_ty = if types.is_unit(def.ret_kind) {
        types.context.void_type().fn_type(&params, false)
    } else {
        types.resolve(def.ret_kind)?.fn_type(&params, false)
    };

    let function = module.add_function(fname, fn_ty, None);
    functions.insert(fname.to_string(), function);
    Ok(())
}

/// Effect declarations are static: the backend only needs their argument kinds
/// to build the handler/perform call signatures.
#[derive(Clone)]
struct EffectInfo {
    args: Vec<ConsVal<DataKind>>,
}

fn collect_effects(
    symbols: &SymbolCons,
    ir: &IrMod,
    prefix: &str,
    effects: &mut HashMap<String, EffectInfo>,
) -> Result<(), LlvmError> {
    for item in &ir.ctnt {
        match &item.item {
            ModItem::Effect { args, .. } => {
                let path = join_symbol(symbols, prefix, item.name)?;
                effects.insert(
                    path,
                    EffectInfo { args: args.iter().map(|arg| arg.kind).collect() },
                );
            }
            ModItem::Sub(sub) => {
                let sub_prefix = join_symbol(symbols, prefix, item.name)?;
                collect_effects(symbols, sub, &sub_prefix, effects)?;
            }
            _ => {}
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Function lowering
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct TypedValue<'ctx> {
    value: BasicValueEnum<'ctx>,
    kind: VKind,
}

#[derive(Clone)]
struct BlockArg<'ctx> {
    value: BasicValueEnum<'ctx>,
    phi: Option<PhiValue<'ctx>>,
    kind: VKind,
}

/// How an outlined function receives its entry-block arguments.
enum OutlineParams<'p> {
    /// The first N entry arguments come from a closure environment.
    Captures(&'p [CaptureArg]),
    /// All entry arguments are ordinary call parameters.
    Plain,
}

struct Lower<'ctx, 'a> {
    context: &'ctx Context,
    module: &'a Module<'ctx>,
    builder: &'a Builder<'ctx>,
    symbols: &'a SymbolCons,
    types: TypeResolver<'ctx, 'a>,
    functions: &'a mut HashMap<String, FunctionValue<'ctx>>,
    effects: &'a HashMap<String, EffectInfo>,
    prefix: String,
}

impl<'ctx, 'a> Lower<'ctx, 'a> {
    fn compile_module(&mut self, ir: &IrMod) -> Result<(), LlvmError> {
        for item in &ir.ctnt {
            match &item.item {
                ModItem::Value(def) | ModItem::Func(def) => {
                    let fname = function_name(self.symbols, &self.prefix, item.name)?;
                    let function = *self.functions.get(&fname).ok_or_else(|| {
                        LlvmError::Invalid(format!("missing declaration for {fname}"))
                    })?;
                    self.compile_function(&fname, function, def)?;
                }
                ModItem::Sub(sub) => {
                    let sub_prefix = join_symbol(self.symbols, &self.prefix, item.name)?;
                    let saved = std::mem::replace(&mut self.prefix, sub_prefix);
                    self.compile_module(sub)?;
                    self.prefix = saved;
                }
                ModItem::Data(_) | ModItem::Kind(_) | ModItem::Effect { .. } => {}
            }
        }

        Ok(())
    }

    /// Lower a module-level function: only blocks outside handler regions are
    /// compiled here; handler regions are outlined on demand by `Perform`.
    fn compile_function(
        &mut self,
        fname: &str,
        function: FunctionValue<'ctx>,
        def: &FuncDef,
    ) -> Result<(), LlvmError> {
        let blocks = &def.blocks;
        if blocks.is_empty() {
            return Err(LlvmError::Invalid("function has no blocks".to_string()));
        }

        let scope = flow_scope(0, blocks)?;
        let ret_is_unit = self.types.is_unit(def.ret_kind);

        let mut bbs = Vec::with_capacity(blocks.len());
        for (index, _) in blocks.iter().enumerate() {
            let name = if index == 0 { "entry".to_string() } else { format!("bb{index}") };
            bbs.push(self.context.append_basic_block(function, &name));
        }

        let mut block_args: Vec<Vec<BlockArg<'ctx>>> = vec![Vec::new(); blocks.len()];
        let entry = blocks
            .first()
            .ok_or_else(|| LlvmError::Invalid("function has no blocks".to_string()))?;
        let mut args = Vec::with_capacity(entry.args.len());
        for (index, arg) in entry.args.iter().enumerate() {
            let Some(value) = function.get_nth_param(index as u32) else {
                return Err(LlvmError::Invalid(format!(
                    "entry block has more args than function params in {fname}"
                )));
            };
            args.push(BlockArg { value, phi: None, kind: VKind::Data(arg.kind) });
        }
        block_args[0] = args;

        self.declare_block_args(blocks, &scope, 0, &bbs, &mut block_args)?;
        self.stub_blocks(blocks, &scope, &bbs)?;
        self.lower_scope(fname, blocks, &scope, &bbs, &block_args, ret_is_unit)
    }

    /// Lower one block graph (already positioned in `bbs`) as a function body.
    fn lower_scope(
        &mut self,
        fname: &str,
        blocks: &[FnBlock],
        scope: &BTreeSet<usize>,
        bbs: &[BasicBlock<'ctx>],
        block_args: &[Vec<BlockArg<'ctx>>],
        ret_is_unit: bool,
    ) -> Result<(), LlvmError> {
        let mut instr_values: Vec<Vec<Option<Vec<TypedValue<'ctx>>>>> =
            blocks.iter().map(|block| vec![None; block.body.len()]).collect();

        for &bi in scope {
            self.builder.position_at_end(bbs[bi]);
            for (ii, instr) in blocks[bi].body.iter().enumerate() {
                let values = self.lower_instr(
                    fname,
                    blocks,
                    bi,
                    ii,
                    instr,
                    block_args,
                    &instr_values,
                )?;
                instr_values[bi][ii] = Some(values);
            }
            self.lower_term(
                bi,
                &blocks[bi].term,
                bbs,
                block_args,
                &instr_values,
                ret_is_unit,
            )?;
        }

        Ok(())
    }

    /// Create phis for the non-entry blocks of `scope`.
    fn declare_block_args(
        &mut self,
        blocks: &[FnBlock],
        scope: &BTreeSet<usize>,
        entry: usize,
        bbs: &[BasicBlock<'ctx>],
        block_args: &mut [Vec<BlockArg<'ctx>>],
    ) -> Result<(), LlvmError> {
        for &id in scope {
            if id == entry {
                continue;
            }
            self.builder.position_at_end(bbs[id]);
            let mut args = Vec::with_capacity(blocks[id].args.len());
            for arg in &blocks[id].args {
                let ty = self.types.resolve(arg.kind)?;
                let phi = self.builder.build_phi(ty, "arg")?;
                args.push(BlockArg { value: phi.as_basic_value(), phi: Some(phi), kind: VKind::Data(arg.kind) });
            }
            block_args[id] = args;
        }
        Ok(())
    }

    /// Terminate blocks that are lowered elsewhere (closure bodies, handler
    /// regions) so the LLVM module stays verifiable.
    fn stub_blocks(
        &self,
        blocks: &[FnBlock],
        scope: &BTreeSet<usize>,
        bbs: &[BasicBlock<'ctx>],
    ) -> Result<(), LlvmError> {
        for (index, _) in blocks.iter().enumerate() {
            if scope.contains(&index) {
                continue;
            }
            self.builder.position_at_end(bbs[index]);
            self.builder.build_unreachable()?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_instr(
        &mut self,
        fname: &str,
        blocks: &[FnBlock],
        bi: usize,
        ii: usize,
        instr: &Instr,
        block_args: &[Vec<BlockArg<'ctx>>],
        instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
    ) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
        match &instr.kind {
            InstrKind::Const { value, kind } => {
                let kind = VKind::Data(*kind);
                let value = self.lower_const(value, kind)?;
                Ok(vec![TypedValue { value, kind }])
            }
            InstrKind::Call { func, tail, args, ret } => {
                let mut llvm_args = Vec::with_capacity(args.len());
                let mut arg_types = Vec::with_capacity(args.len());
                for arg in args {
                    let typed = lookup_value(arg.value, bi, block_args, instr_values)?;
                    llvm_args.push(BasicMetadataValueEnum::from(typed.value));
                    arg_types.push(self.types.vkind_type(typed.kind)?);
                }

                let ret_kind = VKind::Data(*ret);
                let ret_ty = if self.types.vkind_is_unit(ret_kind) {
                    None
                } else {
                    Some(self.types.vkind_type(ret_kind)?)
                };

                let call_site = match func {
                    Callee::Mod(name) => {
                        let callee_name = join_symbol(self.symbols, &self.prefix, *name)?;
                        let function = *self.functions.get(&callee_name).ok_or_else(|| {
                            LlvmError::Invalid(format!("unknown function {callee_name}"))
                        })?;
                        self.builder.build_call(function, &llvm_args, "call")?
                    }
                    Callee::Far(path) => {
                        let callee_name = path_name(self.symbols, path)?;
                        let function = if let Some(function) =
                            self.functions.get(&callee_name).copied()
                        {
                            function
                        } else {
                            let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> =
                                arg_types.iter().copied().map(Into::into).collect();
                            let fn_ty = match ret_ty {
                                Some(ty) => ty.fn_type(&param_tys, false),
                                None => self.context.void_type().fn_type(&param_tys, false),
                            };
                            let function = self.module.add_function(&callee_name, fn_ty, None);
                            self.functions.insert(callee_name.clone(), function);
                            function
                        };
                        self.builder.build_call(function, &llvm_args, "call")?
                    }
                    Callee::Value(value_id) => {
                        let callee = lookup_value(*value_id, bi, block_args, instr_values)?;
                        let ptr = callee.value.into_pointer_value();
                        let is_closure = self.is_closure_kind(callee.kind)?;
                        let (fn_ptr, call_args, call_types) = if is_closure {
                            let ptr_ty = self.context.ptr_type(AddressSpace::default());
                            let closure_ty = closure_struct_type(self.context);
                            let fn_field = self.builder.build_struct_gep(
                                closure_ty,
                                ptr,
                                0,
                                "closure.fn",
                            )?;
                            let env_field = self.builder.build_struct_gep(
                                closure_ty,
                                ptr,
                                1,
                                "closure.env",
                            )?;
                            let env =
                                self.builder.build_load(ptr_ty, env_field, "closure.env")?;
                            let fn_ptr = self
                                .builder
                                .build_load(ptr_ty, fn_field, "closure.fn")?
                                .into_pointer_value();
                            let mut args = Vec::with_capacity(llvm_args.len() + 1);
                            args.push(BasicMetadataValueEnum::from(env));
                            args.extend(llvm_args.iter().copied());
                            let mut tys = Vec::with_capacity(arg_types.len() + 1);
                            tys.push(BasicMetadataTypeEnum::from(ptr_ty));
                            tys.extend(arg_types.iter().copied().map(BasicMetadataTypeEnum::from));
                            (fn_ptr, args, tys)
                        } else {
                            let tys: Vec<BasicMetadataTypeEnum<'ctx>> =
                                arg_types.iter().copied().map(Into::into).collect();
                            (ptr, llvm_args.clone(), tys)
                        };
                        let fn_ty = match ret_ty {
                            Some(ty) => ty.fn_type(&call_types, false),
                            None => self.context.void_type().fn_type(&call_types, false),
                        };
                        if call_args.len() != call_types.len() {
                            return Err(LlvmError::Invalid(
                                "closure call argument count mismatch".to_string(),
                            ));
                        }
                        self.builder.build_indirect_call(fn_ty, fn_ptr, &call_args, "call")?
                    }
                    Callee::Local(block_id) => {
                        let function = self.outline(
                            fname,
                            blocks,
                            *block_id,
                            OutlineParams::Plain,
                            Some(ret_kind),
                            &format!("local_{bi}_{ii}"),
                        )?;
                        self.builder.build_call(function, &llvm_args, "local")?
                    }
                };

                if *tail {
                    call_site.set_tail_call(true);
                }

                match call_site.try_as_basic_value() {
                    ValueKind::Basic(value) => Ok(vec![TypedValue { value, kind: ret_kind }]),
                    ValueKind::Instruction(_) => Ok(Vec::new()),
                }
            }
            InstrKind::Pure { op, args, tys } => {
                self.lower_pure(op, args, tys, bi, block_args, instr_values)
            }
            InstrKind::Load { ptr, kind } => {
                let address = lookup_value(*ptr, bi, block_args, instr_values)?;
                let kind = VKind::Data(*kind);
                let llvm_ty = self.types.vkind_type(kind)?;
                let value =
                    self.builder.build_load(llvm_ty, address.value.into_pointer_value(), "load")?;
                Ok(vec![TypedValue { value, kind }])
            }
            InstrKind::Store { ptr, value, .. } => {
                let address = lookup_value(*ptr, bi, block_args, instr_values)?;
                let value = lookup_value(*value, bi, block_args, instr_values)?;
                self.builder
                    .build_store(address.value.into_pointer_value(), value.value)?;
                Ok(Vec::new())
            }
            InstrKind::Alloc { kind, count, .. } => {
                let elem_ty = self.types.resolve(*kind)?;
                let count = match count {
                    Some(count) => Some(
                        lookup_value(*count, bi, block_args, instr_values)?
                            .value
                            .into_int_value(),
                    ),
                    None => None,
                };
                let ptr = build_malloc_call(self.context, self.module, self.builder, elem_ty, count)?;
                Ok(vec![TypedValue { value: ptr.into(), kind: VKind::Ptr }])
            }
            InstrKind::Dealloc { ptr } => {
                let address = lookup_value(*ptr, bi, block_args, instr_values)?;
                self.builder.build_free(address.value.into_pointer_value())?;
                Ok(Vec::new())
            }
            InstrKind::Cleanup { .. } => {
                // In-band cleanup runs as ordinary code emitted by the frontend;
                // the runtime continuation ABI has no cleanup hook yet.
                Ok(Vec::new())
            }
            InstrKind::Closure { entry, captures, kind, .. } => {
                let mut capture_values = Vec::with_capacity(captures.len());
                for capture in captures {
                    capture_values.push(lookup_value(
                        capture.value,
                        bi,
                        block_args,
                        instr_values,
                    )?);
                }
                let (fn_ptr, env_ptr) = self.outline_closure(
                    fname,
                    blocks,
                    bi,
                    ii,
                    *entry,
                    captures,
                    &capture_values,
                )?;
                let ptr_ty = self.context.ptr_type(AddressSpace::default());
                let closure_ty = closure_struct_type(self.context);
                let closure = self.builder.build_alloca(closure_ty, "closure")?;
                let fn_field =
                    self.builder.build_struct_gep(closure_ty, closure, 0, "closure.fn")?;
                let env_field =
                    self.builder.build_struct_gep(closure_ty, closure, 1, "closure.env")?;
                self.builder.build_store(fn_field, fn_ptr)?;
                self.builder.build_store(
                    env_field,
                    if captures.is_empty() { ptr_ty.const_null() } else { env_ptr },
                )?;
                Ok(vec![TypedValue { value: closure.into(), kind: VKind::Data(*kind) }])
            }
        }
    }

    fn is_closure_kind(&self, kind: VKind) -> Result<bool, LlvmError> {
        let VKind::Data(kind) = kind else {
            return Ok(false);
        };
        let data = self.types.data(kind)?;
        Ok(matches!(data, DataKind::Ref(RefKind::Func { space: FuncSpace::Closure })))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_term(
        &mut self,
        bi: usize,
        term: &Terminator,
        bbs: &[BasicBlock<'ctx>],
        block_args: &[Vec<BlockArg<'ctx>>],
        instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
        ret_is_unit: bool,
    ) -> Result<(), LlvmError> {
        match term {
            Terminator::Ret { value } => {
                let value = lookup_value(*value, bi, block_args, instr_values)?;
                if ret_is_unit {
                    self.builder.build_return(None)?;
                } else {
                    self.builder.build_return(Some(&value.value))?;
                }
            }
            Terminator::Unreachable => {
                self.builder.build_unreachable()?;
            }
            Terminator::Br { kind, targets } => {
                let current_bb = self
                    .builder
                    .get_insert_block()
                    .ok_or_else(|| LlvmError::Build("builder has no insert block".to_string()))?;

                match kind {
                    BrKind::Uncond => {
                        let Some(target) = targets.first() else {
                            return Err(LlvmError::Invalid("uncond br has no target".to_string()));
                        };
                        self.add_incoming(target.block, &target.args, current_bb, bi, block_args, instr_values)?;
                        self.builder.build_unconditional_branch(bbs[target.block])?;
                    }
                    BrKind::Boolean { cond } => {
                        if targets.len() != 2 {
                            return Err(LlvmError::Invalid(
                                "boolean br needs two targets".to_string(),
                            ));
                        }
                        let cond = lookup_value(*cond, bi, block_args, instr_values)?;
                        let cond = cond.value.into_int_value();
                        for target in targets {
                            self.add_incoming(target.block, &target.args, current_bb, bi, block_args, instr_values)?;
                        }
                        self.builder.build_conditional_branch(
                            cond,
                            bbs[targets[0].block],
                            bbs[targets[1].block],
                        )?;
                    }
                    BrKind::Switch { scrutinee, cases } => {
                        if targets.len() != cases.len() + 1 {
                            return Err(LlvmError::Invalid(
                                "switch targets must be cases + default".to_string(),
                            ));
                        }
                        let switch_value =
                            lookup_value(*scrutinee, bi, block_args, instr_values)?
                                .value
                                .into_int_value();

                        let mut llvm_cases = Vec::with_capacity(cases.len());
                        for (case, target) in cases.iter().zip(targets.iter()) {
                            let case = lookup_value(*case, bi, block_args, instr_values)?
                                .value
                                .into_int_value();
                            if !case.is_const() {
                                return Err(LlvmError::Invalid(
                                    "switch case is not a constant".to_string(),
                                ));
                            }
                            llvm_cases.push((case, bbs[target.block]));
                        }

                        for target in targets {
                            self.add_incoming(target.block, &target.args, current_bb, bi, block_args, instr_values)?;
                        }

                        let default = targets.last().expect("checked targets").block;
                        self.builder.build_switch(switch_value, bbs[default], &llvm_cases)?;
                    }
                    BrKind::SumElim { scrutinee } => {
                        let scrutinee = lookup_value(*scrutinee, bi, block_args, instr_values)?;
                        let VKind::Data(scrutinee_kind) = scrutinee.kind else {
                            return Err(LlvmError::Invalid(
                                "sum elimination operand is not a coproduct".to_string(),
                            ));
                        };
                        let variants = self
                            .types
                            .coproduct_variants(scrutinee_kind)?
                            .ok_or_else(|| {
                                LlvmError::Invalid(
                                    "sum elimination operand is not a coproduct".to_string(),
                                )
                            })?;
                        if variants.is_empty() {
                            return Err(LlvmError::Invalid(
                                "cannot eliminate an empty coproduct".to_string(),
                            ));
                        }
                        if targets.len() != variants.len() {
                            return Err(LlvmError::Invalid(format!(
                                "sum elimination expects {} targets, got {}",
                                variants.len(),
                                targets.len()
                            )));
                        }

                        let cop_ty = self.types.resolve(scrutinee_kind)?;
                        if !cop_ty.is_struct_type() {
                            return Err(LlvmError::Invalid(
                                "coproduct does not lower to a struct".to_string(),
                            ));
                        }
                        let tag = self
                            .builder
                            .build_extract_value(scrutinee.value.into_struct_value(), 0, "tag")?
                            .into_int_value();

                        for target in targets {
                            self.add_incoming(target.block, &target.args, current_bb, bi, block_args, instr_values)?;
                        }

                        let default = targets.last().expect("checked targets").block;
                        let mut llvm_cases = Vec::with_capacity(variants.len() - 1);
                        for (index, target) in
                            targets.iter().enumerate().take(variants.len() - 1)
                        {
                            let case = self.context.i8_type().const_int(index as u64, false);
                            llvm_cases.push((case, bbs[target.block]));
                        }
                        self.builder.build_switch(tag, bbs[default], &llvm_cases)?;
                    }
                }
            }
            Terminator::Perform { effect, op, args, ret, resume_dest, .. } => {
                self.lower_perform(
                    bi,
                    bbs,
                    block_args,
                    instr_values,
                    effect,
                    *op,
                    args,
                    *ret,
                    resume_dest,
                )?;
            }
            Terminator::Install { handlers, body, escape, ret } => {
                self.lower_install(
                    bi,
                    bbs,
                    block_args,
                    instr_values,
                    handlers,
                    body,
                    escape,
                    *ret,
                )?;
            }
            Terminator::Resume { cont, value, .. } => {
                self.lower_resume(bi, block_args, instr_values, *cont, *value)?;
            }
        }

        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    /// Delimited effect invocation with *dynamic* dispatch.
    ///
    /// `with-alg` registers handler closures in the C runtime's handler stack
    /// (keyed by `ir::effect_id`), so a perform can cross function and closure
    /// boundaries.  The perform site saves the machine context with `_setjmp`
    /// directly (the frame is still live), calls the handler, and is resumed by
    /// `irq_resume` writing the boxed value and `longjmp`-ing back.
    #[allow(clippy::too_many_arguments)]
    fn lower_perform(
        &mut self,
        bi: usize,
        bbs: &[BasicBlock<'ctx>],
        block_args: &[Vec<BlockArg<'ctx>>],
        instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
        effect: &ValuePath,
        op: ValueId,
        args: &[CallArg],
        ret: ConsVal<DataKind>,
        resume_dest: &TargetDest,
    ) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
        let ptr_ty = self.context.ptr_type(AddressSpace::default());
        let ptr_meta = BasicMetadataTypeEnum::from(ptr_ty);
        let i64_ty = self.context.i64_type();
        let effect_name = path_name(self.symbols, effect)?;
        if let Some(info) = self.effects.get(&effect_name) {
            if args.len() != info.args.len() {
                return Err(LlvmError::Invalid(format!(
                    "perform for {effect_name} expects {} args, got {}",
                    info.args.len(),
                    args.len()
                )));
            }
        }
        let id = crate::ir::effect_id(&effect_name);

        let current_bb = self
            .builder
            .get_insert_block()
            .ok_or_else(|| LlvmError::Build("builder has no insert block".to_string()))?;
        let current_fn = current_bb
            .get_parent()
            .ok_or_else(|| LlvmError::Build("block has no parent function".to_string()))?;

        let ctx_ty = irq_ctx_type(self.context);
        let ctx = self.builder.build_alloca(ctx_ty, "irq.ctx")?;
        let setjmp = setjmp_function(self.context, self.module);
        let jmp_arg = self.builder.build_struct_gep(ctx_ty, ctx, 0, "irq.jmp")?;
        let call = self.builder.build_call(setjmp, &[jmp_arg.into()], "irq.save")?;
        let pick = match call.try_as_basic_value() {
            ValueKind::Basic(value) => value.into_int_value(),
            ValueKind::Instruction(_) => {
                return Err(LlvmError::Build("_setjmp did not return a value".to_string()));
            }
        };
        let zero = self.context.i32_type().const_zero();
        let resumed =
            self.builder.build_int_compare(IntPredicate::NE, pick, zero, "irq.resumed")?;

        let resume_bb = self.context.append_basic_block(current_fn, "perform.resume");
        let call_bb = self.context.append_basic_block(current_fn, "perform.call");
        self.builder.build_conditional_branch(resumed, resume_bb, call_bb)?;

        // Normal path: look the innermost handler up in the runtime stack and
        // call it as `(env, op, args..., continuation)`.
        self.builder.position_at_end(call_bb);
        let closure = call_runtime_ptr(
            self.context,
            self.module,
            self.builder,
            "irq_handler",
            &[BasicMetadataTypeEnum::from(i64_ty)],
            &[i64_ty.const_int(id, false).into()],
        )?;
        if !closure.is_null() {
            // Dynamic checks are the runtime's job; nothing to do here.
        }
        let closure_ty = closure_struct_type(self.context);
        let fn_field = self.builder.build_struct_gep(closure_ty, closure, 0, "handler.fn")?;
        let env_field = self.builder.build_struct_gep(closure_ty, closure, 1, "handler.env")?;
        let handler_fn = self
            .builder
            .build_load(ptr_ty, fn_field, "handler.fn")?
            .into_pointer_value();
        let handler_env = self.builder.build_load(ptr_ty, env_field, "handler.env")?;

        let op_value = lookup_value(op, bi, block_args, instr_values)?;
        let mut param_tys = Vec::with_capacity(args.len() + 3);
        let mut call_args = Vec::with_capacity(args.len() + 3);
        param_tys.push(ptr_meta);
        call_args.push(handler_env.into());
        param_tys.push(BasicMetadataTypeEnum::from(self.types.vkind_type(op_value.kind)?));
        call_args.push(op_value.value.into());
        for arg in args {
            let typed = lookup_value(arg.value, bi, block_args, instr_values)?;
            param_tys.push(BasicMetadataTypeEnum::from(self.types.vkind_type(typed.kind)?));
            call_args.push(typed.value.into());
        }
        param_tys.push(ptr_meta);
        call_args.push(ctx.into());
        // A handler that resumes never returns; one that returns its value
        // (boxed) instead leaves the enclosing `with-alg` early.
        let fn_ty = ptr_ty.fn_type(&param_tys, false);
        let returned = self.builder.build_indirect_call(fn_ty, handler_fn, &call_args, "handler")?;
        let boxed = match returned.try_as_basic_value() {
            ValueKind::Basic(value) => value.into_pointer_value(),
            ValueKind::Instruction(_) => {
                return Err(LlvmError::Build("handler did not return a value".to_string()));
            }
        };
        emit_runtime_call_void(
            self.context,
            self.module,
            self.builder,
            "irq_escape",
            &[ptr_meta],
            &[boxed.into()],
        )?;
        self.builder.build_unreachable()?;

        // Resumed path: the runtime boxed the resumed value and wrote it here.
        self.builder.position_at_end(resume_bb);
        let result_field = self.builder.build_struct_gep(ctx_ty, ctx, 1, "irq.result")?;
        let boxed = self.builder.build_load(ptr_ty, result_field, "irq.result")?;
        let ret_kind = VKind::Data(ret);
        let ret_ty = self.types.vkind_type(ret_kind)?;
        let value = self
            .builder
            .build_load(ret_ty, boxed.into_pointer_value(), "perform.value")?;

        // `resume_dest` receives the resumed value first, then its own args.
        let mut incoming = vec![TypedValue { value, kind: ret_kind }];
        for arg in &resume_dest.args {
            incoming.push(lookup_value(*arg, bi, block_args, instr_values)?);
        }
        self.add_incoming_typed(resume_dest.block, &incoming, resume_bb, block_args)?;
        self.builder.build_unconditional_branch(bbs[resume_dest.block])?;

        Ok(Vec::new())
    }

    /// `with-alg`: push an escape frame, install the handlers, and split into
    /// the body path and the (handler-returned) escape path.
    #[allow(clippy::too_many_arguments)]
    fn lower_install(
        &mut self,
        bi: usize,
        bbs: &[BasicBlock<'ctx>],
        block_args: &[Vec<BlockArg<'ctx>>],
        instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
        handlers: &[(ValuePath, ValueId)],
        body: &TargetDest,
        escape: &TargetDest,
        ret: ConsVal<DataKind>,
    ) -> Result<(), LlvmError> {
        let ptr_ty = self.context.ptr_type(AddressSpace::default());
        let ptr_meta = BasicMetadataTypeEnum::from(ptr_ty);
        let i64_ty = self.context.i64_type();

        let current_bb = self
            .builder
            .get_insert_block()
            .ok_or_else(|| LlvmError::Build("builder has no insert block".to_string()))?;
        let current_fn = current_bb
            .get_parent()
            .ok_or_else(|| LlvmError::Build("block has no parent function".to_string()))?;

        let ctx_ty = irq_ctx_type(self.context);
        let ctx = self.builder.build_alloca(ctx_ty, "irq.esc")?;
        call_runtime_ptr(
            self.context,
            self.module,
            self.builder,
            "irq_escape_frame",
            &[ptr_meta],
            &[ctx.into()],
        )?;

        for (effect, handler_value) in handlers {
            let effect_name = path_name(self.symbols, effect)?;
            let id = crate::ir::effect_id(&effect_name);
            let handler = lookup_value(*handler_value, bi, block_args, instr_values)?;
            let closure = handler.value.into_pointer_value();
            let closure_ty = closure_struct_type(self.context);
            let fn_field = self.builder.build_struct_gep(closure_ty, closure, 0, "handler.fn")?;
            let fn_ptr = self.builder.build_load(ptr_ty, fn_field, "handler.fn")?;
            let env_field = self.builder.build_struct_gep(closure_ty, closure, 1, "handler.env")?;
            let env = self.builder.build_load(ptr_ty, env_field, "handler.env")?;
            let effect_id = i64_ty.const_int(id, false);
            emit_runtime_call_void(
                self.context,
                self.module,
                self.builder,
                "irq_handle_add",
                &[BasicMetadataTypeEnum::from(i64_ty), ptr_meta, ptr_meta],
                &[effect_id.into(), fn_ptr.into(), env.into()],
            )?;
        }

        let setjmp = setjmp_function(self.context, self.module);
        let jmp_arg = self.builder.build_struct_gep(ctx_ty, ctx, 0, "irq.jmp")?;
        let call = self.builder.build_call(setjmp, &[jmp_arg.into()], "irq.esc.save")?;
        let pick = match call.try_as_basic_value() {
            ValueKind::Basic(value) => value.into_int_value(),
            ValueKind::Instruction(_) => {
                return Err(LlvmError::Build("_setjmp did not return a value".to_string()));
            }
        };
        let zero = self.context.i32_type().const_zero();
        let escaped =
            self.builder.build_int_compare(IntPredicate::NE, pick, zero, "irq.escaped")?;
        let escape_bb = self.context.append_basic_block(current_fn, "with-alg.escape");
        self.add_incoming(body.block, &body.args, current_bb, bi, block_args, instr_values)?;
        self.builder.build_conditional_branch(escaped, escape_bb, bbs[body.block])?;

        // Escaped: unbox the handler's returned value for `escape`.
        self.builder.position_at_end(escape_bb);
        let result_field = self.builder.build_struct_gep(ctx_ty, ctx, 1, "irq.esc.value")?;
        let boxed = self.builder.build_load(ptr_ty, result_field, "irq.esc.value")?;
        let ret_kind = VKind::Data(ret);
        let ret_ty = self.types.vkind_type(ret_kind)?;
        let escaped_value = self
            .builder
            .build_load(ret_ty, boxed.into_pointer_value(), "with-alg.value")?;
        let mut incoming = vec![TypedValue { value: escaped_value, kind: ret_kind }];
        for arg in &escape.args {
            incoming.push(lookup_value(*arg, bi, block_args, instr_values)?);
        }
        self.add_incoming_typed(escape.block, &incoming, escape_bb, block_args)?;
        self.builder.build_unconditional_branch(bbs[escape.block])?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_resume(
        &mut self,
        bi: usize,
        block_args: &[Vec<BlockArg<'ctx>>],
        instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
        cont: ValueId,
        value: ValueId,
    ) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
        let ptr_ty = self.context.ptr_type(AddressSpace::default());
        let ptr_meta = BasicMetadataTypeEnum::from(ptr_ty);
        let ctx = lookup_value(cont, bi, block_args, instr_values)?;
        let value = lookup_value(value, bi, block_args, instr_values)?;
        let value_ty = self.types.vkind_type(value.kind)?;
        // The box must survive the stack rollback, so it lives on the heap.
        let boxed =
            build_malloc_call(self.context, self.module, self.builder, value_ty, None)?;
        self.builder.build_store(boxed, value.value)?;
        emit_runtime_call_void(
            self.context,
            self.module,
            self.builder,
            "irq_resume",
            &[ptr_meta, ptr_meta],
            &[ctx.value.into_pointer_value().into(), boxed.into()],
        )?;
        self.builder.build_unreachable()?;
        Ok(Vec::new())
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_pure(
        &mut self,
        op: &PureKind,
        operands: &[ValueId],
        result_kinds: &[ConsVal<DataKind>],
        bi: usize,
        block_args: &[Vec<BlockArg<'ctx>>],
        instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
    ) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
        let values = operands
            .iter()
            .map(|id| lookup_value(*id, bi, block_args, instr_values))
            .collect::<Result<Vec<_>, _>>()?;

        if result_kinds.len() != 1 {
            return Err(LlvmError::Unsupported(
                "multi-result pure ops are not lowered yet".to_string(),
            ));
        }
        let result_kind = VKind::Data(result_kinds[0]);

        let value = match op {
            PureKind::Add
            | PureKind::Sub
            | PureKind::Mul
            | PureKind::Div
            | PureKind::Rem
            | PureKind::Neg
            | PureKind::BAnd
            | PureKind::BOr
            | PureKind::BXor
            | PureKind::BNot
            | PureKind::Shl
            | PureKind::ShrA
            | PureKind::ShrL
            | PureKind::Eq
            | PureKind::Ne
            | PureKind::Lt
            | PureKind::Le
            | PureKind::Gt
            | PureKind::Ge => self.lower_arithmetic(op, &values)?,
            PureKind::Select => {
                if values.len() != 3 {
                    return Err(LlvmError::Invalid(
                        "select expects condition, then, else".to_string(),
                    ));
                }
                let cond = values[0].value.into_int_value();
                self.builder.build_select(cond, values[1].value, values[2].value, "select")?
            }
            PureKind::Cast { kind } => {
                if values.len() != 1 {
                    return Err(LlvmError::Invalid("cast expects one operand".to_string()));
                }
                self.lower_cast(*kind, values[0].value, result_kind)?
            }
            PureKind::Proj { mode, field } => {
                self.lower_proj(*mode, *field, &values, result_kind)?
            }
            PureKind::Prod => {
                let target_ty = self.types.vkind_type(result_kind)?;
                if !target_ty.is_struct_type() {
                    return Err(LlvmError::Invalid(
                        "Prod result kind is not a struct".to_string(),
                    ));
                }
                let struct_ty = target_ty.into_struct_type();
                let mut aggregate = struct_ty.const_zero();
                for (index, value) in values.iter().enumerate() {
                    aggregate = self
                        .builder
                        .build_insert_value(aggregate, value.value, index as u32, "prod")?
                        .into_struct_value();
                }
                aggregate.into()
            }
            PureKind::Inj { variant } => self.lower_inj(*variant, &values, result_kind)?,
            PureKind::Index { .. } => {
                return Err(LlvmError::Unsupported(
                    "index projection is not lowered yet".to_string(),
                ));
            }
        };

        Ok(vec![TypedValue { value, kind: result_kind }])
    }

    fn lower_arithmetic(
        &mut self,
        kind: &PureKind,
        values: &[TypedValue<'ctx>],
    ) -> Result<BasicValueEnum<'ctx>, LlvmError> {
        let is_float = match values.first() {
            Some(value) => self.types.vkind_type(value.kind)?.is_float_type(),
            None => false,
        };

        if is_float {
            let lhs = values
                .first()
                .ok_or_else(|| LlvmError::Invalid("missing float operand".to_string()))?
                .value
                .into_float_value();
            let rhs = values.get(1).map(|value| value.value.into_float_value());

            return Ok(match kind {
                PureKind::Add => self.builder.build_float_add(lhs, rhs.unwrap(), "add")?.into(),
                PureKind::Sub => self.builder.build_float_sub(lhs, rhs.unwrap(), "sub")?.into(),
                PureKind::Mul => self.builder.build_float_mul(lhs, rhs.unwrap(), "mul")?.into(),
                PureKind::Div => self.builder.build_float_div(lhs, rhs.unwrap(), "div")?.into(),
                PureKind::Rem => self.builder.build_float_rem(lhs, rhs.unwrap(), "rem")?.into(),
                PureKind::Neg => self.builder.build_float_neg(lhs, "neg")?.into(),
                PureKind::Eq => self
                    .builder
                    .build_float_compare(FloatPredicate::OEQ, lhs, rhs.unwrap(), "eq")?
                    .into(),
                PureKind::Ne => self
                    .builder
                    .build_float_compare(FloatPredicate::ONE, lhs, rhs.unwrap(), "ne")?
                    .into(),
                PureKind::Lt => self
                    .builder
                    .build_float_compare(FloatPredicate::OLT, lhs, rhs.unwrap(), "lt")?
                    .into(),
                PureKind::Le => self
                    .builder
                    .build_float_compare(FloatPredicate::OLE, lhs, rhs.unwrap(), "le")?
                    .into(),
                PureKind::Gt => self
                    .builder
                    .build_float_compare(FloatPredicate::OGT, lhs, rhs.unwrap(), "gt")?
                    .into(),
                PureKind::Ge => self
                    .builder
                    .build_float_compare(FloatPredicate::OGE, lhs, rhs.unwrap(), "ge")?
                    .into(),
                _ => {
                    return Err(LlvmError::Unsupported(format!(
                        "float operation {kind:?} is not supported"
                    )));
                }
            });
        }

        let lhs = values
            .first()
            .ok_or_else(|| LlvmError::Invalid("missing integer operand".to_string()))?
            .value
            .into_int_value();

        let rhs = values.get(1).map(|value| value.value.into_int_value());

        Ok(match kind {
            PureKind::Add => self.builder.build_int_add(lhs, rhs.unwrap(), "add")?.into(),
            PureKind::Sub => self.builder.build_int_sub(lhs, rhs.unwrap(), "sub")?.into(),
            PureKind::Mul => self.builder.build_int_mul(lhs, rhs.unwrap(), "mul")?.into(),
            PureKind::Div => self
                .builder
                .build_int_signed_div(lhs, rhs.unwrap(), "div")?
                .into(),
            PureKind::Rem => self
                .builder
                .build_int_signed_rem(lhs, rhs.unwrap(), "rem")?
                .into(),
            PureKind::Neg => self.builder.build_int_neg(lhs, "neg")?.into(),
            PureKind::BAnd => self.builder.build_and(lhs, rhs.unwrap(), "and")?.into(),
            PureKind::BOr => self.builder.build_or(lhs, rhs.unwrap(), "or")?.into(),
            PureKind::BXor => self.builder.build_xor(lhs, rhs.unwrap(), "xor")?.into(),
            PureKind::BNot => self.builder.build_not(lhs, "not")?.into(),
            PureKind::Shl => self.builder.build_left_shift(lhs, rhs.unwrap(), "shl")?.into(),
            PureKind::ShrA => self
                .builder
                .build_right_shift(lhs, rhs.unwrap(), true, "shr")?
                .into(),
            PureKind::ShrL => self
                .builder
                .build_right_shift(lhs, rhs.unwrap(), false, "shr")?
                .into(),
            PureKind::Eq => self
                .builder
                .build_int_compare(IntPredicate::EQ, lhs, rhs.unwrap(), "eq")?
                .into(),
            PureKind::Ne => self
                .builder
                .build_int_compare(IntPredicate::NE, lhs, rhs.unwrap(), "ne")?
                .into(),
            PureKind::Lt => self
                .builder
                .build_int_compare(IntPredicate::SLT, lhs, rhs.unwrap(), "lt")?
                .into(),
            PureKind::Le => self
                .builder
                .build_int_compare(IntPredicate::SLE, lhs, rhs.unwrap(), "le")?
                .into(),
            PureKind::Gt => self
                .builder
                .build_int_compare(IntPredicate::SGT, lhs, rhs.unwrap(), "gt")?
                .into(),
            PureKind::Ge => self
                .builder
                .build_int_compare(IntPredicate::SGE, lhs, rhs.unwrap(), "ge")?
                .into(),
            _ => {
                return Err(LlvmError::Unsupported(format!(
                    "integer operation {kind:?} is not supported"
                )));
            }
        })
    }

    fn lower_cast(
        &mut self,
        kind: CastKind,
        value: BasicValueEnum<'ctx>,
        result_kind: VKind,
    ) -> Result<BasicValueEnum<'ctx>, LlvmError> {
        let target = self.types.vkind_type(result_kind)?;

        match kind {
            CastKind::BitReinterpret => {
                Ok(self.builder.build_bit_cast(value, target, "cast")?)
            }
            CastKind::SExt => Ok(self
                .builder
                .build_int_s_extend(value.into_int_value(), target.into_int_type(), "cast")?
                .into()),
            CastKind::ZExt => Ok(self
                .builder
                .build_int_z_extend(value.into_int_value(), target.into_int_type(), "cast")?
                .into()),
            CastKind::Trunc => Ok(self
                .builder
                .build_int_truncate(value.into_int_value(), target.into_int_type(), "cast")?
                .into()),
            CastKind::Int2Ptr => Ok(self
                .builder
                .build_int_to_ptr(value.into_int_value(), target.into_pointer_type(), "cast")?
                .into()),
            CastKind::Ptr2Int => Ok(self
                .builder
                .build_ptr_to_int(value.into_pointer_value(), target.into_int_type(), "cast")?
                .into()),
        }
    }

    fn lower_proj(
        &mut self,
        access: AccessMode,
        field: Symbol,
        values: &[TypedValue<'ctx>],
        result_kind: VKind,
    ) -> Result<BasicValueEnum<'ctx>, LlvmError> {
        let base = values
            .first()
            .ok_or_else(|| LlvmError::Invalid("proj expects a base operand".to_string()))?;

        if matches!(access, AccessMode::Ref) {
            return Err(LlvmError::Unsupported(
                "reference projection requires a typed base; not lowered yet".to_string(),
            ));
        }

        let field_label = symbol_name(self.symbols, field).unwrap_or_default();
        let VKind::Data(base_kind) = base.kind else {
            return Err(LlvmError::Invalid(format!(
                "value projection base is not a nominal product or coproduct (field {field_label})"
            )));
        };
        let DataKind::Nominal(path) = self.types.data(base_kind)?.clone() else {
            return Err(LlvmError::Invalid(format!(
                "value projection on field {field_label}: base kind is {:?}",
                self.types.data(base_kind)?
            )));
        };
        let def = self.types.def(&path)?.clone();
        let field_name = symbol_name(self.symbols, field)?;
        let value = match def {
            KindDef::Product { fields } => {
                let index = field_index(self.symbols, fields.iter().map(|f| f.name), &field_name)?;
                self.builder.build_extract_value(
                    base.value.into_struct_value(),
                    index as u32,
                    "proj",
                )?
            }
            KindDef::Coproduct { variants } => {
                let index =
                    field_index(self.symbols, variants.iter().map(|v| v.name), &field_name)?;
                let payload_kind = variants[index].kind;
                let payload_ty = self.types.resolve(payload_kind)?;

                let cop_ty = self.types.resolve(base_kind)?;
                if !cop_ty.is_struct_type() {
                    return Err(LlvmError::Invalid(
                        "coproduct does not lower to a struct".to_string(),
                    ));
                }
                let cop_struct = cop_ty.into_struct_type();
                let payload_array_ty = cop_struct
                    .get_field_type_at_index(1)
                    .ok_or_else(|| {
                        LlvmError::Invalid("coproduct payload field is missing".to_string())
                    })?
                    .into_array_type();

                let payload =
                    self.builder.build_extract_value(base.value.into_struct_value(), 1, "payload")?;
                let slot = self.builder.build_alloca(payload_array_ty, "payload")?;
                let align = self.types.abi_alignment(&payload_ty).max(1);
                if let Some(instruction) = slot.as_instruction() {
                    instruction.set_alignment(align).ok();
                }
                self.builder.build_store(slot, payload)?;

                let payload_ptr_ty = self.context.ptr_type(AddressSpace::default());
                let payload_ptr =
                    self.builder.build_pointer_cast(slot, payload_ptr_ty, "payload_ptr")?;
                self.builder.build_load(payload_ty, payload_ptr, "proj")?
            }
            KindDef::Alias { .. } | KindDef::Prim { .. } | KindDef::VTable { .. } => {
                return Err(LlvmError::Invalid(
                    "value projection base is not a product or coproduct".to_string(),
                ));
            }
        };

        if self.types.vkind_type(result_kind)? != value.get_type() {
            return Err(LlvmError::Invalid(
                "proj result kind does not match LLVM field type".to_string(),
            ));
        }

        Ok(value)
    }

    fn lower_inj(
        &mut self,
        field: Symbol,
        values: &[TypedValue<'ctx>],
        result_kind: VKind,
    ) -> Result<BasicValueEnum<'ctx>, LlvmError> {
        if values.len() != 1 {
            return Err(LlvmError::Invalid(
                "coproduct injection expects one operand".to_string(),
            ));
        }
        let VKind::Data(result_kind_id) = result_kind else {
            return Err(LlvmError::Invalid(
                "injection result is not a coproduct".to_string(),
            ));
        };
        let variants = self
            .types
            .coproduct_variants(result_kind_id)?
            .ok_or_else(|| LlvmError::Invalid("injection result is not a coproduct".to_string()))?;
        let field_name = symbol_name(self.symbols, field)?;
        let index = field_index(self.symbols, variants.iter().map(|v| v.name), &field_name)?;
        let payload_kind = variants[index].kind;
        let payload_ty = self.types.resolve(payload_kind)?;
        let operand_ty = self.types.vkind_type(values[0].kind)?;
        if operand_ty != payload_ty {
            return Err(LlvmError::Invalid(
                "coproduct injection operand type does not match the variant".to_string(),
            ));
        }

        let cop_ty = self.types.resolve(result_kind_id)?;
        if !cop_ty.is_struct_type() {
            return Err(LlvmError::Invalid(
                "coproduct does not lower to a struct".to_string(),
            ));
        }
        let cop_struct = cop_ty.into_struct_type();
        let payload_array_ty = cop_struct
            .get_field_type_at_index(1)
            .ok_or_else(|| LlvmError::Invalid("coproduct payload field is missing".to_string()))?
            .into_array_type();

        let slot = self.builder.build_alloca(payload_array_ty, "payload")?;
        let align = self.types.abi_alignment(&payload_ty).max(1);
        if let Some(instruction) = slot.as_instruction() {
            instruction.set_alignment(align).ok();
        }
        self.builder.build_store(slot, payload_array_ty.const_zero())?;
        let payload_ptr_ty = self.context.ptr_type(AddressSpace::default());
        let payload_ptr = self.builder.build_pointer_cast(slot, payload_ptr_ty, "payload_ptr")?;
        self.builder.build_store(payload_ptr, values[0].value)?;
        let payload = self.builder.build_load(payload_array_ty, slot, "payload")?;

        let mut aggregate = cop_struct.const_zero();
        let tag = self.context.i8_type().const_int(index as u64, false);
        aggregate = self
            .builder
            .build_insert_value(aggregate, tag, 0, "tag")?
            .into_struct_value();
        aggregate = self
            .builder
            .build_insert_value(aggregate, payload, 1, "payload")?
            .into_struct_value();
        Ok(aggregate.into())
    }

    fn lower_const(
        &mut self,
        kind: &ConstKind,
        result_kind: VKind,
    ) -> Result<BasicValueEnum<'ctx>, LlvmError> {
        let ty = self.types.vkind_type(result_kind)?;
        match kind {
            ConstKind::Unit => {
                if !self.types.vkind_is_unit(result_kind) {
                    return Err(LlvmError::Invalid(
                        "unit constant with a non-unit kind".to_string(),
                    ));
                }
                Ok(self.context.i8_type().const_zero().into())
            }
            ConstKind::Bool(value) => {
                Ok(self.context.bool_type().const_int((*value).into(), false).into())
            }
            ConstKind::Int(value) => Ok(ty.into_int_type().const_int(*value as u64, true).into()),
            ConstKind::Float(value) => Ok(ty.into_float_type().const_float(*value).into()),
            ConstKind::Bytes(bytes) => {
                // NUL-terminated global string, usable as a C `char*`.
                let data = self.context.const_string(bytes, true);
                let global = self.module.add_global(data.get_type(), None, "irq.str");
                global.set_initializer(&data);
                global.set_constant(true);
                global.set_unnamed_addr(true);
                Ok(global.as_pointer_value().into())
            }
            ConstKind::Data(symbol) => {
                let text = symbol_name(self.symbols, *symbol)?;
                let data = self.context.const_string(text.as_bytes(), true);
                let global = self.module.add_global(data.get_type(), None, "irq.data");
                global.set_initializer(&data);
                global.set_constant(true);
                global.set_unnamed_addr(true);
                Ok(global.as_pointer_value().into())
            }
            ConstKind::Value(path) => {
                let name = path_name(self.symbols, path)?;
                let function = *self.functions.get(&name).ok_or_else(|| {
                    LlvmError::Invalid(format!("unknown value or function {name}"))
                })?;
                if matches!(self.types.data_kind(result_kind)?, Some(DataKind::Ref(RefKind::Func { .. })))
                {
                    // A first-class function pointer: expose the LLVM function.
                    Ok(function.as_global_value().as_pointer_value().into())
                } else {
                    // A module-level `Value` is a thunk: evaluate it now.
                    let call = self.builder.build_call(function, &[], "value")?;
                    match call.try_as_basic_value() {
                        ValueKind::Basic(value) => Ok(value),
                        ValueKind::Instruction(_) => Err(LlvmError::Build(format!(
                            "value thunk {name} did not return a value"
                        ))),
                    }
                }
            }
        }
    }

    /// Outline the block graph rooted at `entry` as one LLVM function.
    ///
    /// `params` decides how the entry block's arguments are bound, and
    /// `ret_override` forces the return kind (`None` means "a `noreturn`
    /// function, infer nothing").
    #[allow(clippy::too_many_arguments)]
    fn outline(
        &mut self,
        parent_fn: &str,
        blocks: &[FnBlock],
        entry: usize,
        params: OutlineParams<'_>,
        ret_override: Option<VKind>,
        tag: &str,
    ) -> Result<FunctionValue<'ctx>, LlvmError> {
        let fname = format!("{parent_fn}::__{tag}");
        if self.module.get_function(&fname).is_some() {
            return Err(LlvmError::Invalid(format!(
                "duplicate outlined function {fname}"
            )));
        }

        let entry_block = blocks
            .get(entry)
            .ok_or_else(|| LlvmError::Invalid(format!("unknown block {entry}")))?;
        let capture_count = match &params {
            OutlineParams::Captures(captures) => captures.len(),
            OutlineParams::Plain => 0,
        };
        if capture_count > entry_block.args.len() {
            return Err(LlvmError::Invalid(format!(
                "closure captures {capture_count} values but block {entry} only has {} args",
                entry_block.args.len()
            )));
        }

        let scope = flow_scope(entry, blocks)?;
        let ret_kind = match ret_override {
            Some(kind) => Some(kind),
            None => self.outlined_ret_kind(blocks, &scope)?,
        };
        let ret_void = match ret_kind {
            Some(kind) => self.types.vkind_is_unit(kind),
            None => true,
        };

        let ptr_ty = self.context.ptr_type(AddressSpace::default());
        let mut param_tys = Vec::with_capacity(entry_block.args.len() + 1);
        if matches!(params, OutlineParams::Captures(_)) {
            param_tys.push(BasicMetadataTypeEnum::from(ptr_ty));
        }
        for arg in entry_block.args.iter().skip(capture_count) {
            param_tys.push(BasicMetadataTypeEnum::from(self.types.resolve(arg.kind)?));
        }
        let fn_ty = match ret_kind {
            Some(kind) if !ret_void => self.types.vkind_type(kind)?.fn_type(&param_tys, false),
            _ => self.context.void_type().fn_type(&param_tys, false),
        };

        let function = self.module.add_function(&fname, fn_ty, None);
        if ret_kind.is_none() {
            let kind = Attribute::get_named_enum_kind_id("noreturn");
            function.add_attribute(
                AttributeLoc::Function,
                self.context.create_enum_attribute(kind, 0),
            );
        }

        let saved = self.builder.get_insert_block();

        let mut slots: Vec<Option<BasicBlock<'ctx>>> = vec![None; blocks.len()];
        let entry_bb = self.context.append_basic_block(function, "entry");
        slots[entry] = Some(entry_bb);
        for &id in scope.iter() {
            if id != entry {
                slots[id] = Some(self.context.append_basic_block(function, &format!("bb{id}")));
            }
        }
        let bbs: Vec<BasicBlock<'ctx>> =
            slots.into_iter().map(|block| block.unwrap_or(entry_bb)).collect();

        // Entry arguments: captures come from the environment, the rest are
        // ordinary parameters.
        self.builder.position_at_end(entry_bb);
        let mut block_args: Vec<Vec<BlockArg<'ctx>>> = vec![Vec::new(); blocks.len()];
        let mut entry_args = Vec::with_capacity(entry_block.args.len());
        match &params {
            OutlineParams::Captures(_) => {
                let env = function
                    .get_nth_param(0)
                    .ok_or_else(|| {
                        LlvmError::Build("outlined closure has no env param".to_string())
                    })?
                    .into_pointer_value();
                let env_tys: Vec<BasicTypeEnum<'ctx>> = entry_block.args[..capture_count]
                    .iter()
                    .map(|arg| self.types.resolve(arg.kind))
                    .collect::<Result<_, _>>()?;
                let env_ty = self.context.struct_type(&env_tys, false);
                for (index, arg) in entry_block.args[..capture_count].iter().enumerate() {
                    let field =
                        self.builder.build_struct_gep(env_ty, env, index as u32, "env.field")?;
                    let value = self.builder.build_load(env_tys[index], field, "capture")?;
                    entry_args.push(BlockArg { value, phi: None, kind: VKind::Data(arg.kind) });
                }
                for (index, arg) in entry_block.args.iter().enumerate().skip(capture_count) {
                    let value = function
                        .get_nth_param((1 + index - capture_count) as u32)
                        .ok_or_else(|| {
                            LlvmError::Build(format!(
                                "outlined block {entry} is missing parameter {index}"
                            ))
                        })?;
                    entry_args.push(BlockArg { value, phi: None, kind: VKind::Data(arg.kind) });
                }
            }
            OutlineParams::Plain => {
                for (index, arg) in entry_block.args.iter().enumerate() {
                    let value = function.get_nth_param(index as u32).ok_or_else(|| {
                        LlvmError::Build(format!(
                            "outlined block {entry} is missing parameter {index}"
                        ))
                    })?;
                    entry_args.push(BlockArg { value, phi: None, kind: VKind::Data(arg.kind) });
                }
            }
        }
        block_args[entry] = entry_args;

        self.declare_block_args(blocks, &scope, entry, &bbs, &mut block_args)?;
        self.lower_scope(&fname, blocks, &scope, &bbs, &block_args, ret_void)?;

        if let Some(saved) = saved {
            self.builder.position_at_end(saved);
        }

        Ok(function)
    }

    #[allow(clippy::too_many_arguments)]
    fn outline_closure(
        &mut self,
        parent_fn: &str,
        blocks: &[FnBlock],
        bi: usize,
        ii: usize,
        block_id: usize,
        captures: &[CaptureArg],
        capture_values: &[TypedValue<'ctx>],
    ) -> Result<(PointerValue<'ctx>, PointerValue<'ctx>), LlvmError> {
        let block = blocks
            .get(block_id)
            .ok_or_else(|| LlvmError::Invalid(format!("unknown block {block_id}")))?;
        if captures.len() > block.args.len() {
            return Err(LlvmError::Invalid(format!(
                "closure captures {} values but block {block_id} only has {} args",
                captures.len(),
                block.args.len()
            )));
        }
        let capture_tys: Vec<BasicTypeEnum<'ctx>> = block.args[..captures.len()]
            .iter()
            .map(|arg| self.types.resolve(arg.kind))
            .collect::<Result<_, _>>()?;
        let env_ty = self.context.struct_type(&capture_tys, false);
        let env = self.builder.build_alloca(env_ty, "closure.env")?;
        if capture_values.len() != captures.len() {
            return Err(LlvmError::Invalid(
                "closure capture value count mismatch".to_string(),
            ));
        }
        for (index, value) in capture_values.iter().enumerate() {
            let field =
                self.builder.build_struct_gep(env_ty, env, index as u32, "closure.env.field")?;
            self.builder.build_store(field, value.value)?;
        }

        let function = self.outline(
            parent_fn,
            blocks,
            block_id,
            OutlineParams::Captures(captures),
            None,
            &format!("closure_{bi}_{ii}_{block_id}"),
        )?;
        Ok((function.as_global_value().as_pointer_value(), env))
    }

    fn add_incoming(
        &self,
        target: usize,
        args: &[ValueId],
        current_bb: BasicBlock<'ctx>,
        current_block: usize,
        block_args: &[Vec<BlockArg<'ctx>>],
        instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
    ) -> Result<(), LlvmError> {
        let values = args
            .iter()
            .map(|arg| lookup_value(*arg, current_block, block_args, instr_values))
            .collect::<Result<Vec<_>, _>>()?;
        self.add_incoming_typed(target, &values, current_bb, block_args)
    }

    fn add_incoming_typed(
        &self,
        target: usize,
        values: &[TypedValue<'ctx>],
        current_bb: BasicBlock<'ctx>,
        block_args: &[Vec<BlockArg<'ctx>>],
    ) -> Result<(), LlvmError> {
        let target_args = block_args
            .get(target)
            .ok_or_else(|| LlvmError::Invalid(format!("unknown target block {target}")))?;

        if values.len() != target_args.len() {
            return Err(LlvmError::Invalid(format!(
                "target block {target} expects {} args, got {}",
                target_args.len(),
                values.len()
            )));
        }

        for (value, target_arg) in values.iter().zip(target_args.iter()) {
            let phi = target_arg.phi.ok_or_else(|| {
                LlvmError::Invalid(format!("cannot pass args to entry block {target}"))
            })?;
            phi.add_incoming(&[(&value.value, current_bb)]);
        }

        Ok(())
    }

    fn instr_result_kind(&self, instr: &Instr, result: usize) -> Option<VKind> {
        match &instr.kind {
            InstrKind::Const { kind, .. } => Some(VKind::Data(*kind)),
            InstrKind::Call { ret, .. } => Some(VKind::Data(*ret)),
            InstrKind::Pure { tys, .. } => tys.get(result).map(|kind| VKind::Data(*kind)),
            InstrKind::Load { kind, .. } => Some(VKind::Data(*kind)),
            InstrKind::Alloc { .. } => Some(VKind::Ptr),
            InstrKind::Closure { kind, .. } => Some(VKind::Data(*kind)),
            InstrKind::Store { .. } | InstrKind::Dealloc { .. } | InstrKind::Cleanup { .. } => None,
        }
    }

    fn value_kind(&self, block: &FnBlock, id: ValueId) -> Option<VKind> {
        match id {
            ValueId::Arg(index) => block.args.get(index).map(|arg| VKind::Data(arg.kind)),
            ValueId::Instr { instr, result } => {
                block.body.get(instr).and_then(|instr| self.instr_result_kind(instr, result))
            }
        }
    }

    fn block_ret_kind(&self, block: &FnBlock) -> Option<VKind> {
        match &block.term {
            Terminator::Ret { value } => self.value_kind(block, *value),
            _ => None,
        }
    }

    fn outlined_ret_kind(
        &self,
        blocks: &[FnBlock],
        scope: &BTreeSet<usize>,
    ) -> Result<Option<VKind>, LlvmError> {
        let mut result: Option<VKind> = None;
        for &id in scope {
            if let Some(kind) = self.block_ret_kind(&blocks[id]) {
                match result {
                    None => result = Some(kind),
                    Some(existing) if existing == kind => {}
                    Some(_) => {
                        return Err(LlvmError::Invalid(
                            "outlined block graph has conflicting return kinds".to_string(),
                        ));
                    }
                }
            }
        }
        Ok(result)
    }
}

// ---------------------------------------------------------------------------
// Closures, local blocks, and the continuation runtime ABI
// ---------------------------------------------------------------------------

// The continuation lowering targets a small external runtime.  A handler must
// resume, so there is no abort path and no `returns_twice`: the handler call is
// noreturn, and the continuation is a separate block entered by `irq_resume`.
//
//   irq_save(ctx) -> i1                ; save sp/fp/callee-saved; false for dispatch
//   irq_resume(ctx, value)             ; noreturn; restore and jump to ctx.pc
//
// The handler takes `(op, args..., k)` where `k` is the saved context.  It ends
// in `Resume`, which calls `irq_resume`; it never returns to the perform site.
// The perform site's continuation is the `perform.resume` block, and the
// runtime writes the boxed resume value into `ctx.result`.

fn closure_struct_type<'ctx>(context: &'ctx Context) -> inkwell::types::StructType<'ctx> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    // typed function, environment
    context.struct_type(&[ptr_ty.into(), ptr_ty.into()], false)
}

/// Runtime continuation context layout:
///   { [30 x i64] jmp_buf, ptr result }
///
/// The backend calls `_setjmp` on the first field directly at the perform site
/// (so the frame is still live when a handler resumes) and the C runtime writes
/// the boxed resume value into `result` before `longjmp`-ing back.
fn irq_ctx_type<'ctx>(context: &'ctx Context) -> inkwell::types::StructType<'ctx> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let jmp = context.i64_type().array_type(30);
    context.struct_type(&[jmp.into(), ptr_ty.into()], false)
}

/// `_setjmp` is declared with `returns_twice` so the backend can call it
/// directly from the perform site.
fn setjmp_function<'ctx>(context: &'ctx Context, module: &Module<'ctx>) -> FunctionValue<'ctx> {
    if let Some(function) = module.get_function("_setjmp") {
        return function;
    }
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let fn_ty = context.i32_type().fn_type(&[ptr_ty.into()], false);
    let function = module.add_function("_setjmp", fn_ty, None);
    let kind = Attribute::get_named_enum_kind_id("returns_twice");
    function.add_attribute(AttributeLoc::Function, context.create_enum_attribute(kind, 0));
    function
}

fn runtime_function<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    name: &str,
    ret: Option<BasicTypeEnum<'ctx>>,
    params: &[BasicMetadataTypeEnum<'ctx>],
) -> FunctionValue<'ctx> {
    if let Some(function) = module.get_function(name) {
        return function;
    }
    let fn_ty = match ret {
        Some(ret) => ret.fn_type(params, false),
        None => context.void_type().fn_type(params, false),
    };
    let function = module.add_function(name, fn_ty, None);
    if name == "irq_resume" {
        let kind = Attribute::get_named_enum_kind_id("noreturn");
        function.add_attribute(AttributeLoc::Function, context.create_enum_attribute(kind, 0));
    }
    function
}

fn emit_runtime_call_void<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    name: &str,
    param_tys: &[BasicMetadataTypeEnum<'ctx>],
    args: &[BasicMetadataValueEnum<'ctx>],
) -> Result<(), LlvmError> {
    let function = runtime_function(context, module, name, None, param_tys);
    builder.build_call(function, args, name)?;
    Ok(())
}

fn call_runtime_ptr<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    name: &str,
    param_tys: &[BasicMetadataTypeEnum<'ctx>],
    args: &[BasicMetadataValueEnum<'ctx>],
) -> Result<PointerValue<'ctx>, LlvmError> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let function = runtime_function(context, module, name, Some(ptr_ty.into()), param_tys);
    let call = builder.build_call(function, args, name)?;
    match call.try_as_basic_value() {
        ValueKind::Basic(value) => Ok(value.into_pointer_value()),
        ValueKind::Instruction(_) => {
            Err(LlvmError::Build(format!("runtime function {name} did not return a pointer")))
        }
    }
}


/// Successor blocks of a terminator that are actually entered by emitted edges.
fn term_successors(term: &Terminator) -> Vec<BlockId> {
    match term {
        Terminator::Br { targets, .. } => targets.iter().map(|target| target.block).collect(),
        Terminator::Perform { resume_dest, .. } => vec![resume_dest.block],
        Terminator::Install { body, escape, .. } => vec![body.block, escape.block],
        Terminator::Ret { .. } | Terminator::Unreachable | Terminator::Resume { .. } => Vec::new(),
    }
}





/// Blocks reachable from `entry`.
fn flow_scope(entry: usize, blocks: &[FnBlock]) -> Result<BTreeSet<usize>, LlvmError> {
    let mut scope = BTreeSet::new();
    let mut stack = vec![entry];
    while let Some(id) = stack.pop() {
        if !scope.insert(id) {
            continue;
        }
        let block = blocks
            .get(id)
            .ok_or_else(|| LlvmError::Invalid(format!("unknown block {id}")))?;
        for successor in term_successors(&block.term) {
            stack.push(successor);
        }
    }
    Ok(scope)
}

// ---------------------------------------------------------------------------
// Constants and helpers
// ---------------------------------------------------------------------------

fn build_malloc_call<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    elem_ty: BasicTypeEnum<'ctx>,
    count: Option<IntValue<'ctx>>,
) -> Result<PointerValue<'ctx>, LlvmError> {
    let size = elem_ty
        .size_of()
        .ok_or_else(|| LlvmError::Invalid("cannot allocate an unsized type".to_string()))?;
    let size = to_i64(context, builder, size)?;
    let total = match count {
        Some(count) => {
            builder.build_int_mul(size, to_i64(context, builder, count)?, "alloc_size")?
        }
        None => size,
    };

    let malloc_ty =
        context.ptr_type(AddressSpace::default()).fn_type(&[context.i64_type().into()], false);
    let malloc = match module.get_function("malloc") {
        Some(function) => function,
        None => module.add_function("malloc", malloc_ty, None),
    };

    let call = builder.build_call(malloc, &[total.into()], "alloc")?;
    match call.try_as_basic_value() {
        ValueKind::Basic(value) => Ok(value.into_pointer_value()),
        ValueKind::Instruction(_) => {
            Err(LlvmError::Build("malloc call did not return a value".to_string()))
        }
    }
}

fn to_i64<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    value: IntValue<'ctx>,
) -> Result<IntValue<'ctx>, LlvmError> {
    let width = value.get_type().get_bit_width();
    let target = context.i64_type();
    if width < 64 {
        Ok(builder.build_int_z_extend(value, target, "to_i64")?)
    } else if width > 64 {
        Ok(builder.build_int_truncate(value, target, "to_i64")?)
    } else {
        Ok(value)
    }
}

fn field_index(
    symbols: &SymbolCons,
    mut names: impl Iterator<Item = Symbol>,
    field: &str,
) -> Result<usize, LlvmError> {
    names
        .position(|name| symbol_name(symbols, name).map(|name| name == field).unwrap_or(false))
        .ok_or_else(|| LlvmError::Invalid(format!("unknown field {field}")))
}

fn lookup_value<'ctx>(
    id: ValueId,
    block: usize,
    block_args: &[Vec<BlockArg<'ctx>>],
    instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
) -> Result<TypedValue<'ctx>, LlvmError> {
    match id {
        ValueId::Arg(index) => block_args
            .get(block)
            .and_then(|args| args.get(index))
            .map(|arg| TypedValue { value: arg.value, kind: arg.kind })
            .ok_or_else(|| LlvmError::Invalid(format!("unknown block arg {index}"))),
        ValueId::Instr { instr, result } => instr_values
            .get(block)
            .and_then(|instrs| instrs.get(instr))
            .and_then(|results| results.as_ref())
            .and_then(|results| results.get(result))
            .copied()
            .ok_or_else(|| {
                LlvmError::Invalid(format!(
                    "unknown instruction result %{instr}.{result} in block {block}"
                ))
            }),
    }
}

// ---------------------------------------------------------------------------
// Type resolution
// ---------------------------------------------------------------------------

struct TypeResolver<'ctx, 'a> {
    context: &'ctx Context,
    pool: &'a DataKindCons,
    defs: &'a [NamedKind],
    symbols: &'a SymbolCons,
    cache: HashMap<Vec<Symbol>, BasicTypeEnum<'ctx>>,
    resolving: HashSet<Vec<Symbol>>,
    target_data: TargetData,
}

impl<'ctx, 'a> TypeResolver<'ctx, 'a> {
    fn new(
        context: &'ctx Context,
        pool: &'a DataKindCons,
        defs: &'a [NamedKind],
        symbols: &'a SymbolCons,
        target_data: TargetData,
    ) -> Self {
        Self {
            context,
            pool,
            defs,
            symbols,
            cache: HashMap::new(),
            resolving: HashSet::new(),
            target_data,
        }
    }

    fn abi_alignment(&self, ty: &BasicTypeEnum<'ctx>) -> u32 {
        self.target_data.get_abi_alignment(ty)
    }

    fn data(&self, kind: ConsVal<DataKind>) -> Result<&'a DataKind, LlvmError> {
        self.pool.proj(kind).ok_or_else(|| {
            LlvmError::Invalid("kind does not belong to the backend's interner".to_string())
        })
    }

    /// The data kind of a value kind, if it has one.
    fn data_kind(&self, kind: VKind) -> Result<Option<&'a DataKind>, LlvmError> {
        match kind {
            VKind::Data(kind) => Ok(Some(self.data(kind)?)),
            VKind::Ptr => Ok(None),
        }
    }

    fn is_unit(&self, kind: ConsVal<DataKind>) -> bool {
        matches!(self.data(kind), Ok(DataKind::Prim(NominalPrim::Unit)))
    }

    fn vkind_is_unit(&self, kind: VKind) -> bool {
        matches!(kind, VKind::Data(kind) if self.is_unit(kind))
    }

    fn ptr_type(&self) -> BasicTypeEnum<'ctx> {
        self.context.ptr_type(AddressSpace::default()).into()
    }

    fn vkind_type(&mut self, kind: VKind) -> Result<BasicTypeEnum<'ctx>, LlvmError> {
        match kind {
            VKind::Data(kind) => self.resolve(kind),
            VKind::Ptr => Ok(self.ptr_type()),
        }
    }

    fn resolve(&mut self, kind: ConsVal<DataKind>) -> Result<BasicTypeEnum<'ctx>, LlvmError> {
        let data = self.data(kind)?.clone();
        self.resolve_data(&data)
    }

    fn resolve_data(&mut self, kind: &DataKind) -> Result<BasicTypeEnum<'ctx>, LlvmError> {
        Ok(match kind {
            DataKind::Prim(NominalPrim::Unit) => self.context.i8_type().into(),
            DataKind::Prim(NominalPrim::Bool) => self.context.bool_type().into(),
            DataKind::Prim(NominalPrim::Int) => self.context.i64_type().into(),
            DataKind::Prim(NominalPrim::Float) => self.context.f64_type().into(),
            DataKind::Nominal(path) => self.resolve_nominal(path)?,
            // Vectors and continuations are opaque runtime handles: the C
            // runtime owns their representation, so they lower to pointers.
            DataKind::Ref(_) | DataKind::Cont { .. } | DataKind::Vec { .. } => self.ptr_type(),
        })
    }

    fn path_name(&self, path: &[Symbol]) -> String {
        let mut parts = Vec::with_capacity(path.len());
        for symbol in path {
            parts.push(
                self.symbols
                    .proj_cloned(*symbol)
                    .unwrap_or_else(|| format!("#{}", "?".to_string())),
            );
        }
        parts.join("::")
    }

    fn def_index(&self, path: &[Symbol]) -> Option<usize> {
        if let Some(index) = self.defs.iter().position(|def| def.path == path) {
            return Some(index);
        }
        let mut matches = self.defs.iter().enumerate().filter(|(_, def)| def.path.ends_with(path));
        let first = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(first.0)
    }

    fn def(&self, path: &[Symbol]) -> Result<&'a KindDef, LlvmError> {
        let index = self
            .def_index(path)
            .ok_or_else(|| LlvmError::Invalid(format!("unknown nominal kind {}", self.path_name(path))))?;
        Ok(&self.defs[index].def)
    }

    fn resolve_nominal(&mut self, path: &[Symbol]) -> Result<BasicTypeEnum<'ctx>, LlvmError> {
        let key = path.to_vec();
        if let Some(ty) = self.cache.get(&key) {
            return Ok(*ty);
        }
        if !self.resolving.insert(key.clone()) {
            return Err(LlvmError::Invalid(format!(
                "kind {} is recursive by value",
                self.path_name(path)
            )));
        }

        let def = self.def(path)?.clone();
        let result = match def {
            KindDef::Prim { prim } => self.resolve_data(&DataKind::Prim(prim))?,
            KindDef::Alias { kind, .. } => self.resolve(kind)?,
            KindDef::Product { fields } => {
                let mut field_types = Vec::with_capacity(fields.len());
                for field in &fields {
                    field_types.push(self.resolve(field.kind)?);
                }
                self.context.struct_type(&field_types, false).into()
            }
            KindDef::Coproduct { variants } => {
                if variants.len() > u8::MAX as usize + 1 {
                    return Err(LlvmError::Invalid(
                        "coproduct has more than 256 variants".to_string(),
                    ));
                }
                let mut size = 0u64;
                for variant in &variants {
                    let ty = self.resolve(variant.kind)?;
                    size = size.max(self.target_data.get_abi_size(&ty));
                }
                let size = u32::try_from(size).map_err(|_| {
                    LlvmError::Invalid("coproduct payload is too large".to_string())
                })?;
                let payload = self.context.i8_type().array_type(size);
                self.context
                    .struct_type(&[self.context.i8_type().into(), payload.into()], false)
                    .into()
            }
            KindDef::VTable { .. } => {
                return Err(LlvmError::Unsupported(
                    "vtable types are not lowered yet".to_string(),
                ));
            }
        };

        self.resolving.remove(&key);
        self.cache.insert(key, result);
        Ok(result)
    }

    fn coproduct_variants(
        &mut self,
        kind: ConsVal<DataKind>,
    ) -> Result<Option<Vec<FieldDef>>, LlvmError> {
        let mut current = kind;
        loop {
            let data = self.data(current)?.clone();
            match data {
                DataKind::Nominal(path) => match self.def(&path)?.clone() {
                    KindDef::Coproduct { variants } => return Ok(Some(variants)),
                    KindDef::Alias { kind, .. } => current = kind,
                    _ => return Ok(None),
                },
                _ => return Ok(None),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Symbol helpers
// ---------------------------------------------------------------------------

/// The generated `main` wrapper is called from the C runtime, so it keeps a
/// plain C symbol instead of the module-prefixed one.
const C_ENTRY_SYMBOL: &str = "irq_root_entry";
const C_ENTRY_NAME: &str = "__irq_entry";

fn function_name(
    symbols: &SymbolCons,
    prefix: &str,
    symbol: Symbol,
) -> Result<String, LlvmError> {
    let name = symbol_name(symbols, symbol)?;
    if name == C_ENTRY_NAME && prefix == "root" {
        return Ok(C_ENTRY_SYMBOL.to_string());
    }
    join_symbol(symbols, prefix, symbol)
}

fn symbol_name(symbols: &SymbolCons, symbol: Symbol) -> Result<String, LlvmError> {
    symbols.proj_cloned(symbol).ok_or_else(|| {
        LlvmError::Invalid("symbol does not belong to the backend interner".to_string())
    })
}

fn join_symbol(symbols: &SymbolCons, prefix: &str, symbol: Symbol) -> Result<String, LlvmError> {
    let name = symbol_name(symbols, symbol)?;
    Ok(if prefix.is_empty() { name } else { format!("{prefix}::{name}") })
}

fn path_name(symbols: &SymbolCons, path: &[Symbol]) -> Result<String, LlvmError> {
    if path.is_empty() {
        return Ok("root".to_string());
    }
    let mut parts = Vec::with_capacity(path.len());
    for symbol in path {
        parts.push(symbol_name(symbols, *symbol)?);
    }
    Ok(parts.join("::"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ir::{
            BlockArg as IrArg, BranchTarget, CallArg as IrCallArg, NamedItem, RegionTree,
            TargetDest,
        },
        util::Lens,
    };

    /// Interning fixture: every test builds its symbols and data kinds here and
    /// hands both pools to the backend, mirroring what the frontend does.
    struct Fx {
        symbols: SymbolCons,
        kinds: DataKindCons,
    }

    impl Fx {
        fn new() -> Self {
            Self { symbols: SymbolCons::new(), kinds: DataKindCons::new() }
        }

        fn sym(&mut self, name: &str) -> Symbol {
            self.symbols.mk(name.to_string())
        }

        fn kind(&mut self, kind: DataKind) -> ConsVal<DataKind> {
            self.kinds.mk(kind)
        }

        fn unit(&mut self) -> ConsVal<DataKind> {
            self.kind(DataKind::Prim(NominalPrim::Unit))
        }

        fn bool_(&mut self) -> ConsVal<DataKind> {
            self.kind(DataKind::Prim(NominalPrim::Bool))
        }

        fn int(&mut self) -> ConsVal<DataKind> {
            self.kind(DataKind::Prim(NominalPrim::Int))
        }

        fn closure(&mut self) -> ConsVal<DataKind> {
            self.kind(DataKind::Ref(RefKind::Func { space: FuncSpace::Closure }))
        }

        fn module_fn(&mut self) -> ConsVal<DataKind> {
            self.kind(DataKind::Ref(RefKind::Func { space: FuncSpace::Module }))
        }

        /// An opaque reference, used as the continuation argument kind.
        fn opaque(&mut self) -> ConsVal<DataKind> {
            self.kind(DataKind::Ref(RefKind::Opaque))
        }

        fn nominal(&mut self, path: &[Symbol]) -> ConsVal<DataKind> {
            self.kind(DataKind::Nominal(path.to_vec()))
        }
    }

    fn instr(kind: InstrKind) -> Instr {
        Instr { kind, attrs: Lens::new() }
    }

    fn arg(name: Symbol, kind: ConsVal<DataKind>) -> IrArg {
        IrArg { name, kind, attrs: Lens::new() }
    }

    fn block(args: Vec<IrArg>, body: Vec<Instr>, term: Terminator) -> FnBlock {
        FnBlock { region: 0, args, attrs: Lens::new(), body, term }
    }

    fn func(blocks: Vec<FnBlock>, ret_kind: ConsVal<DataKind>) -> FuncDef {
        FuncDef { blocks, regions: RegionTree::default(), ret_kind, attrs: Lens::new() }
    }

    fn item(name: Symbol, item: ModItem) -> NamedItem {
        NamedItem { name, item }
    }

    fn effect(args: Vec<IrArg>, result: ConsVal<DataKind>) -> ModItem {
        ModItem::Effect {
            args: args
                .into_iter()
                .map(|arg| crate::ir::ParamDef {
                    name: arg.name,
                    kind: arg.kind,
                    attrs: arg.attrs,
                })
                .collect(),
            result,
            attrs: Lens::new(),
        }
    }

    fn res(instr: usize, result: usize) -> ValueId {
        ValueId::Instr { instr, result }
    }

    fn carg(value: ValueId) -> IrCallArg {
        IrCallArg { name: None, value, attrs: Lens::new() }
    }

    fn cap(value: ValueId) -> CaptureArg {
        CaptureArg { value, attrs: Lens::new() }
    }

    fn tgt(block: usize, args: Vec<ValueId>) -> BranchTarget {
        BranchTarget { block, args, attrs: Lens::new() }
    }

    fn dest(block: usize, args: Vec<ValueId>) -> TargetDest {
        TargetDest { block, args }
    }

    fn coproduct(fx: &mut Fx, names: &[(&str, ConsVal<DataKind>)]) -> KindDef {
        KindDef::Coproduct {
            variants: names
                .iter()
                .map(|(name, kind)| FieldDef {
                    name: fx.sym(name),
                    kind: *kind,
                    attrs: Lens::new(),
                })
                .collect(),
        }
    }

    fn named_kind(path: &[Symbol], def: KindDef) -> NamedKind {
        NamedKind { path: path.to_vec(), def }
    }

    #[test]
    fn emits_a_constant_function() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let int = fx.int();

        let blocks = vec![block(vec![],
            vec![instr(InstrKind::Const { value: ConstKind::Int(42), kind: int })],
            Terminator::Ret { value: res(0, 0) },
        )];
        let module =
            IrMod { ctnt: vec![item(main, ModItem::Func(func(blocks, int)))], kinds: vec![] };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("define i64 @\"root::main\"()"));
        assert!(ir.contains("ret i64 42"));
    }

    #[test]
    fn lowers_coproduct_injection_and_projection() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let none = fx.sym("none");
        let some = fx.sym("some");
        let opt_name = fx.sym("opt");
        let unit = fx.unit();
        let int = fx.int();
        let def = coproduct(&mut fx, &[("none", unit), ("some", int)]);
        let opt = fx.nominal(&[root, opt_name]);

        let blocks = vec![block(vec![],
            vec![
                instr(InstrKind::Const { value: ConstKind::Int(42), kind: int }),
                instr(InstrKind::Pure {
                    op: PureKind::Inj { variant: some },
                    args: vec![res(0, 0)],
                    tys: vec![opt],
                }),
                instr(InstrKind::Pure {
                    op: PureKind::Proj { mode: AccessMode::Value, field: some },
                    args: vec![res(1, 0)],
                    tys: vec![int],
                }),
            ],
            Terminator::Ret { value: res(2, 0) },
        )];
        let module = IrMod {
            ctnt: vec![item(main, ModItem::Func(func(blocks, int)))],
            kinds: vec![named_kind(&[root, opt_name], def)],
        };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("insertvalue"));
        assert!(ir.contains("extractvalue"));
        assert!(ir.contains("ret i64"));
        let _ = none;
    }

    #[test]
    fn lowers_coproduct_sum_elimination() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let some = fx.sym("some");
        let opt_name = fx.sym("opt");
        let unit = fx.unit();
        let int = fx.int();
        let value = fx.sym("value");
        let def = coproduct(&mut fx, &[("none", unit), ("some", int)]);
        let opt = fx.nominal(&[root, opt_name]);

        let blocks = vec![
            block(vec![],
                vec![
                    instr(InstrKind::Const { value: ConstKind::Int(7), kind: int }),
                    instr(InstrKind::Pure {
                        op: PureKind::Inj { variant: some },
                        args: vec![res(0, 0)],
                        tys: vec![opt],
                    }),
                ],
                Terminator::Br {
                    kind: BrKind::SumElim { scrutinee: res(1, 0) },
                    targets: vec![tgt(2, vec![]), tgt(1, vec![res(1, 0)])],
                },
            ),
            block(vec![arg(value, opt)],
                vec![instr(InstrKind::Pure {
                    op: PureKind::Proj { mode: AccessMode::Value, field: some },
                    args: vec![ValueId::Arg(0)],
                    tys: vec![int],
                })],
                Terminator::Ret { value: res(0, 0) },
            ),
            block(vec![],
                vec![instr(InstrKind::Const { value: ConstKind::Int(0), kind: int })],
                Terminator::Ret { value: res(0, 0) },
            ),
        ];
        let module = IrMod {
            ctnt: vec![item(main, ModItem::Func(func(blocks, int)))],
            kinds: vec![named_kind(&[root, opt_name], def)],
        };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("switch i8"));
    }

    #[test]
    fn lowers_closure_creation_and_call() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let captured = fx.sym("captured");
        let argument = fx.sym("arg");
        let int = fx.int();
        let closure = fx.closure();

        let blocks = vec![
            block(vec![],
                vec![
                    instr(InstrKind::Const { value: ConstKind::Int(5), kind: int }),
                    instr(InstrKind::Closure {
                        entry: 1,
                        captures: vec![cap(res(0, 0))],
                        kind: closure,
                        escape: false,
                    }),
                    instr(InstrKind::Const { value: ConstKind::Int(7), kind: int }),
                    instr(InstrKind::Call {
                        func: Callee::Value(res(1, 0)),
                        tail: false,
                        args: vec![carg(res(2, 0))],
                        ret: int,
                    }),
                ],
                Terminator::Ret { value: res(3, 0) },
            ),
            block(vec![arg(captured, int), arg(argument, int)],
                vec![instr(InstrKind::Pure {
                    op: PureKind::Add,
                    args: vec![ValueId::Arg(0), ValueId::Arg(1)],
                    tys: vec![int],
                })],
                Terminator::Ret { value: res(0, 0) },
            ),
        ];
        let module =
            IrMod { ctnt: vec![item(main, ModItem::Func(func(blocks, int)))], kinds: vec![] };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("closure.env"));
        assert!(ir.contains("closure.fn"));
        assert!(ir.contains("__closure_0_1_1"));
    }

    #[test]
    fn dispatches_effects_through_the_runtime_registry() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let eff = fx.sym("eff");
        let answer = fx.sym("answer");
        let int = fx.int();
        let effect_path = vec![root, eff];

        let blocks = vec![
            block(
                vec![],
                vec![instr(InstrKind::Const { value: ConstKind::Int(5), kind: int })],
                Terminator::Perform {
                    effect: effect_path.clone(),
                    op: res(0, 0),
                    args: vec![carg(res(0, 0))],
                    ret: int,
                    escape: false,
                    resume_dest: dest(1, vec![]),
                    cleanup_dest: dest(1, vec![]),
                },
            ),
            block(vec![arg(answer, int)], vec![], Terminator::Ret { value: ValueId::Arg(0) }),
        ];
        let module = IrMod {
            ctnt: vec![
                item(eff, effect(vec![arg(fx.sym("x"), int)], int)),
                item(main, ModItem::Func(func(blocks, int))),
            ],
            kinds: vec![],
        };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        let id = crate::ir::effect_id("root::eff");
        assert!(ir.contains("call i32 @_setjmp"), "{ir}");
        assert!(ir.contains("returns_twice"), "{ir}");
        assert!(ir.contains(&format!("call ptr @irq_handler(i64 {id})")), "{ir}");
        assert!(ir.contains("perform.resume"), "{ir}");
        assert!(ir.contains("unreachable"), "{ir}");
        assert!(!ir.contains("irq_handle_new"), "{ir}");
    }

    #[test]
    fn boxes_resumed_effect_values_on_the_heap() {
        // A handler body: resumes the continuation it was given.
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let handler = fx.sym("handler");
        let op = fx.sym("op");
        let k = fx.sym("k");
        let int = fx.int();
        let opaque = fx.opaque();

        let blocks = vec![block(
            vec![arg(op, int), arg(k, opaque)],
            vec![instr(InstrKind::Const { value: ConstKind::Int(7), kind: int })],
            Terminator::Resume { cont: ValueId::Arg(1), value: res(0, 0), escape: false },
        )];
        let module = IrMod {
            ctnt: vec![item(handler, ModItem::Func(func(blocks, int)))],
            kinds: vec![],
        };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("malloc"), "{ir}");
        assert!(ir.contains("store i64 7"), "{ir}");
        assert!(ir.contains("call void @irq_resume"), "{ir}");
        assert!(ir.contains("unreachable"), "{ir}");
    }

    #[test]
    fn uses_distinct_effect_ids_for_distinct_effects() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let first = fx.sym("first");
        let second = fx.sym("second");
        let answer = fx.sym("answer");
        let int = fx.int();

        let perform = |effect: Vec<Symbol>, resume: usize| Terminator::Perform {
            effect,
            op: res(0, 0),
            args: vec![],
            ret: int,
            escape: false,
            resume_dest: dest(resume, vec![]),
            cleanup_dest: dest(resume, vec![]),
        };
        // entry -> first perform -> second perform -> ret
        let blocks = vec![
            block(
                vec![],
                vec![],
                Terminator::Br {
                    kind: BrKind::Uncond,
                    targets: vec![BranchTarget { block: 1, args: vec![], attrs: Lens::new() }],
                },
            ),
            block(
                vec![],
                vec![instr(InstrKind::Const { value: ConstKind::Int(1), kind: int })],
                perform(vec![root, first], 2),
            ),
            block(
                vec![arg(answer, int)],
                vec![instr(InstrKind::Const { value: ConstKind::Int(2), kind: int })],
                perform(vec![root, second], 3),
            ),
            block(vec![arg(answer, int)], vec![], Terminator::Ret { value: ValueId::Arg(0) }),
        ];
        let module = IrMod {
            ctnt: vec![
                item(first, effect(vec![], int)),
                item(second, effect(vec![], int)),
                item(main, ModItem::Func(func(blocks, int))),
            ],
            kinds: vec![],
        };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        let first_id = crate::ir::effect_id("root::first");
        let second_id = crate::ir::effect_id("root::second");
        assert_ne!(first_id, second_id);
        assert!(ir.contains(&format!("@irq_handler(i64 {first_id})")), "{ir}");
        assert!(ir.contains(&format!("@irq_handler(i64 {second_id})")), "{ir}");
    }

    #[test]
    fn lowers_module_value_thunk_and_function_pointer() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let value = fx.sym("value");
        let function = fx.sym("func");
        let int = fx.int();
        let module_fn = fx.module_fn();

        let value_block = block(vec![],
            vec![instr(InstrKind::Const { value: ConstKind::Int(7), kind: int })],
            Terminator::Ret { value: res(0, 0) },
        );
        let func_block = block(vec![],
            vec![instr(InstrKind::Const { value: ConstKind::Int(42), kind: int })],
            Terminator::Ret { value: res(0, 0) },
        );
        let main_block = block(vec![],
            vec![
                instr(InstrKind::Const {
                    value: ConstKind::Value(vec![root, function]),
                    kind: module_fn,
                }),
                instr(InstrKind::Call {
                    func: Callee::Value(res(0, 0)),
                    tail: false,
                    args: vec![],
                    ret: int,
                }),
                instr(InstrKind::Const {
                    value: ConstKind::Value(vec![root, value]),
                    kind: int,
                }),
                instr(InstrKind::Pure {
                    op: PureKind::Add,
                    args: vec![res(1, 0), res(2, 0)],
                    tys: vec![int],
                }),
            ],
            Terminator::Ret { value: res(3, 0) },
        );

        let module = IrMod {
            ctnt: vec![
                item(value, ModItem::Value(func(vec![value_block], int))),
                item(function, ModItem::Func(func(vec![func_block], int))),
                item(main, ModItem::Func(func(vec![main_block], int))),
            ],
            kinds: vec![],
        };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("call i64 @\"root::value\""));
        assert!(ir.contains("call i64 @\"root::func\""));
    }

    #[test]
    fn infers_branching_closure_return_kind() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let int = fx.int();
        let closure = fx.closure();

        let blocks = vec![
            block(vec![],
                vec![
                    instr(InstrKind::Closure {
                        entry: 1,
                        captures: vec![],
                        kind: closure,
                        escape: false,
                    }),
                    instr(InstrKind::Call {
                        func: Callee::Value(res(0, 0)),
                        tail: false,
                        args: vec![],
                        ret: int,
                    }),
                ],
                Terminator::Ret { value: res(1, 0) },
            ),
            block(vec![],
                vec![],
                Terminator::Br { kind: BrKind::Uncond, targets: vec![tgt(2, vec![]), tgt(3, vec![])] },
            ),
            block(vec![],
                vec![instr(InstrKind::Const { value: ConstKind::Int(1), kind: int })],
                Terminator::Ret { value: res(0, 0) },
            ),
            block(vec![],
                vec![instr(InstrKind::Const { value: ConstKind::Int(2), kind: int })],
                Terminator::Ret { value: res(0, 0) },
            ),
        ];
        let module =
            IrMod { ctnt: vec![item(main, ModItem::Func(func(blocks, int)))], kinds: vec![] };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("define i64 @\"root::main::__closure_0_0_1\""));
        assert!(ir.contains("ret i64 1"));
        assert!(ir.contains("ret i64 2"));
    }

    #[test]
    fn lowers_branching_closure() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let x = fx.sym("x");
        let bool_ = fx.bool_();
        let int = fx.int();
        let closure = fx.closure();

        let blocks = vec![
            block(vec![],
                vec![
                    instr(InstrKind::Closure {
                        entry: 1,
                        captures: vec![],
                        kind: closure,
                        escape: false,
                    }),
                    instr(InstrKind::Const { value: ConstKind::Int(7), kind: int }),
                    instr(InstrKind::Call {
                        func: Callee::Value(res(0, 0)),
                        tail: false,
                        args: vec![carg(res(1, 0))],
                        ret: int,
                    }),
                ],
                Terminator::Ret { value: res(2, 0) },
            ),
            block(vec![arg(x, int)],
                vec![instr(InstrKind::Const { value: ConstKind::Bool(true), kind: bool_ })],
                Terminator::Br {
                    kind: BrKind::Boolean { cond: res(0, 0) },
                    targets: vec![tgt(2, vec![]), tgt(3, vec![])],
                },
            ),
            block(vec![],
                vec![instr(InstrKind::Const { value: ConstKind::Int(10), kind: int })],
                Terminator::Ret { value: res(0, 0) },
            ),
            block(vec![],
                vec![instr(InstrKind::Const { value: ConstKind::Int(20), kind: int })],
                Terminator::Ret { value: res(0, 0) },
            ),
        ];
        let module =
            IrMod { ctnt: vec![item(main, ModItem::Func(func(blocks, int)))], kinds: vec![] };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("__closure_0_0_1"));
        assert!(ir.contains("br i1"));
        assert!(ir.contains("ret i64 10"));
        assert!(ir.contains("ret i64 20"));
    }

    #[test]
    fn lowers_local_block_call() {
        let mut fx = Fx::new();
        let root = fx.sym("root");
        let main = fx.sym("main");
        let x = fx.sym("x");
        let int = fx.int();

        let blocks = vec![
            block(vec![],
                vec![
                    instr(InstrKind::Const { value: ConstKind::Int(3), kind: int }),
                    instr(InstrKind::Call {
                        func: Callee::Local(1),
                        tail: false,
                        args: vec![carg(res(0, 0))],
                        ret: int,
                    }),
                ],
                Terminator::Ret { value: res(1, 0) },
            ),
            block(vec![arg(x, int)],
                vec![],
                Terminator::Ret { value: ValueId::Arg(0) },
            ),
        ];
        let module =
            IrMod { ctnt: vec![item(main, ModItem::Func(func(blocks, int)))], kinds: vec![] };

        let mut backend = LlvmBackend::new(fx.symbols, fx.kinds);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("__local_0_1"));
        assert!(ir.contains("call i64 @\"root::main::__local_0_1\""));
    }
}
