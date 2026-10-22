//! A small LLVM backend for the current high-level IR.
//!
//! This is intentionally conservative: it lowers the scalar/core subset that
//! the IR can already describe, and reports [`LlvmError::Unsupported`] for
//! constructs whose lowering is not defined yet (vtables, slices, and some
//! reference projections).
//!
//! Closures (`InstrKind::Closure`) and local calls (`Callee::Local`) are
//! lowered by outlining the block graph reachable from the entry block as one
//! LLVM function.  A closure is a `{ typed_fn, env }` struct on the stack; the
//! environment is an ordinary struct of the captured values.  Because the IR
//! guarantees that such blocks do not escape, the backend does not need a heap
//! representation for the closure itself.
//!
//! `Handle` / `Perform` / `Resume` target a small external continuation
//! runtime described at the lowering site.  A handler must resume, so there is
//! no abort path: the handler call is `noreturn`, the handler closure's block
//! ends in `Resume`, and the perform site's continuation is a separate block
//! entered by `irq_resume`.  `cont` is the region's normal exit.  A handler is
//! a closure whose block's arguments after the captures are exactly
//! `(op, effect args..., continuation)`; its block graph may branch, and the
//! runtime trusts the frontend for one-shotness and non-escape.
//!
//! Type-width information is not part of `DataKind` yet.  The backend uses
//! `i64` for `Int`, `f64` for `Float`, `i1` for `Bool`, and `i8` for `Unit`.
//! Attributes can later override these choices.

use std::{collections::HashMap, fmt, path::Path};

use inkwell::{
    AddressSpace, FloatPredicate, IntPredicate, OptimizationLevel,
    attributes::{Attribute, AttributeLoc},
    builder::{Builder, BuilderError},
    context::Context,
    module::Module,
    targets::{CodeModel, InitializationConfig, RelocMode, Target, TargetData, TargetMachine},
    types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum},
    values::{
        BasicMetadataValueEnum, BasicValueEnum, FunctionValue, IntValue, PhiValue, PointerValue,
        ValueKind,
    },
};

use crate::{
    ir::{
        AccessMode, Backend, BackendError, BlockId, BrKind, Callee, CastKind, ConstKind, DataKind,
        DataSpace, FnBlock, FuncSpace, Instr, InstrKind, IrMod, KindDef, KindId, ModItem,
        NominalPrim, PureKind, RefKind, TermKind, ValueId, ValuePath,
    },
    util::{Lens, Symbol, SymbolCons},
};

type Variant = (Symbol, DataKind, Lens);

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

/// A module sink that keeps IR and lowers it to one LLVM module on demand.
///
/// The current `Backend` trait is deliberately a sink: it has no compile/load
/// lifecycle.  This backend therefore stores the modules and provides
/// [`LlvmBackend::emit_ir`] / [`LlvmBackend::write_bitcode`] as explicit
/// compilation steps.
pub struct LlvmBackend {
    symbols: SymbolCons,
    modules: Vec<(ValuePath, IrMod)>,
}

impl LlvmBackend {
    pub fn new(symbols: SymbolCons) -> Self {
        Self { symbols, modules: Vec::new() }
    }

    pub fn modules(&self) -> &[(ValuePath, IrMod)] {
        &self.modules
    }

    /// Lower all accepted modules into a single LLVM module and return textual IR.
    pub fn emit_ir(&self) -> Result<String, LlvmError> {
        let context = Context::create();
        let module = context.create_module("irinquia");
        configure_target(&module)?;
        let builder = context.create_builder();

        let mut functions = HashMap::new();
        let mut effects = HashMap::new();
        for (path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, path)?;
            declare_module(&context, &module, &self.symbols, ir, &prefix, &mut functions)?;
        }
        for (path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, path)?;
            collect_effects(&self.symbols, ir, &prefix, &mut effects)?;
        }

        for (path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, path)?;
            compile_module(
                &context,
                &module,
                &builder,
                &self.symbols,
                ir,
                &prefix,
                &mut functions,
                &effects,
            )?;
        }

        module.verify().map_err(|err| LlvmError::Invalid(err.to_string()))?;

        Ok(module.print_to_string().to_string())
    }

    pub fn write_bitcode(&self, path: impl AsRef<Path>) -> Result<(), LlvmError> {
        let context = Context::create();
        let module = context.create_module("irinquia");
        configure_target(&module)?;
        let builder = context.create_builder();

        let mut functions = HashMap::new();
        let mut effects = HashMap::new();
        for (module_path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, module_path)?;
            declare_module(&context, &module, &self.symbols, ir, &prefix, &mut functions)?;
        }
        for (module_path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, module_path)?;
            collect_effects(&self.symbols, ir, &prefix, &mut effects)?;
        }
        for (module_path, ir) in &self.modules {
            let prefix = path_name(&self.symbols, module_path)?;
            compile_module(
                &context,
                &module,
                &builder,
                &self.symbols,
                ir,
                &prefix,
                &mut functions,
                &effects,
            )?;
        }

        module.verify().map_err(|err| LlvmError::Invalid(err.to_string()))?;

        if !module.write_bitcode_to_path(path) {
            return Err(LlvmError::Build("failed to write bitcode".to_string()));
        }
        Ok(())
    }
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
        let Some((_, slot)) = module.ctnt.iter_mut().find(|(n, _)| n == name) else {
            return Err(BackendError::NotFound);
        };
        *slot = elem;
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

fn declare_module<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    symbols: &SymbolCons,
    ir: &IrMod,
    prefix: &str,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
) -> Result<(), LlvmError> {
    let mut types = TypeResolver::new(context, &ir.kinds, module_target_data(module)?);

    for (name, item) in &ir.ctnt {
        match item {
            ModItem::Value(blocks, kind, _) => {
                let fname = join_symbol(symbols, prefix, *name)?;
                if module.get_function(&fname).is_some() {
                    continue;
                }
                declare_thunk(context, module, &mut types, &fname, blocks, *kind, functions)?;
            }
            ModItem::Func(blocks, ret, _) => {
                let fname = join_symbol(symbols, prefix, *name)?;
                if module.get_function(&fname).is_some() {
                    continue;
                }
                declare_thunk(context, module, &mut types, &fname, blocks, *ret, functions)?;
            }
            ModItem::Sub(sub) => {
                let sub_prefix = join_symbol(symbols, prefix, *name)?;
                declare_module(context, module, symbols, sub, &sub_prefix, functions)?;
            }
            ModItem::Data(_) | ModItem::Kind(_) | ModItem::Effect { .. } => {}
        }
    }

    Ok(())
}

/// Declare a `Func` or a module-level `Value` thunk.
fn declare_thunk<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    fname: &str,
    blocks: &[FnBlock],
    ret: KindId,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
) -> Result<(), LlvmError> {
    let entry = blocks
        .first()
        .ok_or_else(|| LlvmError::Invalid(format!("function {fname} has no blocks")))?;

    let mut params = Vec::with_capacity(entry.args.len());
    for (_, kind, _) in &entry.args {
        params.push(BasicMetadataTypeEnum::from(types.resolve(kind)?));
    }

    let fn_ty = if types.is_unit_kind(ret) {
        context.void_type().fn_type(&params, false)
    } else {
        types.resolve_kind(ret)?.fn_type(&params, false)
    };

    let f = module.add_function(fname, fn_ty, None);
    functions.insert(fname.to_string(), f);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn compile_module<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    ir: &IrMod,
    prefix: &str,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
    effects: &HashMap<String, EffectInfo>,
) -> Result<(), LlvmError> {
    let mut types = TypeResolver::new(context, &ir.kinds, module_target_data(module)?);

    for (name, item) in &ir.ctnt {
        match item {
            ModItem::Value(blocks, kind, _) => {
                let fname = join_symbol(symbols, prefix, *name)?;
                let function = *functions.get(&fname).ok_or_else(|| {
                    LlvmError::Invalid(format!("missing declaration for {fname}"))
                })?;
                compile_function(
                    context, module, builder, symbols, &mut types, functions, effects, prefix,
                    function, blocks, *kind,
                )?;
            }
            ModItem::Func(blocks, ret, _) => {
                let fname = join_symbol(symbols, prefix, *name)?;
                let function = *functions.get(&fname).ok_or_else(|| {
                    LlvmError::Invalid(format!("missing declaration for {fname}"))
                })?;
                compile_function(
                    context, module, builder, symbols, &mut types, functions, effects, prefix,
                    function, blocks, *ret,
                )?;
            }
            ModItem::Sub(sub) => {
                let sub_prefix = join_symbol(symbols, prefix, *name)?;
                compile_module(
                    context,
                    module,
                    builder,
                    symbols,
                    sub,
                    &sub_prefix,
                    functions,
                    effects,
                )?;
            }
            ModItem::Data(_) | ModItem::Kind(_) | ModItem::Effect { .. } => {}
        }
    }

    Ok(())
}

/// Effect declarations are static: the backend only needs their argument kinds
/// to build the handler/perform call signatures.
#[derive(Clone)]
struct EffectInfo {
    args: Vec<DataKind>,
    id: u64,
}

fn collect_effects(
    symbols: &SymbolCons,
    ir: &IrMod,
    prefix: &str,
    effects: &mut HashMap<String, EffectInfo>,
) -> Result<(), LlvmError> {
    for (name, item) in &ir.ctnt {
        match item {
            ModItem::Effect { args, .. } => {
                let path = join_symbol(symbols, prefix, *name)?;
                let id = effects.len() as u64;
                effects.insert(
                    path,
                    EffectInfo { args: args.iter().map(|(_, kind, _)| kind.clone()).collect(), id },
                );
            }
            ModItem::Sub(sub) => {
                let sub_prefix = join_symbol(symbols, prefix, *name)?;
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

#[derive(Clone)]
struct TypedValue<'ctx> {
    value: BasicValueEnum<'ctx>,
    kind: DataKind,
}

#[derive(Clone)]
struct BlockArg<'ctx> {
    value: BasicValueEnum<'ctx>,
    phi: Option<PhiValue<'ctx>>,
    kind: DataKind,
}

#[allow(clippy::too_many_arguments)]
fn compile_function<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    types: &mut TypeResolver<'ctx, '_>,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
    effects: &HashMap<String, EffectInfo>,
    prefix: &str,
    function: FunctionValue<'ctx>,
    blocks: &[FnBlock],
    ret_kind: KindId,
) -> Result<(), LlvmError> {
    if blocks.is_empty() {
        return Err(LlvmError::Invalid("function has no blocks".to_string()));
    }

    let ret_is_unit = types.is_unit_kind(ret_kind);

    let mut bbs = Vec::with_capacity(blocks.len());
    for (index, _) in blocks.iter().enumerate() {
        let name = if index == 0 { "entry".to_string() } else { format!("bb{index}") };
        bbs.push(context.append_basic_block(function, &name));
    }

    // A `Handle` and its `cont` block are in the same function but are not
    // necessarily adjacent.  Keep the activation in an entry-block slot so the
    // `cont` block can leave it regardless of block order.
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let mut handle_slots: HashMap<usize, PointerValue<'ctx>> = HashMap::new();
    builder.position_at_end(bbs[0]);
    for block in blocks {
        for instr in &block.body {
            if let InstrKind::Handle { cont, .. } = &instr.kind {
                if let std::collections::hash_map::Entry::Vacant(entry) = handle_slots.entry(cont.0)
                {
                    entry.insert(builder.build_alloca(ptr_ty, "act")?);
                }
            }
        }
    }

    let mut block_args: Vec<Vec<BlockArg<'ctx>>> = Vec::with_capacity(blocks.len());
    for (index, block) in blocks.iter().enumerate() {
        if index == 0 {
            let mut args = Vec::with_capacity(block.args.len());
            for (arg_index, (_, kind, _)) in block.args.iter().enumerate() {
                let Some(value) = function.get_nth_param(arg_index as u32) else {
                    return Err(LlvmError::Invalid(format!(
                        "entry block has more args than function params in {}",
                        function.get_name().to_string_lossy()
                    )));
                };
                args.push(BlockArg { value, phi: None, kind: kind.clone() });
            }
            block_args.push(args);
        } else {
            builder.position_at_end(bbs[index]);
            let mut args = Vec::with_capacity(block.args.len());
            for (_, kind, _) in &block.args {
                let ty = types.resolve(kind)?;
                let phi = builder.build_phi(ty, "arg")?;
                args.push(BlockArg {
                    value: phi.as_basic_value(),
                    phi: Some(phi),
                    kind: kind.clone(),
                });
            }
            block_args.push(args);
        }
    }

    let mut instr_values: Vec<Vec<Option<Vec<TypedValue<'ctx>>>>> =
        blocks.iter().map(|block| vec![None; block.body.len()]).collect();

    for (bi, block) in blocks.iter().enumerate() {
        builder.position_at_end(bbs[bi]);
        if let Some(slot) = handle_slots.get(&bi).copied() {
            let act = builder.build_load(ptr_ty, slot, "act")?;
            emit_runtime_call_void(
                context,
                module,
                builder,
                "irq_handle_leave",
                &[ptr_ty.into()],
                &[act.into()],
            )?;
        }
        for (ii, instr) in block.body.iter().enumerate() {
            let values = lower_instr(
                context,
                module,
                builder,
                symbols,
                types,
                functions,
                effects,
                prefix,
                &function.get_name().to_string_lossy(),
                blocks,
                &handle_slots,
                &bbs,
                &block_args,
                &instr_values,
                bi,
                ii,
                instr,
                ret_is_unit,
            )?;
            instr_values[bi][ii] = Some(values);
        }
    }

    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn lower_instr<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    types: &mut TypeResolver<'ctx, '_>,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
    effects: &HashMap<String, EffectInfo>,
    prefix: &str,
    fn_name: &str,
    blocks: &[FnBlock],
    handle_slots: &HashMap<usize, PointerValue<'ctx>>,
    bbs: &[inkwell::basic_block::BasicBlock<'ctx>],
    block_args: &[Vec<BlockArg<'ctx>>],
    instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
    bi: usize,
    ii: usize,
    instr: &Instr,
    ret_is_unit: bool,
) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
    match &instr.kind {
        InstrKind::Const(kind, result_kind) => {
            let value =
                lower_const(context, builder, symbols, types, functions, kind, result_kind)?;
            Ok(vec![TypedValue { value, kind: result_kind.clone() }])
        }
        InstrKind::Term(term) => {
            match term {
                TermKind::Ret(value_id) => {
                    let value = lookup_value(*value_id, bi, block_args, instr_values)?;
                    if ret_is_unit {
                        builder.build_return(None)?;
                    } else {
                        builder.build_return(Some(&value.value))?;
                    }
                }
                TermKind::Unreachable => {
                    builder.build_unreachable()?;
                }
            }
            Ok(Vec::new())
        }
        InstrKind::Call { func, tail, args, ret } => {
            let mut llvm_args = Vec::with_capacity(args.len());
            let mut arg_types = Vec::with_capacity(args.len());
            for (_, value_id, _) in args {
                let typed = lookup_value(*value_id, bi, block_args, instr_values)?;
                llvm_args.push(BasicMetadataValueEnum::from(typed.value));
                arg_types.push(types.resolve(&typed.kind)?);
            }

            let ret_ty =
                if is_unit_data_kind(types, ret) { None } else { Some(types.resolve(ret)?) };

            let call_site = match func {
                Callee::Mod(name) => {
                    let callee_name = join_symbol(symbols, prefix, *name)?;
                    let function = *functions.get(&callee_name).ok_or_else(|| {
                        LlvmError::Invalid(format!("unknown function {callee_name}"))
                    })?;
                    builder.build_call(function, &llvm_args, "call")?
                }
                Callee::Far(path) => {
                    let callee_name = path_name(symbols, path)?;
                    let function = if let Some(function) = functions.get(&callee_name).copied() {
                        function
                    } else {
                        let param_tys: Vec<BasicMetadataTypeEnum<'ctx>> =
                            arg_types.iter().copied().map(Into::into).collect();
                        let fn_ty = match ret_ty {
                            Some(ty) => ty.fn_type(&param_tys, false),
                            None => context.void_type().fn_type(&param_tys, false),
                        };
                        let function = module.add_function(&callee_name, fn_ty, None);
                        functions.insert(callee_name.clone(), function);
                        function
                    };
                    builder.build_call(function, &llvm_args, "call")?
                }
                Callee::Value(value_id) => {
                    let callee = lookup_value(*value_id, bi, block_args, instr_values)?;
                    let ptr = callee.value.into_pointer_value();
                    let is_closure =
                        matches!(&callee.kind, DataKind::Ref(RefKind::Func(FuncSpace::Closure)));
                    let (fn_ptr, call_args, call_types) = if is_closure {
                        let ptr_ty = context.ptr_type(AddressSpace::default());
                        let closure_ty = closure_struct_type(context);
                        let fn_field =
                            builder.build_struct_gep(closure_ty, ptr, 0, "closure.fn")?;
                        let env_field =
                            builder.build_struct_gep(closure_ty, ptr, 1, "closure.env")?;
                        let env = builder.build_load(ptr_ty, env_field, "closure.env")?;
                        let fn_ptr = builder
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
                        None => context.void_type().fn_type(&call_types, false),
                    };
                    if call_args.len() != call_types.len() {
                        return Err(LlvmError::Invalid(
                            "closure call argument count mismatch".to_string(),
                        ));
                    }
                    builder.build_indirect_call(fn_ty, fn_ptr, &call_args, "call")?
                }
                Callee::Local(block_id) => {
                    let function = outline_function(
                        context,
                        module,
                        builder,
                        symbols,
                        types,
                        functions,
                        effects,
                        prefix,
                        fn_name,
                        blocks,
                        *block_id,
                        None,
                        Some(ret),
                        &format!("local_{bi}_{ii}"),
                    )?;
                    builder.build_call(function, &llvm_args, "local")?
                }
            };

            if *tail {
                call_site.set_tail_call(true);
            }

            match call_site.try_as_basic_value() {
                ValueKind::Basic(value) => Ok(vec![TypedValue { value, kind: ret.clone() }]),
                ValueKind::Instruction(_) => Ok(Vec::new()),
            }
        }
        InstrKind::Br(kind, targets) => {
            let current_bb = builder
                .get_insert_block()
                .ok_or_else(|| LlvmError::Build("builder has no insert block".to_string()))?;

            match kind {
                BrKind::Uncond => {
                    let Some((target, args, _)) = targets.first() else {
                        return Err(LlvmError::Invalid("uncond br has no target".to_string()));
                    };
                    add_incoming(*target, args, current_bb, bi, block_args, instr_values)?;
                    builder.build_unconditional_branch(bbs[*target])?;
                }
                BrKind::Boolean(condition) => {
                    if targets.len() != 2 {
                        return Err(LlvmError::Invalid("boolean br needs two targets".to_string()));
                    }
                    let cond = lookup_value(*condition, bi, block_args, instr_values)?;
                    let cond = cond.value.into_int_value();
                    for (target, args, _) in targets {
                        add_incoming(*target, args, current_bb, bi, block_args, instr_values)?;
                    }
                    builder.build_conditional_branch(cond, bbs[targets[0].0], bbs[targets[1].0])?;
                }
                BrKind::Switch(value, cases) => {
                    if targets.len() != cases.len() + 1 {
                        return Err(LlvmError::Invalid(
                            "switch targets must be cases + default".to_string(),
                        ));
                    }
                    let switch_value =
                        lookup_value(*value, bi, block_args, instr_values)?.value.into_int_value();

                    let mut llvm_cases = Vec::with_capacity(cases.len());
                    for (case, (target, _, _)) in cases.iter().zip(targets.iter()) {
                        let case = lookup_value(*case, bi, block_args, instr_values)?
                            .value
                            .into_int_value();
                        if !case.is_const() {
                            return Err(LlvmError::Invalid(
                                "switch case is not a constant".to_string(),
                            ));
                        }
                        llvm_cases.push((case, bbs[*target]));
                    }

                    for (target, args, _) in targets {
                        add_incoming(*target, args, current_bb, bi, block_args, instr_values)?;
                    }

                    let default = targets.last().expect("checked targets").0;
                    builder.build_switch(switch_value, bbs[default], &llvm_cases)?;
                }
                BrKind::SumElim(value) => {
                    let scrutinee = lookup_value(*value, bi, block_args, instr_values)?;
                    let variants =
                        coproduct_variants(types, &scrutinee.kind)?.ok_or_else(|| {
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

                    let cop_ty = types.resolve(&scrutinee.kind)?;
                    if !cop_ty.is_struct_type() {
                        return Err(LlvmError::Invalid(
                            "coproduct does not lower to a struct".to_string(),
                        ));
                    }
                    let tag = builder
                        .build_extract_value(scrutinee.value.into_struct_value(), 0, "tag")?
                        .into_int_value();

                    for (target, args, _) in targets {
                        add_incoming(*target, args, current_bb, bi, block_args, instr_values)?;
                    }

                    let default = targets.last().expect("checked targets").0;
                    let mut llvm_cases = Vec::with_capacity(variants.len() - 1);
                    for (index, (target, _, _)) in
                        targets.iter().enumerate().take(variants.len() - 1)
                    {
                        let case = context.i8_type().const_int(index as u64, false);
                        llvm_cases.push((case, bbs[*target]));
                    }
                    builder.build_switch(tag, bbs[default], &llvm_cases)?;
                }
            }
            Ok(Vec::new())
        }
        InstrKind::Pure(kind, operands, result_kinds) => lower_pure(
            context,
            builder,
            types,
            symbols,
            kind,
            operands,
            result_kinds,
            bi,
            block_args,
            instr_values,
        ),
        InstrKind::Load(address, kind) => {
            let address = lookup_value(*address, bi, block_args, instr_values)?;
            let ptr = address.value.into_pointer_value();
            let llvm_ty = types.resolve(kind)?;
            let value = builder.build_load(llvm_ty, ptr, "load")?;
            Ok(vec![TypedValue { value, kind: kind.clone() }])
        }
        InstrKind::Store(address, value, _kind) => {
            let address = lookup_value(*address, bi, block_args, instr_values)?;
            let value = lookup_value(*value, bi, block_args, instr_values)?;
            builder.build_store(address.value.into_pointer_value(), value.value)?;
            Ok(Vec::new())
        }
        InstrKind::Alloc(elem, count) => {
            let elem_ty = types.resolve(elem)?;
            let count = match count {
                Some(count) => {
                    Some(lookup_value(*count, bi, block_args, instr_values)?.value.into_int_value())
                }
                None => None,
            };
            let ptr = build_malloc_call(context, module, builder, elem_ty, count)?;
            Ok(vec![TypedValue {
                value: ptr.into(),
                kind: DataKind::Ref(RefKind::Data(DataSpace::Local)),
            }])
        }
        InstrKind::Dealloc(address) => {
            let address = lookup_value(*address, bi, block_args, instr_values)?;
            builder.build_free(address.value.into_pointer_value())?;
            Ok(Vec::new())
        }
        InstrKind::Closure(block_id, captures, result_kind) => {
            let mut capture_values = Vec::with_capacity(captures.len());
            for (value_id, _) in captures {
                capture_values.push(lookup_value(*value_id, bi, block_args, instr_values)?);
            }
            let (fn_ptr, env_ptr) = outline_closure(
                context,
                module,
                builder,
                symbols,
                types,
                functions,
                effects,
                prefix,
                fn_name,
                blocks,
                bi,
                ii,
                *block_id,
                captures,
                &capture_values,
            )?;
            let ptr_ty = context.ptr_type(AddressSpace::default());
            let closure_ty = closure_struct_type(context);
            let closure = builder.build_alloca(closure_ty, "closure")?;
            let fn_field = builder.build_struct_gep(closure_ty, closure, 0, "closure.fn")?;
            let env_field = builder.build_struct_gep(closure_ty, closure, 1, "closure.env")?;
            builder.build_store(fn_field, fn_ptr)?;
            builder.build_store(
                env_field,
                if captures.is_empty() { ptr_ty.const_null() } else { env_ptr },
            )?;
            Ok(vec![TypedValue { value: closure.into(), kind: result_kind.clone() }])
        }
        InstrKind::Handle { handlers, body, cont } => lower_handle(
            context,
            module,
            builder,
            symbols,
            effects,
            handle_slots,
            bbs,
            block_args,
            instr_values,
            bi,
            handlers,
            body,
            cont,
        ),
        InstrKind::Perform { effect, op, args, ret } => lower_perform(
            context,
            module,
            builder,
            symbols,
            types,
            effects,
            block_args,
            instr_values,
            bi,
            effect,
            *op,
            args,
            ret,
        ),
        InstrKind::Resume { cont, value } => lower_resume(
            context,
            module,
            builder,
            types,
            bi,
            block_args,
            instr_values,
            *cont,
            *value,
        ),
    }
}

// ---------------------------------------------------------------------------
// Closures, local blocks, and the continuation runtime ABI
// ---------------------------------------------------------------------------

// The continuation lowering targets a small external runtime.  A handler must
// resume, so there is no abort path and no `returns_twice`: the handler call is
// noreturn, and the continuation is a separate block entered by `irq_resume`.
//
//   irq_handle_new() -> act
//   irq_handle_add(act, effect_id, handler_fn, handler_env)
//   irq_handle_leave(act)
//   irq_handler(effect_id) -> handler_fn
//   irq_handler_env(effect_id) -> handler_env
//   irq_save(ctx) -> i1                ; save sp/fp/callee-saved; false for dispatch
//   irq_resume(ctx, value)             ; noreturn; restore and jump to ctx.pc
//
// The handler closure is `(env, op, args..., k) -> !`.  It ends in
// `Resume`, which calls `irq_resume`; it never returns to the perform site.
// The perform site's continuation is the `perform.resume` block, and the
// runtime writes the boxed resume value into `ctx.result`.

fn closure_struct_type<'ctx>(context: &'ctx Context) -> inkwell::types::StructType<'ctx> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    // typed function, environment
    context.struct_type(&[ptr_ty.into(), ptr_ty.into()], false)
}

/// Runtime continuation context layout:
///   { sp, fp, pc, result, [8 x i64] callee_saved }
/// `irq_save` fills sp/fp/callee_saved, the backend writes pc, and
/// `irq_resume` writes result and restores the saved context.
fn irq_ctx_type<'ctx>(context: &'ctx Context) -> inkwell::types::StructType<'ctx> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let regs = context.i64_type().array_type(8);
    context.struct_type(
        &[ptr_ty.into(), ptr_ty.into(), ptr_ty.into(), ptr_ty.into(), regs.into()],
        false,
    )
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

fn call_runtime_i1<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    name: &str,
    param_tys: &[BasicMetadataTypeEnum<'ctx>],
    args: &[BasicMetadataValueEnum<'ctx>],
) -> Result<IntValue<'ctx>, LlvmError> {
    let ret_ty = context.bool_type();
    let function = runtime_function(context, module, name, Some(ret_ty.into()), param_tys);
    let call = builder.build_call(function, args, name)?;
    match call.try_as_basic_value() {
        ValueKind::Basic(value) => Ok(value.into_int_value()),
        ValueKind::Instruction(_) => {
            Err(LlvmError::Build(format!("runtime function {name} did not return i1")))
        }
    }
}

fn instr_result_kind(instr: &Instr, result: usize) -> Option<DataKind> {
    match &instr.kind {
        InstrKind::Const(_, kind) => Some(kind.clone()),
        InstrKind::Call { ret, .. } => Some(ret.clone()),
        InstrKind::Pure(_, _, kinds) => kinds.get(result).cloned(),
        InstrKind::Load(_, kind) => Some(kind.clone()),
        InstrKind::Alloc(_, _) => Some(DataKind::Ref(RefKind::Data(DataSpace::Local))),
        InstrKind::Closure(_, _, kind) => Some(kind.clone()),
        InstrKind::Perform { ret, .. } => Some(ret.clone()),
        InstrKind::Term(_)
        | InstrKind::Br(_, _)
        | InstrKind::Store(_, _, _)
        | InstrKind::Dealloc(_)
        | InstrKind::Handle { .. }
        | InstrKind::Resume { .. } => None,
    }
}

fn value_kind(block: &FnBlock, id: ValueId) -> Option<DataKind> {
    match id {
        ValueId::Arg(index) => block.args.get(index).map(|(_, kind, _)| kind.clone()),
        ValueId::Instr(index, result) => {
            block.body.get(index).and_then(|instr| instr_result_kind(instr, result))
        }
    }
}

fn block_ret_kind(block: &FnBlock) -> Option<DataKind> {
    match block.body.last().map(|instr| &instr.kind) {
        Some(InstrKind::Term(TermKind::Ret(value))) => value_kind(block, *value),
        _ => None,
    }
}

fn reachable_blocks(blocks: &[FnBlock], entry: usize) -> std::collections::BTreeSet<usize> {
    let mut reachable = std::collections::BTreeSet::new();
    let mut stack = vec![entry];
    while let Some(id) = stack.pop() {
        if !reachable.insert(id) {
            continue;
        }
        let Some(block) = blocks.get(id) else {
            continue;
        };
        for instr in &block.body {
            match &instr.kind {
                InstrKind::Br(_, targets) => {
                    for (target, _, _) in targets {
                        stack.push(*target);
                    }
                }
                InstrKind::Handle { body, cont, .. } => {
                    stack.push(body.0);
                    stack.push(cont.0);
                }
                _ => {}
            }
        }
    }
    reachable
}

fn outlined_ret_kind(blocks: &[FnBlock], entry: usize) -> Result<Option<DataKind>, LlvmError> {
    let reachable = reachable_blocks(blocks, entry);
    let mut result: Option<DataKind> = None;
    for id in reachable {
        if let Some(kind) = block_ret_kind(&blocks[id]) {
            match &result {
                None => result = Some(kind),
                Some(existing) if existing == &kind => {}
                Some(existing) => {
                    return Err(LlvmError::Invalid(format!(
                        "outlined block graph has conflicting return kinds: {existing:?} vs {kind:?}"
                    )));
                }
            }
        }
    }
    Ok(result)
}

/// Outline the block graph rooted at `entry` as one LLVM function.  `captures`
/// means the first N arguments of the entry block come from a closure
/// environment; otherwise all entry arguments are ordinary parameters.
#[allow(clippy::too_many_arguments)]
fn outline_function<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    types: &mut TypeResolver<'ctx, '_>,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
    effects: &HashMap<String, EffectInfo>,
    prefix: &str,
    parent_fn: &str,
    blocks: &[FnBlock],
    entry: usize,
    captures: Option<&[(ValueId, Lens)]>,
    ret_override: Option<&DataKind>,
    tag: &str,
) -> Result<FunctionValue<'ctx>, LlvmError> {
    let entry_block =
        blocks.get(entry).ok_or_else(|| LlvmError::Invalid(format!("unknown block {entry}")))?;

    let capture_count = captures.map(|captures| captures.len()).unwrap_or(0);
    if capture_count > entry_block.args.len() {
        return Err(LlvmError::Invalid(format!(
            "closure captures {capture_count} values but block {entry} only has {} args",
            entry_block.args.len()
        )));
    }

    let reachable = reachable_blocks(blocks, entry);
    let ret_kind = match ret_override {
        Some(kind) => Some(kind.clone()),
        None => outlined_ret_kind(blocks, entry)?,
    };
    let ret_is_unit = match &ret_kind {
        Some(kind) => is_unit_data_kind(types, kind),
        None => true,
    };

    let ptr_ty = context.ptr_type(AddressSpace::default());
    let mut params = Vec::with_capacity(entry_block.args.len() + 1);
    if captures.is_some() {
        params.push(BasicMetadataTypeEnum::from(ptr_ty));
    }
    for (_, kind, _) in entry_block.args.iter().skip(capture_count) {
        params.push(BasicMetadataTypeEnum::from(types.resolve(kind)?));
    }
    let fn_ty = match &ret_kind {
        Some(kind) if !is_unit_data_kind(types, kind) => {
            types.resolve(kind)?.fn_type(&params, false)
        }
        _ => context.void_type().fn_type(&params, false),
    };

    let fname = format!("{parent_fn}::__{tag}");
    if module.get_function(&fname).is_some() {
        return Err(LlvmError::Invalid(format!("duplicate outlined function {fname}")));
    }
    let function = module.add_function(&fname, fn_ty, None);
    if ret_kind.is_none() {
        let kind = Attribute::get_named_enum_kind_id("noreturn");
        function.add_attribute(AttributeLoc::Function, context.create_enum_attribute(kind, 0));
    }

    let saved = builder.get_insert_block();

    let mut slots: Vec<Option<inkwell::basic_block::BasicBlock<'ctx>>> = vec![None; blocks.len()];
    let entry_bb = context.append_basic_block(function, "entry");
    slots[entry] = Some(entry_bb);
    for &id in reachable.iter() {
        if id != entry {
            slots[id] = Some(context.append_basic_block(function, &format!("bb{id}")));
        }
    }
    let bbs: Vec<inkwell::basic_block::BasicBlock<'ctx>> =
        slots.into_iter().map(|block| block.unwrap_or(entry_bb)).collect();

    // Entry arguments: captures come from the environment, the rest are
    // ordinary parameters.
    builder.position_at_end(entry_bb);
    let mut block_args: Vec<Vec<BlockArg<'ctx>>> = vec![Vec::new(); blocks.len()];
    let mut entry_args = Vec::with_capacity(entry_block.args.len());
    if captures.is_some() {
        let env = function
            .get_nth_param(0)
            .ok_or_else(|| LlvmError::Build("outlined closure has no env param".to_string()))?
            .into_pointer_value();
        let env_tys: Vec<BasicTypeEnum<'ctx>> = entry_block.args[..capture_count]
            .iter()
            .map(|(_, kind, _)| types.resolve(kind))
            .collect::<Result<_, _>>()?;
        let env_ty = context.struct_type(&env_tys, false);
        for (index, (_, kind, _)) in entry_block.args[..capture_count].iter().enumerate() {
            let field = builder.build_struct_gep(env_ty, env, index as u32, "env.field")?;
            let value = builder.build_load(env_tys[index], field, "capture")?;
            entry_args.push(BlockArg { value, phi: None, kind: kind.clone() });
        }
        for (index, (_, kind, _)) in entry_block.args.iter().enumerate().skip(capture_count) {
            let value =
                function.get_nth_param((1 + index - capture_count) as u32).ok_or_else(|| {
                    LlvmError::Build(format!("outlined block {entry} is missing parameter {index}"))
                })?;
            entry_args.push(BlockArg { value, phi: None, kind: kind.clone() });
        }
    } else {
        for (index, (_, kind, _)) in entry_block.args.iter().enumerate() {
            let value = function.get_nth_param(index as u32).ok_or_else(|| {
                LlvmError::Build(format!("outlined block {entry} is missing parameter {index}"))
            })?;
            entry_args.push(BlockArg { value, phi: None, kind: kind.clone() });
        }
    }
    block_args[entry] = entry_args;

    // Other reachable blocks take their arguments as phis.
    for &id in reachable.iter() {
        if id == entry {
            continue;
        }
        builder.position_at_end(bbs[id]);
        let mut args = Vec::with_capacity(blocks[id].args.len());
        for (_, kind, _) in &blocks[id].args {
            let ty = types.resolve(kind)?;
            let phi = builder.build_phi(ty, "arg")?;
            args.push(BlockArg { value: phi.as_basic_value(), phi: Some(phi), kind: kind.clone() });
        }
        block_args[id] = args;
    }

    let mut instr_values: Vec<Vec<Option<Vec<TypedValue<'ctx>>>>> =
        blocks.iter().map(|block| vec![None; block.body.len()]).collect();

    // Allocate the activation slots for every `Handle` in the outlined graph.
    builder.position_at_end(entry_bb);
    let mut handle_slots: HashMap<usize, PointerValue<'ctx>> = HashMap::new();
    for &id in reachable.iter() {
        for instr in &blocks[id].body {
            if let InstrKind::Handle { cont, .. } = &instr.kind {
                if let std::collections::hash_map::Entry::Vacant(entry) = handle_slots.entry(cont.0)
                {
                    entry.insert(builder.build_alloca(ptr_ty, "act")?);
                }
            }
        }
    }

    for &id in reachable.iter() {
        builder.position_at_end(bbs[id]);
        if let Some(slot) = handle_slots.get(&id).copied() {
            let act = builder.build_load(ptr_ty, slot, "act")?;
            emit_runtime_call_void(
                context,
                module,
                builder,
                "irq_handle_leave",
                &[BasicMetadataTypeEnum::from(ptr_ty)],
                &[act.into()],
            )?;
        }
        for (ii, instr) in blocks[id].body.iter().enumerate() {
            let values = lower_instr(
                context,
                module,
                builder,
                symbols,
                types,
                functions,
                effects,
                prefix,
                &fname,
                blocks,
                &handle_slots,
                &bbs,
                &block_args,
                &instr_values,
                id,
                ii,
                instr,
                ret_is_unit,
            )?;
            instr_values[id][ii] = Some(values);
        }
    }

    if let Some(saved) = saved {
        builder.position_at_end(saved);
    }

    Ok(function)
}

#[allow(clippy::too_many_arguments)]
fn outline_closure<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    types: &mut TypeResolver<'ctx, '_>,
    functions: &mut HashMap<String, FunctionValue<'ctx>>,
    effects: &HashMap<String, EffectInfo>,
    prefix: &str,
    fn_name: &str,
    blocks: &[FnBlock],
    bi: usize,
    ii: usize,
    block_id: usize,
    captures: &[(ValueId, Lens)],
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
        .map(|(_, kind, _)| types.resolve(kind))
        .collect::<Result<_, _>>()?;
    let env_ty = context.struct_type(&capture_tys, false);
    let env = builder.build_alloca(env_ty, "closure.env")?;
    if capture_values.len() != captures.len() {
        return Err(LlvmError::Invalid("closure capture value count mismatch".to_string()));
    }
    for (index, value) in capture_values.iter().enumerate() {
        let field = builder.build_struct_gep(env_ty, env, index as u32, "closure.env.field")?;
        builder.build_store(field, value.value)?;
    }

    let function = outline_function(
        context,
        module,
        builder,
        symbols,
        types,
        functions,
        effects,
        prefix,
        fn_name,
        blocks,
        block_id,
        Some(captures),
        None,
        &format!("closure_{bi}_{ii}_{block_id}"),
    )?;
    Ok((function.as_global_value().as_pointer_value(), env))
}

#[allow(clippy::too_many_arguments)]
fn lower_handle<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    effects: &HashMap<String, EffectInfo>,
    handle_slots: &HashMap<usize, PointerValue<'ctx>>,
    bbs: &[inkwell::basic_block::BasicBlock<'ctx>],
    block_args: &[Vec<BlockArg<'ctx>>],
    instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
    bi: usize,
    handlers: &[(ValuePath, ValueId)],
    body: &(BlockId, Vec<ValueId>),
    cont: &(BlockId, Vec<ValueId>),
) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let ptr_meta = BasicMetadataTypeEnum::from(ptr_ty);
    let current_bb = builder
        .get_insert_block()
        .ok_or_else(|| LlvmError::Build("builder has no insert block".to_string()))?;
    let act_slot = *handle_slots.get(&cont.0).ok_or_else(|| {
        LlvmError::Invalid(format!("handler exit block {} was not registered", cont.0))
    })?;

    let act = call_runtime_ptr(context, module, builder, "irq_handle_new", &[], &[])?;
    builder.build_store(act_slot, act)?;

    for (effect, handler_value) in handlers {
        let effect_name = path_name(symbols, effect)?;
        let effect_info = effects
            .get(&effect_name)
            .ok_or_else(|| LlvmError::Invalid(format!("unknown effect {effect_name}")))?;
        let handler = lookup_value(*handler_value, bi, block_args, instr_values)?;
        if !matches!(&handler.kind, DataKind::Ref(RefKind::Func(FuncSpace::Closure))) {
            return Err(LlvmError::Unsupported("Handle requires a closure handler".to_string()));
        }
        let closure = handler.value.into_pointer_value();
        let closure_ty = closure_struct_type(context);
        let fn_field = builder.build_struct_gep(closure_ty, closure, 0, "handler.fn")?;
        let fn_ptr = builder.build_load(ptr_ty, fn_field, "handler.fn")?;
        let env_field = builder.build_struct_gep(closure_ty, closure, 1, "handler.env")?;
        let env = builder.build_load(ptr_ty, env_field, "handler.env")?;

        let effect_id = context.i64_type().const_int(effect_info.id, false);
        emit_runtime_call_void(
            context,
            module,
            builder,
            "irq_handle_add",
            &[ptr_meta, BasicMetadataTypeEnum::from(context.i64_type()), ptr_meta, ptr_meta],
            &[act.into(), effect_id.into(), fn_ptr.into(), env.into()],
        )?;
    }

    add_incoming(body.0, &body.1, current_bb, bi, block_args, instr_values)?;
    builder.build_unconditional_branch(bbs[body.0])?;
    Ok(Vec::new())
}

#[allow(clippy::too_many_arguments)]
fn lower_perform<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    types: &mut TypeResolver<'ctx, '_>,
    effects: &HashMap<String, EffectInfo>,
    block_args: &[Vec<BlockArg<'ctx>>],
    instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
    bi: usize,
    effect: &ValuePath,
    op: ValueId,
    args: &[(Option<Symbol>, ValueId, Lens)],
    ret: &DataKind,
) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let ptr_meta = BasicMetadataTypeEnum::from(ptr_ty);
    let effect_name = path_name(symbols, effect)?;
    let effect_info = effects
        .get(&effect_name)
        .ok_or_else(|| LlvmError::Invalid(format!("unknown effect {effect_name}")))?;
    if args.len() != effect_info.args.len() {
        return Err(LlvmError::Invalid(format!(
            "perform for {effect_name} expects {} args, got {}",
            effect_info.args.len(),
            args.len()
        )));
    }
    let effect_id = context.i64_type().const_int(effect_info.id, false);

    let current_bb = builder
        .get_insert_block()
        .ok_or_else(|| LlvmError::Build("builder has no insert block".to_string()))?;
    let current_fn = current_bb
        .get_parent()
        .ok_or_else(|| LlvmError::Build("block has no parent function".to_string()))?;

    let ctx_ty = irq_ctx_type(context);
    let ctx = builder.build_alloca(ctx_ty, "irq.ctx")?;
    let pick = call_runtime_i1(context, module, builder, "irq_save", &[ptr_meta], &[ctx.into()])?;

    // The resume block is the continuation.  It is entered by `irq_resume`,
    // but it is also an `indirectbr` target so LLVM keeps it, gives the
    // pre-perform values dominance, and preserves their liveness across the
    // normal `irq_save` call.
    let resume_bb = context.append_basic_block(current_fn, "perform.resume");
    let call_bb = context.append_basic_block(current_fn, "perform.call");
    let resume_addr = unsafe { resume_bb.get_address() }
        .ok_or_else(|| LlvmError::Build("cannot take resume block address".to_string()))?;
    let call_addr = unsafe { call_bb.get_address() }
        .ok_or_else(|| LlvmError::Build("cannot take perform call block address".to_string()))?;
    let pc_field = builder.build_struct_gep(ctx_ty, ctx, 2, "ctx.pc")?;
    builder.build_store(pc_field, resume_addr)?;
    let dispatch = builder.build_select(pick, resume_addr, call_addr, "ctx.dispatch")?;
    builder.build_indirect_branch(dispatch, &[call_bb, resume_bb])?;

    // The handler is called with the continuation context as `k`.  It must
    // resume; it returns to `resume_bb` through `irq_resume`.
    builder.position_at_end(call_bb);
    let handler_fn = call_runtime_ptr(
        context,
        module,
        builder,
        "irq_handler",
        &[BasicMetadataTypeEnum::from(context.i64_type())],
        &[effect_id.into()],
    )?;
    let handler_env = call_runtime_ptr(
        context,
        module,
        builder,
        "irq_handler_env",
        &[BasicMetadataTypeEnum::from(context.i64_type())],
        &[effect_id.into()],
    )?;

    let op_value = lookup_value(op, bi, block_args, instr_values)?;
    let op_ty = types.resolve(&op_value.kind)?;
    let mut param_tys = Vec::with_capacity(args.len() + 3);
    param_tys.push(ptr_meta);
    let mut call_args = Vec::with_capacity(args.len() + 3);
    call_args.push(handler_env.into());
    param_tys.push(BasicMetadataTypeEnum::from(op_ty));
    call_args.push(op_value.value.into());
    for (_, value, _) in args {
        let typed = lookup_value(*value, bi, block_args, instr_values)?;
        param_tys.push(BasicMetadataTypeEnum::from(types.resolve(&typed.kind)?));
        call_args.push(typed.value.into());
    }
    param_tys.push(ptr_meta);
    call_args.push(ctx.into());
    let fn_ty = context.void_type().fn_type(&param_tys, false);
    builder.build_indirect_call(fn_ty, handler_fn, &call_args, "handler")?;
    builder.build_unreachable()?;

    builder.position_at_end(resume_bb);
    let result_field = builder.build_struct_gep(ctx_ty, ctx, 3, "ctx.result")?;
    let boxed = builder.build_load(ptr_ty, result_field, "ctx.result")?;
    let ret_ty = types.resolve(ret)?;
    let value = builder.build_load(ret_ty, boxed.into_pointer_value(), "perform.value")?;
    Ok(vec![TypedValue { value, kind: ret.clone() }])
}

#[allow(clippy::too_many_arguments)]
fn lower_resume<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    bi: usize,
    block_args: &[Vec<BlockArg<'ctx>>],
    instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
    cont: ValueId,
    value: ValueId,
) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let ptr_meta = BasicMetadataTypeEnum::from(ptr_ty);
    let ctx = lookup_value(cont, bi, block_args, instr_values)?;
    let value = lookup_value(value, bi, block_args, instr_values)?;
    let value_ty = types.resolve(&value.kind)?;
    // The box must survive the stack rollback, so it lives on the heap.
    let boxed = build_malloc_call(context, module, builder, value_ty, None)?;
    builder.build_store(boxed, value.value)?;
    emit_runtime_call_void(
        context,
        module,
        builder,
        "irq_resume",
        &[ptr_meta, ptr_meta],
        &[ctx.value.into_pointer_value().into(), boxed.into()],
    )?;
    builder.build_unreachable()?;
    Ok(Vec::new())
}

// ---------------------------------------------------------------------------
// Pure ops
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn lower_pure<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    symbols: &SymbolCons,
    kind: &PureKind,
    operands: &[ValueId],
    result_kinds: &[DataKind],
    bi: usize,
    block_args: &[Vec<BlockArg<'ctx>>],
    instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
) -> Result<Vec<TypedValue<'ctx>>, LlvmError> {
    let values = operands
        .iter()
        .map(|id| lookup_value(*id, bi, block_args, instr_values))
        .collect::<Result<Vec<_>, _>>()?;

    let result_kind = result_kinds
        .first()
        .ok_or_else(|| LlvmError::Invalid("pure op has no result kind".to_string()))?
        .clone();

    if result_kinds.len() != 1 {
        return Err(LlvmError::Unsupported(
            "multi-result pure ops are not lowered yet".to_string(),
        ));
    }

    let value = match kind {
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
        | PureKind::Ge => lower_arithmetic(builder, types, kind, &values)?,
        PureKind::Select => {
            if values.len() != 3 {
                return Err(LlvmError::Invalid("select expects condition, then, else".to_string()));
            }
            let cond = values[0].value.into_int_value();
            builder.build_select(cond, values[1].value, values[2].value, "select")?
        }
        PureKind::Cast(cast_kind) => {
            if values.len() != 1 {
                return Err(LlvmError::Invalid("cast expects one operand".to_string()));
            }
            lower_cast(builder, types, *cast_kind, values[0].value, &result_kind)?
        }
        PureKind::Proj(access, field) => {
            lower_proj(builder, types, symbols, *access, *field, &values, &result_kind)?
        }
        PureKind::Prod => {
            let target_ty = types.resolve(&result_kind)?;
            if !target_ty.is_struct_type() {
                return Err(LlvmError::Invalid("Prod result kind is not a struct".to_string()));
            }
            let struct_ty = target_ty.into_struct_type();
            let mut aggregate = struct_ty.const_zero();
            for (index, value) in values.iter().enumerate() {
                aggregate = builder
                    .build_insert_value(aggregate, value.value, index as u32, "prod")?
                    .into_struct_value();
            }
            aggregate.into()
        }
        PureKind::Inj(field) => {
            lower_inj(context, builder, types, symbols, *field, &values, &result_kind)?
        }
        PureKind::Index(_) => {
            return Err(LlvmError::Unsupported("index projection is not lowered yet".to_string()));
        }
    };

    Ok(vec![TypedValue { value, kind: result_kind }])
}

fn lower_arithmetic<'ctx>(
    builder: &Builder<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    kind: &PureKind,
    values: &[TypedValue<'ctx>],
) -> Result<BasicValueEnum<'ctx>, LlvmError> {
    let is_float = match values.first() {
        Some(value) => types.resolve(&value.kind)?.is_float_type(),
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
            PureKind::Add => builder.build_float_add(lhs, rhs.unwrap(), "add")?.into(),
            PureKind::Sub => builder.build_float_sub(lhs, rhs.unwrap(), "sub")?.into(),
            PureKind::Mul => builder.build_float_mul(lhs, rhs.unwrap(), "mul")?.into(),
            PureKind::Div => builder.build_float_div(lhs, rhs.unwrap(), "div")?.into(),
            PureKind::Rem => builder.build_float_rem(lhs, rhs.unwrap(), "rem")?.into(),
            PureKind::Neg => builder.build_float_neg(lhs, "neg")?.into(),
            PureKind::Eq => {
                builder.build_float_compare(FloatPredicate::OEQ, lhs, rhs.unwrap(), "eq")?.into()
            }
            PureKind::Ne => {
                builder.build_float_compare(FloatPredicate::ONE, lhs, rhs.unwrap(), "ne")?.into()
            }
            PureKind::Lt => {
                builder.build_float_compare(FloatPredicate::OLT, lhs, rhs.unwrap(), "lt")?.into()
            }
            PureKind::Le => {
                builder.build_float_compare(FloatPredicate::OLE, lhs, rhs.unwrap(), "le")?.into()
            }
            PureKind::Gt => {
                builder.build_float_compare(FloatPredicate::OGT, lhs, rhs.unwrap(), "gt")?.into()
            }
            PureKind::Ge => {
                builder.build_float_compare(FloatPredicate::OGE, lhs, rhs.unwrap(), "ge")?.into()
            }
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
        PureKind::Add => builder.build_int_add(lhs, rhs.unwrap(), "add")?.into(),
        PureKind::Sub => builder.build_int_sub(lhs, rhs.unwrap(), "sub")?.into(),
        PureKind::Mul => builder.build_int_mul(lhs, rhs.unwrap(), "mul")?.into(),
        PureKind::Div => builder.build_int_signed_div(lhs, rhs.unwrap(), "div")?.into(),
        PureKind::Rem => builder.build_int_signed_rem(lhs, rhs.unwrap(), "rem")?.into(),
        PureKind::Neg => builder.build_int_neg(lhs, "neg")?.into(),
        PureKind::BAnd => builder.build_and(lhs, rhs.unwrap(), "and")?.into(),
        PureKind::BOr => builder.build_or(lhs, rhs.unwrap(), "or")?.into(),
        PureKind::BXor => builder.build_xor(lhs, rhs.unwrap(), "xor")?.into(),
        PureKind::BNot => builder.build_not(lhs, "not")?.into(),
        PureKind::Shl => builder.build_left_shift(lhs, rhs.unwrap(), "shl")?.into(),
        PureKind::ShrA => builder.build_right_shift(lhs, rhs.unwrap(), true, "shr")?.into(),
        PureKind::ShrL => builder.build_right_shift(lhs, rhs.unwrap(), false, "shr")?.into(),
        PureKind::Eq => {
            builder.build_int_compare(IntPredicate::EQ, lhs, rhs.unwrap(), "eq")?.into()
        }
        PureKind::Ne => {
            builder.build_int_compare(IntPredicate::NE, lhs, rhs.unwrap(), "ne")?.into()
        }
        PureKind::Lt => {
            builder.build_int_compare(IntPredicate::SLT, lhs, rhs.unwrap(), "lt")?.into()
        }
        PureKind::Le => {
            builder.build_int_compare(IntPredicate::SLE, lhs, rhs.unwrap(), "le")?.into()
        }
        PureKind::Gt => {
            builder.build_int_compare(IntPredicate::SGT, lhs, rhs.unwrap(), "gt")?.into()
        }
        PureKind::Ge => {
            builder.build_int_compare(IntPredicate::SGE, lhs, rhs.unwrap(), "ge")?.into()
        }
        _ => {
            return Err(LlvmError::Unsupported(format!(
                "integer operation {kind:?} is not supported"
            )));
        }
    })
}

fn lower_cast<'ctx>(
    builder: &Builder<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    kind: CastKind,
    value: BasicValueEnum<'ctx>,
    result_kind: &DataKind,
) -> Result<BasicValueEnum<'ctx>, LlvmError> {
    let target = types.resolve(result_kind)?;

    match kind {
        CastKind::BitReinterpret => Ok(builder.build_bit_cast(value, target, "cast")?),
        CastKind::SExt => Ok(builder
            .build_int_s_extend(value.into_int_value(), target.into_int_type(), "cast")?
            .into()),
        CastKind::ZExt => Ok(builder
            .build_int_z_extend(value.into_int_value(), target.into_int_type(), "cast")?
            .into()),
        CastKind::Trunc => Ok(builder
            .build_int_truncate(value.into_int_value(), target.into_int_type(), "cast")?
            .into()),
        CastKind::Int2Ptr => Ok(builder
            .build_int_to_ptr(value.into_int_value(), target.into_pointer_type(), "cast")?
            .into()),
        CastKind::Ptr2Int => Ok(builder
            .build_ptr_to_int(value.into_pointer_value(), target.into_int_type(), "cast")?
            .into()),
    }
}

fn lower_proj<'ctx>(
    builder: &Builder<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    symbols: &SymbolCons,
    access: AccessMode,
    field: Symbol,
    values: &[TypedValue<'ctx>],
    result_kind: &DataKind,
) -> Result<BasicValueEnum<'ctx>, LlvmError> {
    let base = values
        .first()
        .ok_or_else(|| LlvmError::Invalid("proj expects a base operand".to_string()))?;

    if matches!(access, AccessMode::Ref) {
        return Err(LlvmError::Unsupported(
            "reference projection requires a typed base; not lowered yet".to_string(),
        ));
    }

    let DataKind::Nominal(kind_id) = &base.kind else {
        return Err(LlvmError::Invalid(
            "value projection base is not a nominal product or coproduct".to_string(),
        ));
    };
    let def = types.kind(*kind_id)?.clone();
    let value = match def {
        KindDef::Product(fields) => {
            let field_name = symbol_name(symbols, field)?;
            let index = fields
                .iter()
                .position(|(name, _, _)| {
                    symbol_name(symbols, *name).map(|name| name == field_name).unwrap_or(false)
                })
                .ok_or_else(|| LlvmError::Invalid(format!("unknown field {field_name}")))?;

            builder.build_extract_value(base.value.into_struct_value(), index as u32, "proj")?
        }
        KindDef::Coproduct(variants) => {
            let field_name = symbol_name(symbols, field)?;
            let index = variants
                .iter()
                .position(|(name, _, _)| {
                    symbol_name(symbols, *name).map(|name| name == field_name).unwrap_or(false)
                })
                .ok_or_else(|| LlvmError::Invalid(format!("unknown variant {field_name}")))?;
            let (_, payload_kind, _) = &variants[index];
            let payload_ty = types.resolve(payload_kind)?;

            let cop_ty = types.resolve(&base.kind)?;
            if !cop_ty.is_struct_type() {
                return Err(LlvmError::Invalid("coproduct does not lower to a struct".to_string()));
            }
            let cop_struct = cop_ty.into_struct_type();
            let payload_array_ty = cop_struct
                .get_field_type_at_index(1)
                .ok_or_else(|| {
                    LlvmError::Invalid("coproduct payload field is missing".to_string())
                })?
                .into_array_type();

            let payload =
                builder.build_extract_value(base.value.into_struct_value(), 1, "payload")?;
            let slot = builder.build_alloca(payload_array_ty, "payload")?;
            let align = types.abi_alignment(&payload_ty).max(1);
            if let Some(instruction) = slot.as_instruction() {
                instruction.set_alignment(align).ok();
            }
            builder.build_store(slot, payload)?;

            let payload_ptr_ty = types.context.ptr_type(AddressSpace::default());
            let payload_ptr = builder.build_pointer_cast(slot, payload_ptr_ty, "payload_ptr")?;
            builder.build_load(payload_ty, payload_ptr, "proj")?
        }
        KindDef::Alias(_, _) | KindDef::Prim(_) | KindDef::VTable(_) => {
            return Err(LlvmError::Invalid(
                "value projection base is not a product or coproduct".to_string(),
            ));
        }
    };

    if types.resolve(result_kind)? != value.get_type() {
        return Err(LlvmError::Invalid(
            "proj result kind does not match LLVM field type".to_string(),
        ));
    }

    Ok(value)
}

fn lower_inj<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    types: &mut TypeResolver<'ctx, '_>,
    symbols: &SymbolCons,
    field: Symbol,
    values: &[TypedValue<'ctx>],
    result_kind: &DataKind,
) -> Result<BasicValueEnum<'ctx>, LlvmError> {
    if values.len() != 1 {
        return Err(LlvmError::Invalid("coproduct injection expects one operand".to_string()));
    }
    let variants = coproduct_variants(types, result_kind)?
        .ok_or_else(|| LlvmError::Invalid("injection result is not a coproduct".to_string()))?;
    let field_name = symbol_name(symbols, field)?;
    let index = variants
        .iter()
        .position(|(name, _, _)| {
            symbol_name(symbols, *name).map(|name| name == field_name).unwrap_or(false)
        })
        .ok_or_else(|| LlvmError::Invalid(format!("unknown variant {field_name}")))?;
    let (_, payload_kind, _) = &variants[index];
    let payload_ty = types.resolve(payload_kind)?;
    let operand_ty = types.resolve(&values[0].kind)?;
    if operand_ty != payload_ty {
        return Err(LlvmError::Invalid(
            "coproduct injection operand type does not match the variant".to_string(),
        ));
    }

    let cop_ty = types.resolve(result_kind)?;
    if !cop_ty.is_struct_type() {
        return Err(LlvmError::Invalid("coproduct does not lower to a struct".to_string()));
    }
    let cop_struct = cop_ty.into_struct_type();
    let payload_array_ty = cop_struct
        .get_field_type_at_index(1)
        .ok_or_else(|| LlvmError::Invalid("coproduct payload field is missing".to_string()))?
        .into_array_type();

    let slot = builder.build_alloca(payload_array_ty, "payload")?;
    let align = types.abi_alignment(&payload_ty).max(1);
    if let Some(instruction) = slot.as_instruction() {
        instruction.set_alignment(align).ok();
    }
    builder.build_store(slot, payload_array_ty.const_zero())?;
    let payload_ptr_ty = context.ptr_type(AddressSpace::default());
    let payload_ptr = builder.build_pointer_cast(slot, payload_ptr_ty, "payload_ptr")?;
    builder.build_store(payload_ptr, values[0].value)?;
    let payload = builder.build_load(payload_array_ty, slot, "payload")?;

    let mut aggregate = cop_struct.const_zero();
    let tag = context.i8_type().const_int(index as u64, false);
    aggregate = builder.build_insert_value(aggregate, tag, 0, "tag")?.into_struct_value();
    aggregate = builder.build_insert_value(aggregate, payload, 1, "payload")?.into_struct_value();
    Ok(aggregate.into())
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

fn coproduct_variants(
    types: &TypeResolver<'_, '_>,
    kind: &DataKind,
) -> Result<Option<Vec<Variant>>, LlvmError> {
    let mut current = kind.clone();
    loop {
        match current {
            DataKind::Nominal(id) => match types.kind(id)?.clone() {
                KindDef::Coproduct(variants) => return Ok(Some(variants)),
                KindDef::Alias(inner, _) => current = inner,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_const<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    symbols: &SymbolCons,
    types: &mut TypeResolver<'ctx, '_>,
    functions: &HashMap<String, FunctionValue<'ctx>>,
    kind: &ConstKind,
    result_kind: &DataKind,
) -> Result<BasicValueEnum<'ctx>, LlvmError> {
    let ty = types.resolve(result_kind)?;
    match kind {
        ConstKind::Unit => Ok(context.i8_type().const_zero().into()),
        ConstKind::Bool(value) => Ok(context.bool_type().const_int((*value).into(), false).into()),
        ConstKind::Int(value) => Ok(ty.into_int_type().const_int(*value as u64, true).into()),
        ConstKind::Float(value) => Ok(ty.into_float_type().const_float(*value).into()),
        ConstKind::Bytes(_) => {
            Err(LlvmError::Unsupported("byte constants are not lowered yet".to_string()))
        }
        ConstKind::Data(_) => {
            Err(LlvmError::Unsupported("data constants are not lowered yet".to_string()))
        }
        ConstKind::Value(path) => {
            let name = path_name(symbols, path)?;
            let function = *functions
                .get(&name)
                .ok_or_else(|| LlvmError::Invalid(format!("unknown value or function {name}")))?;
            if matches!(result_kind, DataKind::Ref(RefKind::Func(_))) {
                // A first-class function pointer: expose the LLVM function.
                Ok(function.as_global_value().as_pointer_value().into())
            } else {
                // A module-level `Value` is a thunk: evaluate it now.
                let call = builder.build_call(function, &[], "value")?;
                match call.try_as_basic_value() {
                    ValueKind::Basic(value) => Ok(value),
                    ValueKind::Instruction(_) => {
                        Err(LlvmError::Build(format!("value thunk {name} did not return a value")))
                    }
                }
            }
        }
    }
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
            .map(|arg| TypedValue { value: arg.value, kind: arg.kind.clone() })
            .ok_or_else(|| LlvmError::Invalid(format!("unknown block arg {index}"))),
        ValueId::Instr(index, result) => instr_values
            .get(block)
            .and_then(|instrs| instrs.get(index))
            .and_then(|results| results.as_ref())
            .and_then(|results| results.get(result))
            .cloned()
            .ok_or_else(|| {
                LlvmError::Invalid(format!(
                    "unknown instruction result %{index}.{result} in block {block}"
                ))
            }),
    }
}

fn add_incoming<'ctx>(
    target: usize,
    args: &[ValueId],
    current_bb: inkwell::basic_block::BasicBlock<'ctx>,
    current_block: usize,
    block_args: &[Vec<BlockArg<'ctx>>],
    instr_values: &[Vec<Option<Vec<TypedValue<'ctx>>>>],
) -> Result<(), LlvmError> {
    let target_args = block_args
        .get(target)
        .ok_or_else(|| LlvmError::Invalid(format!("unknown target block {target}")))?;

    if args.len() != target_args.len() {
        return Err(LlvmError::Invalid(format!(
            "target block {target} expects {} args, got {}",
            target_args.len(),
            args.len()
        )));
    }

    for (arg, target_arg) in args.iter().zip(target_args.iter()) {
        let value = lookup_value(*arg, current_block, block_args, instr_values)?;
        let phi = target_arg.phi.ok_or_else(|| {
            LlvmError::Invalid(format!("cannot pass args to entry block {target}"))
        })?;
        phi.add_incoming(&[(&value.value, current_bb)]);
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Type resolution
// ---------------------------------------------------------------------------

struct TypeResolver<'ctx, 'a> {
    context: &'ctx Context,
    kinds: &'a [KindDef],
    cache: Vec<Option<BasicTypeEnum<'ctx>>>,
    resolving: Vec<bool>,
    target_data: TargetData,
}

impl<'ctx, 'a> TypeResolver<'ctx, 'a> {
    fn new(context: &'ctx Context, kinds: &'a [KindDef], target_data: TargetData) -> Self {
        Self {
            context,
            kinds,
            cache: vec![None; kinds.len()],
            resolving: vec![false; kinds.len()],
            target_data,
        }
    }

    fn abi_alignment(&self, ty: &BasicTypeEnum<'ctx>) -> u32 {
        self.target_data.get_abi_alignment(ty)
    }

    fn kind(&self, id: KindId) -> Result<&KindDef, LlvmError> {
        self.kinds
            .get(id)
            .ok_or_else(|| LlvmError::Invalid(format!("kind id {id} is out of range")))
    }

    fn resolve(&mut self, kind: &DataKind) -> Result<BasicTypeEnum<'ctx>, LlvmError> {
        match kind {
            DataKind::Nominal(id) => self.resolve_kind(*id),
            DataKind::Ref(_) => Ok(self.context.ptr_type(AddressSpace::default()).into()),
            DataKind::Vec(_) => Ok(self
                .context
                .struct_type(
                    &[
                        self.context.ptr_type(AddressSpace::default()).into(),
                        self.context.i64_type().into(),
                        self.context.i64_type().into(),
                    ],
                    false,
                )
                .into()),
        }
    }

    fn resolve_kind(&mut self, id: KindId) -> Result<BasicTypeEnum<'ctx>, LlvmError> {
        if let Some(ty) = self.cache.get(id).and_then(|ty| *ty) {
            return Ok(ty);
        }
        if *self
            .resolving
            .get(id)
            .ok_or_else(|| LlvmError::Invalid(format!("kind id {id} is out of range")))?
        {
            return Err(LlvmError::Invalid(format!("kind {id} is recursive by value")));
        }

        self.resolving[id] = true;
        let def = self.kind(id)?.clone();
        let result = match def {
            KindDef::Prim(prim) => match prim {
                NominalPrim::Unit => self.context.i8_type().into(),
                NominalPrim::Bool => self.context.bool_type().into(),
                NominalPrim::Int => self.context.i64_type().into(),
                NominalPrim::Float => self.context.f64_type().into(),
            },
            KindDef::Alias(kind, _) => self.resolve(&kind)?,
            KindDef::Product(fields) => {
                let mut field_types = Vec::with_capacity(fields.len());
                for (_, kind, _) in fields {
                    field_types.push(self.resolve(&kind)?);
                }
                self.context.struct_type(&field_types, false).into()
            }
            KindDef::Coproduct(variants) => {
                if variants.len() > u8::MAX as usize + 1 {
                    return Err(LlvmError::Invalid(
                        "coproduct has more than 256 variants".to_string(),
                    ));
                }
                let mut size = 0u64;
                for (_, kind, _) in &variants {
                    let ty = self.resolve(kind)?;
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
            KindDef::VTable(_) => {
                return Err(LlvmError::Unsupported("vtable types are not lowered yet".to_string()));
            }
        };
        self.resolving[id] = false;
        self.cache[id] = Some(result);
        Ok(result)
    }

    fn is_unit_kind(&self, id: KindId) -> bool {
        matches!(self.kinds.get(id), Some(KindDef::Prim(NominalPrim::Unit)))
    }
}

fn is_unit_data_kind(types: &TypeResolver<'_, '_>, kind: &DataKind) -> bool {
    matches!(kind, DataKind::Nominal(id) if types.is_unit_kind(*id))
}

// ---------------------------------------------------------------------------
// Symbol helpers
// ---------------------------------------------------------------------------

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
        ir::{Backend, NominalPrim},
        util::Lens,
    };

    #[test]
    fn emits_a_constant_function() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());

        let module = IrMod {
            ctnt: vec![(
                main,
                ModItem::Func(
                    vec![FnBlock {
                        args: vec![],
                        attrs: Lens::new(),
                        body: vec![
                            Instr {
                                kind: InstrKind::Const(ConstKind::Int(42), DataKind::Nominal(1)),
                                attrs: Lens::new(),
                            },
                            Instr {
                                kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                                attrs: Lens::new(),
                            },
                        ],
                    }],
                    1,
                    Lens::new(),
                ),
            )],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("define i64 @\"root::main\"()"));
        assert!(ir.contains("ret i64 42"));
    }

    fn coproduct_kinds(none: Symbol, some: Symbol) -> Vec<KindDef> {
        vec![
            KindDef::Prim(NominalPrim::Unit),
            KindDef::Prim(NominalPrim::Int),
            KindDef::Coproduct(vec![
                (none, DataKind::Nominal(0), Lens::new()),
                (some, DataKind::Nominal(1), Lens::new()),
            ]),
        ]
    }

    #[test]
    fn lowers_coproduct_injection_and_projection() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let none = symbols.mk("none".to_string());
        let some = symbols.mk("some".to_string());

        let block = FnBlock {
            args: vec![],
            attrs: Lens::new(),
            body: vec![
                Instr {
                    kind: InstrKind::Const(ConstKind::Int(42), DataKind::Nominal(1)),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Pure(
                        PureKind::Inj(some),
                        vec![ValueId::Instr(0, 0)],
                        vec![DataKind::Nominal(2)],
                    ),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Pure(
                        PureKind::Proj(AccessMode::Value, some),
                        vec![ValueId::Instr(1, 0)],
                        vec![DataKind::Nominal(1)],
                    ),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(2, 0))),
                    attrs: Lens::new(),
                },
            ],
        };

        let module = IrMod {
            ctnt: vec![(main, ModItem::Func(vec![block], 1, Lens::new()))],
            kinds: coproduct_kinds(none, some),
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("insertvalue"));
        assert!(ir.contains("extractvalue"));
        assert!(ir.contains("ret i64"));
    }

    #[test]
    fn lowers_coproduct_sum_elimination() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let none = symbols.mk("none".to_string());
        let some = symbols.mk("some".to_string());

        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(7), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Pure(
                            PureKind::Inj(some),
                            vec![ValueId::Instr(0, 0)],
                            vec![DataKind::Nominal(2)],
                        ),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Br(
                            BrKind::SumElim(ValueId::Instr(1, 0)),
                            vec![
                                (2, vec![], Lens::new()),
                                (1, vec![ValueId::Instr(1, 0)], Lens::new()),
                            ],
                        ),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(symbols.mk("value".to_string()), DataKind::Nominal(2), Lens::new())],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Pure(
                            PureKind::Proj(AccessMode::Value, some),
                            vec![ValueId::Arg(0)],
                            vec![DataKind::Nominal(1)],
                        ),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(0), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
        ];

        let module = IrMod {
            ctnt: vec![(main, ModItem::Func(blocks, 1, Lens::new()))],
            kinds: coproduct_kinds(none, some),
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("switch i8"));
    }

    #[test]
    fn lowers_closure_creation_and_call() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());

        let closure_kind = DataKind::Ref(RefKind::Func(FuncSpace::Closure));
        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(5), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Closure(
                            1,
                            vec![(ValueId::Instr(0, 0), Lens::new())],
                            closure_kind,
                        ),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(7), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Call {
                            func: Callee::Value(ValueId::Instr(1, 0)),
                            tail: false,
                            args: vec![(None, ValueId::Instr(2, 0), Lens::new())],
                            ret: DataKind::Nominal(1),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(3, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![
                    (symbols.mk("captured".to_string()), DataKind::Nominal(1), Lens::new()),
                    (symbols.mk("arg".to_string()), DataKind::Nominal(1), Lens::new()),
                ],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Pure(
                            PureKind::Add,
                            vec![ValueId::Arg(0), ValueId::Arg(1)],
                            vec![DataKind::Nominal(1)],
                        ),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
        ];

        let module = IrMod {
            ctnt: vec![(main, ModItem::Func(blocks, 1, Lens::new()))],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("closure.env"));
        assert!(ir.contains("closure.fn"));
        assert!(ir.contains("__closure_0_1"));
    }

    #[test]
    fn lowers_handler_region() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let eff = symbols.mk("eff".to_string());
        let x = symbols.mk("x".to_string());
        let captured = symbols.mk("captured".to_string());
        let op = symbols.mk("op".to_string());
        let k = symbols.mk("k".to_string());
        let answer = symbols.mk("answer".to_string());

        let effect_path = vec![root, eff];
        let closure_kind = DataKind::Ref(RefKind::Func(FuncSpace::Closure));
        let cont_kind = DataKind::Ref(RefKind::Opaque);
        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(10), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Closure(
                            1,
                            vec![(ValueId::Instr(0, 0), Lens::new())],
                            closure_kind,
                        ),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(5), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Handle {
                            handlers: vec![(effect_path.clone(), ValueId::Instr(1, 0))],
                            body: (2, vec![ValueId::Instr(2, 0)]),
                            cont: (3, vec![]),
                        },
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![
                    (captured, DataKind::Nominal(1), Lens::new()),
                    (op, DataKind::Nominal(1), Lens::new()),
                    (x, DataKind::Nominal(1), Lens::new()),
                    (k, cont_kind, Lens::new()),
                ],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Pure(
                            PureKind::Add,
                            vec![ValueId::Arg(0), ValueId::Arg(2)],
                            vec![DataKind::Nominal(1)],
                        ),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Resume {
                            cont: ValueId::Arg(3),
                            value: ValueId::Instr(0, 0),
                        },
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(x, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Perform {
                            effect: effect_path.clone(),
                            op: ValueId::Arg(0),
                            args: vec![(None, ValueId::Arg(0), Lens::new())],
                            ret: DataKind::Nominal(1),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Br(
                            BrKind::Uncond,
                            vec![(3, vec![ValueId::Instr(0, 0)], Lens::new())],
                        ),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(answer, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Arg(0))),
                    attrs: Lens::new(),
                }],
            },
        ];

        let module = IrMod {
            ctnt: vec![
                (
                    eff,
                    ModItem::Effect {
                        args: vec![(x, DataKind::Nominal(1), Lens::new())],
                        result: DataKind::Nominal(1),
                        attrs: Lens::new(),
                    },
                ),
                (main, ModItem::Func(blocks, 1, Lens::new())),
            ],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("irq_handle_new"));
        assert!(ir.contains("irq_handle_add"));
        assert!(ir.contains("irq_handler"));
        assert!(ir.contains("irq_save"));
        assert!(ir.contains("irq_resume"));
        assert!(ir.contains("perform.resume"));
        assert!(ir.contains("indirectbr"));
        assert!(ir.contains("blockaddress"));
        assert!(ir.contains("noreturn"));
        assert!(ir.contains("unreachable"));
        assert!(ir.contains("__closure_0_1_1"));
        assert!(!ir.contains("returns_twice"));
    }

    #[test]
    fn lowers_handler_resume_value() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let eff = symbols.mk("eff".to_string());
        let x = symbols.mk("x".to_string());
        let op = symbols.mk("op".to_string());
        let k = symbols.mk("k".to_string());
        let answer = symbols.mk("answer".to_string());

        let effect_path = vec![root, eff];
        let closure_kind = DataKind::Ref(RefKind::Func(FuncSpace::Closure));
        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(5), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr { kind: InstrKind::Closure(1, vec![], closure_kind), attrs: Lens::new() },
                    Instr {
                        kind: InstrKind::Handle {
                            handlers: vec![(effect_path.clone(), ValueId::Instr(1, 0))],
                            body: (2, vec![ValueId::Instr(0, 0)]),
                            cont: (3, vec![]),
                        },
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![
                    (op, DataKind::Nominal(1), Lens::new()),
                    (x, DataKind::Nominal(1), Lens::new()),
                    (k, DataKind::Ref(RefKind::Opaque), Lens::new()),
                ],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Resume { cont: ValueId::Arg(2), value: ValueId::Arg(1) },
                    attrs: Lens::new(),
                }],
            },
            FnBlock {
                args: vec![(x, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Perform {
                            effect: effect_path.clone(),
                            op: ValueId::Arg(0),
                            args: vec![(None, ValueId::Arg(0), Lens::new())],
                            ret: DataKind::Nominal(1),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Br(
                            BrKind::Uncond,
                            vec![(3, vec![ValueId::Instr(0, 0)], Lens::new())],
                        ),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(answer, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Arg(0))),
                    attrs: Lens::new(),
                }],
            },
        ];

        let module = IrMod {
            ctnt: vec![
                (
                    eff,
                    ModItem::Effect {
                        args: vec![(x, DataKind::Nominal(1), Lens::new())],
                        result: DataKind::Nominal(1),
                        attrs: Lens::new(),
                    },
                ),
                (main, ModItem::Func(blocks, 1, Lens::new())),
            ],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("irq_handle_add"));
        assert!(ir.contains("irq_save"));
        assert!(ir.contains("irq_resume"));
        assert!(ir.contains("malloc"));
        assert!(!ir.contains("irq_abort"));
        assert!(!ir.contains("handle.abort"));
    }

    #[test]
    fn lowers_handle_inside_closure() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let eff = symbols.mk("eff".to_string());
        let x = symbols.mk("x".to_string());
        let op = symbols.mk("op".to_string());
        let k = symbols.mk("k".to_string());
        let answer = symbols.mk("answer".to_string());

        let effect_path = vec![root, eff];
        let closure_kind = DataKind::Ref(RefKind::Func(FuncSpace::Closure));
        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Closure(1, vec![], closure_kind.clone()),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Call {
                            func: Callee::Value(ValueId::Instr(0, 0)),
                            tail: false,
                            args: vec![],
                            ret: DataKind::Nominal(1),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(1, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(10), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr { kind: InstrKind::Closure(4, vec![], closure_kind), attrs: Lens::new() },
                    Instr {
                        kind: InstrKind::Handle {
                            handlers: vec![(effect_path.clone(), ValueId::Instr(1, 0))],
                            body: (2, vec![ValueId::Instr(0, 0)]),
                            cont: (3, vec![]),
                        },
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(x, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Perform {
                            effect: effect_path.clone(),
                            op: ValueId::Arg(0),
                            args: vec![(None, ValueId::Arg(0), Lens::new())],
                            ret: DataKind::Nominal(1),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Br(
                            BrKind::Uncond,
                            vec![(3, vec![ValueId::Instr(0, 0)], Lens::new())],
                        ),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(answer, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Arg(0))),
                    attrs: Lens::new(),
                }],
            },
            FnBlock {
                args: vec![
                    (op, DataKind::Nominal(1), Lens::new()),
                    (x, DataKind::Nominal(1), Lens::new()),
                    (k, DataKind::Ref(RefKind::Opaque), Lens::new()),
                ],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Resume { cont: ValueId::Arg(2), value: ValueId::Arg(1) },
                    attrs: Lens::new(),
                }],
            },
        ];

        let module = IrMod {
            ctnt: vec![
                (
                    eff,
                    ModItem::Effect {
                        args: vec![(x, DataKind::Nominal(1), Lens::new())],
                        result: DataKind::Nominal(1),
                        attrs: Lens::new(),
                    },
                ),
                (main, ModItem::Func(blocks, 1, Lens::new())),
            ],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("irq_handle_leave"));
        assert!(ir.contains("irq_handle_add"));
        assert!(ir.contains("irq_save"));
        assert!(ir.contains("irq_resume"));
    }

    #[test]
    fn lowers_multiple_handlers() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let e1 = symbols.mk("e1".to_string());
        let e2 = symbols.mk("e2".to_string());
        let x = symbols.mk("x".to_string());
        let op = symbols.mk("op".to_string());
        let k = symbols.mk("k".to_string());
        let answer = symbols.mk("answer".to_string());

        let e1_path = vec![root, e1];
        let e2_path = vec![root, e2];
        let closure_kind = DataKind::Ref(RefKind::Func(FuncSpace::Closure));
        let cont_kind = DataKind::Ref(RefKind::Opaque);
        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(5), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Closure(1, vec![], closure_kind.clone()),
                        attrs: Lens::new(),
                    },
                    Instr { kind: InstrKind::Closure(3, vec![], closure_kind), attrs: Lens::new() },
                    Instr {
                        kind: InstrKind::Handle {
                            handlers: vec![
                                (e1_path.clone(), ValueId::Instr(1, 0)),
                                (e2_path.clone(), ValueId::Instr(2, 0)),
                            ],
                            body: (2, vec![ValueId::Instr(0, 0)]),
                            cont: (4, vec![]),
                        },
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![
                    (op, DataKind::Nominal(1), Lens::new()),
                    (x, DataKind::Nominal(1), Lens::new()),
                    (k, cont_kind.clone(), Lens::new()),
                ],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Resume { cont: ValueId::Arg(2), value: ValueId::Arg(1) },
                    attrs: Lens::new(),
                }],
            },
            FnBlock {
                args: vec![(x, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Perform {
                            effect: e2_path.clone(),
                            op: ValueId::Arg(0),
                            args: vec![(None, ValueId::Arg(0), Lens::new())],
                            ret: DataKind::Nominal(1),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Br(
                            BrKind::Uncond,
                            vec![(4, vec![ValueId::Instr(0, 0)], Lens::new())],
                        ),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![
                    (op, DataKind::Nominal(1), Lens::new()),
                    (x, DataKind::Nominal(1), Lens::new()),
                    (k, cont_kind, Lens::new()),
                ],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Resume { cont: ValueId::Arg(2), value: ValueId::Arg(1) },
                    attrs: Lens::new(),
                }],
            },
            FnBlock {
                args: vec![(answer, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Arg(0))),
                    attrs: Lens::new(),
                }],
            },
        ];

        let module = IrMod {
            ctnt: vec![
                (
                    e1,
                    ModItem::Effect {
                        args: vec![(x, DataKind::Nominal(1), Lens::new())],
                        result: DataKind::Nominal(1),
                        attrs: Lens::new(),
                    },
                ),
                (
                    e2,
                    ModItem::Effect {
                        args: vec![(x, DataKind::Nominal(1), Lens::new())],
                        result: DataKind::Nominal(1),
                        attrs: Lens::new(),
                    },
                ),
                (main, ModItem::Func(blocks, 1, Lens::new())),
            ],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert_eq!(ir.matches("call void @irq_handle_add").count(), 2);
        assert!(ir.contains("irq_handler(i64 1)"));
    }

    #[test]
    fn lowers_module_value_thunk_and_function_pointer() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let value = symbols.mk("value".to_string());
        let func = symbols.mk("func".to_string());

        let value_block = FnBlock {
            args: vec![],
            attrs: Lens::new(),
            body: vec![
                Instr {
                    kind: InstrKind::Const(ConstKind::Int(7), DataKind::Nominal(1)),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                    attrs: Lens::new(),
                },
            ],
        };
        let func_block = FnBlock {
            args: vec![],
            attrs: Lens::new(),
            body: vec![
                Instr {
                    kind: InstrKind::Const(ConstKind::Int(42), DataKind::Nominal(1)),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                    attrs: Lens::new(),
                },
            ],
        };
        let main_block = FnBlock {
            args: vec![],
            attrs: Lens::new(),
            body: vec![
                Instr {
                    kind: InstrKind::Const(
                        ConstKind::Value(vec![root, func]),
                        DataKind::Ref(RefKind::Func(FuncSpace::Module)),
                    ),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Call {
                        func: Callee::Value(ValueId::Instr(0, 0)),
                        tail: false,
                        args: vec![],
                        ret: DataKind::Nominal(1),
                    },
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Const(
                        ConstKind::Value(vec![root, value]),
                        DataKind::Nominal(1),
                    ),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Pure(
                        PureKind::Add,
                        vec![ValueId::Instr(1, 0), ValueId::Instr(2, 0)],
                        vec![DataKind::Nominal(1)],
                    ),
                    attrs: Lens::new(),
                },
                Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(3, 0))),
                    attrs: Lens::new(),
                },
            ],
        };

        let module = IrMod {
            ctnt: vec![
                (value, ModItem::Value(vec![value_block], 1, Lens::new())),
                (func, ModItem::Func(vec![func_block], 1, Lens::new())),
                (main, ModItem::Func(vec![main_block], 1, Lens::new())),
            ],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("call i64 @\"root::value\""));
        assert!(ir.contains("call i64 @\"root::func\""));
    }

    #[test]
    fn infers_branching_return_kind() {
        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Br(
                        BrKind::Uncond,
                        vec![(1, vec![], Lens::new()), (2, vec![], Lens::new())],
                    ),
                    attrs: Lens::new(),
                }],
            },
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(1), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(2), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
        ];
        assert_eq!(outlined_ret_kind(&blocks, 0).unwrap(), Some(DataKind::Nominal(1)));
    }

    #[test]
    fn lowers_branching_closure() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let x = symbols.mk("x".to_string());

        let closure_kind = DataKind::Ref(RefKind::Func(FuncSpace::Closure));
        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr { kind: InstrKind::Closure(1, vec![], closure_kind), attrs: Lens::new() },
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(7), DataKind::Nominal(2)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Call {
                            func: Callee::Value(ValueId::Instr(0, 0)),
                            tail: false,
                            args: vec![(None, ValueId::Instr(1, 0), Lens::new())],
                            ret: DataKind::Nominal(2),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(2, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(x, DataKind::Nominal(2), Lens::new())],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Bool(true), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Br(
                            BrKind::Boolean(ValueId::Instr(0, 0)),
                            vec![(2, vec![], Lens::new()), (3, vec![], Lens::new())],
                        ),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(10), DataKind::Nominal(2)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(20), DataKind::Nominal(2)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(0, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
        ];

        let module = IrMod {
            ctnt: vec![(main, ModItem::Func(blocks, 2, Lens::new()))],
            kinds: vec![
                KindDef::Prim(NominalPrim::Unit),
                KindDef::Prim(NominalPrim::Bool),
                KindDef::Prim(NominalPrim::Int),
            ],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("__closure_0_0_1"));
        assert!(ir.contains("br i1"));
        assert!(ir.contains("ret i64 10"));
        assert!(ir.contains("ret i64 20"));
    }

    #[test]
    fn lowers_local_block_call() {
        let mut symbols = SymbolCons::new();
        let root = symbols.mk("root".to_string());
        let main = symbols.mk("main".to_string());
        let x = symbols.mk("x".to_string());

        let blocks = vec![
            FnBlock {
                args: vec![],
                attrs: Lens::new(),
                body: vec![
                    Instr {
                        kind: InstrKind::Const(ConstKind::Int(3), DataKind::Nominal(1)),
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Call {
                            func: Callee::Local(1),
                            tail: false,
                            args: vec![(None, ValueId::Instr(0, 0), Lens::new())],
                            ret: DataKind::Nominal(1),
                        },
                        attrs: Lens::new(),
                    },
                    Instr {
                        kind: InstrKind::Term(TermKind::Ret(ValueId::Instr(1, 0))),
                        attrs: Lens::new(),
                    },
                ],
            },
            FnBlock {
                args: vec![(x, DataKind::Nominal(1), Lens::new())],
                attrs: Lens::new(),
                body: vec![Instr {
                    kind: InstrKind::Term(TermKind::Ret(ValueId::Arg(0))),
                    attrs: Lens::new(),
                }],
            },
        ];

        let module = IrMod {
            ctnt: vec![(main, ModItem::Func(blocks, 1, Lens::new()))],
            kinds: vec![KindDef::Prim(NominalPrim::Unit), KindDef::Prim(NominalPrim::Int)],
        };

        let mut backend = LlvmBackend::new(symbols);
        backend.mk_mod(vec![root], module).unwrap();
        let ir = backend.emit_ir().unwrap();
        assert!(ir.contains("__local_0_1"));
        assert!(ir.contains("call i64 @\"root::main::__local_0_1\""));
    }
}
