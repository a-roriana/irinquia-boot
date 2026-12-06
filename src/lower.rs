//! A minimal, hardcoded `parse::Ast -> ir::IrMod` lowerer for the bootstrap.
//!
//! Per [`docs/boot.md`](../docs/boot.md) this is **not** an elaborator: there is
//! no `TermElab`, no metavariable worklist, no row/Rémy unification and no
//! substructural checking.  Every surface form is hardcoded in one `match` arm,
//! and annotation-only information (`#:forall`, `Region`, `Modal`, `#:row`,
//! `#:where`, `&*`, `end-reg`, `#:abi`, `#:pub`, ...) is erased.  What survives
//! is just enough type information to pick a [`DataKind`] for every value, so
//! the backend can compute layouts, projections and signatures.
//!
//! Implemented subset:
//!
//! * literals (including strings, which become global C strings), top-level
//!   `define` values and `define` functions,
//! * `lambda` (with capture analysis), application, arithmetic/comparison, and
//!   the hardcoded host primitives from [`BUILTINS`],
//! * `if` / `when` / `unless` / `cond` / `and` / `or` / `begin`,
//! * `let` (including destructuring patterns), named `let` and `letrec`,
//! * `define-type` (product / coproduct, multi-field variant payloads) and
//!   `#:forall` generic types with on-demand monomorphization,
//! * construction, `.` projection, `elim`, references (`(.& ...)`, `get`,
//!   `set!` including product place paths, `replace`),
//! * `->` / `doto` sugar, `#:kw` arguments with declared defaults,
//! * `extern #:abi C`, which calls a raw C symbol,
//! * signatures: nullable `#:effect` items, protocol automata (`primal` /
//!   `dual` states, `#:ret`, `#:fin`, `#:drop`), algebras with `(node ...)`
//!   handlers, `with-alg` / `with-alg*`, `call/alg` (single step and
//!   `#:start` state machines), `continue` / `branch`,
//! * `#:forall` functions, monomorphized per concrete argument types,
//! * flat multi-file `import` (resolved by [`crate::driver`]).
//!
//! # Effect semantics
//!
//! `with-alg` pushes an escape frame and installs its handler closures in the C
//! runtime's handler stack, so a perform reaches them from any function or
//! closure.  A handler either
//!
//! * *resumes* — `(continue k v)` for a two-state effect, or
//!   `(continue k <state> v)` / `(continue k #:resume v)` /
//!   `(continue k #:fin v)` for a protocol action — which returns to the perform
//!   site, or
//! * *returns a value*, which for a two-state `#:effect` leaves the enclosing
//!   `with-alg` with that value (the `fail`/`#:fin` early-exit path).  The
//!   compiler boxes the value, so this works from arbitrarily deep calls.
//!
//! For protocol actions a plain return follows the action's declared target:
//! `#:ret T` answers in place, `#:fin` finishes the protocol,
//! `#:drop` cancels it, and a state name moves the primal side there.  A primal
//! node is entered by the `#:start` dispatch loop and hands control back with
//! `(continue k <state> v)`; a plain value ends the protocol with that value.
//! Dual actions that the *algebra* invokes are declarative only.
//!
//! # Bootstrap simplifications worth remembering
//!
//! * `(.& x)` / `(.&! x)` on a non-reference allocates a fresh slot holding a
//!   copy of `x` (the IR has no address-of), so mutations through that borrow do
//!   not alias the original local binding.
//! * `set!` on a plain local rebinds the local instead of storing through a
//!   place, since plain locals are SSA values.
//! * A `named let` keeps its parameters in heap boxes, so a recursive call never
//!   has to forward argument values across the blocks introduced by nested
//!   expressions.
//! * Integer and pointer types are interchangeable where an annotation demands
//!   one and the value has the other (a vector slot holds either).
//! * An unannotated `with-alg` yields an opaque box; annotate the expression
//!   (`(: expr T)`) when the result is used.
//! * Monomorphization picks the instantiation from the annotation in context,
//!   then from the literal arguments, and finally from the single existing
//!   instance of that generic type; when all else fails, annotate.
//!
//! Deliberately *not* implemented yet (they report [`LowerError`]): `ref:proj` /
//! `ref:dyn`, `lease`/`transit!`, internal function `define`s in blocks, and
//! module visibility (`#:pub` / `#:opaque` are erased).  Effect handlers are
//! single-shot.
//!
//! The lowerer owns the single [`DataKindCons`] interning pool and hands it over
//! in [`LoweredProgram::kinds`]; the same pool must be given to
//! [`crate::llvm::LlvmBackend::new`].

use std::collections::HashMap;

use crate::{
    ir::{
        AccessMode, BlockArg as IrBlockArg, BlockId, BrKind, BranchTarget, CallArg, Callee,
        CaptureArg, CastKind, ConstKind, DataKind, DataKindCons, DataSpace, FieldDef, FnBlock,
        FuncDef, FuncSpace, Instr, InstrKind, IrMod, KindDef, ModItem, NamedItem, NamedKind,
        NominalPrim, PureKind, RefKind, RegionTree, TargetDest, Terminator, ValueId, ValuePath,
    },
    parse::{Ast, Elem, Lit, Span},
    util::{ConsVal, Lens, Symbol, SymbolCons},
};

#[derive(Debug, Clone, PartialEq)]
pub struct LowerError {
    pub message: String,
    pub span: Option<Span>,
}

impl LowerError {
    fn at(ast: &Ast, message: impl Into<String>) -> Self {
        Self { message: message.into(), span: Some(ast.span) }
    }

    fn bare(message: impl Into<String>) -> Self {
        Self { message: message.into(), span: None }
    }
}

impl std::fmt::Display for LowerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.span {
            Some(span) => {
                write!(f, "{}:{}: {}", span.start_pos.line, span.start_pos.col, self.message)
            }
            None => write!(f, "{}", self.message),
        }
    }
}

impl std::error::Error for LowerError {}

pub type LowerResult<T> = Result<T, LowerError>;

/// The lowered module plus the interning pool that owns its `DataKind`s.
pub struct LoweredProgram {
    pub module: IrMod,
    pub kinds: DataKindCons,
}

/// Erased, layout-only type information.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Unit,
    Bool,
    Int,
    Float,
    /// A nominal `define-type` (product or coproduct).
    Nominal(ValuePath),
    /// `(Ref ...)` / a borrow: a pointer to the inner type.
    Ref(Box<Ty>),
    /// A first-class function / closure value.
    Fn(FuncSpace),
    /// Untyped pointer-ish values (`RawPtr`, `String`, `Char`, ...).
    Opaque,
    /// A `#:forall` type parameter that has not been instantiated.
    Param(Symbol),
    /// Missing annotation: usable as a value, but using it where a layout is
    /// needed reports an error.
    Unknown,
}

impl Ty {
    /// The last path segment of a nominal type.
    fn nominal_symbol(&self) -> Symbol {
        match self {
            Ty::Nominal(path) => path.last().copied().unwrap_or_else(|| path[0]),
            _ => panic!("not nominal"),
        }
    }

    fn is_unknown(&self) -> bool {
        matches!(self, Ty::Unknown)
    }

    /// Layout-level compatibility for annotations: a global function value
    /// (`FuncSpace::Module`) satisfies any `(fn ...)` annotation (and vice
    /// versa) — the distinction only matters for closure conversion, which
    /// happens after this check.
    fn fits(&self, expected: &Ty) -> bool {
        self == expected || (matches!(self, Ty::Fn(_)) && matches!(expected, Ty::Fn(_)))
    }

    fn describe(&self) -> String {
        match self {
            Ty::Unit => "Unit".to_string(),
            Ty::Bool => "Bool".to_string(),
            Ty::Int => "Int".to_string(),
            Ty::Float => "Float".to_string(),
            Ty::Nominal(path) => format!("nominal {:?}", path),
            Ty::Ref(inner) => format!("(Ref {})", inner.describe()),
            Ty::Fn(_) => "(fn ...)".to_string(),
            Ty::Opaque => "opaque".to_string(),
            Ty::Param(symbol) => format!("T#{symbol:?}"),
            Ty::Unknown => "?".to_string(),
        }
    }
}

#[derive(Clone)]
struct VariantInfo {
    name: Symbol,
    /// Declared payload fields (named, or synthetic for tuple variants).
    fields: Vec<(Symbol, Ty)>,
    /// The `Inj` payload type: `None` for no fields, the field type for one
    /// field, and a synthetic product type for several fields.
    payload: Option<Ty>,
}

/// Where a protocol edge lands.
#[derive(Clone, PartialEq)]
enum Target {
    /// A state of the opposite polarity.
    State(usize),
    /// Ends the protocol; the action's value becomes the `call/alg` result.
    Fin,
    /// Returns to the caller in place (`#:ret T`).
    Ret(Ty),
    /// `#:drop`: cancels the paused work and finishes with `Unit`.
    Drop,
}

/// An unresolved protocol edge (state names are resolved after the whole
/// signature has been read).
#[derive(Clone)]
enum TargetSlot {
    Named(Symbol),
    Fin,
    Ret(Ty),
    Drop,
}

/// Protocol state while lowering a primal node body.
#[derive(Clone)]
struct DispatchCtx {
    sig: Symbol,
    /// The dispatch block every `(continue k state payload)` jumps to.
    block: BlockId,
    state_var: VarId,
    payload_var: VarId,
    /// Primal state of the node being lowered.
    node: usize,
}

/// Signature/state while lowering a dual action clause.
#[derive(Clone)]
#[allow(dead_code)]
struct DualCtx {
    state: usize,
    target: Target,
}

/// How a lowered closure ends.
#[derive(Clone)]
enum Finish {
    /// Return the body's value (`lambda`).
    Return,
    /// Box the body's value and return the pointer: a `with-alg` handler that
    /// leaves the scope instead of resuming.
    Escape,
    /// Send the body's value back to the protocol as a `{ state, payload }` cell.
    Resume { k: Symbol, target: Target },
}

/// `#:fin` marker for a protocol dispatch (distinct from every real state).
const PROTOCOL_FIN: i64 = i64::MIN;
/// "resume in place" marker (`#:ret`, `#:resume`).
const PROTOCOL_SAME: i64 = -1;

#[derive(Clone)]
struct ActionInfo {
    name: Symbol,
    params: Vec<(Symbol, Ty)>,
    ret: Ty,
    target: Target,
}

#[derive(Clone)]
#[allow(dead_code)]
struct StateInfo {
    name: Symbol,
    dual: bool,
    /// `#:no-drop`: the state must be left explicitly.
    no_drop: bool,
    actions: Vec<ActionInfo>,
}

/// A signature declaration: passive methods, single-shot effects, and protocol
/// automata (`primal` / `dual` state nodes).
#[derive(Clone)]
struct SigInfo {
    /// `(op params... ret)` for every `#:effect` item.
    effects: Vec<(Symbol, Vec<(Symbol, Ty)>, Ty)>,
    /// `(method params... ret)` for every passive method item.
    methods: Vec<(Symbol, Vec<(Symbol, Ty)>, Ty)>,
    states: Vec<StateInfo>,
    /// Primal state name -> index into `states`.
    primal_index: HashMap<Symbol, usize>,
    /// Dual state name -> index into `states`.
    dual_index: HashMap<Symbol, usize>,
}

impl SigInfo {
    fn state(&self, index: usize) -> Option<&StateInfo> {
        self.states.get(index)
    }

    /// The primal action `name` of primal state `state`.
    fn primal_action(&self, state: usize, name: Symbol) -> Option<&ActionInfo> {
        self.state(state)?.actions.iter().find(|action| action.name == name)
    }

    /// The primal action named `name` whose edge targets dual state `state`
    /// (i.e. what a `(node state ...)` handler clause must implement).
    fn handler_action(&self, state: usize, name: Symbol) -> Option<&ActionInfo> {
        self.states
            .iter()
            .filter(|info| !info.dual)
            .flat_map(|info| info.actions.iter())
            .find(|action| action.name == name && action.target == Target::State(state))
    }
}

/// A dual-node clause: `((action params...) [#:cont k]) body...`.
#[derive(Clone)]
struct HandlerClause {
    action: Symbol,
    params: Vec<(Symbol, Ty)>,
    cont: Option<Symbol>,
    body: Vec<Ast>,
}

/// One `(node (state params...) clause...)` handler of an algebra.
#[derive(Clone)]
struct NodeHandler {
    state: Symbol,
    clauses: Vec<HandlerClause>,
}

/// A `#:forall` type definition template: field types are kept as source ASTs
/// so that an instantiation can substitute them.
#[derive(Clone)]
struct GenericType {
    params: Vec<Symbol>,
    /// `None` for a single-constructor (product) type.
    variants: Option<Vec<(Symbol, Vec<(Symbol, Ast)>)>>,
    /// Product fields (when `variants` is `None`).
    fields: Vec<(Symbol, Ast)>,
}

/// A `#:forall` function template.
#[derive(Clone)]
struct GenericFn {
    tparams: Vec<Symbol>,
    params: Vec<(Symbol, Ast, Option<Ast>)>,
    ret: Option<Ast>,
    body: Vec<Ast>,
}

/// An algebra: the handler bodies for one signature.
#[derive(Clone)]
struct AlgInfo {
    sig: Symbol,
    /// The instance this algebra implements, used to make its lowered passive
    /// methods unique per instance (`HashMap:lookup` vs `IntHashMap:lookup`).
    /// Derived from the first type argument of the `(Sig Ty*)` head; a bare
    /// `(Sig)` head falls back to the signature name.
    inst: Symbol,
    /// `(op, params, continuation name, body)` for 2-state `#:effect` items.
    effects: Vec<(Symbol, Vec<(Symbol, Ty)>, Symbol, Vec<Ast>)>,
    /// `(method, params, body)`.
    methods: Vec<(Symbol, Vec<(Symbol, Ty)>, Vec<Ast>)>,
    /// Protocol node handlers.
    nodes: Vec<NodeHandler>,
}

#[derive(Clone)]
struct TypeInfo {
    path: ValuePath,
    /// Set for single-constructor (product) types.
    fields: Option<Vec<(Symbol, Ty)>>,
    /// Set for coproducts.
    variants: Option<Vec<VariantInfo>>,
}

#[derive(Clone)]
struct FnSig {
    params: Vec<Ty>,
    ret: Ty,
}

/// A function-level variable.  Every variable gets a stable id; the SSA value
/// that currently holds it is block local and tracked in `values`.
type VarId = usize;

#[derive(Clone)]
enum Binding {
    Var(VarId),
    /// A local join block (`named let` / `letrec`) with its parameter count.
    Join {
        block: BlockId,
        params: usize,
    },
    /// A `named let` loop: the jump target plus the heap boxes that carry its
    /// parameters.
    Loop {
        block: BlockId,
        boxes: Vec<(VarId, Ty)>,
    },
}

#[derive(Clone)]
struct Val {
    id: ValueId,
    ty: Ty,
}

/// Saved state of the enclosing function while a nested body is lowered.
struct FunctionState {
    blocks: Vec<FnBlock>,
    current: BlockId,
    terminated: bool,
    scopes: Vec<Vec<(Symbol, Binding)>>,
    frame: Vec<Ty>,
    slots: HashMap<VarId, ValueId>,
    block_sigs: HashMap<BlockId, Vec<VarId>>,
}

/// Control flow of an expression: either it produced a value, or it already
/// transferred control (a join-block jump or a non-returning form).
enum Flow {
    Value(Val),
    Jump,
}

// ---------------------------------------------------------------------------
// Host primitives (C ABI runtime in `runtime/irq_runtime.c`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq)]
enum Prim {
    Int,
    Str,
    Bool,
    Any,
    Unit,
}

/// One hardcoded host primitive: source name, C symbol, parameters, result.
struct Builtin {
    source: &'static str,
    symbol: &'static str,
    params: &'static [Prim],
    ret: Prim,
}

const BUILTINS: &[Builtin] = &[
    Builtin { source: "print", symbol: "irq_print_str", params: &[Prim::Str], ret: Prim::Unit },
    Builtin { source: "println", symbol: "irq_println", params: &[Prim::Str], ret: Prim::Unit },
    Builtin { source: "print-int", symbol: "irq_print_int", params: &[Prim::Int], ret: Prim::Unit },
    Builtin {
        source: "print-bool",
        symbol: "irq_print_bool",
        params: &[Prim::Bool],
        ret: Prim::Unit,
    },
    Builtin { source: "print-newline", symbol: "irq_print_newline", params: &[], ret: Prim::Unit },
    Builtin { source: "eprint", symbol: "irq_eprint_str", params: &[Prim::Str], ret: Prim::Unit },
    Builtin {
        source: "eprint-int",
        symbol: "irq_eprint_int",
        params: &[Prim::Int],
        ret: Prim::Unit,
    },
    Builtin { source: "flush", symbol: "irq_flush", params: &[], ret: Prim::Unit },
    Builtin { source: "argc", symbol: "irq_argc", params: &[], ret: Prim::Int },
    Builtin { source: "argv", symbol: "irq_argv", params: &[Prim::Int], ret: Prim::Str },
    Builtin { source: "read-file", symbol: "irq_read_file", params: &[Prim::Str], ret: Prim::Str },
    Builtin {
        source: "write-file",
        symbol: "irq_write_file",
        params: &[Prim::Str, Prim::Str],
        ret: Prim::Bool,
    },
    Builtin {
        source: "str-concat",
        symbol: "irq_str_concat",
        params: &[Prim::Str, Prim::Str],
        ret: Prim::Str,
    },
    Builtin {
        source: "str=",
        symbol: "irq_str_eq",
        params: &[Prim::Str, Prim::Str],
        ret: Prim::Bool,
    },
    Builtin { source: "str-len", symbol: "irq_str_len", params: &[Prim::Str], ret: Prim::Int },
    Builtin {
        source: "str-at",
        symbol: "irq_str_at",
        params: &[Prim::Str, Prim::Int],
        ret: Prim::Int,
    },
    Builtin {
        source: "str-sub",
        symbol: "irq_str_sub",
        params: &[Prim::Str, Prim::Int, Prim::Int],
        ret: Prim::Str,
    },
    Builtin {
        source: "str-find",
        symbol: "irq_str_find",
        params: &[Prim::Str, Prim::Str],
        ret: Prim::Int,
    },
    Builtin {
        source: "str-has?",
        symbol: "irq_str_has",
        params: &[Prim::Str, Prim::Str],
        ret: Prim::Bool,
    },
    Builtin { source: "int->str", symbol: "irq_int_to_str", params: &[Prim::Int], ret: Prim::Str },
    Builtin {
        source: "char->str",
        symbol: "irq_char_to_str",
        params: &[Prim::Int],
        ret: Prim::Str,
    },
    Builtin { source: "vec-new", symbol: "irq_vec_new", params: &[], ret: Prim::Any },
    Builtin {
        source: "vec-push!",
        symbol: "irq_vec_push",
        params: &[Prim::Any, Prim::Int],
        ret: Prim::Unit,
    },
    Builtin { source: "vec-len", symbol: "irq_vec_len", params: &[Prim::Any], ret: Prim::Int },
    Builtin {
        source: "vec-at",
        symbol: "irq_vec_at",
        params: &[Prim::Any, Prim::Int],
        ret: Prim::Int,
    },
    Builtin {
        source: "vec-set!",
        symbol: "irq_vec_set",
        params: &[Prim::Any, Prim::Int, Prim::Int],
        ret: Prim::Unit,
    },
    Builtin { source: "vec-free!", symbol: "irq_vec_free", params: &[Prim::Any], ret: Prim::Unit },
    Builtin { source: "exit", symbol: "irq_exit", params: &[Prim::Int], ret: Prim::Unit },
    Builtin { source: "abort", symbol: "irq_abort", params: &[Prim::Str], ret: Prim::Unit },
];

fn builtin(name: &str) -> Option<&'static Builtin> {
    BUILTINS.iter().find(|builtin| builtin.source == name)
}

fn prim_ty(prim: Prim) -> Ty {
    match prim {
        Prim::Int => Ty::Int,
        Prim::Str | Prim::Any => Ty::Opaque,
        Prim::Bool => Ty::Bool,
        Prim::Unit => Ty::Unit,
    }
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Lower a whole program into one `IrMod`.
///
/// `root` is the absolute path prefix of this module (used for `NamedKind`
/// paths and for module-level value/function references).
pub fn lower_program(
    symbols: &mut SymbolCons,
    root: &[Symbol],
    forms: &[Ast],
) -> LowerResult<LoweredProgram> {
    let mut lowerer = Lowerer::new(symbols, root.to_vec());
    lowerer.run(forms)?;
    lowerer.finish()
}

// ---------------------------------------------------------------------------
// `(project ...)` desugaring (the build DSL)
// ---------------------------------------------------------------------------
//
// A `(project "name" [#:version "v"] clause...)` form expands — before any
// collection — into the two defines of the build DSL:
//
//   (define #:pub #:row ((Build)) [(build) Unit] (let (...) ... (Unit)))
//   (define [(main) Int] (build:run-cli build))
//
// The `let` bindings are the target clauses in declaration order (a leading
// `graph` binding emits the project header through `build-graph`); `step` /
// `do` clauses become thunked calls in the `let` body, so `--plan` evaluates
// none of their expressions.  Diagnostics point at the exact clause, id or
// keyword that caused them.

/// The clause heads a `(project ...)` accepts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ProjectClause {
    Dep,
    CObj,
    Lib,
    Exe,
    Step,
    Do,
}

impl ProjectClause {
    fn from_head(head: &str) -> Option<Self> {
        match head {
            "dep" => Some(Self::Dep),
            "c-obj" => Some(Self::CObj),
            "lib" => Some(Self::Lib),
            "exe" => Some(Self::Exe),
            "step" => Some(Self::Step),
            "do" => Some(Self::Do),
            _ => None,
        }
    }

    fn head(self) -> &'static str {
        match self {
            Self::Dep => "dep",
            Self::CObj => "c-obj",
            Self::Lib => "lib",
            Self::Exe => "exe",
            Self::Step => "step",
            Self::Do => "do",
        }
    }

    /// The `(build-* ...)` call a target clause lowers to; `None` for the
    /// thunked `step` / `do` clauses, whose calls sit in the `let` body.
    fn builder(self) -> Option<&'static str> {
        match self {
            Self::Dep => Some("build-dep"),
            Self::CObj => Some("build-c-obj"),
            Self::Lib => Some("build-lib"),
            Self::Exe => Some("build-exe"),
            Self::Step | Self::Do => None,
        }
    }
}

/// A fresh node carrying `span`.
fn project_node(elem: Elem, span: Span) -> Ast {
    Ast { span, quoted: false, elem }
}

fn project_ident(symbols: &mut SymbolCons, span: Span, name: &str) -> Ast {
    project_node(Elem::Ident(symbols.mk(name.to_string())), span)
}

fn project_str(span: Span, text: &str) -> Ast {
    project_node(Elem::Lit(Lit::Str(text.to_string())), span)
}

fn project_list(span: Span, items: Vec<Ast>) -> Ast {
    project_node(Elem::List(items), span)
}

/// The parameter list of a `define` / `letrec` / algebra-method target, and
/// its inline return type when the target writes one.
///
/// `(f params...)` and `[(f params...) Ret]` are distinguished purely by
/// whether the target's first child is itself a list — never by whether the
/// delimiters were `(...)` or `[...]`.
fn fn_header(target: &Ast) -> Option<(&[Ast], Option<&Ast>)> {
    let items = target.as_list()?;
    match items.first() {
        Some(first) if first.is_list() => Some((first.as_list()?, items.get(1))),
        _ => Some((items, None)),
    }
}

/// The text of a form's head symbol, if it is a list with an ident head.
fn project_head(symbols: &SymbolCons, form: &Ast) -> Option<String> {
    let head = form.as_list()?.first()?.as_ident()?;
    symbols.proj_cloned(head)
}

/// `(str-concat a (str-concat " " b))` over `parts`; `""` when empty.
fn project_join(symbols: &mut SymbolCons, span: Span, parts: Vec<Ast>) -> Ast {
    let mut parts = parts.into_iter().rev();
    let Some(mut joined) = parts.next() else {
        return project_str(span, "");
    };
    for part in parts {
        let space = project_list(
            span,
            vec![project_ident(symbols, span, "str-concat"), project_str(span, " "), joined],
        );
        joined = project_list(span, vec![project_ident(symbols, span, "str-concat"), part, space]);
    }
    joined
}

/// `(lambda () e1 ... en (Unit))` — a deferred `step` / `do` body.
fn project_thunk(symbols: &mut SymbolCons, span: Span, exprs: Vec<Ast>) -> Ast {
    let mut body = exprs;
    body.push(project_list(span, vec![project_ident(symbols, span, "Unit")]));
    let mut items = vec![project_ident(symbols, span, "lambda"), project_list(span, Vec::new())];
    items.extend(body);
    project_list(span, items)
}

/// A `#:deps` / `#:objects` list: every entry must be the id of an earlier
/// target clause of an accepted role, projected through its std helper and
/// joined with single spaces.
fn project_refs(
    value: &Ast,
    clause: &Ast,
    head: &str,
    keyword: &str,
    accepted: &[&'static str],
    symbols: &mut SymbolCons,
    declared: &[(String, &'static str)],
) -> Result<Ast, LowerError> {
    let Some(entries) = value.as_list() else {
        return Err(LowerError::at(
            value,
            format!("`{head}` `#:{keyword}` expects a list like (id ...)"),
        ));
    };
    let span = clause.span;
    let mut parts = Vec::with_capacity(entries.len());
    for entry in entries {
        let Some(symbol) = entry.as_ident() else {
            return Err(LowerError::at(
                entry,
                format!("`{head}` `#:{keyword}` entries must be target ids"),
            ));
        };
        let text = symbols.proj_cloned(symbol).unwrap_or_default();
        let Some((_, role)) = declared.iter().find(|(id, _)| *id == text) else {
            return Err(LowerError::at(
                entry,
                format!("`{head}` references unknown target `{text}`"),
            ));
        };
        if !accepted.contains(role) {
            return Err(LowerError::at(
                entry,
                format!("`{head}` `#:{keyword}` cannot use a `{role}` target here"),
            ));
        }
        let helper = match *role {
            "dep" => "build:dep-flag",
            "lib" => "build:lib-flag",
            "c-obj" => "build:obj-path",
            _ => unreachable!(),
        };
        parts.push(project_list(
            span,
            vec![
                project_ident(symbols, span, helper),
                project_node(Elem::Ident(symbol), entry.span),
            ],
        ));
    }
    Ok(project_join(symbols, span, parts))
}

/// One `(dep|c-obj|lib|exe ...)` clause -> its `let` binding and its id.
fn project_target_binding(
    clause: &Ast,
    kind: ProjectClause,
    symbols: &mut SymbolCons,
    declared: &[(String, &'static str)],
) -> Result<(Ast, String), LowerError> {
    let raw = clause.as_list().unwrap_or(&[]);
    let items: Vec<&Ast> = raw.iter().collect();
    let head = kind.head();
    let id_ast = items
        .get(1)
        .copied()
        .ok_or_else(|| LowerError::at(clause, format!("`{head}` expects a target id")))?;
    let id_symbol = id_ast
        .as_ident()
        .filter(|symbol| symbols.proj_cloned(*symbol).is_some_and(|text| !text.starts_with("#:")));
    let Some(id_symbol) = id_symbol else {
        return Err(LowerError::at(id_ast, format!("`{head}` expects a target id")));
    };
    let id_text = symbols.proj_cloned(id_symbol).unwrap_or_default();

    // Keyword arguments: each clause accepts its own set, once each.
    let mut seen: Vec<String> = Vec::new();
    let mut path: Option<Ast> = None;
    let mut src: Option<Ast> = None;
    let mut cflags: Option<Ast> = None;
    let mut root: Option<Ast> = None;
    let mut module_root: Option<Ast> = None;
    let mut deps: Option<Ast> = None;
    let mut objects: Option<Ast> = None;
    let mut link_flags: Option<Ast> = None;
    let mut index = 2;
    while index < items.len() {
        let item = items[index];
        let keyword = item
            .as_ident()
            .and_then(|symbol| symbols.proj_cloned(symbol))
            .and_then(|text| text.strip_prefix("#:").map(str::to_string));
        let Some(keyword) = keyword else {
            return Err(LowerError::at(item, format!("`{head}` takes `#:keyword` arguments")));
        };
        if seen.iter().any(|prior| *prior == keyword) {
            return Err(LowerError::at(item, format!("duplicate `#:{keyword}` in `{head}`")));
        }
        let Some(value) = items.get(index + 1).copied() else {
            return Err(LowerError::at(item, format!("`#:{keyword}` needs a value")));
        };
        let accepted = match (kind, keyword.as_str()) {
            (ProjectClause::Dep, "path") => {
                path = Some(value.clone());
                true
            }
            (ProjectClause::CObj, "src") => {
                src = Some(value.clone());
                true
            }
            (ProjectClause::CObj, "cflags") => {
                cflags = Some(value.clone());
                true
            }
            (ProjectClause::Lib, "root") => {
                root = Some(value.clone());
                true
            }
            (ProjectClause::Lib, "module-root") => {
                module_root = Some(value.clone());
                true
            }
            (ProjectClause::Lib, "deps") => {
                deps = Some(value.clone());
                true
            }
            (ProjectClause::Exe, "root") => {
                root = Some(value.clone());
                true
            }
            (ProjectClause::Exe, "module-root") => {
                module_root = Some(value.clone());
                true
            }
            (ProjectClause::Exe, "deps") => {
                deps = Some(value.clone());
                true
            }
            (ProjectClause::Exe, "objects") => {
                objects = Some(value.clone());
                true
            }
            (ProjectClause::Exe, "link-flags") => {
                link_flags = Some(value.clone());
                true
            }
            _ => false,
        };
        if !accepted {
            return Err(LowerError::at(item, format!("`{head}` does not accept `#:{keyword}`")));
        }
        seen.push(keyword);
        index += 2;
    }

    let span = clause.span;
    let id_literal = project_str(id_ast.span, &id_text);
    let mut args = vec![
        project_ident(symbols, span, kind.builder().expect("target clause")),
        id_literal.clone(),
    ];
    match kind {
        ProjectClause::Dep => {
            let path = path.ok_or_else(|| LowerError::at(clause, "`dep` requires `#:path`"))?;
            args.push(path);
        }
        ProjectClause::CObj => {
            let src = src.ok_or_else(|| LowerError::at(clause, "`c-obj` requires `#:src`"))?;
            args.push(src);
            args.push(cflags.unwrap_or_else(|| project_str(span, "")));
        }
        ProjectClause::Lib => {
            args.push(root.unwrap_or_else(|| project_str(span, "")));
            args.push(module_root.unwrap_or_else(|| id_literal.clone()));
        }
        ProjectClause::Exe => {
            let root = root.ok_or_else(|| LowerError::at(clause, "`exe` requires `#:root`"))?;
            args.push(root);
            args.push(module_root.unwrap_or_else(|| project_str(span, "")));
        }
        ProjectClause::Step | ProjectClause::Do => unreachable!("no binding"),
    }
    // `#:deps` / `#:objects` were stored raw; expand them into joined
    // projection calls once every earlier id is known.  `(lib ...)` carries
    // only `#:deps`; `(exe ...)` also carries `#:objects` and link flags.
    match kind {
        ProjectClause::Lib => {
            let joined = match deps {
                Some(value) => {
                    project_refs(&value, clause, head, "deps", &["dep", "lib"], symbols, declared)?
                }
                None => project_str(span, ""),
            };
            args.push(joined);
        }
        ProjectClause::Exe => {
            let joined_deps = match deps {
                Some(value) => {
                    project_refs(&value, clause, head, "deps", &["dep", "lib"], symbols, declared)?
                }
                None => project_str(span, ""),
            };
            let joined_objects = match objects {
                Some(value) => {
                    project_refs(&value, clause, head, "objects", &["c-obj"], symbols, declared)?
                }
                None => project_str(span, ""),
            };
            args.push(joined_deps);
            args.push(joined_objects);
            args.push(link_flags.unwrap_or_else(|| project_str(span, "")));
        }
        _ => {}
    }
    let call = project_list(span, args);
    Ok((project_list(span, vec![project_node(Elem::Ident(id_symbol), id_ast.span), call]), id_text))
}

/// The two defines one `(project ...)` form expands to.
fn desugar_project(form: &Ast, symbols: &mut SymbolCons) -> Result<Vec<Ast>, LowerError> {
    let span = form.span;
    let raw = form.as_list().ok_or_else(|| LowerError::at(form, "`project` must be a list"))?;
    let items: Vec<&Ast> = raw.iter().collect();
    if items.len() < 2 {
        return Err(LowerError::at(form, "`project` expects a name string"));
    }
    let name_ast = items[1];
    let project_name = match &name_ast.elem {
        Elem::Lit(Lit::Str(text)) => text.clone(),
        _ => return Err(LowerError::at(name_ast, "`project` expects a name string")),
    };

    let mut version: Option<Ast> = None;
    let mut declared: Vec<(String, &'static str)> = Vec::new();
    let mut bindings: Vec<Ast> = Vec::new();
    let mut body: Vec<Ast> = Vec::new();
    let mut index = 2;
    while index < items.len() {
        let item = items[index];
        // `#:version "v"` — the only top-level keyword.
        if let Some(keyword) = item
            .as_ident()
            .and_then(|symbol| symbols.proj_cloned(symbol))
            .and_then(|text| text.strip_prefix("#:").map(str::to_string))
        {
            if keyword != "version" {
                return Err(LowerError::at(item, format!("unknown `#:{keyword}` in `project`")));
            }
            if version.is_some() {
                return Err(LowerError::at(item, "duplicate `#:version`"));
            }
            let Some(value) = items.get(index + 1) else {
                return Err(LowerError::at(item, "`#:version` needs a value"));
            };
            version = Some((*value).clone());
            index += 2;
            continue;
        }
        // A clause: a list whose head selects it.
        let head = project_head(symbols, item)
            .ok_or_else(|| LowerError::at(item, "unknown project clause"))?;
        let Some(kind) = ProjectClause::from_head(&head) else {
            return Err(LowerError::at(item, format!("unknown project clause `{head}`")));
        };
        match kind {
            ProjectClause::Step | ProjectClause::Do => {
                let clause_items: Vec<&Ast> =
                    item.as_list().map(|list| list.iter().collect()).unwrap_or_default();
                if kind == ProjectClause::Step {
                    if clause_items.len() != 3 {
                        return Err(LowerError::at(
                            item,
                            "`step` expects a step name string and one expression",
                        ));
                    }
                    let step_name = match &clause_items[1].elem {
                        Elem::Lit(Lit::Str(text)) => text.clone(),
                        _ => {
                            return Err(LowerError::at(
                                clause_items[1],
                                "`step` expects a step name string",
                            ));
                        }
                    };
                    let thunk = project_thunk(symbols, item.span, vec![clause_items[2].clone()]);
                    body.push(project_list(
                        item.span,
                        vec![
                            project_ident(symbols, item.span, "build-step"),
                            project_str(clause_items[1].span, &step_name),
                            thunk,
                        ],
                    ));
                } else {
                    if clause_items.len() < 2 {
                        return Err(LowerError::at(item, "`do` expects at least one expression"));
                    }
                    let exprs: Vec<Ast> =
                        clause_items[1..].iter().map(|ast| (*ast).clone()).collect();
                    let thunk = project_thunk(symbols, item.span, exprs);
                    body.push(project_list(
                        item.span,
                        vec![project_ident(symbols, item.span, "build-do"), thunk],
                    ));
                }
            }
            _ => {
                // Duplicate ids are rejected before the clause is parsed, so
                // the diagnostic points at the id token itself.
                let prior = item
                    .as_list()
                    .and_then(|list| list.get(1))
                    .filter(|id_ast| id_ast.as_ident().is_some())
                    .and_then(|id_ast| {
                        symbols
                            .proj_cloned(id_ast.as_ident().unwrap())
                            .map(|text| (text, id_ast.clone()))
                    });
                if let Some((text, id_ast)) = prior {
                    if declared.iter().any(|(id, _)| *id == text) {
                        return Err(LowerError::at(
                            &id_ast,
                            format!("duplicate target id `{text}`"),
                        ));
                    }
                }
                let (binding, id_text) = project_target_binding(item, kind, symbols, &declared)?;
                bindings.push(binding);
                declared.push((id_text, kind.head()));
            }
        }
        index += 1;
    }

    // `(let ((graph (build-graph "name" "version")) <bindings>) <body> (Unit))`
    let graph_binding = project_list(
        span,
        vec![
            project_ident(symbols, span, "graph"),
            project_list(
                span,
                vec![
                    project_ident(symbols, span, "build-graph"),
                    project_str(name_ast.span, &project_name),
                    version.unwrap_or_else(|| project_str(span, "")),
                ],
            ),
        ],
    );
    // One single-binding `let` per binding, nested right-to-left with the
    // graph header outermost:
    //
    //   (let ((graph (build-graph ...)))
    //     (let ((c1 ...)) (let ((c2 ...)) <body> (Unit))))
    //
    // A single `let` carrying several bindings is re-hoisted by the nanopass
    // control hoister as soon as a *later* initialiser performs an effect, and
    // that hoist loses the earlier binders (`(build:obj-path geo)` then reads a
    // zero); nested frames keep every projection intact.
    let mut all_bindings = vec![graph_binding];
    all_bindings.append(&mut bindings);
    let last = all_bindings.pop().expect("the graph binding");
    let mut inner_items = vec![project_ident(symbols, span, "let"), project_list(span, vec![last])];
    inner_items.append(&mut body);
    inner_items.push(project_list(span, vec![project_ident(symbols, span, "Unit")]));
    let mut let_form = project_list(span, inner_items);
    while let Some(binding) = all_bindings.pop() {
        let_form = project_list(
            span,
            vec![project_ident(symbols, span, "let"), project_list(span, vec![binding]), let_form],
        );
    }

    let build_define = project_list(
        span,
        vec![
            project_ident(symbols, span, "define"),
            project_ident(symbols, span, "#:pub"),
            project_ident(symbols, span, "#:row"),
            project_list(
                span,
                vec![project_list(span, vec![project_ident(symbols, span, "Build")])],
            ),
            project_list(
                span,
                vec![
                    project_list(span, vec![project_ident(symbols, span, "build")]),
                    project_ident(symbols, span, "Unit"),
                ],
            ),
            let_form,
        ],
    );
    let main_define = project_list(
        span,
        vec![
            project_ident(symbols, span, "define"),
            project_list(
                span,
                vec![
                    project_list(span, vec![project_ident(symbols, span, "main")]),
                    project_ident(symbols, span, "Int"),
                ],
            ),
            project_list(
                span,
                vec![
                    project_ident(symbols, span, "build:run-cli"),
                    project_ident(symbols, span, "build"),
                ],
            ),
        ],
    );
    Ok(vec![build_define, main_define])
}

/// Replace every top-level `(project ...)` with its two defines (the
/// `build` registration function and the `main` that runs it).
fn expand_projects(forms: Vec<Ast>, symbols: &mut SymbolCons) -> Result<Vec<Ast>, LowerError> {
    if !forms.iter().any(|form| project_head(symbols, form).as_deref() == Some("project")) {
        return Ok(forms);
    }
    let mut expanded = Vec::with_capacity(forms.len() + 1);
    for form in forms {
        if project_head(symbols, &form).as_deref() == Some("project") {
            expanded.extend(desugar_project(&form, symbols)?);
        } else {
            expanded.push(form);
        }
    }
    Ok(expanded)
}

// ---------------------------------------------------------------------------
// Lowerer
// ---------------------------------------------------------------------------

struct Lowerer<'s> {
    symbols: &'s mut SymbolCons,
    kinds: DataKindCons,
    root: ValuePath,
    types: HashMap<Symbol, TypeInfo>,
    /// Coproduct variant name -> owning type name.
    constructors: HashMap<Symbol, Symbol>,
    sigs: HashMap<Symbol, SigInfo>,
    algebras: HashMap<Symbol, AlgInfo>,
    /// Effect operation name -> owning signature (2-state `#:effect` items).
    effect_ops: HashMap<Symbol, Symbol>,
    /// `#:forall` type templates, keyed by their name.
    generic_types: HashMap<Symbol, GenericType>,
    /// Instantiated generic types, keyed by name and arguments.
    generic_instances: HashMap<(Symbol, Vec<Ty>), ValuePath>,
    /// `#:forall` function templates.
    generic_fns: HashMap<Symbol, GenericFn>,
    /// Instantiated generic functions.
    generic_fn_instances: HashMap<(Symbol, Vec<Ty>), Symbol>,
    /// Current nesting of on-demand generic-body lowering.  Polymorphic
    /// recursion keeps creating fresh instances (`T`, `(List T)`,
    /// `(List (List T))`, ...); this is the depth guard that turns it into a
    /// diagnostic instead of a stack overflow.
    generic_depth: usize,
    /// Current nesting of generic *type* instantiation (the same growing type
    /// argument can recurse through a field type before any function body is
    /// lowered).
    type_depth: usize,
    /// Active type-parameter substitution while instantiating.
    subst: HashMap<Symbol, Ty>,
    /// `extern #:abi C` declarations: name -> signature.
    externs: HashMap<Symbol, FnSig>,
    /// Default expressions of keyword parameters, aligned with `FnSig::params`.
    fn_defaults: HashMap<Symbol, Vec<Option<Ast>>>,
    /// Bodies of `#:forall` functions whose signature is already concrete; they
    /// are lowered like ordinary functions (the type parameters are unused).
    pending_generic_bodies: HashMap<Symbol, (Vec<(Symbol, Ty)>, Ty, Vec<Ast>)>,
    /// The `{ state, payload }` cell used to resume into a protocol dispatch.
    cell_symbol: Symbol,
    cell_state_field: Symbol,
    cell_payload_field: Symbol,
    /// Protocol context while lowering a primal node body.
    dispatch: Option<DispatchCtx>,
    /// Current signature/state while lowering a dual action clause.
    dual: Option<DualCtx>,
    /// Field names of the synthetic node-payload products.
    synthetic_fields: Vec<Symbol>,
    funcs: HashMap<Symbol, FnSig>,
    values: HashMap<Symbol, Ty>,
    items: Vec<NamedItem>,
    kind_defs: Vec<NamedKind>,
    // Function-body state.
    blocks: Vec<FnBlock>,
    current: BlockId,
    terminated: bool,
    scopes: Vec<Vec<(Symbol, Binding)>>,
    /// Types of every variable of the current function.
    frame: Vec<Ty>,
    /// The SSA value holding each variable in the current block.
    slots: HashMap<VarId, ValueId>,
    /// Variables each block receives as arguments.
    block_sigs: HashMap<BlockId, Vec<VarId>>,
    fresh: usize,
}

impl<'s> Lowerer<'s> {
    fn new(symbols: &'s mut SymbolCons, root: ValuePath) -> Self {
        let cell_symbol = symbols.mk("#:resume-cell".to_string());
        let cell_state_field = symbols.mk("state".to_string());
        let cell_payload_field = symbols.mk("payload".to_string());
        Self {
            symbols,
            kinds: DataKindCons::new(),
            root,
            types: HashMap::new(),
            constructors: HashMap::new(),
            generic_types: HashMap::new(),
            generic_instances: HashMap::new(),
            generic_fns: HashMap::new(),
            generic_fn_instances: HashMap::new(),
            generic_depth: 0,
            type_depth: 0,
            subst: HashMap::new(),
            externs: HashMap::new(),
            fn_defaults: HashMap::new(),
            pending_generic_bodies: HashMap::new(),
            sigs: HashMap::new(),
            algebras: HashMap::new(),
            effect_ops: HashMap::new(),
            cell_symbol,
            cell_state_field,
            cell_payload_field,
            dispatch: None,
            dual: None,
            synthetic_fields: Vec::new(),
            funcs: HashMap::new(),
            values: HashMap::new(),
            items: Vec::new(),
            kind_defs: Vec::new(),
            blocks: Vec::new(),
            current: 0,
            terminated: false,
            scopes: Vec::new(),
            frame: Vec::new(),
            slots: HashMap::new(),
            block_sigs: HashMap::new(),
            fresh: 0,
        }
    }

    fn finish(mut self) -> LowerResult<LoweredProgram> {
        let module = IrMod { ctnt: std::mem::take(&mut self.items), kinds: self.kind_defs };
        Ok(LoweredProgram { module, kinds: self.kinds })
    }

    fn run(&mut self, forms: &[Ast]) -> LowerResult<()> {
        // Comments are pure trivia: drop them everywhere so the structural
        // parsers below never have to skip them.
        let forms: Vec<Ast> = forms.iter().map(strip_comments).collect();
        // `(project ...)` desugars into the `build` + `main` defines before
        // anything is collected (see `expand_projects`).
        let forms: Vec<Ast> = expand_projects(forms, self.symbols)?;
        let forms: Vec<&Ast> = forms.iter().collect();
        for form in &forms {
            self.collect_declaration(form)?;
        }
        for form in &forms {
            self.lower_declaration(form)?;
        }
        self.synthesize_entry()?;
        Ok(())
    }

    // -----------------------------------------------------------------------
    // Small helpers
    // -----------------------------------------------------------------------

    fn name(&self, symbol: Symbol) -> String {
        self.symbols.proj_cloned(symbol).unwrap_or_else(|| "#?".to_string())
    }

    fn head(&self, ast: &Ast) -> Option<Symbol> {
        match &ast.elem {
            Elem::List(items) => items.first().and_then(|item| item.as_ident()),
            _ => None,
        }
    }

    fn head_name(&self, ast: &Ast) -> Option<String> {
        self.head(ast).map(|symbol| self.name(symbol))
    }

    fn is_form(&self, ast: &Ast, form: &str) -> bool {
        self.head_name(ast).as_deref() == Some(form)
    }

    /// The list elements of `ast`, with comments removed (they are trivia for
    /// structural parsing but still form their own body expressions).
    fn parts<'a>(&self, ast: &'a Ast) -> &'a [Ast] {
        ast.as_list().unwrap_or(&[])
    }

    fn fresh_symbol(&mut self, prefix: &str) -> Symbol {
        self.fresh += 1;
        let name = format!("{prefix}{}", self.fresh);
        self.symbols.mk(name)
    }

    fn mk(&self, span: Span, elem: Elem) -> Ast {
        Ast { span, quoted: false, elem }
    }

    fn mk_list(&self, span: Span, items: Vec<Ast>) -> Ast {
        self.mk(span, Elem::List(items))
    }

    fn mk_ident(&mut self, span: Span, name: &str) -> Ast {
        let symbol = self.symbols.mk(name.to_string());
        self.mk(span, Elem::Ident(symbol))
    }

    fn mk_bool(&self, span: Span, value: bool) -> Ast {
        self.mk(span, Elem::Lit(Lit::Bool(value)))
    }

    fn mk_unit(&mut self, span: Span) -> Ast {
        // Bare `()` is not an expression literal; the unit value is the
        // prelude's `(Unit)` constructor.
        let unit = self.mk_ident(span, "Unit");
        self.mk_list(span, vec![unit])
    }

    /// One body expression: a single form stays as is, several are wrapped in
    /// `begin`.
    fn mk_body(&mut self, span: Span, forms: &[Ast]) -> Ast {
        match forms {
            [] => self.mk_unit(span),
            [single] => single.clone(),
            _ => {
                let begin = self.mk_ident(span, "begin");
                let mut items = vec![begin];
                items.extend(forms.iter().cloned());
                self.mk_list(span, items)
            }
        }
    }

    /// Is this the keyword `name`?
    fn is_kw(&self, ast: &Ast, name: &str) -> bool {
        ast.as_ident().map(|symbol| self.name(symbol)).as_deref() == Some(name)
    }

    // -----------------------------------------------------------------------
    // Data kinds
    // -----------------------------------------------------------------------

    fn unit_kind(&mut self) -> ConsVal<DataKind> {
        self.kinds.mk(DataKind::Prim(NominalPrim::Unit))
    }

    fn kind(&mut self, ty: &Ty) -> LowerResult<ConsVal<DataKind>> {
        Ok(match ty {
            Ty::Unit => self.kinds.mk(DataKind::Prim(NominalPrim::Unit)),
            Ty::Bool => self.kinds.mk(DataKind::Prim(NominalPrim::Bool)),
            Ty::Int => self.kinds.mk(DataKind::Prim(NominalPrim::Int)),
            Ty::Float => self.kinds.mk(DataKind::Prim(NominalPrim::Float)),
            Ty::Nominal(path) => self.kinds.mk(DataKind::Nominal(path.clone())),
            Ty::Ref(inner) => {
                let inner = self.kind(inner)?;
                self.kinds.mk(DataKind::Ref(RefKind::Data { kind: inner, space: DataSpace::Local }))
            }
            Ty::Fn(space) => self.kinds.mk(DataKind::Ref(RefKind::Func { space: space.clone() })),
            Ty::Opaque => self.kinds.mk(DataKind::Ref(RefKind::Opaque)),
            // An uninstantiated type parameter has no layout: erase it.
            Ty::Param(_) => self.kinds.mk(DataKind::Ref(RefKind::Opaque)),
            Ty::Unknown => {
                return Err(LowerError::bare(
                    "cannot lower an unannotated expression: add a type annotation",
                ));
            }
        })
    }

    /// A kind for a value whose result is discarded: missing annotations degrade
    /// to an opaque pointer instead of failing.
    fn loose_kind(&mut self, ty: &Ty) -> LowerResult<ConsVal<DataKind>> {
        if ty.is_unknown() {
            Ok(self.kinds.mk(DataKind::Ref(RefKind::Opaque)))
        } else {
            self.kind(ty)
        }
    }

    // -----------------------------------------------------------------------
    // Types from source
    // -----------------------------------------------------------------------

    /// Mangle a generic instance name (`Option Int` -> `Option$Int`).
    fn instance_symbol(&mut self, base: Symbol, args: &[Ty]) -> Symbol {
        let names: Vec<String> = args
            .iter()
            .map(|ty| match ty {
                Ty::Int => "Int".to_string(),
                Ty::Float => "Float".to_string(),
                Ty::Bool => "Bool".to_string(),
                Ty::Unit => "Unit".to_string(),
                Ty::Opaque => "RawPtr".to_string(),
                Ty::Nominal(path) => path.last().map(|s| self.name(*s)).unwrap_or_default(),
                Ty::Ref(inner) => format!("Ref_{}", inner.describe()),
                Ty::Fn(_) => "Fn".to_string(),
                Ty::Param(symbol) => self.name(*symbol),
                Ty::Unknown => "Any".to_string(),
            })
            .collect();
        let key = format!("{}${}", self.name(base), names.join("_"));
        self.symbols.mk(key)
    }

    /// Instantiate (or reuse) a monomorphic instance of a generic type.  The
    /// depth guard stops a growing type argument (`T`, `(List T)`,
    /// `(List (List T))`, ...) from recursing forever inside the field types.
    fn instantiate_type(&mut self, base: Symbol, args: &[Ty]) -> Option<Ty> {
        const MAX_GENERIC_TYPE_DEPTH: usize = 24;
        if self.type_depth >= MAX_GENERIC_TYPE_DEPTH {
            return None;
        }
        self.type_depth += 1;
        let result = self.instantiate_type_inner(base, args);
        self.type_depth -= 1;
        result
    }

    fn instantiate_type_inner(&mut self, base: Symbol, args: &[Ty]) -> Option<Ty> {
        let template = self.generic_types.get(&base)?.clone();
        if template.params.len() != args.len() {
            return None;
        }
        let key = (base, args.to_vec());
        if let Some(path) = self.generic_instances.get(&key) {
            return Some(Ty::Nominal(path.clone()));
        }
        let saved = std::mem::take(&mut self.subst);
        for (param, arg) in template.params.iter().zip(args) {
            self.subst.insert(*param, arg.clone());
        }
        let symbol = self.instance_symbol(base, args);
        let mut path = self.root.clone();
        path.push(symbol);

        // Substitute every field type; an uninstantiated parameter has no
        // layout, so the instantiation is refused in that case.
        let mut ok = true;
        let def = match &template.variants {
            Some(variants) => {
                let mut defs = Vec::with_capacity(variants.len());
                let mut infos = Vec::with_capacity(variants.len());
                for (name, fields) in variants {
                    let typed: Vec<(Symbol, Ty)> =
                        fields.iter().map(|(field, ast)| (*field, self.ty_from_ast(ast))).collect();
                    let payload = match typed.len() {
                        0 => None,
                        1 => Some(typed[0].1.clone()),
                        _ => None,
                    };
                    let kind_ty = payload.clone().unwrap_or(Ty::Unit);
                    match self.kind(&kind_ty) {
                        Ok(kind) => defs.push(FieldDef { name: *name, kind, attrs: Lens::new() }),
                        Err(_) => ok = false,
                    }
                    infos.push(VariantInfo { name: *name, fields: typed, payload });
                }
                if ok {
                    self.types.insert(
                        symbol,
                        TypeInfo { path: path.clone(), fields: None, variants: Some(infos) },
                    );
                }
                KindDef::Coproduct { variants: defs }
            }
            None => {
                let typed: Vec<(Symbol, Ty)> = template
                    .fields
                    .iter()
                    .map(|(name, ast)| (*name, self.ty_from_ast(ast)))
                    .collect();
                let mut defs = Vec::with_capacity(typed.len());
                for (name, ty) in &typed {
                    match self.kind(ty) {
                        Ok(kind) => defs.push(FieldDef { name: *name, kind, attrs: Lens::new() }),
                        Err(_) => ok = false,
                    }
                }
                if ok {
                    self.types.insert(
                        symbol,
                        TypeInfo { path: path.clone(), fields: Some(typed), variants: None },
                    );
                }
                KindDef::Product { fields: defs }
            }
        };
        self.subst = saved;
        if !ok {
            return None;
        }
        self.kind_defs.push(NamedKind { path: path.clone(), def });
        self.generic_instances.insert(key, path.clone());
        Some(Ty::Nominal(path))
    }

    fn ty_from_ast(&mut self, ast: &Ast) -> Ty {
        match &ast.elem {
            Elem::Ident(symbol) => self.ty_from_name(*symbol),
            Elem::List(items) => {
                let Some(head) = items.first().and_then(|item| item.as_ident()) else {
                    return Ty::Unknown;
                };
                // A user `#:forall` type named like a stdlib container wins.
                if self.generic_types.contains_key(&head) {
                    let args: Vec<Ty> =
                        items[1..].iter().map(|item| self.ty_from_ast(item)).collect();
                    return self.instantiate_type(head, &args).unwrap_or(Ty::Param(head));
                }
                match self.name(head).as_str() {
                    // Erasable quantifiers: the payload type is the last argument.
                    "forall" | "opaque" => {
                        items.last().map(|item| self.ty_from_ast(item)).unwrap_or(Ty::Unknown)
                    }
                    "Ref" => Ty::Ref(Box::new(
                        items.last().map(|item| self.ty_from_ast(item)).unwrap_or(Ty::Unknown),
                    )),
                    "fn" | "Fn" | "Cont" => Ty::Fn(FuncSpace::Closure),
                    "Array" | "Slice" | "Vec" | "Box" | "Row" | "dyn" => Ty::Opaque,
                    _ => {
                        if self.generic_types.contains_key(&head) {
                            let args: Vec<Ty> =
                                items[1..].iter().map(|item| self.ty_from_ast(item)).collect();
                            return self
                                .instantiate_type(head, &args)
                                .unwrap_or_else(|| Ty::Nominal(self.nominal_path(head)));
                        }
                        Ty::Nominal(self.nominal_path(head))
                    }
                }
            }
            _ => Ty::Unknown,
        }
    }

    fn ty_from_name(&self, symbol: Symbol) -> Ty {
        match self.name(symbol).as_str() {
            "Int" | "ISize" | "USize" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8"
            | "UInt16" | "UInt32" | "UInt64" => Ty::Int,
            "Float" | "Float32" | "Float64" => Ty::Float,
            "Bool" => Ty::Bool,
            "Unit" => Ty::Unit,
            "Char" | "String" | "RawPtr" => Ty::Opaque,
            "Top" | "Bot" => Ty::Unknown,
            _ => {
                if let Some(ty) = self.subst.get(&symbol) {
                    return ty.clone();
                }
                if self.generic_types.contains_key(&symbol) {
                    // A bare generic type name has no layout by itself.
                    return Ty::Param(symbol);
                }
                match self.types.get(&symbol) {
                    Some(info) => Ty::Nominal(info.path.clone()),
                    None => Ty::Unknown,
                }
            }
        }
    }

    fn nominal_path(&self, symbol: Symbol) -> ValuePath {
        if let Some(info) = self.types.get(&symbol) {
            return info.path.clone();
        }
        let mut path = self.root.clone();
        path.push(symbol);
        path
    }

    fn looks_like_type(&self, ast: &Ast) -> bool {
        match &ast.elem {
            Elem::Ident(symbol) => {
                let name = self.name(*symbol);
                matches!(
                    name.as_str(),
                    "Int"
                        | "ISize"
                        | "USize"
                        | "Int8"
                        | "Int16"
                        | "Int32"
                        | "Int64"
                        | "UInt8"
                        | "UInt16"
                        | "UInt32"
                        | "UInt64"
                        | "Float"
                        | "Float32"
                        | "Float64"
                        | "Bool"
                        | "Unit"
                        | "Char"
                        | "String"
                        | "RawPtr"
                        | "Top"
                        | "Bot"
                ) || self.types.contains_key(symbol)
                    || name.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false)
            }
            Elem::List(items) => items
                .first()
                .and_then(|item| item.as_ident())
                .map(|symbol| {
                    let name = self.name(symbol);
                    matches!(
                        name.as_str(),
                        "Ref"
                            | "fn"
                            | "Fn"
                            | "Array"
                            | "forall"
                            | "opaque"
                            | "dyn"
                            | "Cont"
                            | "Row"
                            | "Slice"
                    ) || self.types.contains_key(&symbol)
                        || name.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false)
                })
                .unwrap_or(false),
            _ => false,
        }
    }

    // -----------------------------------------------------------------------
    // Pass 1: declarations and signatures
    // -----------------------------------------------------------------------

    fn collect_declaration(&mut self, form: &Ast) -> LowerResult<()> {
        let Some(name) = self.head_name(form) else {
            return Ok(());
        };
        match name.as_str() {
            "define-type" => self.collect_type_def(form),
            "define" => {
                let (index, target, trailing) = self.define_parts(form)?;
                if let Some(tparams) = self.forall_params(form) {
                    // A `#:forall` function is a template; it is lowered once
                    // per concrete instantiation.
                    if let Some((name, params, ret)) = self.parse_fn_header(&target, trailing)? {
                        let body = self.body_after_ret(&target, trailing).to_vec();
                        let raw_params: Vec<Ast> = match fn_header(&target) {
                            Some((header, _)) => header[1..].to_vec(),
                            None => Vec::new(),
                        };
                        let mut decls = Vec::with_capacity(params.len());
                        for (offset, (param, _)) in params.into_iter().enumerate() {
                            let type_ast = raw_params
                                .get(offset)
                                .and_then(|item| item.as_list())
                                .and_then(|parts| parts.get(1).cloned())
                                .unwrap_or_else(|| self.mk_ident(form.span, "RawPtr"));
                            decls.push((param, type_ast, None));
                        }
                        // The declared return type: inline in a `[(f ...)
                        // Ret]` header (either delimiter style), otherwise
                        // written before the body.
                        let ret_ast = match fn_header(&target) {
                            Some((_, Some(ret))) => Some(ret.clone()),
                            _ => {
                                trailing.first().filter(|item| self.looks_like_type(item)).cloned()
                            }
                        }
                        .or_else(|| {
                            (!ret.is_unknown()).then(|| self.mk_ident(form.span, "RawPtr"))
                        });
                        // Declared type parameters that no signature type
                        // mentions make the function effectively monomorphic.
                        let uses = decls.iter().any(|(_, ast, _)| type_mentions(ast, &tparams))
                            || ret_ast
                                .as_ref()
                                .map(|ast| type_mentions(ast, &tparams))
                                .unwrap_or(false);
                        if !uses {
                            let params: Vec<(Symbol, Ty)> = decls
                                .iter()
                                .map(|(name, ast, _)| (*name, self.ty_from_ast(ast)))
                                .collect();
                            let ret = ret_ast
                                .as_ref()
                                .map(|ast| self.ty_from_ast(ast))
                                .unwrap_or(Ty::Unknown);
                            let signature = FnSig {
                                params: params.iter().map(|(_, ty)| ty.clone()).collect(),
                                ret: ret.clone(),
                            };
                            self.funcs.insert(name, signature);
                            self.pending_generic_bodies.insert(name, (params, ret, body));
                        } else {
                            self.generic_fns.insert(
                                name,
                                GenericFn { tparams, params: decls, ret: ret_ast, body },
                            );
                        }
                    }
                    let _ = index;
                    return Ok(());
                }
                if let Some((name, params, ret)) = self.parse_fn_header(&target, trailing)? {
                    let defaults = self.keyword_defaults(&target);
                    let params = params.into_iter().map(|(_, ty)| ty).collect();
                    self.funcs.insert(name, FnSig { params, ret });
                    if defaults.iter().any(|default| default.is_some()) {
                        self.fn_defaults.insert(name, defaults);
                    }
                } else if let Some((name, _)) = self.value_target(&target) {
                    let (declared, _) = self.value_parts(form, trailing)?;
                    self.values.insert(name, declared);
                }
                Ok(())
            }
            "extern" => self.collect_extern(form),
            "define-sig" => self.collect_sig(form),
            "define-alg" => self.collect_alg(form),
            "module" | "export" => Ok(()),
            // The driver splices imported files into this module.
            "import" => Ok(()),
            _ => Ok(()),
        }
    }

    /// Default expressions of a function header's keyword parameters
    /// (`[#:kw Type default]`), aligned with the positional parameters.
    fn keyword_defaults(&self, target: &Ast) -> Vec<Option<Ast>> {
        let header = fn_header(target).map(|(header, _)| header.to_vec());
        let Some(header) = header else { return Vec::new() };
        let mut defaults = Vec::with_capacity(header.len().saturating_sub(1));
        for param in header.iter().skip(1) {
            let default = param
                .as_list()
                .filter(|parts| {
                    parts
                        .first()
                        .and_then(|item| item.as_ident())
                        .map(|symbol| self.name(symbol).starts_with("#:"))
                        == Some(true)
                })
                .and_then(|parts| parts.get(2).cloned());
            defaults.push(default);
        }
        defaults
    }

    /// The `#:forall (T ...)` parameters of a declaration, if any.
    fn forall_params(&self, form: &Ast) -> Option<Vec<Symbol>> {
        let items = self.parts(form);
        let index = items.iter().position(|item| self.is_kw(item, "#:forall"))?;
        let list = items.get(index + 1)?.as_list()?;
        let mut params = Vec::new();
        for param in list {
            match &param.elem {
                Elem::Ident(symbol) => params.push(*symbol),
                Elem::List(parts) => params.extend(parts.first().and_then(|part| part.as_ident())),
                _ => {}
            }
        }
        Some(params)
    }

    /// `(extern #:abi C [(name [a Int] ...) Ret (#:link-name "...")?] ...)`.
    fn collect_extern(&mut self, form: &Ast) -> LowerResult<()> {
        let items: Vec<Ast> = self.parts(form).to_vec();
        let mut index = 1;
        while index < items.len() {
            match items[index].as_ident().map(|symbol| self.name(symbol)) {
                Some(flag) if flag.starts_with("#:") => index += 2,
                _ => break,
            }
        }
        for declaration in items.iter().skip(index) {
            let Some(parts) = declaration.as_list() else { continue };
            let Some(header) = parts.first().and_then(|item| item.as_list()) else {
                return Err(LowerError::at(declaration, "malformed extern declaration"));
            };
            let Some(name) = header.first().and_then(|item| item.as_ident()) else {
                return Err(LowerError::at(declaration, "malformed extern declaration"));
            };
            let mut params = Vec::new();
            for param in &header[1..] {
                if let Some((_, ty)) = self.param(param)? {
                    params.push(ty);
                }
            }
            let ret = parts.get(1).map(|item| self.ty_from_ast(item)).unwrap_or(Ty::Unit);
            self.externs.insert(name, FnSig { params, ret });
        }
        Ok(())
    }

    fn collect_type_def(&mut self, form: &Ast) -> LowerResult<()> {
        let items = self.parts(form).to_vec();
        let mut index = 1;
        // `#:forall (T ...)`: the type is monomorphized on demand instead of
        // getting one concrete kind.
        let mut tparams: Vec<Symbol> = Vec::new();
        while index < items.len() {
            match items[index].as_ident().map(|symbol| self.name(symbol)) {
                Some(flag)
                    if matches!(
                        flag.as_str(),
                        "#:pub" | "#:opaque" | "#:ambient" | "#:shadowable" | "#:shadow"
                    ) =>
                {
                    index += 1;
                }
                Some(flag) if flag == "#:forall" => {
                    if let Some(list) = items.get(index + 1).and_then(|item| item.as_list()) {
                        for param in list {
                            match &param.elem {
                                Elem::Ident(symbol) => tparams.push(*symbol),
                                Elem::List(parts) => {
                                    if let Some(symbol) = parts.first().and_then(|p| p.as_ident()) {
                                        tparams.push(symbol);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    index += 2;
                }
                Some(flag) if matches!(flag.as_str(), "#:mod" | "#:abi") => index += 2,
                _ => break,
            }
        }

        let Some(spec) = items.get(index).cloned() else {
            return Err(LowerError::at(form, "define-type is missing its name"));
        };
        index += 1;

        // Field declarations, still as source ASTs (a generic template needs
        // them unsubstituted).
        let (type_name, mut variants): (Symbol, Vec<(Symbol, Vec<(Symbol, Ast)>)>) =
            match &spec.elem {
                Elem::Ident(symbol) => (*symbol, Vec::new()),
                Elem::List(parts) => {
                    let Some(head) = parts.first().and_then(|part| part.as_ident()) else {
                        return Err(LowerError::at(&spec, "define-type needs a type name"));
                    };
                    (head, vec![(head, self.field_asts(&parts[1..])?)])
                }
                _ => return Err(LowerError::at(&spec, "define-type needs a type name")),
            };
        for variant in &items[index..] {
            let Some(parts) = variant.as_list() else {
                return Err(LowerError::at(variant, "malformed variant"));
            };
            let Some(head) = parts.first().and_then(|part| part.as_ident()) else {
                return Err(LowerError::at(variant, "a variant needs a name"));
            };
            let mut declarations = &parts[1..];
            if declarations.first().map(|item| self.is_kw(item, "#:priv")).unwrap_or(false) {
                declarations = &declarations[1..];
            }
            let fields = self.field_asts(declarations)?;
            variants.push((head, fields));
        }

        if !tparams.is_empty() {
            let template = if variants.len() <= 1 {
                GenericType {
                    params: tparams,
                    variants: None,
                    fields: variants.pop().map(|(_, fields)| fields).unwrap_or_default(),
                }
            } else {
                GenericType { params: tparams, variants: Some(variants), fields: Vec::new() }
            };
            self.generic_types.insert(type_name, template);
            return Ok(());
        }

        let mut path = self.root.clone();
        path.push(type_name);
        let info = if variants.len() <= 1 {
            let fields = variants.pop().map(|(_, fields)| fields).unwrap_or_default();
            let mut typed = Vec::with_capacity(fields.len());
            let mut defs = Vec::with_capacity(fields.len());
            for (field_name, ast) in &fields {
                let ty = self.ty_from_ast(ast);
                typed.push((*field_name, ty.clone()));
                defs.push(FieldDef {
                    name: *field_name,
                    kind: self.kind(&ty)?,
                    attrs: Lens::new(),
                });
            }
            self.kind_defs
                .push(NamedKind { path: path.clone(), def: KindDef::Product { fields: defs } });
            TypeInfo { path, fields: Some(typed), variants: None }
        } else {
            let mut infos = Vec::with_capacity(variants.len());
            let mut defs = Vec::with_capacity(variants.len());
            for (variant_name, fields) in &variants {
                let typed: Vec<(Symbol, Ty)> =
                    fields.iter().map(|(name, ast)| (*name, self.ty_from_ast(ast))).collect();
                let payload = match typed.len() {
                    0 => None,
                    1 => Some(typed[0].1.clone()),
                    _ => {
                        // Several fields: the injection payload is a synthetic
                        // product named after the variant.
                        let mut product = path.clone();
                        product.push(*variant_name);
                        let mut field_defs = Vec::with_capacity(typed.len());
                        for (field_name, ty) in &typed {
                            field_defs.push(FieldDef {
                                name: *field_name,
                                kind: self.kind(ty)?,
                                attrs: Lens::new(),
                            });
                        }
                        self.kind_defs.push(NamedKind {
                            path: product.clone(),
                            def: KindDef::Product { fields: field_defs },
                        });
                        Some(Ty::Nominal(product))
                    }
                };
                let kind_ty = payload.clone().unwrap_or(Ty::Unit);
                defs.push(FieldDef {
                    name: *variant_name,
                    kind: self.kind(&kind_ty)?,
                    attrs: Lens::new(),
                });
                infos.push(VariantInfo { name: *variant_name, fields: typed, payload });
            }
            self.kind_defs
                .push(NamedKind { path: path.clone(), def: KindDef::Coproduct { variants: defs } });
            TypeInfo { path, fields: None, variants: Some(infos) }
        };

        if let Some(variants) = &info.variants {
            for variant in variants {
                self.constructors.insert(variant.name, type_name);
            }
        }
        self.types.insert(type_name, info);
        Ok(())
    }

    /// Field declarations as `(name, type AST)` pairs.
    fn field_asts(&mut self, items: &[Ast]) -> LowerResult<Vec<(Symbol, Ast)>> {
        let mut fields = Vec::with_capacity(items.len());
        for item in items {
            match &item.elem {
                Elem::Ident(symbol) => fields.push((*symbol, self.mk_ident(item.span, "RawPtr"))),
                Elem::List(parts) => match parts.len() {
                    0 => return Err(LowerError::at(item, "empty field declaration")),
                    1 => {
                        let name = self.fresh_symbol("#:field");
                        fields.push((name, parts[0].clone()));
                    }
                    _ => {
                        let Some(name) = parts[0].as_ident() else {
                            return Err(LowerError::at(item, "a field needs a name"));
                        };
                        // `[name #:of Type]` would silently drop the type: the
                        // field annotation is positional, like a parameter's.
                        if parts.iter().any(|part| self.is_kw(part, "#:of")) {
                            return Err(LowerError::at(
                                item,
                                "`#:of` is not a field annotation; write (name Type)",
                            ));
                        }
                        fields.push((name, parts[1].clone()));
                    }
                },
                _ => return Err(LowerError::at(item, "malformed field declaration")),
            }
        }
        Ok(fields)
    }

    /// Skip declaration flags; returns the index of the definition target.
    fn define_parts<'a>(&self, form: &'a Ast) -> LowerResult<(usize, Ast, &'a [Ast])> {
        let items = self.parts(form);
        let mut index = 1;
        while index < items.len() {
            match items[index].as_ident().map(|symbol| self.name(symbol)) {
                Some(flag)
                    if matches!(
                        flag.as_str(),
                        "#:pub"
                            | "#:shadowable"
                            | "#:shadow"
                            | "#:manual-proof"
                            | "#:erasable"
                            | "#:effect"
                    ) =>
                {
                    index += 1;
                }
                Some(flag)
                    if matches!(
                        flag.as_str(),
                        "#:forall" | "#:row" | "#:abi" | "#:return" | "#:mod" | "#:reg"
                    ) =>
                {
                    index += 2;
                }
                _ => break,
            }
        }
        let Some(target) = items.get(index).cloned() else {
            return Err(LowerError::at(form, "define is missing its target"));
        };
        Ok((index + 1, target, &items[(index + 1).min(items.len())..]))
    }

    /// A value define target: `(define (#:pub ...)? name (#:of Type)? expr)`.
    /// Function targets are handled by `parse_fn_header`, which recognizes them
    /// structurally (their first child is a list).
    fn value_target(&mut self, target: &Ast) -> Option<(Symbol, Ty)> {
        match &target.elem {
            Elem::Ident(symbol) => Some((*symbol, Ty::Unknown)),
            _ => None,
        }
    }

    /// Parse a function header, returning params and the declared return type.
    fn parse_fn_header(
        &mut self,
        target: &Ast,
        trailing: &[Ast],
    ) -> LowerResult<Option<(Symbol, Vec<(Symbol, Ty)>, Ty)>> {
        let Some((header, inline_ret)) = fn_header(target) else {
            return Ok(None);
        };
        let Some(name) = header.first().and_then(|item| item.as_ident()) else {
            return Ok(None);
        };
        let mut params = Vec::new();
        for param in &header[1..] {
            let Some(param) = self.param(param)? else {
                return Ok(None);
            };
            params.push(param);
        }
        let ret = match inline_ret {
            Some(item) => self.ty_from_ast(item),
            None => self.trailing_ret(trailing).unwrap_or(Ty::Unknown),
        };
        Ok(Some((name, params, ret)))
    }

    /// One parameter: `name`, `(name Type)` or `(#:kw Type default)` (either
    /// delimiter style).  `#:of` is *not* the parameter annotation — that would
    /// silently drop the type — so it is rejected here.
    fn param(&mut self, param: &Ast) -> LowerResult<Option<(Symbol, Ty)>> {
        match &param.elem {
            Elem::Ident(symbol) => Ok(Some((*symbol, Ty::Unknown))),
            Elem::List(parts) => {
                let Some(symbol) = parts.first().and_then(|part| part.as_ident()) else {
                    return Ok(None);
                };
                // `[#:kw Type default]`: the value binds under the tag's name.
                if let Some(tag) = self.name(symbol).strip_prefix("#:").map(|s| s.to_string()) {
                    let name = self.symbols.mk(tag);
                    let ty = parts.get(1).map(|item| self.ty_from_ast(item)).unwrap_or(Ty::Unknown);
                    return Ok(Some((name, ty)));
                }
                if parts.iter().any(|item| self.is_kw(item, "#:of")) {
                    return Err(LowerError::at(
                        param,
                        "`#:of` is not a parameter annotation; write (name Type)",
                    ));
                }
                let ty = parts.get(1).map(|item| self.ty_from_ast(item)).unwrap_or(Ty::Unknown);
                Ok(Some((symbol, ty)))
            }
            _ => Ok(None),
        }
    }

    /// The declared type and initializer of a value define:
    /// `(define name (#:of Type)? expr)`.
    fn value_parts<'a>(
        &mut self,
        form: &Ast,
        trailing: &'a [Ast],
    ) -> LowerResult<(Ty, Option<&'a Ast>)> {
        if trailing.first().map(|item| self.is_kw(item, "#:of")).unwrap_or(false) {
            let Some(ty_ast) = trailing.get(1) else {
                return Err(LowerError::at(
                    form,
                    "`#:of` needs a type: write (define name #:of Type expr)",
                ));
            };
            let ty = self.ty_from_ast(ty_ast);
            return Ok((ty, trailing.get(2)));
        }
        Ok((Ty::Unknown, trailing.first()))
    }

    /// A return type written between the header and the body.
    fn trailing_ret(&mut self, trailing: &[Ast]) -> Option<Ty> {
        if trailing.len() >= 2 && self.looks_like_type(&trailing[0]) {
            Some(self.ty_from_ast(&trailing[0]))
        } else {
            None
        }
    }

    fn body_after_ret<'a>(&mut self, target: &Ast, trailing: &'a [Ast]) -> &'a [Ast] {
        // A `[(f params...) Ret]` header (in either delimiter style) carries
        // its return type inline, so every following form is body.
        let inline_header = target
            .as_list()
            .and_then(|items| items.first())
            .map(|first| first.is_list())
            .unwrap_or(false);
        if inline_header {
            return trailing;
        }
        if self.trailing_ret(trailing).is_some() { &trailing[1..] } else { trailing }
    }

    // -----------------------------------------------------------------------
    // Pass 2: lowering
    // -----------------------------------------------------------------------

    fn lower_declaration(&mut self, form: &Ast) -> LowerResult<()> {
        let Some(name) = self.head_name(form) else {
            return Ok(());
        };
        match name.as_str() {
            "define-alg" => self.lower_define_alg(form),
            "define-type" | "define-sig" | "extern" | "module" | "export" => Ok(()),
            // The driver splices imported files into this module.
            "import" => Ok(()),
            "define" => {
                if self.forall_params(form).is_some() {
                    // A template is lowered per instantiation, unless its
                    // signature is already concrete.
                    let (index, target, _) = self.define_parts(form)?;
                    let trailing: Vec<Ast> = self.parts(form)[index..].to_vec();
                    if let Some(name) =
                        self.parse_fn_header(&target, &trailing)?.map(|(name, _, _)| name)
                    {
                        if let Some((params, ret, body)) = self.pending_generic_bodies.remove(&name)
                        {
                            self.lower_function(name, &params, &ret, &body)?;
                        }
                    }
                    return Ok(());
                }
                self.lower_define(form)
            }
            _ => Err(LowerError::at(
                form,
                "only declarations are lowered at the top level in this milestone",
            )),
        }
    }

    fn lower_define(&mut self, form: &Ast) -> LowerResult<()> {
        let (index, target, _) = self.define_parts(form)?;
        let trailing = &self.parts(form)[index..];
        if let Some((name, params, ret)) = self.parse_fn_header(&target, trailing)? {
            let body = self.body_after_ret(&target, trailing);
            if body.is_empty() {
                return Err(LowerError::at(form, "a function definition needs a body"));
            }
            self.lower_function(name, &params, &ret, body)?;
            return Ok(());
        }

        let Some((name, _)) = self.value_target(&target) else {
            return Err(LowerError::at(&target, "unsupported define target"));
        };
        let (declared, expr) = self.value_parts(form, trailing)?;
        let Some(expr) = expr else {
            return Err(LowerError::at(form, "define is missing its value"));
        };
        let expected = (!declared.is_unknown()).then(|| declared.clone());
        let ty = self.lower_thunk(name, expr, expected.as_ref())?;
        self.values.insert(name, if declared.is_unknown() { ty } else { declared });
        Ok(())
    }

    /// Create the entry block of a function body and bind its parameters.
    fn open_entry(&mut self, params: &[(Symbol, Ty)]) -> LowerResult<BlockId> {
        let entry = self.new_block();
        self.switch_to(entry);
        self.push_scope();
        let mut sig = Vec::with_capacity(params.len());
        for (index, (name, ty)) in params.iter().enumerate() {
            let var = self.new_var(ty.clone());
            self.slots.insert(var, ValueId::Arg(index));
            self.scopes
                .last_mut()
                .expect("a scope is always active")
                .push((*name, Binding::Var(var)));
            sig.push(var);
        }
        self.set_sig(entry, sig);
        self.fill_block_args(entry)?;
        Ok(entry)
    }

    /// Lower a top-level `define` value as a zero-argument thunk.
    fn lower_thunk(&mut self, name: Symbol, expr: &Ast, expected: Option<&Ty>) -> LowerResult<Ty> {
        let saved = self.enter_function();
        self.open_entry(&[])?;
        let flow = self.lower_expr(expr, expected)?;
        let ty = match flow {
            Flow::Value(val) => {
                let id = val.id;
                let ty = val.ty.clone();
                self.set_term(Terminator::Ret { value: id });
                ty
            }
            Flow::Jump => Ty::Unit,
        };
        let blocks = self.leave_function(saved);
        let ret_kind = self.loose_kind(&ty)?;
        let def = FuncDef { blocks, regions: RegionTree::default(), ret_kind, attrs: Lens::new() };
        self.items.push(NamedItem { name, item: ModItem::Value(def) });
        Ok(ty)
    }

    fn lower_function(
        &mut self,
        name: Symbol,
        params: &[(Symbol, Ty)],
        ret: &Ty,
        body: &[Ast],
    ) -> LowerResult<()> {
        let saved = self.enter_function();
        self.open_entry(params)?;
        let expected = (!ret.is_unknown()).then(|| ret.clone());
        let flow = self.lower_body(body, expected.as_ref())?;
        let inferred = match flow {
            Flow::Value(val) => {
                if !self.terminated {
                    let ret_ty = ret.clone();
                    let val = self.adjust_bare(val.clone(), &ret_ty)?;
                    self.set_term(Terminator::Ret { value: val.id });
                }
                val.ty.clone()
            }
            Flow::Jump => Ty::Unknown,
        };
        let blocks = self.leave_function(saved);
        let final_ret =
            if ret.is_unknown() && !inferred.is_unknown() { inferred } else { ret.clone() };
        let ret_kind = self.loose_kind(&final_ret)?;
        let def = FuncDef { blocks, regions: RegionTree::default(), ret_kind, attrs: Lens::new() };
        self.items.push(NamedItem { name, item: ModItem::Func(def) });
        Ok(())
    }

    fn enter_function(&mut self) -> FunctionState {
        let saved = FunctionState {
            blocks: std::mem::take(&mut self.blocks),
            current: self.current,
            terminated: self.terminated,
            scopes: std::mem::take(&mut self.scopes),
            frame: std::mem::take(&mut self.frame),
            slots: std::mem::take(&mut self.slots),
            block_sigs: std::mem::take(&mut self.block_sigs),
        };
        self.blocks = Vec::new();
        self.current = 0;
        self.terminated = false;
        self.scopes = Vec::new();
        self.frame = Vec::new();
        self.slots = HashMap::new();
        self.block_sigs = HashMap::new();
        saved
    }

    /// Check that every value reference of the function points at an earlier
    /// instruction of the *same* block (the IR's block-local numbering).
    fn validate_blocks(&self) -> LowerResult<()> {
        for (index, block) in self.blocks.iter().enumerate() {
            let count = block.body.len();
            let produces_value = |kind: &InstrKind| {
                !matches!(
                    kind,
                    InstrKind::Store { .. } | InstrKind::Dealloc { .. } | InstrKind::Cleanup { .. }
                )
            };
            let check = |value: ValueId, what: &str| -> LowerResult<()> {
                if let ValueId::Instr { instr, result } = value {
                    if instr >= count {
                        if std::env::var("IRQ_DUMP_BLOCKS").is_ok() {
                            for (i, b) in self.blocks.iter().enumerate() {
                                eprintln!(
                                    "[b{i}] len={} sig={:?}",
                                    b.body.len(),
                                    self.block_sigs.get(&i).map(|sig| sig
                                        .iter()
                                        .map(|v| self.name_of_var(*v))
                                        .collect::<Vec<_>>())
                                );
                                for (ii, ins) in b.body.iter().enumerate() {
                                    eprintln!("    {ii}: {}", instruction_kind_name(&ins.kind));
                                }
                                eprintln!("    term: {}", terminator_name(&b.term));
                            }
                        }
                        return Err(LowerError::bare(format!(
                            "block {index} {what} references %{instr}.{result} but has only {count} instructions (term {:?}, sig {:?})",
                            terminator_name(&block.term),
                            self.block_sigs.get(&index).map(|sig| sig
                                .iter()
                                .map(|v| self.name_of_var(*v))
                                .collect::<Vec<_>>())
                        )));
                    }
                    if !produces_value(&block.body[instr].kind) {
                        return Err(LowerError::bare(format!(
                            "block {index} {what} references %{instr}.{result}, a value-less instruction ({})",
                            instruction_kind_name(&block.body[instr].kind)
                        )));
                    }
                }
                Ok(())
            };
            for (offset, instr) in block.body.iter().enumerate() {
                let mut values: Vec<ValueId> = Vec::new();
                match &instr.kind {
                    InstrKind::Const { .. } => {}
                    InstrKind::Call { args, .. } => {
                        values.extend(args.iter().map(|arg| arg.value));
                    }
                    InstrKind::Pure { args, .. } => values.extend(args.iter().copied()),
                    InstrKind::Load { ptr, .. } => values.push(*ptr),
                    InstrKind::Store { ptr, value, .. } => {
                        values.push(*ptr);
                        values.push(*value);
                    }
                    InstrKind::Alloc { count, .. } => values.extend(count.iter().copied()),
                    InstrKind::Dealloc { ptr } => values.push(*ptr),
                    InstrKind::Cleanup { cont } => values.push(*cont),
                    InstrKind::Closure { captures, .. } => {
                        values.extend(captures.iter().map(|capture| capture.value))
                    }
                }
                for value in values {
                    check(value, &format!("instruction {offset}"))?;
                }
            }
            match &block.term {
                Terminator::Ret { value } => check(*value, "return")?,
                Terminator::Br { targets, .. } => {
                    for target in targets {
                        for value in &target.args {
                            check(*value, &format!("branch to {}", target.block))?;
                        }
                    }
                }
                Terminator::Perform { op, args, resume_dest, .. } => {
                    check(*op, "perform op")?;
                    for arg in args {
                        check(arg.value, "perform argument")?;
                    }
                    for value in &resume_dest.args {
                        check(*value, "perform resume")?;
                    }
                }
                Terminator::Install { handlers, body, escape, .. } => {
                    for (_, handler) in handlers {
                        check(*handler, "install handler")?;
                    }
                    for value in body.args.iter().chain(escape.args.iter()) {
                        check(*value, "install target")?;
                    }
                }
                Terminator::Resume { cont, value, .. } => {
                    check(*cont, "resume cont")?;
                    check(*value, "resume value")?;
                }
                Terminator::Unreachable => {}
            }
        }
        Ok(())
    }

    fn leave_function(&mut self, saved: FunctionState) -> Vec<FnBlock> {
        if std::env::var("IRQ_NO_VALIDATE").is_err() {
            if let Err(err) = self.validate_blocks() {
                panic!("IRQ internal error: {err}");
            }
        }
        let blocks = std::mem::replace(&mut self.blocks, saved.blocks);
        self.current = saved.current;
        self.terminated = saved.terminated;
        self.scopes = saved.scopes;
        self.frame = saved.frame;
        self.slots = saved.slots;
        self.block_sigs = saved.block_sigs;
        blocks
    }

    // -----------------------------------------------------------------------
    // Blocks and instructions
    // -----------------------------------------------------------------------

    fn new_block(&mut self) -> BlockId {
        let id = self.blocks.len();
        self.blocks.push(FnBlock {
            region: 0,
            args: Vec::new(),
            attrs: Lens::new(),
            body: Vec::new(),
            term: Terminator::Unreachable,
        });
        id
    }

    /// Declare which variables a block receives as arguments.
    fn set_sig(&mut self, block: BlockId, vars: Vec<VarId>) {
        self.block_sigs.insert(block, vars);
    }

    /// Materialize the argument kinds of `block` from its signature.
    fn fill_block_args(&mut self, block: BlockId) -> LowerResult<()> {
        if !self.blocks[block].args.is_empty() {
            return Ok(());
        }
        let vars = self.block_sigs.get(&block).cloned().unwrap_or_default();
        let mut args = Vec::with_capacity(vars.len());
        for var in &vars {
            let ty = self.frame[*var].clone();
            let kind = self.loose_kind(&ty)?;
            let name = self.fresh_symbol("__v");
            args.push(IrBlockArg { name, kind, attrs: Lens::new() });
        }
        self.blocks[block].args = args;
        Ok(())
    }

    fn switch_to(&mut self, block: BlockId) {
        self.current = block;
        self.terminated = false;
        // A block only starts with its own arguments live; `enter` re-binds
        // them, and any other value must be forwarded explicitly.
        if self.block_sigs.contains_key(&block) {
            self.slots.clear();
        }
    }

    /// Switch to `block` and rebind the variables it receives.  Only a block's
    /// arguments are live at its entry, so stale values are dropped.
    fn enter(&mut self, block: BlockId) {
        self.switch_to(block);
        self.slots.clear();
        let vars = self.block_sigs.get(&block).cloned().unwrap_or_default();
        for (index, var) in vars.iter().enumerate() {
            self.slots.insert(*var, ValueId::Arg(index));
        }
    }

    fn name_of_var(&self, var: VarId) -> String {
        for scope in self.scopes.iter().rev() {
            for (name, binding) in scope.iter().rev() {
                if let Binding::Var(bound) = binding {
                    if *bound == var {
                        return self.name(*name);
                    }
                }
            }
        }
        format!("#var{var}")
    }

    fn new_var(&mut self, ty: Ty) -> VarId {
        self.frame.push(ty);
        self.frame.len() - 1
    }

    /// Variables that currently carry a value in this block, in a stable order.
    ///
    /// Forwarding exactly this set across a branch keeps block signatures and
    /// branch arguments consistent.
    fn visible_vars(&self) -> Vec<VarId> {
        let mut out: Vec<VarId> = self.slots.keys().copied().collect();
        out.sort_unstable();
        out
    }

    fn var_value(&self, var: VarId) -> LowerResult<ValueId> {
        self.slots.get(&var).copied().ok_or_else(|| {
            LowerError::bare(format!(
                "internal: variable {} has no value in block {} (slots: {:?}, kind={:?})",
                self.name_of_var(var),
                self.current,
                {
                    let mut keys: Vec<_> = self.slots.keys().copied().collect();
                    keys.sort_unstable();
                    keys
                },
                self.frame.get(var).map(|ty| ty.describe())
            ))
        })
    }

    /// Materialize `val` into a fresh temporary variable.
    ///
    /// Argument lists may contain expressions that open further basic blocks
    /// (an `if`, an `elim`, ...).  Block-local value ids from an earlier block
    /// are not valid afterwards, so every evaluated argument is parked in a
    /// variable that the later blocks forward automatically.
    fn hold(&mut self, val: Val) -> LowerResult<VarId> {
        let name = self.fresh_symbol("#:arg");
        let ty = val.ty.clone();
        let id = val.id;
        self.bind_name(name, ty, id);
        match self.lookup(name) {
            Some(Binding::Var(var)) => Ok(var),
            _ => Err(LowerError::bare("internal: temporary was not bound")),
        }
    }

    fn reload(&mut self, var: VarId) -> LowerResult<Val> {
        let id = self.var_value(var)?;
        Ok(Val { id, ty: self.frame[var].clone() })
    }

    /// Bind a name to a fresh variable holding `id`.
    fn bind_name(&mut self, name: Symbol, ty: Ty, id: ValueId) {
        let var = self.new_var(ty);
        self.slots.insert(var, id);
        self.scopes.last_mut().expect("a scope is always active").push((name, Binding::Var(var)));
    }

    /// Park `val` in a fresh variable without binding a name for it.
    ///
    /// A [`ValueId`] is block-local: it names an instruction or an argument of
    /// the block that is current when it is produced.  A later binding or body
    /// expression that opens blocks (`if`, `cond`, ...) enters a join block
    /// whose signature only carries the variables live at that point —
    /// dropping every value that was not parked.  Parking puts the value in
    /// `slots`, so `visible_vars` forwards it into the join signature and
    /// `enter` re-binds it to a fresh `ValueId::Arg` valid in the new block.
    fn park(&mut self, val: Val) -> VarId {
        let ty = val.ty.clone();
        let id = val.id;
        let var = self.new_var(ty);
        self.slots.insert(var, id);
        var
    }

    fn set_term(&mut self, term: Terminator) {
        self.blocks[self.current].term = term;
        self.terminated = true;
    }

    fn emit(&mut self, kind: InstrKind) -> ValueId {
        assert!(!self.terminated, "instruction emitted into a terminated block");
        let index = self.blocks[self.current].body.len();
        self.blocks[self.current].body.push(Instr { kind, attrs: Lens::new() });
        ValueId::Instr { instr: index, result: 0 }
    }

    fn emit_unit(&mut self) -> ValueId {
        let kind = self.unit_kind();
        self.emit(InstrKind::Const { value: ConstKind::Unit, kind })
    }

    /// The argument values a branch into `block` must pass.  Blocks are given
    /// their argument lists on first use, when every type is already known.
    fn branch_args(&mut self, block: BlockId) -> LowerResult<Vec<ValueId>> {
        self.fill_block_args(block)?;
        let vars = self.block_sigs.get(&block).cloned().unwrap_or_default();
        let mut args = Vec::with_capacity(vars.len());
        for var in &vars {
            let value = self.var_value(*var)?;
            args.push(value);
        }
        Ok(args)
    }

    fn branch_to(&mut self, block: BlockId) -> LowerResult<()> {
        let args = self.branch_args(block)?;
        self.set_term(Terminator::Br {
            kind: BrKind::Uncond,
            targets: vec![BranchTarget { block, args, attrs: Lens::new() }],
        });
        Ok(())
    }

    fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind(&mut self, name: Symbol, binding: Binding) {
        self.scopes.last_mut().expect("a scope is always active").push((name, binding));
    }

    fn lookup(&self, name: Symbol) -> Option<Binding> {
        for scope in self.scopes.iter().rev() {
            for (bound, binding) in scope.iter().rev() {
                if *bound == name {
                    return Some(binding.clone());
                }
            }
        }
        None
    }

    /// Adapt `val` to `expected`; integers and pointers are interchangeable in
    /// the erased world (a vector slot holds either), so those pairs are cast
    /// instead of rejected.
    fn adjust(&mut self, at: &Ast, val: Val, expected: &Ty) -> LowerResult<Val> {
        if val.ty == *expected || expected.is_unknown() || val.ty.is_unknown() {
            return self.expect(at, &val, expected).map(|_| val);
        }
        let cast = match (&val.ty, expected) {
            (Ty::Int | Ty::Bool, Ty::Opaque) => Some(CastKind::Int2Ptr),
            (Ty::Opaque, Ty::Int) => Some(CastKind::Ptr2Int),
            (Ty::Bool, Ty::Int) => Some(CastKind::ZExt),
            (Ty::Int, Ty::Bool) => Some(CastKind::Trunc),
            _ => None,
        };
        match cast {
            Some(kind) => {
                let target = expected.clone();
                let data_kind = self.kind(&target)?;
                let id = self.emit(InstrKind::Pure {
                    op: PureKind::Cast { kind },
                    args: vec![val.id],
                    tys: vec![data_kind],
                });
                Ok(Val { id, ty: target })
            }
            None => {
                self.expect(at, &val, expected)?;
                Ok(val)
            }
        }
    }

    /// [`Self::adjust`] without a source span (used for implicit coercions at
    /// return positions).
    fn adjust_bare(&mut self, val: Val, expected: &Ty) -> LowerResult<Val> {
        if val.ty == *expected || expected.is_unknown() || val.ty.is_unknown() {
            return Ok(val);
        }
        let cast = match (&val.ty, expected) {
            (Ty::Int | Ty::Bool, Ty::Opaque) => Some(CastKind::Int2Ptr),
            (Ty::Opaque, Ty::Int) => Some(CastKind::Ptr2Int),
            (Ty::Bool, Ty::Int) => Some(CastKind::ZExt),
            (Ty::Int, Ty::Bool) => Some(CastKind::Trunc),
            _ => None,
        };
        match cast {
            Some(kind) => {
                let target = expected.clone();
                let data_kind = self.kind(&target)?;
                let id = self.emit(InstrKind::Pure {
                    op: PureKind::Cast { kind },
                    args: vec![val.id],
                    tys: vec![data_kind],
                });
                Ok(Val { id, ty: target })
            }
            None => Ok(val),
        }
    }

    /// Check that `val` has the `expected` layout, so the emitted instruction
    /// kinds stay consistent with the operand types.
    fn expect(&self, at: &Ast, val: &Val, expected: &Ty) -> LowerResult<()> {
        if val.ty.is_unknown() {
            return Err(LowerError::at(
                at,
                format!(
                    "cannot determine this expression's type: expected {}; add an annotation",
                    expected.describe()
                ),
            ));
        }
        if expected.is_unknown() || val.ty.fits(expected) {
            return Ok(());
        }
        Err(LowerError::at(
            at,
            format!("type mismatch: expected {}, found {}", expected.describe(), val.ty.describe()),
        ))
    }

    // -----------------------------------------------------------------------
    // Bodies
    // -----------------------------------------------------------------------

    fn lower_body(&mut self, forms: &[Ast], expected: Option<&Ty>) -> LowerResult<Flow> {
        let forms: Vec<&Ast> =
            forms.iter().filter(|form| !matches!(form.elem, Elem::Comment(..))).collect();
        let Some((last, init)) = forms.split_last() else {
            let id = self.emit_unit();
            return Ok(Flow::Value(Val { id, ty: Ty::Unit }));
        };
        for form in init {
            if self.is_form(form, "define") {
                self.lower_internal_define(form)?;
                continue;
            }
            if let Flow::Jump = self.lower_expr(form, None)? {
                return Err(LowerError::at(
                    form,
                    "unreachable code after a control transfer in a sequential block",
                ));
            }
        }
        self.lower_expr(last, expected)
    }

    fn lower_internal_define(&mut self, form: &Ast) -> LowerResult<()> {
        let (index, target, _) = self.define_parts(form)?;
        let trailing = &self.parts(form)[index..];
        if self.parse_fn_header(&target, trailing)?.is_some() {
            return Err(LowerError::at(
                form,
                "internal function definitions are not lowered yet; use named let or letrec",
            ));
        }
        let Some((name, _)) = self.value_target(&target) else {
            return Err(LowerError::at(&target, "unsupported define target"));
        };
        let (declared, expr) = self.value_parts(form, trailing)?;
        let Some(expr) = expr else {
            return Err(LowerError::at(form, "define is missing its value"));
        };
        let expected = (!declared.is_unknown()).then(|| declared.clone());
        let flow = self.lower_expr(expr, expected.as_ref())?;
        let val = match flow {
            Flow::Value(val) => val,
            Flow::Jump => return Ok(()),
        };
        let ty = if declared.is_unknown() { val.ty } else { declared };
        self.bind_name(name, ty, val.id);
        Ok(())
    }

    // -----------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------

    fn lower_expr(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        match &ast.elem {
            Elem::Comment(..) => {
                let id = self.emit_unit();
                Ok(Flow::Value(Val { id, ty: Ty::Unit }))
            }
            Elem::Lit(lit) => self.lower_literal(ast, lit),
            Elem::Ident(symbol) => self.lower_ident(ast, *symbol),
            Elem::List(_) => self.lower_list(ast, expected),
        }
    }

    fn lower_literal(&mut self, _ast: &Ast, lit: &Lit) -> LowerResult<Flow> {
        let (const_kind, ty) = match lit {
            Lit::Int(value) => (ConstKind::Int(*value), Ty::Int),
            Lit::Float(value) => (ConstKind::Float(*value), Ty::Float),
            Lit::Bool(value) => (ConstKind::Bool(*value), Ty::Bool),
            Lit::Char(value) => (ConstKind::Int(*value as i64), Ty::Int),
            Lit::Str(text) => {
                let kind = self.kind(&Ty::Opaque)?;
                let id = self.emit(InstrKind::Const {
                    value: ConstKind::Bytes(text.clone().into_bytes().into_boxed_slice()),
                    kind,
                });
                return Ok(Flow::Value(Val { id, ty: Ty::Opaque }));
            }
        };
        let kind = self.kind(&ty)?;
        let id = self.emit(InstrKind::Const { value: const_kind, kind });
        Ok(Flow::Value(Val { id, ty }))
    }

    fn lower_ident(&mut self, ast: &Ast, symbol: Symbol) -> LowerResult<Flow> {
        if let Some(binding) = self.lookup(symbol) {
            return match binding {
                Binding::Var(var) => {
                    let id = self.var_value(var)?;
                    Ok(Flow::Value(Val { id, ty: self.frame[var].clone() }))
                }
                Binding::Join { .. } | Binding::Loop { .. } => Err(LowerError::at(
                    ast,
                    "a join block is not a first-class value in this milestone",
                )),
            };
        }
        if self.funcs.contains_key(&symbol) {
            // A global function in *value* position becomes a forwarding
            // closure: the `(fn ...)` ABI passes the environment first, so a
            // bare module-level pointer would shift the real arguments (the
            // self-hosted elaborator builds the same wrapper in `elab-fn-value`).
            return self.lower_fn_forward(ast, symbol);
        }
        if let Some(ty) = self.values.get(&symbol).cloned() {
            // A module-level value is evaluated by calling its thunk.
            let ret = self.loose_kind(&ty)?;
            let id = self.emit(InstrKind::Call {
                func: Callee::Mod(symbol),
                tail: false,
                args: Vec::new(),
                ret,
            });
            return Ok(Flow::Value(Val { id, ty }));
        }
        Err(LowerError::at(ast, format!("unbound identifier {}", self.name(symbol))))
    }

    fn lower_list(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.is_empty() {
            return Err(LowerError::at(
                ast,
                "bare () is not an expression literal; write (Unit) for the unit value",
            ));
        }
        let Some(head) = items.first().and_then(|item| item.as_ident()) else {
            return self.lower_app(ast, expected);
        };
        let name = self.name(head);
        match name.as_str() {
            "when" | "unless" | "cond" | "and" | "or" | "->" | "doto" => {
                let desugared = self.desugar(ast, &name)?;
                self.lower_expr(&desugared, expected)
            }
            "if" => self.lower_if(ast, expected),
            "begin" => {
                let start =
                    if items.get(1).map(|item| self.is_kw(item, "#:return")).unwrap_or(false) {
                        3
                    } else {
                        1
                    };
                let body = items.get(start..).unwrap_or(&[]);
                self.lower_body(body, expected)
            }
            "let" => self.lower_let(ast, expected),
            "letrec" => self.lower_letrec(ast, expected),
            "lambda" => self.lower_lambda_expr(ast, expected),
            "elim" => self.lower_elim(ast, expected),
            "set!" => self.lower_set(ast),
            "replace" => self.lower_replace(ast),
            "get" | ".*" => self.lower_get(ast),
            "." => self.lower_dot(ast),
            ".&" | "&" | ".&!" | "&!" | "&*" => self.lower_borrow(ast),
            ":" => {
                let Some(expr) = items.get(1) else {
                    return Err(LowerError::at(ast, ": expects an expression"));
                };
                let Some(type_ast) = items.get(2) else {
                    return Err(LowerError::at(ast, ": expects a type"));
                };
                let ty = self.ty_from_ast(type_ast);
                let expected = (!ty.is_unknown()).then_some(ty);
                self.lower_expr(expr, expected.as_ref())
            }
            "end-reg" => self.lower_body(items.get(2..).unwrap_or(&[]), expected),
            "manual-proof" | "fn:ptr" => {
                // `(manual-proof ["reason"] body...)`: a leading reason string is
                // audit documentation, not an evaluated expression.
                let mut body = &items[1..];
                if body.len() >= 2 {
                    if let Elem::Lit(Lit::Str(_)) = &body[0].elem {
                        body = &body[1..];
                    }
                }
                self.lower_body(body, expected)
            }
            "abort-process" => {
                if let Some(message) = items.get(1) {
                    let value = self.require_value(message, Some(&Ty::Opaque))?;
                    let value = self.coerce(message, value, Prim::Str)?;
                    self.emit_host_call("irq_abort", vec![value], Ty::Unit)?;
                } else {
                    let kind = self.kind(&Ty::Int)?;
                    let code = self.emit(InstrKind::Const { value: ConstKind::Int(1), kind });
                    self.emit_host_call("irq_exit", vec![Val { id: code, ty: Ty::Int }], Ty::Unit)?;
                }
                self.set_term(Terminator::Unreachable);
                Ok(Flow::Jump)
            }
            "define" => Err(LowerError::at(
                ast,
                "define is only allowed at the top level or at the start of a block",
            )),
            "with-alg" | "with-alg*" => self.lower_with_alg(ast, expected),
            "call/alg" => self.lower_call_alg(ast, expected),
            "continue" => self.lower_continue(ast),
            "define-type" | "define-sig" | "define-alg" | "algebra" | "node" | "transit!"
            | "ref:proj" | "ref:dyn" | "import" | "export" | "module" | "extern" => {
                Err(LowerError::at(ast, format!("{name} is not allowed here")))
            }
            _ => self.lower_app(ast, expected),
        }
    }

    fn require_value(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Val> {
        match self.lower_expr(ast, expected)? {
            Flow::Value(val) => Ok(val),
            Flow::Jump => {
                Err(LowerError::at(ast, "expression transfers control and has no value here"))
            }
        }
    }

    fn lower_if(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() != 4 {
            return Err(LowerError::at(ast, "if expects a condition, a then and an else branch"));
        }
        let cond = self.require_value(&items[1], Some(&Ty::Bool))?;
        self.expect(&items[1], &cond, &Ty::Bool)?;

        let forward = self.visible_vars();
        let then_block = self.new_block();
        self.set_sig(then_block, forward.clone());
        let else_block = self.new_block();
        self.set_sig(else_block, forward.clone());
        let result_var = self.new_var(Ty::Unknown);
        let join_block = self.new_block();
        let mut join_sig = vec![result_var];
        join_sig.extend(forward.iter().copied());
        self.set_sig(join_block, join_sig);
        self.fill_block_args(then_block)?;
        self.fill_block_args(else_block)?;

        let then_args = self.branch_args(then_block)?;
        let else_args = self.branch_args(else_block)?;
        self.set_term(Terminator::Br {
            kind: BrKind::Boolean { cond: cond.id },
            targets: vec![
                BranchTarget { block: then_block, args: then_args, attrs: Lens::new() },
                BranchTarget { block: else_block, args: else_args, attrs: Lens::new() },
            ],
        });

        self.enter(then_block);
        let then_flow = self.lower_expr(&items[2], expected)?;
        let then_end = self.current;
        self.enter(else_block);
        let else_flow = self.lower_expr(&items[3], expected)?;
        let else_end = self.current;

        let (join_ty, then_val, else_val) = match (then_flow, else_flow) {
            (Flow::Value(then_val), Flow::Value(else_val)) => {
                if !then_val.ty.is_unknown()
                    && !else_val.ty.is_unknown()
                    && then_val.ty != else_val.ty
                {
                    return Err(LowerError::at(
                        ast,
                        format!(
                            "if branches have different types: {} vs {}",
                            then_val.ty.describe(),
                            else_val.ty.describe()
                        ),
                    ));
                }
                let join_ty = if then_val.ty.is_unknown() {
                    else_val.ty.clone()
                } else {
                    then_val.ty.clone()
                };
                (join_ty, Some(then_val), Some(else_val))
            }
            (Flow::Value(then_val), Flow::Jump) => (then_val.ty.clone(), Some(then_val), None),
            (Flow::Jump, Flow::Value(else_val)) => (else_val.ty.clone(), None, Some(else_val)),
            (Flow::Jump, Flow::Jump) => {
                self.switch_to(join_block);
                self.set_term(Terminator::Unreachable);
                return Ok(Flow::Jump);
            }
        };
        let join_ty = match (join_ty, expected) {
            (ty, _) if !ty.is_unknown() => ty,
            (_, Some(expected)) => expected.clone(),
            (ty, _) => ty,
        };
        self.frame[result_var] = join_ty.clone();
        self.fill_block_args(join_block)?;
        if let Some(val) = then_val {
            self.enter(then_end);
            self.slots.insert(result_var, val.id);
            self.branch_to(join_block)?;
        }
        if let Some(val) = else_val {
            self.enter(else_end);
            self.slots.insert(result_var, val.id);
            self.branch_to(join_block)?;
        }
        self.enter(join_block);
        let id = self.var_value(result_var)?;
        Ok(Flow::Value(Val { id, ty: join_ty }))
    }

    /// `let` and named `let`.
    fn lower_let(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() < 3 {
            return Err(LowerError::at(ast, "let expects bindings and a body"));
        }
        let mut index = 1;
        let named = if items[index].as_ident().is_some() && items[index + 1].is_list() {
            let name = items[index].as_ident().expect("checked");
            index += 1;
            Some(name)
        } else {
            None
        };
        let Some(bindings) = items.get(index).and_then(|item| item.as_list()) else {
            return Err(LowerError::at(ast, "let expects a binding list"));
        };
        let body = &items[index + 1..];
        if body.is_empty() {
            return Err(LowerError::at(ast, "let needs a body"));
        }
        let Some(loop_name) = named else {
            // `let` is sequential (`let*`): each binding is in scope for every
            // later initializer and for the body.
            self.push_scope();
            self.lower_bindings(bindings)?;
            let flow = self.lower_body(body, expected);
            self.pop_scope();
            return flow;
        };

        // Named let: the loop parameters live in heap boxes, so a recursive
        // call never has to forward argument values across blocks (a nested
        // block inside an argument would otherwise invalidate them).  The
        // initializers are still sequential, so they are lowered in a
        // temporary scope that is closed before the loop body.
        self.push_scope();
        let decls = self.lower_bindings(bindings)?;
        let forward = self.visible_vars();
        let mut boxes: Vec<(Symbol, Ty, VarId)> = Vec::with_capacity(decls.len());
        for (symbol, var) in &decls {
            // Re-read through the parked variable: the id produced while
            // lowering the initializer may already belong to an earlier block.
            let val = self.reload(*var)?;
            let kind = self.kind(&val.ty)?;
            let slot = self.emit(InstrKind::Alloc { space: DataSpace::Local, kind, count: None });
            self.emit(InstrKind::Store { ptr: slot, value: val.id, kind });
            let name = self.fresh_symbol(&format!("{}_box", self.name(*symbol)));
            self.bind_name(name, Ty::Ref(Box::new(val.ty.clone())), slot);
            let var = match self.lookup(name) {
                Some(Binding::Var(var)) => var,
                _ => return Err(LowerError::bare("internal: missing loop box")),
            };
            boxes.push((*symbol, val.ty.clone(), var));
        }
        self.pop_scope();

        let loop_block = self.new_block();
        let mut loop_sig = forward.clone();
        loop_sig.extend(boxes.iter().map(|(_, _, var)| *var));
        self.set_sig(loop_block, loop_sig);
        self.fill_block_args(loop_block)?;
        self.branch_to(loop_block)?;
        self.enter(loop_block);

        self.push_scope();
        let boxed: Vec<(Symbol, Ty, VarId)> = boxes.clone();
        for (symbol, ty, var) in boxed {
            let ptr = self.var_value(var)?;
            let kind = self.kind(&ty)?;
            let loaded = self.emit(InstrKind::Load { ptr, kind });
            self.bind_name(symbol, ty, loaded);
        }
        self.bind(
            loop_name,
            Binding::Loop {
                block: loop_block,
                boxes: boxes.iter().map(|(_, ty, var)| (*var, ty.clone())).collect(),
            },
        );

        let flow = self.lower_body(body, expected)?;
        let result_var = self.new_var(Ty::Unknown);
        let join_block = self.new_block();
        let mut join_sig = vec![result_var];
        join_sig.extend(forward.iter().copied());
        self.set_sig(join_block, join_sig);

        let mut join_ty = Ty::Unknown;
        let mut join_used = false;
        if let Flow::Value(val) = flow {
            if !self.terminated {
                join_ty = val.ty.clone();
                self.slots.insert(result_var, val.id);
                join_used = true;
            }
        }
        self.pop_scope();
        if !join_used {
            self.switch_to(join_block);
            self.set_term(Terminator::Unreachable);
            return Ok(Flow::Jump);
        }
        let join_ty = match (join_ty, expected) {
            (ty, _) if !ty.is_unknown() => ty,
            (_, Some(expected)) => expected.clone(),
            (ty, _) => ty,
        };
        self.frame[result_var] = join_ty.clone();
        self.fill_block_args(join_block)?;
        self.branch_to(join_block)?;
        self.enter(join_block);
        let id = self.var_value(result_var)?;
        Ok(Flow::Value(Val { id, ty: join_ty }))
    }

    /// `letrec`: local join blocks whose exits return from the enclosing function.
    fn lower_letrec(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() < 3 {
            return Err(LowerError::at(ast, "letrec expects declarations and a body"));
        }
        let Some(decls) = items[1].as_list() else {
            return Err(LowerError::at(&items[1], "letrec expects a declaration list"));
        };
        struct Decl {
            name: Symbol,
            params: Vec<(Symbol, Ty)>,
            ret: Option<Ty>,
            body: Vec<Ast>,
        }
        let mut functions = Vec::with_capacity(decls.len());
        for decl in decls {
            let Some(parts) = decl.as_list() else {
                return Err(LowerError::at(decl, "malformed letrec declaration"));
            };
            // `[(f params...) Ret] body...` carries the return type inline;
            // the bare `(f params...) Ret? body...` header may spell it as the
            // first form after the header.  Which one it is depends only on
            // whether the header's first child is itself a list.
            let Some(target) = parts.first() else {
                return Err(LowerError::at(decl, "malformed letrec header"));
            };
            let Some((header, inline)) = fn_header(target) else {
                return Err(LowerError::at(decl, "malformed letrec header"));
            };
            let inline_ret = inline.map(|item| self.ty_from_ast(item));
            let body_start = 1usize;
            let Some(name) = header.first().and_then(|item| item.as_ident()) else {
                return Err(LowerError::at(decl, "malformed letrec header"));
            };
            let mut params = Vec::new();
            for param in &header[1..] {
                let Some(param) = self.param(param)? else {
                    return Err(LowerError::at(decl, "malformed letrec parameter"));
                };
                params.push(param);
            }
            let mut body = &parts[body_start..];
            let ret = if let Some(ret) = inline_ret {
                Some(ret)
            } else if body.len() >= 2 && self.looks_like_type(&body[0]) {
                let ty = self.ty_from_ast(&body[0]);
                body = &body[1..];
                Some(ty)
            } else {
                None
            };
            functions.push(Decl { name, params, ret, body: body.to_vec() });
        }

        let entry_block = self.current;
        let forward = self.visible_vars();
        self.push_scope();
        let mut blocks = Vec::with_capacity(functions.len());
        for decl in &functions {
            let block = self.new_block();
            let mut param_vars = Vec::with_capacity(decl.params.len());
            for (_, ty) in &decl.params {
                param_vars.push(self.new_var(ty.clone()));
            }
            let mut sig = param_vars.clone();
            sig.extend(forward.iter().copied());
            self.set_sig(block, sig);
            self.fill_block_args(block)?;
            self.bind(decl.name, Binding::Join { block, params: param_vars.len() });
            blocks.push((block, param_vars));
        }

        for (decl, (block, param_vars)) in functions.iter().zip(&blocks) {
            self.enter(*block);
            self.push_scope();
            for ((param, _), var) in decl.params.iter().zip(param_vars) {
                self.bind(*param, Binding::Var(*var));
            }
            let expected_ret = decl.ret.clone().or_else(|| expected.cloned());
            let flow = self.lower_body(&decl.body, expected_ret.as_ref())?;
            self.pop_scope();
            if let Flow::Value(val) = flow {
                if !self.terminated {
                    // A join point's value is the enclosing function's result.
                    let id = val.id;
                    self.set_term(Terminator::Ret { value: id });
                }
            }
        }

        self.enter(entry_block);
        let flow = self.lower_body(&items[2..], expected);
        self.pop_scope();
        flow
    }

    fn lower_bindings(&mut self, bindings: &[Ast]) -> LowerResult<Vec<(Symbol, VarId)>> {
        let mut decls = Vec::with_capacity(bindings.len());
        for binding in bindings {
            let Some(parts) = binding.as_list() else {
                return Err(LowerError::at(binding, "malformed let binding"));
            };
            if parts.len() < 2 {
                return Err(LowerError::at(binding, "malformed let binding"));
            }
            // `(pat (#:of Type)? expr)`: the optional `#:of Type` annotation
            // follows the binding pattern.  A `#:of` in that slot is always the
            // annotation, so a missing or extra part is an error rather than a
            // binding whose initializer is the tag itself.
            let annotated = parts.len() >= 2
                && parts[1].as_ident().map(|symbol| self.name(symbol)).as_deref() == Some("#:of");
            if annotated && parts.len() != 4 {
                return Err(LowerError::at(
                    binding,
                    "malformed `#:of` binding: write (pattern #:of Type expr)",
                ));
            }
            let (pattern, declared, expr): (&Ast, Option<Ty>, &Ast) = if annotated {
                let ty = self.ty_from_ast(&parts[2]);
                (&parts[0], Some(ty), &parts[3])
            } else if parts.len() == 2 {
                (&parts[0], None, &parts[1])
            } else {
                return Err(LowerError::at(binding, "malformed let binding"));
            };
            let expected = declared.filter(|ty| !ty.is_unknown());
            // A destructuring pattern: `((Point x y) expr)`.
            if let Elem::List(pat) = &pattern.elem {
                let Some(head) = pat.first().and_then(|item| item.as_ident()) else {
                    return Err(LowerError::at(
                        pattern,
                        "destructuring and lease bindings are not lowered yet",
                    ));
                };
                // `([x Int] e)` — the old bracketed annotation — reads here as a
                // one-field destructuring pattern.  Name the real problem instead
                // of failing later with "destructuring needs a product".
                if pat.len() == 2
                    && !self.constructors.contains_key(&head)
                    && self.looks_like_type(&pat[1])
                {
                    return Err(LowerError::at(
                        pattern,
                        "bracketed type annotations were removed; \
                         write (x #:of Type expr) or ((Ctor x) expr)",
                    ));
                }
                let name = self.name(head);
                if name == "lease" {
                    return Err(LowerError::at(pattern, "lease bindings are not lowered yet"));
                }
                let value = self.require_value(expr, expected.as_ref())?;
                // Park the whole value, then project and bind each pattern name
                // at once, so later initializers and the body can see it.
                let whole = self.park(value);
                let base = self.reload(whole)?;
                for (offset, binding) in pat.iter().skip(1).enumerate() {
                    let Some(binding) = binding.as_ident() else {
                        return Err(LowerError::at(binding, "unsupported destructuring pattern"));
                    };
                    let Ty::Nominal(path) = base.ty.clone() else {
                        return Err(LowerError::at(pattern, "destructuring needs a product"));
                    };
                    let Some(fields) = self
                        .types
                        .values()
                        .find(|info| info.path == path)
                        .and_then(|info| info.fields.clone())
                    else {
                        return Err(LowerError::at(pattern, "destructuring needs a product"));
                    };
                    let Some((field_name, ty)) = fields.get(offset).cloned() else {
                        return Err(LowerError::at(
                            pattern,
                            "destructuring pattern has too many names",
                        ));
                    };
                    let kind = self.kind(&ty)?;
                    let id = self.emit(InstrKind::Pure {
                        op: PureKind::Proj { mode: AccessMode::Value, field: field_name },
                        args: vec![base.id],
                        tys: vec![kind],
                    });
                    let var = self.park(Val { id, ty });
                    self.bind(binding, Binding::Var(var));
                    decls.push((binding, var));
                }
                continue;
            }
            let Elem::Ident(symbol) = &pattern.elem else {
                return Err(LowerError::at(pattern, "malformed let binding"));
            };
            let name = *symbol;
            let mut val = self.require_value(expr, expected.as_ref())?;
            if let Some(expected) = &expected {
                val = self.adjust(expr, val, expected)?;
            }
            let ty = match &expected {
                Some(ty) => ty.clone(),
                None => val.ty,
            };
            let var = self.park(Val { id: val.id, ty });
            self.bind(name, Binding::Var(var));
            decls.push((name, var));
        }
        Ok(decls)
    }

    fn lower_lambda_expr(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        let mut index = 1;
        if items.get(index).map(|item| self.is_kw(item, "#:escape")).unwrap_or(false) {
            index += 1;
        }
        while index < items.len() {
            let flag = items[index].as_ident().map(|symbol| self.name(symbol));
            match flag.as_deref() {
                Some("#:forall") | Some("#:row") | Some("#:mod") | Some("#:reg") => index += 2,
                _ => break,
            }
        }
        let Some(params_list) = items.get(index).and_then(|item| item.as_list()) else {
            return Err(LowerError::at(ast, "lambda expects a parameter list"));
        };
        let mut params = Vec::with_capacity(params_list.len());
        for param in params_list {
            let Some(param) = self.param(param)? else {
                return Err(LowerError::at(ast, "malformed lambda parameter"));
            };
            params.push(param);
        }
        let body = &items[index + 1..];
        if body.is_empty() {
            return Err(LowerError::at(ast, "lambda needs a body"));
        }
        // The expectation on a lambda *expression* is its own closure type
        // (`(fn A B)`), never the body's return type: a `(fn ...)` expectation
        // carries no parameter/return information, so infer the body instead.
        let ret = match expected {
            Some(ty) if !matches!(ty, Ty::Fn(_)) => ty.clone(),
            _ => Ty::Unknown,
        };
        let (entry, captures, _body_ty) = self.lower_lambda(&params, body, &ret)?;
        let ty = Ty::Fn(FuncSpace::Closure);
        let kind = self.kind(&ty)?;
        let id = self.emit(InstrKind::Closure { entry, captures, kind, escape: true });
        Ok(Flow::Value(Val { id, ty }))
    }

    /// Lower a lambda into its own outlined block graph.
    fn lower_lambda(
        &mut self,
        params: &[(Symbol, Ty)],
        body: &[Ast],
        expected: &Ty,
    ) -> LowerResult<(BlockId, Vec<CaptureArg>, Ty)> {
        self.lower_closure(params, body, Finish::Return, expected)
    }

    /// A global function used as a *value*: outline a forwarding closure whose
    /// body is `(global p0 p1 ...)`, so the value has the `(fn ...)` closure
    /// ABI (`{ fn, env }`, environment passed first) that `(fn ...)` annotations
    /// promise.  Direct calls never reach here — `lower_app` dispatches them
    /// through `Callee::Mod`.
    fn lower_fn_forward(&mut self, ast: &Ast, symbol: Symbol) -> LowerResult<Flow> {
        let sig = self
            .funcs
            .get(&symbol)
            .cloned()
            .ok_or_else(|| LowerError::at(ast, "not a function"))?;
        let params: Vec<(Symbol, Ty)> = sig
            .params
            .iter()
            .enumerate()
            .map(|(index, ty)| (self.fresh_symbol(&format!("$fwd{index}_")), ty.clone()))
            .collect();
        // `(global p0 p1 ...)` — the fresh parameter symbols re-intern to the
        // same names `mk_ident` produces, so lookup inside the body matches.
        let mut items = Vec::with_capacity(params.len() + 1);
        items.push(self.mk_ident(ast.span, &self.name(symbol)));
        for (name, _) in &params {
            items.push(self.mk_ident(ast.span, &self.name(*name)));
        }
        let body = vec![self.mk_list(ast.span, items)];
        let (entry, captures, _) = self.lower_closure(&params, &body, Finish::Return, &sig.ret)?;
        let ty = Ty::Fn(FuncSpace::Closure);
        let kind = self.kind(&ty)?;
        let id = self.emit(InstrKind::Closure { entry, captures, kind, escape: true });
        Ok(Flow::Value(Val { id, ty }))
    }

    /// Lower a closure body, ending it according to `finish`.
    fn lower_closure(
        &mut self,
        params: &[(Symbol, Ty)],
        body: &[Ast],
        finish: Finish,
        expected: &Ty,
    ) -> LowerResult<(BlockId, Vec<CaptureArg>, Ty)> {
        let captures = self.free_variables(body);
        let mut capture_args = Vec::with_capacity(captures.len());
        let mut entry_params = Vec::with_capacity(captures.len() + params.len());
        for symbol in &captures {
            match self.lookup(*symbol) {
                Some(Binding::Var(var)) => {
                    let id = self.var_value(var)?;
                    capture_args.push(CaptureArg { value: id, attrs: Lens::new() });
                    entry_params.push((*symbol, self.frame[var].clone()));
                }
                Some(Binding::Join { .. }) | Some(Binding::Loop { .. }) => {
                    return Err(LowerError::bare(
                        "cannot capture a loop or join block in a closure in this milestone",
                    ));
                }
                None => {
                    return Err(LowerError::bare(format!(
                        "internal: {} was not captured",
                        self.name(*symbol)
                    )));
                }
            }
        }
        entry_params.extend(params.iter().cloned());

        let saved = self.enter_function();
        let entry = self.open_entry(&entry_params)?;
        debug_assert_eq!(entry, 0);

        let expected_opt = (!expected.is_unknown()).then(|| expected.clone());
        let flow = self.lower_body(body, expected_opt.as_ref())?;
        let ty = match flow {
            Flow::Value(val) => {
                if !self.terminated {
                    match &finish {
                        Finish::Return => {
                            self.set_term(Terminator::Ret { value: val.id });
                        }
                        Finish::Escape => {
                            let boxed = self.box_value(val.clone())?;
                            self.set_term(Terminator::Ret { value: boxed.id });
                        }
                        Finish::Resume { k, target } => {
                            self.action_resume(*k, target, val.clone())?;
                        }
                    }
                }
                val.ty.clone()
            }
            Flow::Jump => expected_opt.clone().unwrap_or(Ty::Unit),
        };
        let mut lambda_blocks = self.leave_function(saved);
        // The outlined block graph joins the enclosing function's block list, so
        // its block references must be shifted by the insertion point.
        let base = self.blocks.len();
        shift_block_ids(&mut lambda_blocks, base);
        self.blocks.extend(lambda_blocks);

        let ty = if ty.is_unknown() { expected_opt.unwrap_or(Ty::Unknown) } else { ty };
        Ok((base + entry, capture_args, ty))
    }

    fn lower_set(&mut self, ast: &Ast) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() != 3 {
            return Err(LowerError::at(ast, "set! expects a place and a value"));
        }
        let place = &items[1];
        if let Some(symbol) = place.as_ident() {
            let Some(binding) = self.lookup(symbol) else {
                return Err(LowerError::at(place, "set! of an unknown place"));
            };
            match binding {
                Binding::Var(var) => {
                    let ty = self.frame[var].clone();
                    if let Ty::Ref(inner) = ty {
                        let ptr = self.var_value(var)?;
                        let kind = self.kind(&inner)?;
                        let value = self.require_value(&items[2], Some(&inner))?;
                        self.expect(&items[2], &value, &inner)?;
                        self.emit(InstrKind::Store { ptr, value: value.id, kind });
                    } else {
                        // Plain locals are SSA values: rebinding is the only
                        // mutation the bootstrap supports.
                        let expected = (!ty.is_unknown()).then(|| ty.clone());
                        let value = self.require_value(&items[2], expected.as_ref())?;
                        if let Some(expected) = expected {
                            self.expect(&items[2], &value, &expected)?;
                        }
                        self.slots.insert(var, value.id);
                    }
                }
                Binding::Join { .. } | Binding::Loop { .. } => {
                    return Err(LowerError::at(place, "cannot assign to a loop or join block"));
                }
            }
            let id = self.emit_unit();
            return Ok(Flow::Value(Val { id, ty: Ty::Unit }));
        }
        if self.is_form(place, ".") {
            return self.lower_set_path(ast, place);
        }
        let target = self.require_value(place, None)?;
        let Ty::Ref(inner) = target.ty.clone() else {
            return Err(LowerError::at(place, "set! needs a reference-valued place"));
        };
        let kind = self.kind(&inner)?;
        let value = self.require_value(&items[2], Some(&inner))?;
        self.expect(&items[2], &value, &inner)?;
        self.emit(InstrKind::Store { ptr: target.id, value: value.id, kind });
        let id = self.emit_unit();
        Ok(Flow::Value(Val { id, ty: Ty::Unit }))
    }

    fn lower_replace(&mut self, ast: &Ast) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() != 3 {
            return Err(LowerError::at(ast, "replace expects a reference and a value"));
        }
        let reference = self.require_value(&items[1], None)?;
        let Ty::Ref(inner) = reference.ty.clone() else {
            return Err(LowerError::at(&items[1], "replace needs a reference"));
        };
        let kind = self.kind(&inner)?;
        let old = self.emit(InstrKind::Load { ptr: reference.id, kind });
        let value = self.require_value(&items[2], Some(&inner))?;
        self.expect(&items[2], &value, &inner)?;
        self.emit(InstrKind::Store { ptr: reference.id, value: value.id, kind });
        Ok(Flow::Value(Val { id: old, ty: inner.as_ref().clone() }))
    }

    fn lower_get(&mut self, ast: &Ast) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() != 2 {
            return Err(LowerError::at(ast, "get expects a reference"));
        }
        let reference = self.require_value(&items[1], None)?;
        let Ty::Ref(inner) = reference.ty else {
            return Err(LowerError::at(&items[1], "get needs a reference"));
        };
        let kind = self.kind(&inner)?;
        let id = self.emit(InstrKind::Load { ptr: reference.id, kind });
        Ok(Flow::Value(Val { id, ty: inner.as_ref().clone() }))
    }

    fn lower_borrow(&mut self, ast: &Ast) -> LowerResult<Flow> {
        let items = self.parts(ast);
        let mut index = 1;
        if items.get(index).map(|item| self.is_kw(item, "#:reg")).unwrap_or(false) {
            index += 2;
        }
        let Some(target) = items.get(index) else {
            return Err(LowerError::at(ast, "borrow expects an expression"));
        };
        let val = self.require_value(target, None)?;
        if let Ty::Ref(_) = val.ty {
            // Reborrowing a reference is an identity operation in the IR.
            return Ok(Flow::Value(val));
        }
        let kind = self.kind(&val.ty)?;
        let slot = self.emit(InstrKind::Alloc { space: DataSpace::Local, kind, count: None });
        self.emit(InstrKind::Store { ptr: slot, value: val.id, kind });
        Ok(Flow::Value(Val { id: slot, ty: Ty::Ref(Box::new(val.ty)) }))
    }

    fn lower_dot(&mut self, ast: &Ast) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() < 3 {
            return Err(LowerError::at(ast, ". expects a target and an accessor"));
        }
        let mut current = self.require_value(&items[1], None)?;
        for accessor in &items[2..] {
            let Some(symbol) = accessor.as_ident() else {
                return Err(LowerError::at(accessor, "unsupported accessor"));
            };
            let name = self.name(symbol);
            if name == "*" || name == ".*" {
                let Ty::Ref(inner) = current.ty.clone() else {
                    return Err(LowerError::at(accessor, "* needs a reference"));
                };
                let kind = self.kind(&inner)?;
                let id = self.emit(InstrKind::Load { ptr: current.id, kind });
                current = Val { id, ty: inner.as_ref().clone() };
            } else {
                current = self.project_field(accessor, current, symbol)?;
            }
        }
        Ok(Flow::Value(current))
    }

    fn project_field(&mut self, at: &Ast, base: Val, field: Symbol) -> LowerResult<Val> {
        let Ty::Nominal(path) = base.ty.clone() else {
            return Err(LowerError::at(
                at,
                format!(". projection needs a product value, found {}", base.ty.describe()),
            ));
        };
        let Some(fields) =
            self.types.values().find(|info| info.path == path).and_then(|info| info.fields.clone())
        else {
            return Err(LowerError::at(at, "projection on a non-product type"));
        };
        let Some((_, ty)) = fields.iter().find(|(name, _)| *name == field) else {
            return Err(LowerError::at(at, format!("unknown field {}", self.name(field))));
        };
        let ty = ty.clone();
        let kind = self.kind(&ty)?;
        let id = self.emit(InstrKind::Pure {
            op: PureKind::Proj { mode: AccessMode::Value, field },
            args: vec![base.id],
            tys: vec![kind],
        });
        Ok(Val { id, ty })
    }

    fn lower_elim(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() < 3 {
            return Err(LowerError::at(ast, "elim expects a scrutinee and clauses"));
        }
        let scrutinee = self.require_value(&items[1], None)?;
        let Ty::Nominal(path) = scrutinee.ty.clone() else {
            return Err(LowerError::at(&items[1], "elim is only lowered for nominal types"));
        };
        let Some(info) = self.types.values().find(|info| info.path == path).cloned() else {
            return Err(LowerError::at(ast, "elim on an unknown type"));
        };

        // Irrefutable single-constructor elimination: project and continue.
        if let Some(fields) = info.fields.clone() {
            let clause = &items[2];
            let Some(parts) = clause.as_list() else {
                return Err(LowerError::at(clause, "malformed elim clause"));
            };
            let Some(pattern) = parts.first().and_then(|item| item.as_list()) else {
                return Err(LowerError::at(clause, "malformed elim pattern"));
            };
            self.push_scope();
            for (offset, pattern_arg) in pattern.iter().skip(1).enumerate() {
                let Some(binding) = pattern_arg.as_ident() else {
                    return Err(LowerError::at(pattern_arg, "unsupported pattern"));
                };
                let Some((field_name, ty)) = fields.get(offset) else {
                    return Err(LowerError::at(pattern_arg, "product pattern has too many fields"));
                };
                let kind = self.kind(ty)?;
                let id = self.emit(InstrKind::Pure {
                    op: PureKind::Proj { mode: AccessMode::Value, field: *field_name },
                    args: vec![scrutinee.id],
                    tys: vec![kind],
                });
                let ty = ty.clone();
                self.bind_name(binding, ty, id);
            }
            let flow = self.lower_body(&parts[1..], expected);
            self.pop_scope();
            return flow;
        }

        let Some(variants) = info.variants.clone() else {
            return Err(LowerError::at(ast, "elim on a non-algebraic type"));
        };
        // variant -> (body, pattern argument names)
        let mut clauses: HashMap<Symbol, (&[Ast], Vec<Ast>)> = HashMap::new();
        let mut wildcard: Option<&[Ast]> = None;
        for clause in &items[2..] {
            let Some(parts) = clause.as_list() else {
                return Err(LowerError::at(clause, "malformed elim clause"));
            };
            let Some(pattern) = parts.first() else {
                return Err(LowerError::at(clause, "malformed elim clause"));
            };
            match &pattern.elem {
                Elem::Ident(symbol) if self.name(*symbol) == "_" => {
                    wildcard = Some(&parts[1..]);
                }
                Elem::List(pattern_parts) => {
                    let Some(name) = pattern_parts.first().and_then(|item| item.as_ident()) else {
                        return Err(LowerError::at(pattern, "malformed elim pattern"));
                    };
                    clauses.insert(name, (&parts[1..], pattern_parts[1..].to_vec()));
                }
                _ => {
                    return Err(LowerError::at(
                        pattern,
                        "scalar elim patterns are not lowered yet",
                    ));
                }
            }
        }

        let forward = self.visible_vars();
        let scrutinee_var = self.new_var(scrutinee.ty.clone());
        self.slots.insert(scrutinee_var, scrutinee.id);
        let result_var = self.new_var(Ty::Unknown);
        let join_block = self.new_block();
        let mut join_sig = vec![result_var];
        join_sig.extend(forward.iter().copied());
        self.set_sig(join_block, join_sig);

        let mut blocks = Vec::with_capacity(variants.len());
        for _ in &variants {
            let block = self.new_block();
            let mut sig = vec![scrutinee_var];
            sig.extend(forward.iter().copied());
            self.set_sig(block, sig);
            self.fill_block_args(block)?;
            blocks.push(block);
        }
        let mut targets = Vec::with_capacity(variants.len());
        for block in &blocks {
            let args = self.branch_args(*block)?;
            targets.push(BranchTarget { block: *block, args, attrs: Lens::new() });
        }
        self.set_term(Terminator::Br {
            kind: BrKind::SumElim { scrutinee: scrutinee.id },
            targets,
        });

        let mut result_ty = Ty::Unknown;
        let mut join_used = false;
        for (index, variant) in variants.iter().enumerate() {
            let block = blocks[index];
            self.enter(block);
            let empty: Vec<Ast> = Vec::new();
            let (body, pattern_args) = match clauses.get(&variant.name) {
                Some((body, pattern_args)) => (*body, pattern_args.clone()),
                None => match wildcard {
                    Some(body) => (body, empty),
                    None => {
                        return Err(LowerError::at(
                            ast,
                            format!(
                                "elim is missing a clause for {} and has no wildcard",
                                self.name(variant.name)
                            ),
                        ));
                    }
                },
            };
            self.push_scope();
            if let Some(payload_ty) = &variant.payload {
                let kind = self.kind(payload_ty)?;
                let scrutinee_value = self.var_value(scrutinee_var)?;
                let payload = self.emit(InstrKind::Pure {
                    op: PureKind::Proj { mode: AccessMode::Value, field: variant.name },
                    args: vec![scrutinee_value],
                    tys: vec![kind],
                });
                if variant.fields.len() == 1 {
                    if let Some(binding) = pattern_args.first().and_then(|item| item.as_ident()) {
                        let payload_ty = payload_ty.clone();
                        self.bind_name(binding, payload_ty, payload);
                    }
                } else {
                    // Several payload fields are one synthetic product: project
                    // each pattern name out of it.
                    for (offset, (field_name, field_ty)) in variant.fields.iter().enumerate() {
                        let Some(pattern_arg) = pattern_args.get(offset) else {
                            break;
                        };
                        let Some(name) = pattern_arg.as_ident() else {
                            return Err(LowerError::at(pattern_arg, "unsupported pattern"));
                        };
                        let kind = self.kind(field_ty)?;
                        let id = self.emit(InstrKind::Pure {
                            op: PureKind::Proj { mode: AccessMode::Value, field: *field_name },
                            args: vec![payload],
                            tys: vec![kind],
                        });
                        let field_ty = field_ty.clone();
                        self.bind_name(name, field_ty, id);
                    }
                }
            }
            let flow = self.lower_body(body, expected)?;
            self.pop_scope();
            if let Flow::Value(val) = flow {
                if !self.terminated {
                    if result_ty.is_unknown() {
                        let ty = if val.ty.is_unknown() {
                            expected.cloned().unwrap_or(Ty::Unknown)
                        } else {
                            val.ty.clone()
                        };
                        result_ty = ty.clone();
                        // The join block's argument type must be known before
                        // the first branch into it.
                        self.frame[result_var] = ty;
                        self.fill_block_args(join_block)?;
                    }
                    self.slots.insert(result_var, val.id);
                    self.branch_to(join_block)?;
                    join_used = true;
                }
            }
        }

        if !join_used {
            self.switch_to(join_block);
            self.set_term(Terminator::Unreachable);
            return Ok(Flow::Jump);
        }
        let result_ty = match (result_ty, expected) {
            (ty, _) if !ty.is_unknown() => ty,
            (_, Some(expected)) => expected.clone(),
            (ty, _) => ty,
        };
        self.frame[result_var] = result_ty.clone();
        self.fill_block_args(join_block)?;
        self.enter(join_block);
        let id = self.var_value(result_var)?;
        Ok(Flow::Value(Val { id, ty: result_ty }))
    }

    // -----------------------------------------------------------------------
    // Application, construction, primitives
    // -----------------------------------------------------------------------

    fn lower_app(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        let Some(head) = items.first() else {
            return Err(LowerError::at(ast, "empty application"));
        };
        // Keyword arguments are stripped: `(f a #:kw v)` passes `v` after the
        // positional arguments, in source order.
        let mut arg_asts = Vec::with_capacity(items.len().saturating_sub(1));
        let mut skip_next = false;
        for arg in &items[1..] {
            if skip_next {
                skip_next = false;
                arg_asts.push(arg);
                continue;
            }
            match arg.as_ident().map(|symbol| self.name(symbol)) {
                Some(name) if name.starts_with("#:") => {
                    skip_next = true;
                }
                _ => arg_asts.push(arg),
            }
        }

        // Primitive arithmetic and comparison.
        if let Some(symbol) = head.as_ident() {
            let name = self.name(symbol);
            if let Some(builtin) = builtin(&name) {
                let flow = self.lower_builtin(builtin, ast, &arg_asts)?;
                // A builtin's declared result (`vec-at` -> Int) meets the
                // expected type at the use site (`String` in an `if` branch):
                // coerce exactly like any other argument position.
                return match (flow, expected) {
                    (Flow::Value(val), Some(expected)) if !expected.is_unknown() => {
                        let val = self.adjust(ast, val, &expected)?;
                        Ok(Flow::Value(val))
                    }
                    (flow, _) => Ok(flow),
                };
            }
            // A 2-state `#:effect` is invoked with ordinary call syntax.
            if let Some(sig) = self.effect_ops.get(&symbol).copied() {
                let decl = self
                    .sigs
                    .get(&sig)
                    .and_then(|info| info.effects.iter().find(|(op, _, _)| *op == symbol).cloned());
                if let Some((_, params, ret)) = decl {
                    return self.lower_effect_call(ast, sig, symbol, &params, &ret, &arg_asts);
                }
            }
            if let Some(flow) = self.lower_primitive(ast, &name, &arg_asts, expected)? {
                return Ok(flow);
            }
            if name == "Unit" && arg_asts.is_empty() {
                let id = self.emit_unit();
                return Ok(Flow::Value(Val { id, ty: Ty::Unit }));
            }
            if let Some(info) = self.types.get(&symbol).cloned() {
                return self.lower_constructor(ast, symbol, &info, &arg_asts);
            }
            if let Some(type_name) = self.constructors.get(&symbol).copied() {
                if let Some(info) = self.types.get(&type_name).cloned() {
                    return self.lower_constructor(ast, symbol, &info, &arg_asts);
                }
            }
            if self.is_generic_constructor(symbol) {
                return self.lower_generic_constructor(ast, symbol, &arg_asts, expected);
            }
        }

        // Local callable bindings.
        // `extern #:abi C` declarations: call the raw C symbol.
        if let Some(symbol) = head.as_ident() {
            if let Some(sig) = self.externs.get(&symbol).cloned() {
                // Park each argument: a later one may open blocks, which would
                // invalidate the block-local ids produced so far.
                let mut held = Vec::with_capacity(arg_asts.len());
                for (offset, arg) in arg_asts.iter().enumerate() {
                    let expected = sig.params.get(offset).cloned();
                    let val = self.require_value(arg, expected.as_ref())?;
                    held.push(self.hold(val)?);
                }
                let mut args = Vec::with_capacity(held.len());
                for var in held {
                    let val = self.reload(var)?;
                    args.push(CallArg { name: None, value: val.id, attrs: Lens::new() });
                }
                let ret = self.loose_kind(&sig.ret)?;
                let name = self.name(symbol);
                let path = vec![self.symbols.mk(name)];
                let id =
                    self.emit(InstrKind::Call { func: Callee::Far(path), tail: false, args, ret });
                if sig.ret == Ty::Unit {
                    return Ok(Flow::Value(self.unit_value()));
                }
                return Ok(Flow::Value(Val { id, ty: sig.ret }));
            }
        }
        // A `#:forall` function is monomorphized for the argument types.
        if let Some(symbol) = head.as_ident() {
            if self.generic_fns.contains_key(&symbol) {
                return self.lower_generic_call(ast, symbol, &arg_asts, expected);
            }
        }

        let mut callee = None;
        if let Some(symbol) = head.as_ident() {
            match self.lookup(symbol) {
                Some(Binding::Loop { block, boxes }) => {
                    // A loop call stores each argument into its parameter box
                    // and jumps back to the loop head (no argument forwarding).
                    if arg_asts.len() != boxes.len() {
                        return Err(LowerError::at(
                            ast,
                            format!(
                                "loop expects {} arguments, got {}",
                                boxes.len(),
                                arg_asts.len()
                            ),
                        ));
                    }
                    for (arg, (var, ty)) in arg_asts.iter().zip(&boxes) {
                        let val = self.require_value(arg, Some(ty))?;
                        let val = self.adjust(arg, val, &ty.clone())?;
                        let ptr = self.var_value(*var)?;
                        let kind = self.kind(ty)?;
                        self.emit(InstrKind::Store { ptr, value: val.id, kind });
                    }
                    // Re-read the store arguments so they stay valid even if an
                    // argument opened new blocks: boxes are forwarded vars.
                    self.branch_to(block)?;
                    return Ok(Flow::Jump);
                }
                Some(Binding::Join { block, params }) => {
                    // A join point is a tail transfer: assign the new parameter
                    // values, then branch (outer variables are forwarded).
                    if arg_asts.len() != params {
                        return Err(LowerError::at(
                            ast,
                            format!("join block expects {params} arguments"),
                        ));
                    }
                    let sig = self.block_sigs.get(&block).cloned().unwrap_or_default();
                    // Lower every argument before binding any of them: the
                    // arguments may read the parameters being rebound.
                    let mut values = Vec::with_capacity(arg_asts.len());
                    for (index, arg) in arg_asts.iter().enumerate() {
                        let val = self.require_value(arg, None)?;
                        let var = sig[index];
                        let expected = self.frame[var].clone();
                        if !expected.is_unknown() {
                            self.expect(arg, &val, &expected)?;
                        }
                        values.push((var, val.id));
                    }
                    for (var, id) in values {
                        self.slots.insert(var, id);
                    }
                    self.branch_to(block)?;
                    return Ok(Flow::Jump);
                }
                Some(Binding::Var(var)) => {
                    let id = self.var_value(var)?;
                    if matches!(self.frame[var], Ty::Fn(_)) {
                        callee = Some(Callee::Value(id));
                    } else {
                        return Err(LowerError::at(head, "calling a non-function binding"));
                    }
                }
                None => {}
            }
            if callee.is_none() && self.funcs.contains_key(&symbol) {
                callee = Some(Callee::Mod(symbol));
            }
        }
        if callee.is_none() {
            // A computed callee: `((lambda ...) args)` or a call through an
            // expression of function type.
            let value = self.require_value(head, None)?;
            if !matches!(value.ty, Ty::Fn(_)) {
                return Err(LowerError::at(head, "call target is not a function"));
            }
            callee = Some(Callee::Value(value.id));
        }
        let Some(callee) = callee else {
            return Err(LowerError::at(head, "unknown function in application"));
        };

        let sig = match &callee {
            Callee::Mod(symbol) => self.funcs.get(symbol).cloned(),
            _ => None,
        };
        // Omitted keyword arguments fall back to their declared defaults,
        // evaluated here at the call site.
        let mut call_arg_asts: Vec<Ast> = arg_asts.iter().map(|arg| (*arg).clone()).collect();
        if let Callee::Mod(symbol) = &callee {
            if let Some(defaults) = self.fn_defaults.get(symbol).cloned() {
                for (offset, default) in defaults.iter().enumerate() {
                    if offset >= call_arg_asts.len() {
                        match default {
                            Some(ast) => call_arg_asts.push(ast.clone()),
                            None => break,
                        }
                    }
                }
            }
        }
        let mut held = Vec::with_capacity(call_arg_asts.len());
        for (index, arg) in call_arg_asts.iter().enumerate() {
            let expected_arg = sig.as_ref().and_then(|sig| sig.params.get(index).cloned());
            let val = self.require_value(arg, expected_arg.as_ref())?;
            let val = match expected_arg {
                Some(expected_arg) => self.adjust(arg, val, &expected_arg)?,
                None => val,
            };
            held.push(self.hold(val)?);
        }
        let mut args = Vec::with_capacity(held.len());
        for var in held {
            let val = self.reload(var)?;
            args.push(CallArg { name: None, value: val.id, attrs: Lens::new() });
        }
        let ret_ty = match &sig {
            Some(sig) if !sig.ret.is_unknown() => sig.ret.clone(),
            _ => expected.cloned().unwrap_or(Ty::Unknown),
        };
        let ret = self.loose_kind(&ret_ty)?;
        let id = self.emit(InstrKind::Call { func: callee, tail: false, args, ret });
        if ret_ty == Ty::Unit {
            return Ok(Flow::Value(self.unit_value()));
        }
        Ok(Flow::Value(Val { id, ty: ret_ty }))
    }

    /// Arithmetic/comparison primitives, hardcoded.
    fn lower_primitive(
        &mut self,
        ast: &Ast,
        name: &str,
        args: &[&Ast],
        expected: Option<&Ty>,
    ) -> LowerResult<Option<Flow>> {
        let arithmetic =
            matches!(name, "+" | "-" | "*" | "/" | "rem" | "mod" | "%" | "quotient" | "remainder");
        let comparison = matches!(name, "=" | "/=" | "!=" | "<" | ">" | "<=" | ">=");
        if !arithmetic && !comparison && name != "not" {
            return Ok(None);
        }

        if name == "not" {
            let Some(arg) = args.first() else {
                return Err(LowerError::at(ast, "not expects an operand"));
            };
            let value = self.require_value(arg, Some(&Ty::Bool))?;
            self.expect(arg, &value, &Ty::Bool)?;
            let bool_kind = self.kind(&Ty::Bool)?;
            let truth =
                self.emit(InstrKind::Const { value: ConstKind::Bool(true), kind: bool_kind });
            let id = self.emit(InstrKind::Pure {
                op: PureKind::BXor,
                args: vec![value.id, truth],
                tys: vec![bool_kind],
            });
            return Ok(Some(Flow::Value(Val { id, ty: Ty::Bool })));
        }

        if args.is_empty() {
            return Err(LowerError::at(ast, format!("{name} expects an operand")));
        }
        if comparison && args.len() < 2 {
            return Err(LowerError::at(ast, format!("{name} expects two operands")));
        }

        let hint = if comparison {
            None
        } else {
            expected.filter(|ty| matches!(ty, Ty::Int | Ty::Float)).cloned()
        };
        let mut held = Vec::with_capacity(args.len());
        for arg in args {
            let val = self.require_value(arg, hint.as_ref())?;
            held.push(self.hold(val)?);
        }
        let mut operands = Vec::with_capacity(held.len());
        for var in held {
            operands.push(self.reload(var)?);
        }
        let all_bool = operands.iter().all(|val| val.ty == Ty::Bool);
        let numeric = if all_bool {
            Ty::Bool
        } else if operands.iter().any(|val| val.ty == Ty::Float) {
            Ty::Float
        } else {
            hint.clone().unwrap_or(Ty::Int)
        };
        for (arg, val) in args.iter().zip(&operands) {
            self.expect(arg, val, &numeric)?;
        }
        if all_bool && !matches!(name, "=" | "/=" | "!=") {
            return Err(LowerError::at(ast, format!("{name} needs numeric operands")));
        }
        let result_ty = if comparison { Ty::Bool } else { numeric.clone() };
        let kind = self.kind(&result_ty)?;

        let op = match name {
            "+" if operands.len() == 1 => {
                return Ok(Some(Flow::Value(operands.pop().expect("checked"))));
            }
            "+" => PureKind::Add,
            "-" if operands.len() == 1 => PureKind::Neg,
            "-" => PureKind::Sub,
            "*" => PureKind::Mul,
            "/" | "quotient" => PureKind::Div,
            "rem" | "mod" | "%" | "remainder" => PureKind::Rem,
            "=" => PureKind::Eq,
            "/=" | "!=" => PureKind::Ne,
            "<" => PureKind::Lt,
            ">" => PureKind::Gt,
            "<=" => PureKind::Le,
            ">=" => PureKind::Ge,
            other => return Err(LowerError::at(ast, format!("unknown primitive {other}"))),
        };
        if comparison || operands.len() <= 2 {
            let id = self.emit(InstrKind::Pure {
                op,
                args: operands.iter().map(|val| val.id).collect(),
                tys: vec![kind],
            });
            return Ok(Some(Flow::Value(Val { id, ty: result_ty })));
        }
        // n-ary arithmetic folds to the left over the binary IR operation.
        let mut iter = operands.into_iter();
        let mut acc = iter.next().expect("checked non-empty");
        for operand in iter {
            let id = self.emit(InstrKind::Pure {
                op: op.clone(),
                args: vec![acc.id, operand.id],
                tys: vec![kind],
            });
            acc = Val { id, ty: result_ty.clone() };
        }
        Ok(Some(Flow::Value(acc)))
    }

    fn lower_constructor(
        &mut self,
        ast: &Ast,
        ctor: Symbol,
        info: &TypeInfo,
        args: &[&Ast],
    ) -> LowerResult<Flow> {
        let ty = Ty::Nominal(info.path.clone());
        if let Some(fields) = &info.fields {
            if args.len() != fields.len() {
                return Err(LowerError::at(
                    ast,
                    format!(
                        "{} expects {} fields, got {}",
                        self.name(ctor),
                        fields.len(),
                        args.len()
                    ),
                ));
            }
            let mut held = Vec::with_capacity(args.len());
            for (index, arg) in args.iter().enumerate() {
                let expected = fields[index].1.clone();
                let val = self.require_value(arg, Some(&expected))?;
                self.expect(arg, &val, &expected)?;
                held.push(self.hold(val)?);
            }
            let mut values = Vec::with_capacity(held.len());
            for var in held {
                values.push(self.reload(var)?.id);
            }
            let kind = self.kind(&ty)?;
            let id =
                self.emit(InstrKind::Pure { op: PureKind::Prod, args: values, tys: vec![kind] });
            return Ok(Flow::Value(Val { id, ty }));
        }

        let Some(variants) = &info.variants else {
            return Err(LowerError::at(ast, "construction of an unsupported type"));
        };
        let Some(variant) = variants.iter().find(|variant| variant.name == ctor) else {
            return Err(LowerError::at(ast, "unknown constructor"));
        };
        if args.len() != variant.fields.len() {
            return Err(LowerError::at(
                ast,
                format!(
                    "constructor {} takes {} arguments, got {}",
                    self.name(ctor),
                    variant.fields.len(),
                    args.len()
                ),
            ));
        }
        let payload_id = match (&variant.payload, args) {
            (None, []) => {
                let kind = self.unit_kind();
                self.emit(InstrKind::Const { value: ConstKind::Unit, kind })
            }
            (Some(payload_ty), [arg]) => {
                let val = self.require_value(arg, Some(payload_ty))?;
                self.expect(arg, &val, payload_ty)?;
                val.id
            }
            (Some(payload_ty), args) => {
                // Several fields: build the synthetic product, then inject it.
                let mut values = Vec::with_capacity(args.len());
                for (index, arg) in args.iter().enumerate() {
                    let Some((_, expected)) = variant.fields.get(index) else {
                        return Err(LowerError::at(arg, "too many constructor arguments"));
                    };
                    let expected = expected.clone();
                    let val = self.require_value(arg, Some(&expected))?;
                    self.expect(arg, &val, &expected)?;
                    values.push(val.id);
                }
                let kind = self.kind(payload_ty)?;
                self.emit(InstrKind::Pure { op: PureKind::Prod, args: values, tys: vec![kind] })
            }
            (None, _) => {
                return Err(LowerError::at(
                    ast,
                    format!(
                        "constructor {} takes 0 arguments, got {}",
                        self.name(ctor),
                        args.len()
                    ),
                ));
            }
        };
        let kind = self.kind(&ty)?;
        let id = self.emit(InstrKind::Pure {
            op: PureKind::Inj { variant: ctor },
            args: vec![payload_id],
            tys: vec![kind],
        });
        Ok(Flow::Value(Val { id, ty }))
    }

    // -----------------------------------------------------------------------
    // Desugaring
    // -----------------------------------------------------------------------

    fn desugar(&mut self, ast: &Ast, name: &str) -> LowerResult<Ast> {
        let span = ast.span;
        let items = self.parts(ast).to_vec();
        match name {
            "when" | "unless" => {
                if items.len() < 3 {
                    return Err(LowerError::at(
                        ast,
                        format!("{name} expects a condition and a body"),
                    ));
                }
                let condition = items[1].clone();
                let body = self.mk_body(span, &items[2..]);
                let unit = self.mk_unit(span);
                let (then_branch, else_branch) =
                    if name == "when" { (body, unit) } else { (unit, body) };
                let if_sym = self.mk_ident(span, "if");
                Ok(self.mk_list(span, vec![if_sym, condition, then_branch, else_branch]))
            }
            "cond" => {
                let mut result: Option<Ast> = None;
                for clause in items[1..].iter().rev() {
                    let Some(parts) = clause.as_list() else {
                        return Err(LowerError::at(clause, "malformed cond clause"));
                    };
                    let Some(test) = parts.first() else {
                        return Err(LowerError::at(clause, "malformed cond clause"));
                    };
                    let is_else =
                        test.as_ident().map(|symbol| self.name(symbol)).as_deref() == Some("else");
                    let body = self.mk_body(span, &parts[1..]);
                    result = Some(match result {
                        None => {
                            if !is_else {
                                return Err(LowerError::at(
                                    clause,
                                    "the last cond clause needs an else",
                                ));
                            }
                            body
                        }
                        Some(rest) => {
                            if is_else {
                                return Err(LowerError::at(
                                    clause,
                                    "else must be the last cond clause",
                                ));
                            }
                            let if_sym = self.mk_ident(span, "if");
                            self.mk_list(span, vec![if_sym, test.clone(), body, rest])
                        }
                    });
                }
                Ok(result.unwrap_or_else(|| self.mk_unit(span)))
            }
            "and" | "or" => {
                let is_and = name == "and";
                if items.len() == 1 {
                    return Ok(self.mk_bool(span, is_and));
                }
                if items.len() == 2 {
                    return Ok(items[1].clone());
                }
                let first = items[1].clone();
                let rest = self.mk_list(
                    span,
                    std::iter::once(items[0].clone()).chain(items[2..].iter().cloned()).collect(),
                );
                let if_sym = self.mk_ident(span, "if");
                let (then_branch, else_branch) = if is_and {
                    (rest, self.mk_bool(span, false))
                } else {
                    (self.mk_bool(span, true), rest)
                };
                Ok(self.mk_list(span, vec![if_sym, first, then_branch, else_branch]))
            }
            "->" => {
                if items.len() < 2 {
                    return Err(LowerError::at(ast, "-> expects a value and steps"));
                }
                let mut current = items[1].clone();
                for step in &items[2..] {
                    let mut step_items = match &step.elem {
                        Elem::List(parts) => parts.clone(),
                        Elem::Ident(_) => vec![step.clone()],
                        _ => return Err(LowerError::at(step, "unsupported -> step")),
                    };
                    step_items.insert(1, current);
                    current = self.mk_list(span, step_items);
                }
                Ok(current)
            }
            "doto" => {
                if items.len() < 2 {
                    return Err(LowerError::at(ast, "doto expects a value and steps"));
                }
                let temp = self.fresh_symbol("__doto");
                let temp_ast = self.mk(span, Elem::Ident(temp));
                let mut forms = Vec::with_capacity(items.len());
                for step in &items[2..] {
                    let mut step_items = match &step.elem {
                        Elem::List(parts) => parts.clone(),
                        Elem::Ident(_) => vec![step.clone()],
                        _ => return Err(LowerError::at(step, "unsupported doto step")),
                    };
                    step_items.insert(1, temp_ast.clone());
                    forms.push(self.mk_list(span, step_items));
                }
                forms.push(temp_ast.clone());
                let binding = self.mk_list(span, vec![temp_ast, items[1].clone()]);
                let bindings = self.mk_list(span, vec![binding]);
                let let_sym = self.mk_ident(span, "let");
                let mut all = vec![let_sym, bindings];
                all.extend(forms);
                Ok(self.mk_list(span, all))
            }
            other => Err(LowerError::at(ast, format!("unsupported desugaring {other}"))),
        }
    }

    /// Skip declaration flags at `index` and return the next index.
    fn skip_flags(&self, items: &[Ast], mut index: usize) -> usize {
        while index < items.len() {
            match items[index].as_ident().map(|symbol| self.name(symbol)) {
                Some(flag) if flag.starts_with("#:") && flag != "#:effect" => {
                    // A *valueless* flag never takes the following item as its
                    // value, even when that item is a list: `(define-alg #:pub
                    // (Map K V) ...)` used to skip `#:pub` *and* the `(Map ...)`
                    // head, so the algebra was parsed with the signature head
                    // `define` and every clause body was lowered against the
                    // wrong parameter types.
                    if matches!(
                        flag.as_str(),
                        "#:pub"
                            | "#:manual-proof"
                            | "#:erasable"
                            | "#:opaque"
                            | "#:shadowable"
                            | "#:shadow"
                            | "#:partial"
                            | "#:ambient"
                            | "#:closed"
                            | "#:no-drop"
                            | "#:escape"
                    ) {
                        index += 1;
                        continue;
                    }
                    index += if items.get(index + 1).map(|item| item.is_list()).unwrap_or(false)
                        || matches!(flag.as_str(), "#:as" | "#:as-ty" | "#:as-type" | "#:id")
                    {
                        2
                    } else {
                        1
                    };
                }
                _ => break,
            }
        }
        index
    }

    /// An unresolved protocol edge.
    fn parse_target(&mut self, target: &Ast) -> LowerResult<(TargetSlot, Ty)> {
        match &target.elem {
            Elem::Ident(symbol) => match self.name(*symbol).as_str() {
                "#:fin" => Ok((TargetSlot::Fin, Ty::Unit)),
                "#:drop" => Ok((TargetSlot::Drop, Ty::Unit)),
                // The reply type comes from the matching dual action.
                _ => Ok((TargetSlot::Named(*symbol), Ty::Unknown)),
            },
            Elem::List(parts)
                if parts.first().map(|item| self.is_kw(item, "#:ret")).unwrap_or(false) =>
            {
                let ty = parts.get(1).map(|item| self.ty_from_ast(item)).unwrap_or(Ty::Unit);
                Ok((TargetSlot::Ret(ty.clone()), ty))
            }
            _ => Err(LowerError::at(target, "malformed protocol target")),
        }
    }

    /// `(define-sig [#:pub] [#:forall (...)] Name [#:cont Tag] items...)`.
    fn collect_sig(&mut self, form: &Ast) -> LowerResult<()> {
        let items = self.parts(form);
        let mut index = self.skip_flags(items, 1);
        let Some(name) = items.get(index).and_then(|item| item.as_ident()) else {
            return Err(LowerError::at(form, "define-sig needs a name"));
        };
        index += 1;
        if items.get(index).map(|item| self.is_kw(item, "#:cont")).unwrap_or(false) {
            index += 2;
        }

        let mut info = SigInfo {
            effects: Vec::new(),
            methods: Vec::new(),
            states: Vec::new(),
            primal_index: HashMap::new(),
            dual_index: HashMap::new(),
        };
        let mut pending: Vec<(usize, Vec<(Symbol, Vec<(Symbol, Ty)>, TargetSlot, Ty)>)> =
            Vec::new();

        for item in &items[index..] {
            let Some(parts) = item.as_list() else { continue };
            let Some(first) = parts.first() else { continue };
            if self.is_kw(first, "#:effect") {
                let Some(signature) = parts.get(1).and_then(|item| item.as_list()) else {
                    return Err(LowerError::at(item, "malformed #:effect declaration"));
                };
                let Some(op) = signature.first().and_then(|item| item.as_ident()) else {
                    return Err(LowerError::at(item, "malformed #:effect declaration"));
                };
                let params = self.parse_params(&signature[1..])?;
                let ret = parts.get(2).map(|item| self.ty_from_ast(item)).unwrap_or(Ty::Unit);
                self.effect_ops.insert(op, name);
                info.effects.push((op, params, ret));
                continue;
            }
            match self.head_name(item).as_deref() {
                Some(kind) if kind == "primal" || kind == "dual" => {
                    let is_dual = kind == "dual";
                    let Some(state) = parts.get(1).and_then(|item| item.as_ident()) else {
                        return Err(LowerError::at(item, "a protocol node needs a state name"));
                    };
                    let mut cursor = 2;
                    let mut no_drop = false;
                    while cursor < parts.len() {
                        match parts[cursor].as_ident().map(|symbol| self.name(symbol)).as_deref() {
                            Some("#:no-drop") => {
                                no_drop = true;
                                cursor += 1;
                            }
                            Some("#:drop") => cursor += 1,
                            _ => break,
                        }
                    }
                    let mut actions = Vec::new();
                    for action in &parts[cursor..] {
                        let Some(action_parts) = action.as_list() else {
                            return Err(LowerError::at(action, "malformed protocol action"));
                        };
                        let Some(header) = action_parts.first().and_then(|item| item.as_list())
                        else {
                            return Err(LowerError::at(action, "malformed protocol action"));
                        };
                        let Some(action_name) = header.first().and_then(|item| item.as_ident())
                        else {
                            return Err(LowerError::at(action, "malformed protocol action"));
                        };
                        let params = self.parse_params(&header[1..])?;
                        let (slot, ret) = match action_parts.get(1) {
                            // `#:ret Type` is written as two sibling items.
                            Some(target) if self.is_kw(target, "#:ret") => {
                                let ty = action_parts
                                    .get(2)
                                    .map(|item| self.ty_from_ast(item))
                                    .unwrap_or(Ty::Unit);
                                (TargetSlot::Ret(ty.clone()), ty)
                            }
                            Some(target) => self.parse_target(target)?,
                            None => (TargetSlot::Fin, Ty::Unit),
                        };
                        actions.push((action_name, params, slot, ret));
                    }
                    let state_index = info.states.len();
                    if is_dual {
                        info.dual_index.insert(state, state_index);
                    } else {
                        info.primal_index.insert(state, state_index);
                    }
                    info.states.push(StateInfo {
                        name: state,
                        dual: is_dual,
                        no_drop,
                        actions: Vec::new(),
                    });
                    pending.push((state_index, actions));
                }
                _ => {
                    // A passive method may carry leading declaration flags, e.g.
                    // `[#:manual-proof (m [p T]) Ret]`.
                    let mut cursor = 0;
                    while cursor < parts.len() {
                        match parts[cursor].as_ident().map(|symbol| self.name(symbol)).as_deref() {
                            Some(flag) if flag.starts_with("#:") => cursor += 1,
                            _ => break,
                        }
                    }
                    if let Some(method) = parts.get(cursor).and_then(|item| item.as_list()) {
                        let Some(method_name) = method.first().and_then(|item| item.as_ident())
                        else {
                            return Err(LowerError::at(item, "malformed method declaration"));
                        };
                        let params = self.parse_params(&method[1..])?;
                        let ret = parts
                            .get(cursor + 1)
                            .map(|item| self.ty_from_ast(item))
                            .unwrap_or(Ty::Unknown);
                        let symbol = self.method_symbol(name, method_name);
                        self.funcs.insert(
                            symbol,
                            FnSig {
                                params: params.iter().map(|(_, ty)| ty.clone()).collect(),
                                ret: ret.clone(),
                            },
                        );
                        info.methods.push((method_name, params, ret));
                    }
                }
            }
        }

        for (state_index, actions) in pending {
            let dual = info.states[state_index].dual;
            let mut resolved = Vec::with_capacity(actions.len());
            for (action_name, params, slot, ret) in actions {
                let target = match slot {
                    TargetSlot::Fin => Target::Fin,
                    TargetSlot::Drop => Target::Drop,
                    TargetSlot::Ret(ty) => Target::Ret(ty),
                    TargetSlot::Named(state) => {
                        let table = if dual { &info.primal_index } else { &info.dual_index };
                        match table.get(&state) {
                            Some(index) => Target::State(*index),
                            None => {
                                return Err(LowerError::at(
                                    form,
                                    format!("unknown protocol state {}", self.name(state)),
                                ));
                            }
                        }
                    }
                };
                resolved.push(ActionInfo { name: action_name, params, ret, target });
            }
            info.states[state_index].actions = resolved;
        }

        // A primal action's reply type is taken from the matching dual action
        // (`#:ret T`) when the signature does not declare one itself.
        for state in 0..info.states.len() {
            if info.states[state].dual {
                continue;
            }
            for index in 0..info.states[state].actions.len() {
                let action = info.states[state].actions[index].clone();
                if !matches!(action.target, Target::State(_)) || !action.ret.is_unknown() {
                    continue;
                }
                let Target::State(dual) = action.target else { continue };
                // Prefer the same-named dual action; otherwise a dual state
                // with exactly one `#:ret T` action defines the reply type.
                let reply = info.states[dual]
                    .actions
                    .iter()
                    .find(|other| other.name == action.name)
                    .map(|other| other.ret.clone())
                    .or_else(|| {
                        let mut typed = info.states[dual]
                            .actions
                            .iter()
                            .filter(|other| matches!(other.target, Target::Ret(_)));
                        match (typed.next(), typed.next()) {
                            (Some(only), None) => Some(only.ret.clone()),
                            _ => None,
                        }
                    });
                if let Some(reply) = reply {
                    info.states[state].actions[index].ret = reply;
                }
            }
        }

        self.sigs.insert(name, info);
        Ok(())
    }

    fn method_symbol(&mut self, sig: Symbol, method: Symbol) -> Symbol {
        let name = format!("{}:{}", self.name(sig), self.name(method));
        self.symbols.mk(name)
    }

    fn parse_params(&mut self, items: &[Ast]) -> LowerResult<Vec<(Symbol, Ty)>> {
        let mut params = Vec::new();
        for item in items {
            match &item.elem {
                Elem::Ident(symbol) => {
                    if self.name(*symbol).starts_with("#:") {
                        break;
                    }
                    params.push((*symbol, Ty::Unknown));
                }
                Elem::List(parts) => {
                    let Some(name) = parts.first().and_then(|part| part.as_ident()) else {
                        return Err(LowerError::at(item, "malformed parameter"));
                    };
                    if parts.iter().any(|part| self.is_kw(part, "#:of")) {
                        return Err(LowerError::at(
                            item,
                            "`#:of` is not a parameter annotation; write (name Type)",
                        ));
                    }
                    let ty = parts.get(1).map(|part| self.ty_from_ast(part)).unwrap_or(Ty::Unknown);
                    params.push((name, ty));
                }
                _ => return Err(LowerError::at(item, "malformed parameter")),
            }
        }
        Ok(params)
    }

    /// `(define-alg (Sig T...) [#:as name] items...)` and `(algebra ...)`.
    fn parse_alg(&mut self, form: &Ast, head_index: usize) -> LowerResult<AlgInfo> {
        let items = self.parts(form);
        let mut index = self.skip_flags(items, head_index);
        let Some(head) = items.get(index) else {
            return Err(LowerError::at(form, "an algebra needs a signature head"));
        };
        let sig = match &head.elem {
            Elem::List(parts) => parts
                .first()
                .and_then(|item| item.as_ident())
                .ok_or_else(|| LowerError::at(head, "malformed signature head"))?,
            Elem::Ident(symbol) => *symbol,
            _ => return Err(LowerError::at(head, "malformed signature head")),
        };
        index += 1;
        // The instance key: the first type argument of `(Sig Ty*)`, so that two
        // algebras of one signature never lower their passive methods under the
        // same `Sig:method` symbol (Stage 0 has no method dispatch, but it does
        // compile every clause body, and an overwritten signature used to draw
        // one algebra's body with the other's parameter types).
        let inst = match head.as_list().and_then(|parts| parts.get(1)) {
            Some(arg) => match &arg.elem {
                Elem::Ident(symbol) => *symbol,
                Elem::List(inner) => {
                    inner.first().and_then(|item| item.as_ident()).unwrap_or(sig)
                }
                _ => sig,
            },
            None => sig,
        };
        while index < items.len() {
            let Some(flag) = items[index].as_ident().map(|symbol| self.name(symbol)) else {
                break;
            };
            match flag.as_str() {
                "#:as" | "#:as-ty" | "#:as-type" | "#:id" => index += 2,
                "#:mode" | "#:erasable" | "#:partial" | "#:ambient" | "#:shadowable"
                | "#:shadow" => index += 1,
                _ => break,
            }
        }

        let mut effects = Vec::new();
        let mut methods = Vec::new();
        let mut nodes = Vec::new();
        let mut sam_body: Option<&[Ast]> = None;
        for item in &items[index..] {
            let Some(parts) = item.as_list() else { continue };
            match self.head_name(item).as_deref() {
                Some("type") | Some("#:drop") => {}
                Some("node") => {
                    let Some(head) = parts.get(1) else {
                        return Err(LowerError::at(item, "a node needs a state"));
                    };
                    let (state, mut implicit_cont) = match &head.elem {
                        Elem::Ident(symbol) => (*symbol, None),
                        Elem::List(inner) => {
                            let Some(symbol) = inner.first().and_then(|item| item.as_ident())
                            else {
                                return Err(LowerError::at(head, "malformed node state"));
                            };
                            (symbol, inner.get(1).and_then(|item| item.as_ident()))
                        }
                        _ => return Err(LowerError::at(head, "malformed node state")),
                    };
                    let mut clauses = Vec::new();
                    for clause in &parts[2..] {
                        let Some(clause_parts) = clause.as_list() else {
                            return Err(LowerError::at(clause, "malformed node clause"));
                        };
                        let Some(header) = clause_parts.first().and_then(|item| item.as_list())
                        else {
                            return Err(LowerError::at(clause, "malformed node clause"));
                        };
                        let Some(action) = header.first().and_then(|item| item.as_ident()) else {
                            return Err(LowerError::at(clause, "malformed node clause"));
                        };
                        let mut cont = implicit_cont.take();
                        let mut raw = Vec::new();
                        let mut cursor = 1;
                        while cursor < header.len() {
                            if self.is_kw(&header[cursor], "#:cont") {
                                cont = header.get(cursor + 1).and_then(|item| item.as_ident());
                                cursor += 2;
                                continue;
                            }
                            raw.push(header[cursor].clone());
                            cursor += 1;
                        }
                        let params = self.parse_params(&raw)?;
                        clauses.push(HandlerClause {
                            action,
                            params,
                            cont,
                            body: clause_parts[1..].to_vec(),
                        });
                    }
                    nodes.push(NodeHandler { state, clauses });
                }
                Some("define") => {
                    let mut inner = 1;
                    let mut is_effect = false;
                    if parts.get(inner).map(|item| self.is_kw(item, "#:effect")).unwrap_or(false) {
                        is_effect = true;
                        inner += 1;
                    }
                    // `[(m params...) Ret]` carries the return type inline;
                    // the bare `(m params...) Ret?` header may spell it as the
                    // next form.  The `define-sig` already fixes the method's
                    // type, so the return annotation is only documentation here.
                    // Which header it is depends only on whether the first
                    // child is itself a list.
                    let Some(target) = parts.get(inner) else {
                        return Err(LowerError::at(item, "malformed algebra item"));
                    };
                    let Some((header, inline)) = fn_header(target) else {
                        return Err(LowerError::at(item, "malformed algebra item"));
                    };
                    let inline_ret = inline.is_some();
                    let mut body_start = inner + 1;
                    let Some(name) = header.first().and_then(|item| item.as_ident()) else {
                        return Err(LowerError::at(item, "malformed algebra item"));
                    };
                    let mut params = Vec::new();
                    let mut cont = None;
                    let mut cursor = 1;
                    while cursor < header.len() {
                        if self.is_kw(&header[cursor], "#:cont") {
                            cont = header.get(cursor + 1).and_then(|item| item.as_ident());
                            cursor += 2;
                            continue;
                        }
                        let Some(param) = self.param(&header[cursor])? else {
                            return Err(LowerError::at(item, "malformed algebra parameter"));
                        };
                        params.push(param);
                        cursor += 1;
                    }
                    // A bare header with an explicit return type: skip it so
                    // the body starts at the first expression.
                    if !is_effect
                        && !inline_ret
                        && parts.len() > body_start + 1
                        && self.looks_like_type(&parts[body_start])
                    {
                        body_start += 1;
                    }
                    let body = parts[body_start..].to_vec();
                    if is_effect {
                        let cont = cont.unwrap_or_else(|| self.symbol_for("k"));
                        effects.push((name, params, cont, body));
                    } else {
                        methods.push((name, params, body));
                    }
                }
                _ => {
                    if parts.first().map(|item| item.as_ident().is_some()).unwrap_or(false) {
                        sam_body = Some(&items[index..]);
                        break;
                    }
                }
            }
        }

        if let Some(body) = sam_body {
            if let Some(info) = self.sigs.get(&sig).cloned() {
                if let Some((method, declared, _)) = info.methods.first().cloned() {
                    let Some(header) = body.first().and_then(|item| item.as_list()) else {
                        return Err(LowerError::at(form, "malformed algebra body"));
                    };
                    let bound = self.parse_params(header)?;
                    let mut params: Vec<(Symbol, Ty)> = Vec::new();
                    for (offset, (_, ty)) in declared.iter().enumerate() {
                        let name = bound
                            .get(offset)
                            .map(|(name, _)| *name)
                            .unwrap_or_else(|| self.fresh_symbol("__sam"));
                        params.push((name, ty.clone()));
                    }
                    methods.push((method, params, body[1..].to_vec()));
                }
            }
        }

        Ok(AlgInfo { sig, inst, effects, methods, nodes })
    }

    fn alg_name(&self, form: &Ast) -> Option<Symbol> {
        let items = self.parts(form);
        let mut name = None;
        let mut index = 1;
        while index + 1 < items.len() {
            if self.is_kw(&items[index], "#:as") {
                name = items[index + 1].as_ident();
            }
            index += 1;
        }
        name
    }

    fn collect_alg(&mut self, form: &Ast) -> LowerResult<()> {
        let info = self.parse_alg(form, 1)?;
        for (method, params, ret) in
            self.sigs.get(&info.sig).cloned().map(|sig| sig.methods).unwrap_or_default()
        {
            let symbol = self.method_symbol(info.sig, method);
            self.funcs.insert(
                symbol,
                FnSig { params: params.iter().map(|(_, ty)| ty.clone()).collect(), ret },
            );
        }
        let key = self.alg_name(form).unwrap_or(info.sig);
        self.algebras.insert(key, info);
        Ok(())
    }

    /// Lower an algebra's passive methods as module functions named
    /// `Instance:method` (`HashMap:lookup`).  The signature's declared types are
    /// still consulted for the result type, so the values keep Stage 0's
    /// coercion behaviour.
    fn lower_define_alg(&mut self, form: &Ast) -> LowerResult<()> {
        let info = self.parse_alg(form, 1)?;
        for (method, params, body) in info.methods.clone() {
            if body.is_empty() {
                continue;
            }
            // The result type comes from the clause body, not from the
            // signature: the signature writes it over the signature's *own*
            // `#:forall` witnesses (`(Option V)`), which Stage 0 does not
            // instantiate here, and the clause's declared result is already part
            // of `body`'s typing.
            let symbol = self.method_symbol(info.inst, method);
            self.lower_function(symbol, &params, &Ty::Unknown, &body)?;
        }
        let key = self.alg_name(form).unwrap_or(info.sig);
        self.algebras.insert(key, info);
        Ok(())
    }

    /// Resolve a `with-alg` binding to an algebra.
    fn resolve_alg(&mut self, binding: &Ast) -> LowerResult<AlgInfo> {
        if let Some(symbol) = binding.as_ident() {
            if let Some(info) = self.algebras.get(&symbol).cloned() {
                return Ok(info);
            }
            return Err(LowerError::at(binding, format!("unknown algebra {}", self.name(symbol))));
        }
        if matches!(self.head_name(binding).as_deref(), Some("algebra") | Some("alg")) {
            return self.parse_alg(binding, 1);
        }
        if let Some(inner) = self.parts(binding).first().cloned() {
            return self.resolve_alg(&inner);
        }
        Err(LowerError::at(binding, "malformed algebra binding"))
    }

    fn symbol_for(&mut self, name: &str) -> Symbol {
        self.symbols.mk(name.to_string())
    }

    /// Call a host runtime function by its C symbol.
    fn emit_host_call(&mut self, symbol_name: &str, args: Vec<Val>, ret: Ty) -> LowerResult<Val> {
        let symbol = self.symbol_for(symbol_name);
        let ret_kind = self.loose_kind(&ret)?;
        let args = args
            .into_iter()
            .map(|val| CallArg { name: None, value: val.id, attrs: Lens::new() })
            .collect();
        let id = self.emit(InstrKind::Call {
            func: Callee::Far(vec![symbol]),
            tail: false,
            args,
            ret: ret_kind,
        });
        if ret == Ty::Unit {
            return Ok(self.unit_value());
        }
        Ok(Val { id, ty: ret })
    }

    fn coerce(&mut self, at: &Ast, val: Val, prim: Prim) -> LowerResult<Val> {
        let target = match prim {
            Prim::Int => Ty::Int,
            Prim::Str | Prim::Any => Ty::Opaque,
            Prim::Bool => Ty::Bool,
            Prim::Unit => Ty::Unit,
        };
        if val.ty == target {
            return Ok(val);
        }
        let (cast, result) = match (&val.ty, &target) {
            (Ty::Bool, Ty::Int) => (CastKind::ZExt, target),
            (Ty::Float, Ty::Int) => (CastKind::BitReinterpret, target),
            (_, Ty::Int) => (CastKind::Ptr2Int, target),
            (Ty::Int | Ty::Bool, Ty::Opaque) => (CastKind::Int2Ptr, target),
            _ => {
                return Err(LowerError::at(
                    at,
                    format!(
                        "cannot pass {} where {} is expected",
                        val.ty.describe(),
                        target.describe()
                    ),
                ));
            }
        };
        let kind = self.kind(&result)?;
        let id = self.emit(InstrKind::Pure {
            op: PureKind::Cast { kind: cast },
            args: vec![val.id],
            tys: vec![kind],
        });
        Ok(Val { id, ty: result })
    }

    // -----------------------------------------------------------------------
    // Monomorphization
    // -----------------------------------------------------------------------

    fn is_generic_constructor(&self, symbol: Symbol) -> bool {
        self.generic_types.values().any(|template| match &template.variants {
            Some(variants) => variants.iter().any(|(name, _)| *name == symbol),
            None => false,
        })
    }

    /// `(Some x)` where `Some` belongs to a `#:forall` type: pick the
    /// instantiation from the expected type, or from the arguments.
    fn lower_generic_constructor(
        &mut self,
        ast: &Ast,
        ctor: Symbol,
        args: &[&Ast],
        expected: Option<&Ty>,
    ) -> LowerResult<Flow> {
        // Find the generic type that owns this constructor.
        let Some((base, template)) = self
            .generic_types
            .iter()
            .find(|(_, template)| match &template.variants {
                Some(variants) => variants.iter().any(|(name, _)| *name == ctor),
                None => false,
            })
            .map(|(base, template)| (*base, template.clone()))
        else {
            return Err(LowerError::at(ast, "unknown constructor"));
        };
        let variants = template.variants.clone().unwrap_or_default();
        let Some((_, fields)) = variants.iter().find(|(name, _)| *name == ctor) else {
            return Err(LowerError::at(ast, "unknown constructor"));
        };

        // Infer the type arguments from the expected type or the fields.
        let mut inferred: Vec<Ty> = Vec::with_capacity(template.params.len());
        if let Some(Ty::Nominal(path)) = expected {
            if let Some((_, args)) = self
                .generic_instances
                .iter()
                .find(|((owner, _), instance)| *owner == base && *instance == path)
                .map(|(key, _)| (key.0, key.1.clone()))
            {
                inferred = args;
            }
        }
        if inferred.len() != template.params.len() {
            inferred = Vec::with_capacity(template.params.len());
            for param in &template.params {
                let mut found = None;
                for (offset, (_, field_ast)) in fields.iter().enumerate() {
                    if field_ast.as_ident() == Some(*param) {
                        if let Some(arg) = args.get(offset) {
                            let val = self.require_value(arg, None)?;
                            found = Some(val.ty.clone());
                            break;
                        }
                    }
                }
                inferred.push(found.unwrap_or(Ty::Unknown));
            }
        }
        // A constructor that cannot pin every parameter falls back to the
        // instantiation named by the annotation in context, and otherwise to the
        // single existing instance of that type (a bootstrap-friendly rule).
        if inferred.iter().any(|ty| ty.is_unknown()) {
            let from_expected = match expected {
                Some(Ty::Nominal(path)) => self
                    .generic_instances
                    .iter()
                    .find(|((owner, _), instance)| {
                        *owner == base && instance.as_slice() == path.as_slice()
                    })
                    .map(|(key, _)| key.1.clone()),
                _ => None,
            };
            let from_unique = || {
                let mut instances = self
                    .generic_instances
                    .iter()
                    .filter(|((owner, _), _)| *owner == base)
                    .map(|(key, _)| key.1.clone());
                match (instances.next(), instances.next()) {
                    (Some(only), None) => Some(only),
                    _ => None,
                }
            };
            match from_expected.or_else(from_unique) {
                Some(known) => inferred = known,
                None => {
                    return Err(LowerError::at(
                        ast,
                        format!(
                            "cannot instantiate {}<{}>: annotate the constructor's type",
                            self.name(base),
                            inferred.iter().map(|ty| ty.describe()).collect::<Vec<_>>().join(", ")
                        ),
                    ));
                }
            }
        }
        let Some(instance) = self.instantiate_type(base, &inferred) else {
            return Err(LowerError::at(
                ast,
                format!(
                    "cannot instantiate {}<{}>: annotate the constructor's type",
                    self.name(base),
                    inferred.iter().map(|ty| ty.describe()).collect::<Vec<_>>().join(", ")
                ),
            ));
        };
        let Some(info) = self.types.get(&instance.nominal_symbol()).cloned() else {
            return Err(LowerError::at(ast, "missing generic instance"));
        };
        self.lower_constructor(ast, ctor, &info, args)
    }

    /// `(f a b)` where `f` is a `#:forall` function.
    fn lower_generic_call(
        &mut self,
        ast: &Ast,
        symbol: Symbol,
        args: &[&Ast],
        expected: Option<&Ty>,
    ) -> LowerResult<Flow> {
        let Some(template) = self.generic_fns.get(&symbol).cloned() else {
            return Err(LowerError::at(ast, "unknown generic function"));
        };
        // First infer what the literal arguments already pin down, so that a
        // payload-less constructor like `(None)` receives its expected type.
        let mut bindings: HashMap<Symbol, Ty> = HashMap::new();
        for (offset, (_, type_ast, _)) in template.params.iter().enumerate() {
            if let Some(ty) = args.get(offset).and_then(|arg| static_ty(arg)) {
                self.infer_type_params(type_ast, &ty, &mut bindings);
            }
        }
        // The expected type of the *whole* call can pin phantom type
        // parameters that no argument mentions -- `(hm-new)` for a
        // `(HashMap String Int)` has to instantiate both `K` and `V` from the
        // let annotation, not leave them `?` (which then fails to fit the
        // annotation).  Infer from the declared return type before building
        // the instance.
        if let Some(expected) = expected {
            if let Some(ret_ast) = &template.ret {
                self.infer_type_params(ret_ast, expected, &mut bindings);
            }
        }
        let mut values = Vec::with_capacity(args.len());
        for (offset, arg) in args.iter().enumerate() {
            let expected = template.params.get(offset).and_then(|(_, type_ast, _)| {
                let saved = self.subst.clone();
                self.subst.extend(bindings.clone());
                let ty = self.ty_from_ast(type_ast);
                self.subst = saved;
                (!ty.is_unknown() && !matches!(ty, Ty::Param(_))).then_some(ty)
            });
            let val = self.require_value(arg, expected.as_ref())?;
            if let Some((_, type_ast, _)) = template.params.get(offset) {
                let ty = val.ty.clone();
                self.infer_type_params(type_ast, &ty, &mut bindings);
            }
            values.push(val);
        }
        let inferred: Vec<Ty> = template
            .tparams
            .iter()
            .map(|param| bindings.get(param).cloned().unwrap_or(Ty::Unknown))
            .collect();
        let instance = match self.generic_fn_instances.get(&(symbol, inferred.clone())) {
            Some(instance) => *instance,
            None => {
                let name = self.instance_symbol(symbol, &inferred);
                let saved = std::mem::take(&mut self.subst);
                for (param, arg) in template.tparams.iter().zip(&inferred) {
                    self.subst.insert(*param, arg.clone());
                }
                let params: Vec<(Symbol, Ty)> = template
                    .params
                    .iter()
                    .map(|(name, type_ast, _)| (*name, self.ty_from_ast(type_ast)))
                    .collect();
                let ret =
                    template.ret.as_ref().map(|ast| self.ty_from_ast(ast)).unwrap_or(Ty::Unknown);
                self.subst = saved;
                self.funcs.insert(
                    name,
                    FnSig {
                        params: params.iter().map(|(_, ty)| ty.clone()).collect(),
                        ret: ret.clone(),
                    },
                );
                const MAX_GENERIC_DEPTH: usize = 24;
                if self.generic_depth >= MAX_GENERIC_DEPTH {
                    return Err(LowerError::at(
                        ast,
                        "monomorphization limit reached (polymorphic recursion?)",
                    ));
                }
                self.generic_depth += 1;
                let lowered = self.lower_function(name, &params, &ret, &template.body);
                self.generic_depth -= 1;
                lowered?;
                self.generic_fn_instances.insert((symbol, inferred.clone()), name);
                name
            }
        };
        let sig = self.funcs.get(&instance).cloned();
        let mut call_args = Vec::with_capacity(values.len());
        for (offset, val) in values.into_iter().enumerate() {
            if let Some(expected) = sig.as_ref().and_then(|sig| sig.params.get(offset)).cloned() {
                if !expected.is_unknown() && !val.ty.is_unknown() && !val.ty.fits(&expected) {
                    return Err(LowerError::at(
                        args[offset],
                        format!(
                            "type mismatch: expected {}, found {}",
                            expected.describe(),
                            val.ty.describe()
                        ),
                    ));
                }
            }
            call_args.push(CallArg { name: None, value: val.id, attrs: Lens::new() });
        }
        let ret_ty = match sig {
            Some(sig) if !sig.ret.is_unknown() => sig.ret,
            _ => expected.cloned().unwrap_or(Ty::Unknown),
        };
        let ret = self.loose_kind(&ret_ty)?;
        let id = self.emit(InstrKind::Call {
            func: Callee::Mod(instance),
            tail: false,
            args: call_args,
            ret,
        });
        if ret_ty == Ty::Unit {
            return Ok(Flow::Value(self.unit_value()));
        }
        Ok(Flow::Value(Val { id, ty: ret_ty }))
    }

    /// Bind type parameters by matching a declared type AST against an actual
    /// type (`T`, `(Option T)`, `(Ref T)`).
    fn infer_type_params(&mut self, declared: &Ast, actual: &Ty, out: &mut HashMap<Symbol, Ty>) {
        match &declared.elem {
            Elem::Ident(symbol) => {
                if self.generic_types.contains_key(symbol) {
                    return;
                }
                out.entry(*symbol).or_insert_with(|| actual.clone());
            }
            Elem::List(items) => {
                let Some(head) = items.first().and_then(|item| item.as_ident()) else { return };
                match self.name(head).as_str() {
                    "Ref" => {
                        if let (Some(inner_ast), Ty::Ref(inner)) = (items.last(), actual) {
                            self.infer_type_params(inner_ast, inner, out);
                        }
                    }
                    _ => {
                        let Ty::Nominal(path) = actual else { return };
                        let instance = self
                            .generic_instances
                            .iter()
                            .find(|((owner, _), instance)| *owner == head && *instance == path)
                            .map(|(key, _)| key.1.clone());
                        let Some(args) = instance else { return };
                        for (arg_ast, arg_ty) in items[1..].iter().zip(&args) {
                            self.infer_type_params(arg_ast, arg_ty, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Lower a call to a hardcoded host primitive.
    fn lower_builtin(
        &mut self,
        builtin: &'static Builtin,
        at: &Ast,
        args: &[&Ast],
    ) -> LowerResult<Flow> {
        if args.len() != builtin.params.len() {
            return Err(LowerError::at(
                at,
                format!(
                    "{} expects {} arguments, got {}",
                    builtin.source,
                    builtin.params.len(),
                    args.len()
                ),
            ));
        }
        let mut held = Vec::with_capacity(args.len());
        for (index, arg) in args.iter().enumerate() {
            let prim = builtin.params[index];
            let expected = prim_ty(prim);
            let val = self.require_value(arg, Some(&expected))?;
            let coerced = self.coerce(arg, val, prim)?;
            held.push(self.hold(coerced)?);
        }
        let mut values = Vec::with_capacity(held.len());
        for var in held {
            values.push(self.reload(var)?);
        }
        let ret = prim_ty(builtin.ret);
        let value = self.emit_host_call(builtin.symbol, values, ret)?;
        if matches!(builtin.symbol, "irq_exit" | "irq_abort") {
            self.set_term(Terminator::Unreachable);
            return Ok(Flow::Jump);
        }
        Ok(Flow::Value(value))
    }

    /// Box a value on the heap, yielding an opaque pointer.
    fn box_value(&mut self, val: Val) -> LowerResult<Val> {
        if val.ty == Ty::Unit {
            // A unit has no representation to keep; a marker box is enough.
            let kind = self.kind(&Ty::Unit)?;
            let slot = self.emit(InstrKind::Alloc { space: DataSpace::Local, kind, count: None });
            self.emit(InstrKind::Store { ptr: slot, value: val.id, kind });
            return Ok(Val { id: slot, ty: Ty::Opaque });
        }
        // An inferred-position call was lowered with the degraded `loose_kind`
        // (opaque pointer), so box it as such instead of demanding a layout.
        let ty = if val.ty.is_unknown() { Ty::Opaque } else { val.ty.clone() };
        let kind = self.kind(&ty)?;
        let slot = self.emit(InstrKind::Alloc { space: DataSpace::Local, kind, count: None });
        self.emit(InstrKind::Store { ptr: slot, value: val.id, kind });
        Ok(Val { id: slot, ty: Ty::Opaque })
    }

    /// Unbox a heap pointer as `ty`.
    fn unbox_value(&mut self, ptr: Val, ty: &Ty) -> LowerResult<Val> {
        if ty == &Ty::Unit {
            return Ok(self.unit_value());
        }
        let kind = self.kind(ty)?;
        let id = self.emit(InstrKind::Load { ptr: ptr.id, kind });
        Ok(Val { id, ty: ty.clone() })
    }

    fn state_symbol(&mut self, sig: Symbol, state: usize) -> Symbol {
        self.sigs.get(&sig).and_then(|info| info.state(state).map(|info| info.name)).unwrap_or(sig)
    }

    /// Build a `{ state, payload }` cell for protocol resumption.
    fn resume_cell(&mut self, state: i64, payload: Val) -> LowerResult<Val> {
        let state_kind = self.kind(&Ty::Int)?;
        let id = self.emit(InstrKind::Const { value: ConstKind::Int(state), kind: state_kind });
        let payload = self.box_value(payload)?;
        let cell = self.cell_kind()?;
        let value = self.emit(InstrKind::Pure {
            op: PureKind::Prod,
            args: vec![id, payload.id],
            tys: vec![cell],
        });
        Ok(Val { id: value, ty: Ty::Nominal(self.cell_path()) })
    }

    fn cell_path(&self) -> ValuePath {
        let mut path = self.root.clone();
        path.push(self.cell_symbol);
        path
    }

    /// Register the `{ state, payload }` cell kind on first use.
    fn ensure_cell_kind(&mut self) -> LowerResult<()> {
        let path = self.cell_path();
        if self.kind_defs.iter().any(|def| def.path == path) {
            return Ok(());
        }
        let state_kind = self.kind(&Ty::Int)?;
        let payload_kind = self.kind(&Ty::Opaque)?;
        self.kind_defs.push(NamedKind {
            path,
            def: KindDef::Product {
                fields: vec![
                    FieldDef { name: self.cell_state_field, kind: state_kind, attrs: Lens::new() },
                    FieldDef {
                        name: self.cell_payload_field,
                        kind: payload_kind,
                        attrs: Lens::new(),
                    },
                ],
            },
        });
        Ok(())
    }

    fn cell_kind(&mut self) -> LowerResult<ConsVal<DataKind>> {
        self.ensure_cell_kind()?;
        let path = self.cell_path();
        self.kind(&Ty::Nominal(path))
    }

    /// Read the state word of a resume cell.
    fn cell_state(&mut self, cell: Val) -> LowerResult<Val> {
        let kind = self.kind(&Ty::Int)?;
        let id = self.emit(InstrKind::Pure {
            op: PureKind::Proj { mode: AccessMode::Value, field: self.cell_state_field },
            args: vec![cell.id],
            tys: vec![kind],
        });
        Ok(Val { id, ty: Ty::Int })
    }

    /// Read the payload pointer of a resume cell.
    fn cell_payload(&mut self, cell: Val) -> LowerResult<Val> {
        let kind = self.kind(&Ty::Opaque)?;
        let id = self.emit(InstrKind::Pure {
            op: PureKind::Proj { mode: AccessMode::Value, field: self.cell_payload_field },
            args: vec![cell.id],
            tys: vec![kind],
        });
        Ok(Val { id, ty: Ty::Opaque })
    }

    /// Lower a handler body as a closure that ends in `finish`.
    fn lower_handler_closure(
        &mut self,
        params: &[(Symbol, Ty)],
        body: &[Ast],
        finish: Finish,
    ) -> LowerResult<ValueId> {
        let (entry, captures, _ty) = self.lower_closure(params, body, finish, &Ty::Unknown)?;
        let kind = self.kind(&Ty::Fn(FuncSpace::Closure))?;
        Ok(self.emit(InstrKind::Closure { entry, captures, kind, escape: true }))
    }

    /// Lower `with-alg`: install the handlers for the dynamic extent of the
    /// body, with an escape path for handlers that return instead of resuming.
    fn lower_with_alg(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() < 3 {
            return Err(LowerError::at(ast, "with-alg expects bindings and a body"));
        }
        let Some(bindings) = items[1].as_list() else {
            return Err(LowerError::at(&items[1], "with-alg expects a binding list"));
        };

        // Handler closures are built (and capture) *before* the scope opens.
        let mut handlers: Vec<(ValuePath, ValueId)> = Vec::new();
        for binding in bindings {
            let alg = self.resolve_alg(binding)?;
            let info = self.sigs.get(&alg.sig).cloned();
            for (op, params, cont, body) in alg.effects.clone() {
                let mut lambda_params = vec![(self.fresh_symbol("__irq_op"), Ty::Opaque)];
                lambda_params.extend(params.iter().cloned());
                lambda_params.push((cont, Ty::Opaque));
                let closure = self.lower_handler_closure(&lambda_params, &body, Finish::Escape)?;
                handlers.push((vec![alg.sig, op], closure));
            }
            for node in alg.nodes.clone() {
                let Some(info) = info.clone() else {
                    return Err(LowerError::at(binding, "unknown signature"));
                };
                let Some(state_index) = info.dual_index.get(&node.state).copied() else {
                    return Err(LowerError::at(
                        binding,
                        format!("unknown dual state {}", self.name(node.state)),
                    ));
                };
                for clause in &node.clauses {
                    let Some(action) = self
                        .sigs
                        .get(&alg.sig)
                        .and_then(|info| info.handler_action(state_index, clause.action).cloned())
                    else {
                        return Err(LowerError::at(
                            binding,
                            format!("unknown action {}", self.name(clause.action)),
                        ));
                    };
                    let cont = clause.cont.unwrap_or_else(|| self.fresh_symbol("__irq_k"));
                    // Bind the clause's own parameter names, typed by the
                    // signature's action parameters.
                    let mut lambda_params = vec![(self.fresh_symbol("__irq_op"), Ty::Opaque)];
                    for (offset, (declared_name, ty)) in action.params.iter().enumerate() {
                        let name = clause
                            .params
                            .get(offset)
                            .map(|(name, _)| *name)
                            .unwrap_or(*declared_name);
                        lambda_params.push((name, ty.clone()));
                    }
                    lambda_params.push((cont, Ty::Opaque));
                    let saved = self.dual.clone();
                    let implicit = Target::Ret(action.ret.clone());
                    self.dual = Some(DualCtx { state: state_index, target: implicit.clone() });
                    let closure = self.lower_handler_closure(
                        &lambda_params,
                        &clause.body,
                        Finish::Resume { k: cont, target: implicit },
                    );
                    self.dual = saved;
                    let closure = closure?;
                    let state_symbol = self.state_symbol(alg.sig, state_index);
                    handlers.push((vec![alg.sig, state_symbol, clause.action], closure));
                }
            }
        }

        // The mark must survive across the body's blocks, so it becomes a
        // forwarded variable rather than a bare value.
        let mark = self.emit_host_call("irq_handle_mark", Vec::new(), Ty::Opaque)?;
        let mark_var = self.new_var(Ty::Opaque);
        self.slots.insert(mark_var, mark.id);
        let forward = self.visible_vars();
        let result_var = self.new_var(Ty::Unknown);
        let body_block = self.new_block();
        let escape_block = self.new_block();
        // The body only receives the forwarded variables (it produces the
        // result itself); the escape path receives the handler's value plus the
        // same forwarded variables.  The result type must be known before the
        // block arguments are created so their LLVM types agree.
        // An unannotated `with-alg` yields an opaque box: the body boxes its
        // value and a handler that returns already carries a box, so both paths
        // agree on the block's argument type.
        let ret_ty = expected.cloned().unwrap_or(Ty::Opaque);
        self.frame[result_var] = ret_ty.clone();
        self.set_sig(body_block, forward.clone());
        let escape_sig: Vec<VarId> =
            std::iter::once(result_var).chain(forward.iter().copied()).collect();
        self.set_sig(escape_block, escape_sig);
        self.fill_block_args(body_block)?;
        self.fill_block_args(escape_block)?;

        let ret_kind = self.loose_kind(&ret_ty)?;
        let body_args = self.branch_args(body_block)?;
        let escape_args: Vec<ValueId> =
            forward.iter().map(|var| self.var_value(*var)).collect::<LowerResult<_>>()?;
        self.set_term(Terminator::Install {
            handlers,
            body: TargetDest { block: body_block, args: body_args },
            escape: TargetDest { block: escape_block, args: escape_args },
            ret: ret_kind,
        });

        self.enter(body_block);
        let flow = self.lower_body(&items[2..], expected);
        if !self.terminated {
            let mark = self.var_value(mark_var)?;
            self.emit_host_call(
                "irq_handle_restore",
                vec![Val { id: mark, ty: Ty::Opaque }],
                Ty::Unit,
            )?;
            self.emit_host_call("irq_escape_pop", Vec::new(), Ty::Unit)?;
        }
        let flow = flow?;
        if let Flow::Value(val) = flow {
            if !self.terminated {
                let value = if ret_ty == Ty::Opaque { self.box_value(val)? } else { val };
                self.slots.insert(result_var, value.id);
                self.branch_to(escape_block)?;
            }
        }

        let join_ty = ret_ty;
        self.enter(escape_block);
        let id = self.var_value(result_var)?;
        Ok(Flow::Value(Val { id, ty: join_ty }))
    }

    /// `(call/alg (op args...) branch)` and
    /// `(call/alg Sig #:start (q args...) (node ...) ...)`.
    fn lower_call_alg(&mut self, ast: &Ast, expected: Option<&Ty>) -> LowerResult<Flow> {
        let items = self.parts(ast);
        let mut index = 1;
        if items.get(index).map(|item| self.is_kw(item, "#:id")).unwrap_or(false) {
            index += 2;
        }
        if items.get(index).map(|item| self.is_kw(item, "#:start")).unwrap_or(false) {
            // `(call/alg #:start (q0 ...) nodes...)`: the signature is the one
            // being lowered lexically, so only the primal-node form applies.
            return Err(LowerError::at(ast, "call/alg #:start needs an explicit signature head"));
        }
        if let Some(head) = items.get(index).and_then(|item| item.as_ident()) {
            if self.sigs.contains_key(&head)
                && items.get(index + 1).map(|item| self.is_kw(item, "#:start")).unwrap_or(false)
            {
                return self.lower_protocol_states(ast, head, index + 2, expected);
            }
        }
        self.lower_single_call_alg(ast, index, expected)
    }

    /// `(op args...)` for a 2-state `#:effect`: perform and continue with the
    /// resumed value (a `Bot` effect simply never resumes).
    #[allow(clippy::too_many_arguments)]
    fn lower_effect_call(
        &mut self,
        ast: &Ast,
        sig: Symbol,
        op: Symbol,
        params: &[(Symbol, Ty)],
        ret: &Ty,
        args: &[&Ast],
    ) -> LowerResult<Flow> {
        if params.len() != args.len() {
            return Err(LowerError::at(
                ast,
                format!("{} expects {} arguments, got {}", self.name(op), params.len(), args.len()),
            ));
        }
        let mut call_args = Vec::with_capacity(args.len());
        for (offset, arg) in args.iter().enumerate() {
            let expected = params[offset].1.clone();
            let val = self.require_value(arg, Some(&expected))?;
            if !expected.is_unknown() {
                self.expect(arg, &val, &expected)?;
            }
            call_args.push(CallArg { name: None, value: val.id, attrs: Lens::new() });
        }

        let forward = self.visible_vars();
        let value_var = self.new_var(ret.clone());
        let resume_block = self.new_block();
        let sig_vars: Vec<VarId> =
            std::iter::once(value_var).chain(forward.iter().copied()).collect();
        self.set_sig(resume_block, sig_vars);
        self.fill_block_args(resume_block)?;
        let resume_args: Vec<ValueId> =
            forward.iter().map(|var| self.var_value(*var)).collect::<LowerResult<_>>()?;

        let ret_kind = self.loose_kind(ret)?;
        let int_kind = self.kind(&Ty::Int)?;
        let dummy_op = self.emit(InstrKind::Const { value: ConstKind::Int(0), kind: int_kind });
        self.set_term(Terminator::Perform {
            effect: vec![sig, op],
            op: dummy_op,
            args: call_args,
            ret: ret_kind,
            escape: false,
            resume_dest: TargetDest { block: resume_block, args: resume_args.clone() },
            cleanup_dest: TargetDest { block: resume_block, args: resume_args },
        });
        if ret.is_unknown() {
            // `Bot`: the effect transfers control and never returns.
            self.switch_to(resume_block);
            self.set_term(Terminator::Unreachable);
            return Ok(Flow::Jump);
        }
        self.enter(resume_block);
        let id = self.var_value(value_var)?;
        Ok(Flow::Value(Val { id, ty: ret.clone() }))
    }

    /// `(call/alg (op args...) [(tag param) body] ...)`.
    fn lower_single_call_alg(
        &mut self,
        ast: &Ast,
        index: usize,
        expected: Option<&Ty>,
    ) -> LowerResult<Flow> {
        let items = self.parts(ast);
        let Some(call) = items.get(index).and_then(|item| item.as_list()) else {
            return Err(LowerError::at(ast, "call/alg expects an operation call"));
        };
        let Some(op) = call.first().and_then(|item| item.as_ident()) else {
            return Err(LowerError::at(ast, "call/alg expects an operation name"));
        };

        // A 2-state `#:effect` item, or a protocol action of the primal node we
        // are currently lowering.
        let (sig, params, ret_ty, protocol, dual_state) = match self.effect_ops.get(&op).copied() {
            Some(sig) => {
                let decl = self
                    .sigs
                    .get(&sig)
                    .and_then(|info| info.effects.iter().find(|(name, _, _)| *name == op).cloned())
                    .ok_or_else(|| LowerError::at(ast, "unknown effect declaration"))?;
                (sig, decl.1, decl.2, false, 0)
            }
            None => {
                let Some(dispatch) = self.dispatch.clone() else {
                    return Err(LowerError::at(ast, format!("unknown effect {}", self.name(op))));
                };
                let action = self
                    .sigs
                    .get(&dispatch.sig)
                    .and_then(|info| info.primal_action(dispatch.node, op).cloned())
                    .ok_or_else(|| {
                        LowerError::at(ast, format!("unknown action {}", self.name(op)))
                    })?;
                let dual_state = match action.target {
                    Target::State(state) => state,
                    _ => {
                        return Err(LowerError::at(
                            ast,
                            "a protocol action must target a dual state",
                        ));
                    }
                };
                (dispatch.sig, action.params, action.ret, true, dual_state)
            }
        };

        let ret_ty = if ret_ty.is_unknown() { Ty::Unit } else { ret_ty };
        if params.len() != call.len() - 1 {
            return Err(LowerError::at(
                ast,
                format!("effect takes {} arguments, got {}", params.len(), call.len() - 1),
            ));
        }
        let mut args = Vec::with_capacity(params.len());
        for (offset, arg) in call[1..].iter().enumerate() {
            let expected = params[offset].1.clone();
            let val = self.require_value(arg, Some(&expected))?;
            if !expected.is_unknown() {
                self.expect(arg, &val, &expected)?;
            }
            args.push(CallArg { name: None, value: val.id, attrs: Lens::new() });
        }

        let forward = self.visible_vars();
        // The resumed value of a protocol action is the `{state, payload}` cell;
        // the in-place path then receives the unboxed payload separately.
        let cell_ty = Ty::Nominal(self.cell_path());
        let value_var = self.new_var(if protocol { cell_ty.clone() } else { ret_ty.clone() });
        let resume_block = self.new_block();
        let sig_vars: Vec<VarId> =
            std::iter::once(value_var).chain(forward.iter().copied()).collect();
        self.set_sig(resume_block, sig_vars);
        self.fill_block_args(resume_block)?;
        let resume_args: Vec<ValueId> =
            forward.iter().map(|var| self.var_value(*var)).collect::<LowerResult<_>>()?;

        let effect = if protocol {
            vec![sig, self.state_symbol(sig, dual_state), op]
        } else {
            vec![sig, op]
        };
        let perform_ret = if protocol { self.cell_kind()? } else { self.kind(&ret_ty)? };
        let int_kind = self.kind(&Ty::Int)?;
        let dummy_op = self.emit(InstrKind::Const { value: ConstKind::Int(0), kind: int_kind });
        self.set_term(Terminator::Perform {
            effect,
            op: dummy_op,
            args,
            ret: perform_ret,
            escape: false,
            resume_dest: TargetDest { block: resume_block, args: resume_args.clone() },
            cleanup_dest: TargetDest { block: resume_block, args: resume_args },
        });
        self.enter(resume_block);

        let clause = items
            .get(index + 1)
            .ok_or_else(|| LowerError::at(ast, "call/alg expects a branch clause"))?;
        let Some(parts) = clause.as_list() else {
            return Err(LowerError::at(clause, "malformed call/alg branch"));
        };
        let Some(header) = parts.first().and_then(|item| item.as_list()) else {
            return Err(LowerError::at(clause, "malformed call/alg branch"));
        };
        // A branch header is `(tag params...)`.  With a single element it is a
        // lone parameter name unless it happens to name a protocol state.
        let binding = match header.len() {
            0 => None,
            1 => {
                let lone = header[0].as_ident();
                match lone {
                    Some(symbol) if !self.is_state_name(symbol) => Some(symbol),
                    _ => None,
                }
            }
            _ => header[1].as_ident(),
        };

        let resumed = self.var_value(value_var)?;
        let value = if protocol {
            let cell = Val { id: resumed, ty: cell_ty.clone() };
            let state = self.cell_state(cell.clone())?;
            let payload = self.cell_payload(cell.clone())?;
            let bool_kind = self.kind(&Ty::Bool)?;
            let int_kind = self.kind(&Ty::Int)?;
            let sentinel = self
                .emit(InstrKind::Const { value: ConstKind::Int(PROTOCOL_SAME), kind: int_kind });
            let is_same = self.emit(InstrKind::Pure {
                op: PureKind::Eq,
                args: vec![state.id, sentinel],
                tys: vec![bool_kind],
            });
            let in_place = self.new_block();
            let away = self.new_block();
            // `in_place` receives the unboxed payload pointer, `away` the cell.
            let payload_var = self.new_var(Ty::Opaque);
            let in_place_sig: Vec<VarId> =
                std::iter::once(payload_var).chain(forward.iter().copied()).collect();
            let away_sig: Vec<VarId> =
                std::iter::once(value_var).chain(forward.iter().copied()).collect();
            self.set_sig(in_place, in_place_sig);
            self.set_sig(away, away_sig);
            self.fill_block_args(in_place)?;
            self.fill_block_args(away)?;
            let forward_vals: Vec<ValueId> =
                forward.iter().map(|var| self.var_value(*var)).collect::<LowerResult<_>>()?;
            self.set_term(Terminator::Br {
                kind: BrKind::Boolean { cond: is_same },
                targets: vec![
                    BranchTarget {
                        block: in_place,
                        args: std::iter::once(payload.id)
                            .chain(forward_vals.iter().copied())
                            .collect(),
                        attrs: Lens::new(),
                    },
                    BranchTarget {
                        block: away,
                        args: std::iter::once(cell.id)
                            .chain(forward_vals.iter().copied())
                            .collect(),
                        attrs: Lens::new(),
                    },
                ],
            });

            // The handler moved the protocol on: hand the cell to the dispatch.
            self.enter(away);
            let Some(ctx) = self.dispatch.clone() else {
                return Err(LowerError::at(
                    ast,
                    "a protocol action left the enclosing call/alg #:start",
                ));
            };
            let cell = Val { id: self.var_value(value_var)?, ty: Ty::Nominal(self.cell_path()) };
            let state = self.cell_state(cell.clone())?;
            let payload = self.cell_payload(cell)?;
            self.slots.insert(ctx.state_var, state.id);
            self.slots.insert(ctx.payload_var, payload.id);
            self.branch_to(ctx.block)?;

            self.enter(in_place);
            let ptr = Val { id: self.var_value(payload_var)?, ty: Ty::Opaque };
            if ret_ty.is_unknown() {
                return Err(LowerError::at(
                    ast,
                    format!(
                        "action {} needs a result annotation: the protocol resumes in place with an untyped value",
                        self.name(op)
                    ),
                ));
            }
            self.unbox_value(ptr, &ret_ty)?
        } else {
            Val { id: resumed, ty: ret_ty.clone() }
        };

        // The branch body's value must leave this block graph through a join so
        // the enclosing expression can use it from its own block.
        let forward_now = self.visible_vars();
        let result_var = self.new_var(if protocol { ret_ty.clone() } else { ret_ty.clone() });
        let join_block = self.new_block();
        let join_sig: Vec<VarId> =
            std::iter::once(result_var).chain(forward_now.iter().copied()).collect();
        self.set_sig(join_block, join_sig);

        self.push_scope();
        if let Some(binding) = binding {
            let ty = value.ty.clone();
            let id = value.id;
            self.bind_name(binding, ty, id);
        }
        let flow = self.lower_body(&parts[1..], expected);
        self.pop_scope();
        match flow? {
            Flow::Value(val) => {
                if !self.terminated {
                    let ty = if val.ty.is_unknown() {
                        expected.cloned().unwrap_or(Ty::Unknown)
                    } else {
                        val.ty.clone()
                    };
                    self.frame[result_var] = ty.clone();
                    self.fill_block_args(join_block)?;
                    self.slots.insert(result_var, val.id);
                    self.branch_to(join_block)?;
                    self.enter(join_block);
                    let id = self.var_value(result_var)?;
                    return Ok(Flow::Value(Val { id, ty }));
                }
                Ok(Flow::Value(val))
            }
            Flow::Jump => {
                self.switch_to(join_block);
                self.set_term(Terminator::Unreachable);
                Ok(Flow::Jump)
            }
        }
    }

    /// `(call/alg Sig #:start (q args...) (node (state params...) body...) ...)`.
    fn lower_protocol_states(
        &mut self,
        ast: &Ast,
        sig: Symbol,
        index: usize,
        expected: Option<&Ty>,
    ) -> LowerResult<Flow> {
        let items = self.parts(ast);
        let Some(start) = items.get(index).and_then(|item| item.as_list()) else {
            return Err(LowerError::at(ast, "call/alg #:start expects (state args...)"));
        };
        let Some(start_state) = start.first().and_then(|item| item.as_ident()) else {
            return Err(LowerError::at(ast, "malformed #:start state"));
        };
        let Some(info) = self.sigs.get(&sig).cloned() else {
            return Err(LowerError::at(ast, "unknown signature"));
        };
        let Some(start_index) = info.primal_index.get(&start_state).copied() else {
            return Err(LowerError::at(ast, "unknown primal state"));
        };

        struct Node {
            index: usize,
            params: Vec<(Symbol, Ty)>,
            body: Vec<Ast>,
        }
        let mut nodes: Vec<Node> = Vec::new();
        for node in &items[index + 1..] {
            let Some(parts) = node.as_list() else {
                return Err(LowerError::at(node, "malformed primal node"));
            };
            let Some(header) = parts.get(1).and_then(|item| item.as_list()) else {
                return Err(LowerError::at(node, "malformed primal node header"));
            };
            let Some(state) = header.first().and_then(|item| item.as_ident()) else {
                return Err(LowerError::at(node, "malformed primal node header"));
            };
            let Some(node_index) = info.primal_index.get(&state).copied() else {
                return Err(LowerError::at(node, "node for an unknown primal state"));
            };
            let params = self.parse_params(&header[1..])?;
            nodes.push(Node { index: node_index, params, body: parts[2..].to_vec() });
        }
        if nodes.is_empty() {
            return Err(LowerError::at(ast, "call/alg #:start needs primal nodes"));
        }

        let start_params = nodes
            .iter()
            .find(|node| node.index == start_index)
            .map(|node| node.params.clone())
            .unwrap_or_default();
        if start_params.len() != start.len() - 1 {
            return Err(LowerError::at(
                ast,
                format!(
                    "#:start expects {} arguments, got {}",
                    start_params.len(),
                    start.len() - 1
                ),
            ));
        }
        let mut initial = Vec::with_capacity(start_params.len());
        for (offset, arg) in start[1..].iter().enumerate() {
            let expected = start_params[offset].1.clone();
            let val = self.require_value(arg, Some(&expected))?;
            if !expected.is_unknown() {
                self.expect(arg, &val, &expected)?;
            }
            initial.push(val);
        }
        let payload = self.pack_payload(&initial, &start_params)?;

        let forward = self.visible_vars();
        let state_var = self.new_var(Ty::Int);
        let payload_var = self.new_var(Ty::Opaque);
        let result_var = self.new_var(Ty::Unknown);
        let kind = self.kind(&Ty::Int)?;
        let start_const =
            self.emit(InstrKind::Const { value: ConstKind::Int(start_index as i64), kind });
        self.slots.insert(state_var, start_const);
        self.slots.insert(payload_var, payload.id);

        let dispatch_block = self.new_block();
        let fin_block = self.new_block();
        let result_block = self.new_block();
        let dispatch_sig: Vec<VarId> =
            [state_var, payload_var].into_iter().chain(forward.iter().copied()).collect();
        let result_sig: Vec<VarId> =
            std::iter::once(result_var).chain(forward.iter().copied()).collect();
        self.set_sig(dispatch_block, dispatch_sig);
        self.set_sig(fin_block, result_sig.clone());
        self.set_sig(result_block, result_sig);
        // The fin block receives the payload instead of the result; overwrite
        // its signature accordingly.
        self.set_sig(
            fin_block,
            std::iter::once(payload_var).chain(forward.iter().copied()).collect(),
        );
        self.fill_block_args(dispatch_block)?;
        self.fill_block_args(fin_block)?;
        // `result_block`'s argument type is only known once a node yields a
        // value (or from the annotation), so it is filled lazily below.

        self.branch_to(dispatch_block)?;
        self.enter(dispatch_block);

        let state_value = self.var_value(state_var)?;
        let mut node_blocks = Vec::with_capacity(nodes.len());
        let mut cases = Vec::with_capacity(nodes.len() + 1);
        for node in &nodes {
            let block = self.new_block();
            let sig_vars: Vec<VarId> =
                std::iter::once(payload_var).chain(forward.iter().copied()).collect();
            self.set_sig(block, sig_vars);
            self.fill_block_args(block)?;
            node_blocks.push(block);
            let kind = self.kind(&Ty::Int)?;
            cases.push(
                self.emit(InstrKind::Const { value: ConstKind::Int(node.index as i64), kind }),
            );
        }
        let int_kind = self.kind(&Ty::Int)?;
        cases.push(
            self.emit(InstrKind::Const { value: ConstKind::Int(PROTOCOL_FIN), kind: int_kind }),
        );
        let mut targets = Vec::with_capacity(cases.len() + 1);
        for block in &node_blocks {
            let args = self.branch_args(*block)?;
            targets.push(BranchTarget { block: *block, args, attrs: Lens::new() });
        }
        // One target per case, plus the default target (`#:fin` and anything
        // unknown end the protocol).
        for _ in 0..2 {
            let fin_args = self.branch_args(fin_block)?;
            targets.push(BranchTarget { block: fin_block, args: fin_args, attrs: Lens::new() });
        }
        self.set_term(Terminator::Br {
            kind: BrKind::Switch { scrutinee: state_value, cases },
            targets,
        });

        let mut result_ty = Ty::Unknown;
        for (node, block) in nodes.iter().zip(&node_blocks) {
            self.enter(*block);
            let payload_ptr = Val { id: self.var_value(payload_var)?, ty: Ty::Opaque };
            let unpacked = self.unpack_payload(payload_ptr, &node.params)?;
            self.push_scope();
            for ((name, ty), val) in node.params.iter().zip(unpacked) {
                let ty = if ty.is_unknown() { val.ty.clone() } else { ty.clone() };
                self.bind_name(*name, ty, val.id);
            }
            let k_symbol = self.symbols.mk("k".to_string());
            self.bind(k_symbol, Binding::Join { block: dispatch_block, params: 2 });
            let saved = self.dispatch.clone();
            self.dispatch = Some(DispatchCtx {
                sig,
                block: dispatch_block,
                state_var,
                payload_var,
                node: node.index,
            });
            let flow = self.lower_body(&node.body, None);
            self.dispatch = saved;
            self.pop_scope();
            if let Flow::Value(val) = flow? {
                // The annotation wins; a `Unit` node body next to a non-unit
                // annotation is a tail transfer, not the protocol's result.
                let annotated = expected.cloned().unwrap_or(Ty::Unknown);
                let use_value =
                    !(val.ty == Ty::Unit && !annotated.is_unknown() && annotated != Ty::Unit);
                if !self.terminated && use_value {
                    if result_ty.is_unknown() {
                        let ty = if !annotated.is_unknown() {
                            annotated.clone()
                        } else if val.ty.is_unknown() {
                            Ty::Unknown
                        } else {
                            val.ty.clone()
                        };
                        result_ty = ty.clone();
                        self.frame[result_var] = ty;
                        self.fill_block_args(result_block)?;
                    }
                    self.slots.insert(result_var, val.id);
                    self.branch_to(result_block)?;
                }
            }
        }

        // `#:fin`: the payload becomes the result.  Without a node body that
        // produced a value, take the type from the annotation in context.
        self.enter(fin_block);
        let payload_ptr = Val { id: self.var_value(payload_var)?, ty: Ty::Opaque };
        let ty = match (expected, result_ty) {
            (Some(expected), _) => expected.clone(),
            (_, ty) if !ty.is_unknown() => ty,
            (_, ty) => ty,
        };
        self.frame[result_var] = ty.clone();
        self.fill_block_args(result_block)?;
        let value = self.unbox_value(payload_ptr, &ty)?;
        self.slots.insert(result_var, value.id);
        self.branch_to(result_block)?;

        let ty = if ty.is_unknown() { Ty::Opaque } else { ty };
        self.frame[result_var] = ty.clone();
        self.enter(result_block);
        let id = self.var_value(result_var)?;
        Ok(Flow::Value(Val { id, ty }))
    }

    /// Pack node arguments into one opaque payload pointer.
    fn pack_payload(&mut self, values: &[Val], params: &[(Symbol, Ty)]) -> LowerResult<Val> {
        match values.len() {
            0 => {
                let unit = self.unit_value();
                self.box_value(unit)
            }
            1 => {
                let value = values[0].clone();
                if value.ty.is_unknown() {
                    // Already an opaque value: box it so the shapes stay uniform.
                    return self.box_value(values[0].clone());
                }
                self.box_value(value)
            }
            _ => {
                let mut tys = Vec::with_capacity(values.len());
                for (value, (_, ty)) in values.iter().zip(params) {
                    tys.push(if ty.is_unknown() { value.ty.clone() } else { ty.clone() });
                }
                let path = self.synthetic_product(&tys);
                let kind = self.kind(&Ty::Nominal(path.clone()))?;
                let id = self.emit(InstrKind::Pure {
                    op: PureKind::Prod,
                    args: values.iter().map(|value| value.id).collect(),
                    tys: vec![kind],
                });
                self.box_value(Val { id, ty: Ty::Nominal(path) })
            }
        }
    }

    /// Unpack an opaque payload pointer into the node's parameters.
    fn unpack_payload(&mut self, payload: Val, params: &[(Symbol, Ty)]) -> LowerResult<Vec<Val>> {
        match params.len() {
            0 => Ok(Vec::new()),
            1 => {
                let ty = params[0].1.clone();
                if ty.is_unknown() {
                    return Ok(vec![payload]);
                }
                let unboxed = self.unbox_value(payload, &ty)?;
                Ok(vec![unboxed])
            }
            _ => {
                let tys: Vec<Ty> = params.iter().map(|(_, ty)| ty.clone()).collect();
                let path = self.synthetic_product(&tys);
                let product = self.unbox_value(payload, &Ty::Nominal(path))?;
                let mut out = Vec::with_capacity(params.len());
                for (offset, (_, ty)) in params.iter().enumerate() {
                    let kind = self.kind(ty)?;
                    let name = self.synthetic_field(offset);
                    let id = self.emit(InstrKind::Pure {
                        op: PureKind::Proj { mode: AccessMode::Value, field: name },
                        args: vec![product.id],
                        tys: vec![kind],
                    });
                    out.push(Val { id, ty: ty.clone() });
                }
                Ok(out)
            }
        }
    }

    fn synthetic_field(&mut self, index: usize) -> Symbol {
        while self.synthetic_fields.len() <= index {
            let offset = self.synthetic_fields.len();
            let name = self.symbols.mk(format!("#:arg{offset}"));
            self.synthetic_fields.push(name);
        }
        self.synthetic_fields[index]
    }

    /// Register (or reuse) a synthetic product kind for `tys`.
    fn synthetic_product(&mut self, tys: &[Ty]) -> ValuePath {
        let mut path = self.root.clone();
        let key = format!(
            "#:payload:{}",
            tys.iter().map(|ty| ty.describe()).collect::<Vec<_>>().join(",")
        );
        let symbol = self.symbols.mk(key);
        path.push(symbol);
        if !self.kind_defs.iter().any(|def| def.path == path) {
            let mut fields = Vec::with_capacity(tys.len());
            for (offset, ty) in tys.iter().enumerate() {
                let name = self.synthetic_field(offset);
                let kind =
                    self.kind(ty).unwrap_or_else(|_| self.kinds.mk(DataKind::Ref(RefKind::Opaque)));
                fields.push(FieldDef { name, kind, attrs: Lens::new() });
            }
            self.kind_defs.push(NamedKind { path: path.clone(), def: KindDef::Product { fields } });
        }
        path
    }

    /// `(continue k selector value...)`, `(branch k value)`.
    fn lower_continue(&mut self, ast: &Ast) -> LowerResult<Flow> {
        let items = self.parts(ast);
        if items.len() < 3 {
            return Err(LowerError::at(ast, "continue expects a continuation and a value"));
        }
        let k_symbol = items[1].as_ident();
        let selector = items[2].as_ident().map(|symbol| self.name(symbol));
        let mut value_index = 2;
        let selector_is_tag =
            matches!(selector.as_deref(), Some("#:resume") | Some("#:drop") | Some("#:fin"))
                || selector
                    .as_deref()
                    .map(|name| self.primal_state_index(name).is_some())
                    .unwrap_or(false);
        if selector_is_tag {
            value_index = 3;
        }
        let value = items
            .get(value_index)
            .map(|arg| self.require_value(arg, None))
            .transpose()?
            .unwrap_or_else(|| self.unit_value());

        // A primal node's `k` transfers control back to the dispatch.
        if let Some(Binding::Join { block, params }) = self.lookup_binding(k_symbol) {
            if params == 2 {
                let state = match selector.as_deref() {
                    Some("#:fin") | Some("#:drop") => PROTOCOL_FIN,
                    Some("#:resume") => PROTOCOL_SAME,
                    _ => {
                        let name = selector.clone().ok_or_else(|| {
                            LowerError::at(ast, "continue needs a protocol state")
                        })?;
                        match self.primal_state_index(&name) {
                            Some(index) => index as i64,
                            None => {
                                return Err(LowerError::at(
                                    &items[2],
                                    format!("unknown primal state {name}"),
                                ));
                            }
                        }
                    }
                };
                let payload = self.box_value(value)?;
                let int_kind = self.kind(&Ty::Int)?;
                let state_val =
                    self.emit(InstrKind::Const { value: ConstKind::Int(state), kind: int_kind });
                if let Some(sig) = self.block_sigs.get(&block).cloned() {
                    if sig.len() >= 2 {
                        self.slots.insert(sig[0], state_val);
                        self.slots.insert(sig[1], payload.id);
                    }
                }
                self.branch_to(block)?;
                return Ok(Flow::Jump);
            }
        }

        // A handler continuation resumes the perform site.  Protocol handlers
        // exchange `{ state, payload }` cells so the primal dispatch can move.
        let k = self.require_value(&items[1], None)?;
        match self.dual.as_ref().map(|dual| dual.target.clone()) {
            Some(target) => {
                let state = match (&target, selector.as_deref()) {
                    (_, Some("#:fin")) => PROTOCOL_FIN,
                    (_, Some("#:drop")) => PROTOCOL_FIN,
                    (_, Some("#:resume")) => PROTOCOL_SAME,
                    (Target::Ret(_), _) => PROTOCOL_SAME,
                    (Target::Fin, _) | (Target::Drop, _) => PROTOCOL_FIN,
                    (Target::State(index), _) => *index as i64,
                };
                let cell = self.resume_cell(state, value)?;
                self.set_term(Terminator::Resume { cont: k.id, value: cell.id, escape: false });
            }
            None => {
                self.set_term(Terminator::Resume { cont: k.id, value: value.id, escape: false });
            }
        }
        Ok(Flow::Jump)
    }

    /// Resume a protocol action with `value` (the implicit `#:fin`/`#:ret` path
    /// used when a handler clause body returns normally).
    fn action_resume(&mut self, k: Symbol, target: &Target, value: Val) -> LowerResult<()> {
        let Some(Binding::Var(var)) = self.lookup(k) else {
            return Err(LowerError::bare("internal: missing continuation parameter"));
        };
        let id = self.var_value(var)?;
        let cont = Val { id, ty: self.frame[var].clone() };
        let state = match target {
            Target::Ret(_) => PROTOCOL_SAME,
            Target::Fin | Target::Drop => PROTOCOL_FIN,
            Target::State(index) => *index as i64,
        };
        let cell = self.resume_cell(state, value)?;
        self.set_term(Terminator::Resume { cont: cont.id, value: cell.id, escape: false });
        Ok(())
    }

    fn lookup_binding(&self, symbol: Option<Symbol>) -> Option<Binding> {
        symbol.and_then(|symbol| self.lookup(symbol))
    }

    /// Does `symbol` name a protocol state of the signature being lowered?
    fn is_state_name(&self, symbol: Symbol) -> bool {
        let Some(sig) = self.dispatch.as_ref().map(|dispatch| dispatch.sig) else {
            return false;
        };
        let Some(info) = self.sigs.get(&sig) else { return false };
        let name = self.name(symbol);
        info.primal_index
            .keys()
            .chain(info.dual_index.keys())
            .any(|state| self.name(*state) == name)
    }

    /// The index of a primal state of the signature currently being lowered.
    fn primal_state_index(&self, name: &str) -> Option<usize> {
        let sig = self.dispatch.as_ref().map(|dispatch| dispatch.sig)?;
        let info = self.sigs.get(&sig)?;
        info.primal_index
            .iter()
            .find(|(symbol, _)| self.name(**symbol) == name)
            .map(|(_, index)| *index)
    }

    /// `(set! (. target accessor...) value)`: rebuild a product value.
    fn lower_set_path(&mut self, ast: &Ast, place: &Ast) -> LowerResult<Flow> {
        let items = self.parts(place);
        if items.len() < 3 {
            return Err(LowerError::at(place, "malformed place"));
        }
        let target = &items[1];
        let mut accessors = &items[2..];
        let value = &self.parts(ast)[2];

        // `(. ref * field ...)`: read the referent, rebuild, store it back.
        let first_is_deref = accessors
            .first()
            .and_then(|item| item.as_ident())
            .map(|symbol| {
                let name = self.name(symbol);
                name == "*" || name == ".*"
            })
            .unwrap_or(false);
        if first_is_deref {
            let reference = self.require_value(target, None)?;
            let Ty::Ref(inner) = reference.ty.clone() else {
                return Err(LowerError::at(target, "* needs a reference"));
            };
            let kind = self.kind(&inner)?;
            let id = self.emit(InstrKind::Load { ptr: reference.id, kind });
            let mut base = Val { id, ty: inner.as_ref().clone() };
            for accessor in &accessors[1..] {
                base = self.rebuild_field(accessor, base, value)?;
            }
            let kind = self.kind(&inner)?;
            self.emit(InstrKind::Store { ptr: reference.id, value: base.id, kind });
            let id = self.emit_unit();
            return Ok(Flow::Value(Val { id, ty: Ty::Unit }));
        }

        let Some(symbol) = target.as_ident() else {
            return Err(LowerError::at(target, "unsupported place target"));
        };
        let Some(Binding::Var(var)) = self.lookup(symbol) else {
            return Err(LowerError::at(target, "set! of an unknown place"));
        };
        let ty = self.frame[var].clone();
        let id = self.var_value(var)?;
        let mut base = Val { id, ty };
        while let Some((accessor, rest)) = accessors.split_first() {
            base = self.rebuild_field(accessor, base, value)?;
            accessors = rest;
        }
        self.slots.insert(var, base.id);
        let id = self.emit_unit();
        Ok(Flow::Value(Val { id, ty: Ty::Unit }))
    }

    /// Rebuild one product value with `field` replaced by `value`.
    fn rebuild_field(&mut self, accessor: &Ast, base: Val, value: &Ast) -> LowerResult<Val> {
        let Some(field) = accessor.as_ident() else {
            return Err(LowerError::at(accessor, "unsupported accessor"));
        };
        let Ty::Nominal(path) = base.ty.clone() else {
            return Err(LowerError::at(accessor, "set! path needs a product value"));
        };
        let Some(fields) =
            self.types.values().find(|info| info.path == path).and_then(|info| info.fields.clone())
        else {
            return Err(LowerError::at(accessor, "set! path needs a product type"));
        };
        let mut values = Vec::with_capacity(fields.len());
        for (name, ty) in &fields {
            if *name == field {
                let val = self.require_value(value, Some(ty))?;
                self.expect(value, &val, ty)?;
                values.push(val.id);
                continue;
            }
            let kind = self.kind(ty)?;
            let id = self.emit(InstrKind::Pure {
                op: PureKind::Proj { mode: AccessMode::Value, field: *name },
                args: vec![base.id],
                tys: vec![kind],
            });
            values.push(id);
        }
        let kind = self.kind(&base.ty)?;
        let id = self.emit(InstrKind::Pure { op: PureKind::Prod, args: values, tys: vec![kind] });
        Ok(Val { id, ty: base.ty })
    }

    /// Emit `irq_root_entry` calling `main`, returning an i64 status.
    fn synthesize_entry(&mut self) -> LowerResult<()> {
        let main = self.symbol_for("main");
        let Some(sig) = self.funcs.get(&main).cloned() else {
            return Ok(());
        };
        if !sig.params.is_empty() {
            return Err(LowerError::bare("main must not take parameters in the bootstrap"));
        }
        let saved = self.enter_function();
        self.open_entry(&[])?;
        let ret_kind = self.loose_kind(&sig.ret)?;
        let call = self.emit(InstrKind::Call {
            func: Callee::Mod(main),
            tail: false,
            args: Vec::new(),
            ret: ret_kind,
        });
        let value = if sig.ret == Ty::Unit || sig.ret.is_unknown() {
            let kind = self.kind(&Ty::Int)?;
            self.emit(InstrKind::Const { value: ConstKind::Int(0), kind })
        } else if sig.ret == Ty::Int {
            call
        } else {
            return Err(LowerError::bare("main must return Int or Unit in the bootstrap"));
        };
        self.set_term(Terminator::Ret { value });
        let blocks = self.leave_function(saved);
        let ret_kind = self.kind(&Ty::Int)?;
        let def = FuncDef { blocks, regions: RegionTree::default(), ret_kind, attrs: Lens::new() };
        let name = self.symbol_for("__irq_entry");
        self.items.push(NamedItem { name, item: ModItem::Func(def) });
        Ok(())
    }

    /// A real `Unit` value (the IR has no void value to hand around).
    fn unit_value(&mut self) -> Val {
        let id = self.emit_unit();
        Val { id, ty: Ty::Unit }
    }

    // -----------------------------------------------------------------------
    // Capture analysis
    // -----------------------------------------------------------------------

    fn free_variables(&self, body: &[Ast]) -> Vec<Symbol> {
        let mut out = Vec::new();
        let mut bound: Vec<Symbol> = Vec::new();
        for form in body {
            self.collect_free(form, &mut bound, &mut out);
        }
        out
    }

    fn collect_free(&self, ast: &Ast, bound: &mut Vec<Symbol>, out: &mut Vec<Symbol>) {
        match &ast.elem {
            Elem::Lit(_) | Elem::Comment(..) => {}
            Elem::Ident(symbol) => {
                if !bound.contains(symbol)
                    && !out.contains(symbol)
                    && self.lookup(*symbol).is_some()
                {
                    out.push(*symbol);
                }
            }
            Elem::List(_) => self.collect_free_list(ast, bound, out),
        }
    }

    fn collect_free_list(&self, ast: &Ast, bound: &mut Vec<Symbol>, out: &mut Vec<Symbol>) {
        let items = self.parts(ast);
        match self.head_name(ast).as_deref() {
            Some("define") => {
                let Some(target) = items.get(1) else { return };
                if let Some((name, params)) = self.header_of(target) {
                    let mut names: Vec<Symbol> =
                        params.iter().filter_map(|param| self.param_name(param)).collect();
                    names.push(name);
                    let start = bound.len();
                    bound.extend(names);
                    // A `[(f ...) Ret]` header carries the return type inside
                    // the target, so its body starts right after it.
                    let inline_header = target
                        .as_list()
                        .and_then(|items| items.first())
                        .map(|first| first.is_list())
                        .unwrap_or(false);
                    let body_start = if inline_header {
                        2
                    } else if items.len() >= 3 && self.looks_like_type(&items[2]) {
                        3
                    } else {
                        2
                    };
                    for item in items.iter().skip(body_start) {
                        self.collect_free(item, bound, out);
                    }
                    bound.truncate(start);
                    return;
                }
                let name = target.as_ident();
                // Skip the `#:of Type` annotation of a value define.
                let mut rest = &items[2..];
                if rest.first().map(|item| self.is_kw(item, "#:of")).unwrap_or(false) {
                    rest = rest.get(2..).unwrap_or(&[]);
                }
                for item in rest {
                    self.collect_free(item, bound, out);
                }
                if let Some(name) = name {
                    bound.push(name);
                }
            }
            Some("lambda") => {
                let mut index = 1;
                while index < items.len() && !items[index].is_list() {
                    index += 1;
                }
                let params = items.get(index).and_then(|item| item.as_list()).unwrap_or(&[]);
                let mut names: Vec<Symbol> =
                    params.iter().filter_map(|param| self.param_name(param)).collect();
                let start = bound.len();
                bound.append(&mut names);
                for item in items.iter().skip(index + 1) {
                    self.collect_free(item, bound, out);
                }
                bound.truncate(start);
            }
            Some("let") => {
                let mut index = 1;
                let mut names = Vec::new();
                if items.get(index).map(|item| item.as_ident().is_some()).unwrap_or(false) {
                    if let Some(name) = items[index].as_ident() {
                        names.push(name);
                    }
                    index += 1;
                }
                let bindings = items.get(index).and_then(|item| item.as_list()).unwrap_or(&[]);
                for binding in bindings {
                    let parts = binding.as_list().unwrap_or(&[]);
                    if let Some(Elem::Ident(symbol)) = parts.first().map(|pattern| &pattern.elem) {
                        names.push(*symbol);
                    }
                    // Skip the `#:of Type` annotation of an annotated binding.
                    let mut exprs = &parts[1..];
                    if parts.len() >= 4
                        && parts[1].as_ident().map(|symbol| self.name(symbol)).as_deref()
                            == Some("#:of")
                    {
                        exprs = &parts[3..];
                    }
                    for expr in exprs {
                        self.collect_free(expr, bound, out);
                    }
                }
                let start = bound.len();
                bound.append(&mut names);
                for item in items.iter().skip(index + 1) {
                    self.collect_free(item, bound, out);
                }
                bound.truncate(start);
            }
            Some("letrec") => {
                let decls = items.get(1).and_then(|item| item.as_list()).unwrap_or(&[]);
                let mut names = Vec::new();
                for decl in decls {
                    let parts = decl.as_list().unwrap_or(&[]);
                    if let Some(header) = parts.first().and_then(|item| item.as_list()) {
                        if let Some(name) = header.first().and_then(|item| item.as_ident()) {
                            names.push(name);
                        }
                        names.extend(
                            header.iter().skip(1).filter_map(|param| self.param_name(param)),
                        );
                    }
                }
                let start = bound.len();
                bound.append(&mut names);
                for decl in decls {
                    let parts = decl.as_list().unwrap_or(&[]);
                    for item in parts.iter().skip(1) {
                        self.collect_free(item, bound, out);
                    }
                }
                for item in items.iter().skip(2) {
                    self.collect_free(item, bound, out);
                }
                bound.truncate(start);
            }
            Some("elim") => {
                if let Some(scrutinee) = items.get(1) {
                    self.collect_free(scrutinee, bound, out);
                }
                for clause in items.iter().skip(2) {
                    let parts = clause.as_list().unwrap_or(&[]);
                    let mut names = Vec::new();
                    if let Some(pattern) = parts.first().and_then(|item| item.as_list()) {
                        names.extend(pattern.iter().skip(1).filter_map(|item| item.as_ident()));
                    }
                    let start = bound.len();
                    bound.append(&mut names);
                    for item in parts.iter().skip(1) {
                        self.collect_free(item, bound, out);
                    }
                    bound.truncate(start);
                }
            }
            _ => {
                for item in items {
                    self.collect_free(item, bound, out);
                }
            }
        }
    }

    /// The binding name of a parameter, without resolving its type (used by
    /// capture analysis, which must not mutate the lowerer).
    fn param_name(&self, param: &Ast) -> Option<Symbol> {
        match &param.elem {
            Elem::Ident(symbol) => Some(*symbol),
            Elem::List(parts) => parts.first().and_then(|part| part.as_ident()),
            _ => None,
        }
    }

    fn header_of(&self, target: &Ast) -> Option<(Symbol, Vec<Ast>)> {
        let (header, _) = fn_header(target)?;
        Some((header.first()?.as_ident()?, header[1..].to_vec()))
    }
}

/// Shift every block reference of an outlined block graph by `base`.
fn instruction_kind_name(kind: &InstrKind) -> String {
    match kind {
        InstrKind::Const { .. } => "const".to_string(),
        InstrKind::Call { args, .. } => {
            format!("call {:?}", args.iter().map(|arg| arg.value).collect::<Vec<_>>())
        }
        InstrKind::Pure { op, .. } => format!("pure {op:?}"),
        InstrKind::Load { .. } => "load".to_string(),
        InstrKind::Store { .. } => "store".to_string(),
        InstrKind::Alloc { .. } => "alloc".to_string(),
        InstrKind::Dealloc { .. } => "dealloc".to_string(),
        InstrKind::Cleanup { .. } => "cleanup".to_string(),
        InstrKind::Closure { .. } => "closure".to_string(),
    }
}

fn terminator_name(term: &Terminator) -> String {
    match term {
        Terminator::Ret { value } => format!("ret {value:?}"),
        Terminator::Unreachable => "unreachable".to_string(),
        Terminator::Br { targets, .. } => {
            format!(
                "br {:?}",
                targets.iter().map(|t| (t.block, t.args.clone())).collect::<Vec<_>>()
            )
        }
        Terminator::Perform { resume_dest, .. } => format!("perform -> {}", resume_dest.block),
        Terminator::Install { body, escape, .. } => {
            format!("install body={} escape={}", body.block, escape.block)
        }
        Terminator::Resume { .. } => "resume".to_string(),
    }
}

/// Does this type AST mention one of `tparams`?
fn type_mentions(ast: &Ast, tparams: &[Symbol]) -> bool {
    match &ast.elem {
        Elem::Ident(symbol) => tparams.contains(symbol),
        Elem::List(items) => items.iter().any(|item| type_mentions(item, tparams)),
        _ => false,
    }
}

/// The type of a literal expression, when it is statically obvious.
fn static_ty(ast: &Ast) -> Option<Ty> {
    match &ast.elem {
        Elem::Lit(Lit::Int(_)) => Some(Ty::Int),
        Elem::Lit(Lit::Float(_)) => Some(Ty::Float),
        Elem::Lit(Lit::Bool(_)) => Some(Ty::Bool),
        Elem::Lit(Lit::Char(_)) => Some(Ty::Int),
        Elem::Lit(Lit::Str(_)) => Some(Ty::Opaque),
        _ => None,
    }
}

/// Recursively drop comment elements from every list in `ast`.
fn strip_comments(ast: &Ast) -> Ast {
    match &ast.elem {
        Elem::List(items) => Ast {
            span: ast.span,
            quoted: ast.quoted,
            elem: Elem::List(
                items
                    .iter()
                    .filter(|item| !matches!(item.elem, Elem::Comment(..)))
                    .map(strip_comments)
                    .collect(),
            ),
        },
        _ => ast.clone(),
    }
}

fn shift_block_ids(blocks: &mut [FnBlock], base: BlockId) {
    for block in blocks.iter_mut() {
        for instr in &mut block.body {
            if let InstrKind::Closure { entry, .. } = &mut instr.kind {
                *entry += base;
            }
        }
        match &mut block.term {
            Terminator::Br { targets, .. } => {
                for target in targets {
                    target.block += base;
                }
            }
            Terminator::Perform { resume_dest, cleanup_dest, .. } => {
                resume_dest.block += base;
                cleanup_dest.block += base;
            }
            Terminator::Install { body, escape, .. } => {
                body.block += base;
                escape.block += base;
            }
            _ => {}
        }
    }
}
