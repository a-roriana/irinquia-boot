/*! Codegen IR

Designed to be high-level, thus may lack many details. If the details are needed, the attributes may help.
*/

use std::any::TypeId;

use crate::util::{Cons, ConsVal, Lens, Symbol};

pub type RegionId = usize;
pub type ValuePath = Vec<Symbol>;
pub type BlockId = usize;

/// Interned handle to a `DataKind`
pub type DataKindId = ConsVal<DataKind>;
/// Hash-consing interner pool for `DataKind`
pub type DataKindCons = Cons<DataKind>;
/// Compatibility alias: KindId is now unified with DataKindId
pub type KindId = DataKindId;

#[derive(Debug, Clone)]
pub struct VTableMethod {
    pub name: Symbol,
    pub kind: ConsVal<DataKind>,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub struct VTableField {
    pub kind: ConsVal<DataKind>,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub struct VTableEntry {
    pub name: Symbol,
    pub methods: Vec<VTableMethod>,
    pub fields: Vec<VTableField>,
    pub attrs: Lens,
}

/// Region hierarchy tree for a function's region-partitioned CFG
#[derive(Debug, Clone, Default)]
pub struct RegionTree {
    /// Maps each RegionId to its parent RegionId (None for the root region)
    pub parents: Vec<Option<RegionId>>,
    /// Maps each RegionId to its designated entry block (shallow-to-deep jumps must enter here)
    pub entry_blocks: Vec<BlockId>,
    /// Optional region metadata definitions
    pub regions: Vec<RegionDef>,
}

#[derive(Debug, Clone)]
pub struct RegionDef {
    pub id: RegionId,
    pub parent: Option<RegionId>,
    pub kind: RegionKind,
    pub entry: BlockId,
    pub blocks: Vec<BlockId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegionKind {
    Root,
    Lexical {
        name: Option<Symbol>,
    },
    /// A region with an installed handler for `effect`.
    ///
    /// The blocks reachable from `handler_entry` are the handler body: they are
    /// lowered as their own (never returning) function and entered from
    /// `Terminator::Perform`.  The other blocks of the region run with the
    /// handler installed and resume into `exit_block`-side continuations.
    Handler {
        effect: ValuePath,
        handler_entry: BlockId,
        exit_block: BlockId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DataKind {
    /// Primitive types (Unit, Bool, Int, Float)
    Prim(NominalPrim),
    /// Nominal type reference by path
    Nominal(ValuePath),
    /// Reference types
    Ref(RefKind),
    /// Dynamic-length array in a specific data space
    Vec {
        elem: ConsVal<DataKind>,
        space: DataSpace,
    },
    /// First-class continuation with fixed dual entry (resume and in-band cleanup)
    Cont {
        resume_arg: ConsVal<DataKind>,
        yield_ret: ConsVal<DataKind>,
        space: DataSpace,
        escape: bool,
    },
}

impl DataKind {
    pub fn unit() -> Self {
        DataKind::Prim(NominalPrim::Unit)
    }

    pub fn bool() -> Self {
        DataKind::Prim(NominalPrim::Bool)
    }

    pub fn int() -> Self {
        DataKind::Prim(NominalPrim::Int)
    }

    pub fn float() -> Self {
        DataKind::Prim(NominalPrim::Float)
    }

    pub fn nominal(path: ValuePath) -> Self {
        DataKind::Nominal(path)
    }

    pub fn nominal_sym(name: Symbol) -> Self {
        DataKind::Nominal(vec![name])
    }
}

/// Nominal primitives, as a stable interface, don't occupy the main data kind: referenced by kind id
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(usize)]
pub enum NominalPrim {
    Unit,
    Bool,
    Int,
    Float,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RefKind {
    Data {
        kind: ConsVal<DataKind>,
        space: DataSpace,
    },
    Func {
        space: FuncSpace,
    },
    Slice {
        kind: ConsVal<DataKind>,
        space: DataSpace,
    },
    /// Don't know anything: should be avoided
    Opaque,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DataSpace {
    /// Stack frame or scoped phase arena tied to a region
    Region(RegionId),
    /// Target platform's default dynamic heap (RAII discipline)
    Local,
    /// Unmanaged native physical heap
    NativeHeap,
    /// Traced garbage-collected heap (managed / image snapshot roots)
    Managed,
    /// Alien data, with optionally type tagged origin
    Alien {
        origin: Option<TypeId>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FuncSpace {
    /// Module-level functions, no captures or anything different
    Module,
    /// Standard LC lambda that takes closure, escaping
    Closure,
    /// LC lambda that takes closure, not escaping, thus more lightweight than full closures
    Block,
    /// Non-escaping closure strictly bound to a region
    ScopedBlock {
        region: RegionId,
    },
    /// Alien fn, with optionally type tagged origin
    Alien {
        origin: Option<TypeId>,
    },
}

#[derive(Debug, Clone)]
pub struct FieldDef {
    pub name: Symbol,
    pub kind: ConsVal<DataKind>,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub enum KindDef {
    /// Left for nominal prim
    Prim {
        prim: NominalPrim,
    },
    Alias {
        kind: ConsVal<DataKind>,
        attrs: Lens,
    },
    Product {
        fields: Vec<FieldDef>,
    },
    Coproduct {
        variants: Vec<FieldDef>,
    },
    VTable {
        entries: Vec<VTableEntry>,
    },
}

#[derive(Debug, Clone)]
pub struct NamedItem {
    pub name: Symbol,
    pub item: ModItem,
}

/// Deterministic effect id derived from an effect's canonical name (`Sig:op`).
///
/// The lowerer registers handlers with this id and the backend performs with the
/// same id, so no side table has to be threaded between them.
pub fn effect_id(name: &str) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in name.as_bytes() {
        hash ^= *byte as u64;
        hash = hash.wrapping_mul(0x1000_0000_01b3);
    }
    // Keep it positive and non-zero so it survives the C ABI as an int64.
    (hash & 0x7fff_ffff_ffff_ffff).max(1)
}

/// A kind definition together with the module path it is bound to.
///
/// `DataKind::Nominal` refers to types by path, so the backend needs this
/// name to resolve a nominal type to its definition.
#[derive(Debug, Clone)]
pub struct NamedKind {
    pub path: ValuePath,
    pub def: KindDef,
}

#[derive(Debug, Clone)]
pub struct IrMod {
    pub ctnt: Vec<NamedItem>,
    pub kinds: Vec<NamedKind>,
}

#[derive(Debug, Clone)]
pub struct FuncDef {
    pub blocks: Vec<FnBlock>,
    pub regions: RegionTree,
    pub ret_kind: ConsVal<DataKind>,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub struct ParamDef {
    pub name: Symbol,
    pub kind: ConsVal<DataKind>,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub enum ModItem {
    Data(Box<[u8]>),
    Value(FuncDef),
    Sub(IrMod),
    /// Kind definition or registered kind handle
    Kind(ConsVal<DataKind>),
    /// Function definition with region-partitioned CFG
    Func(FuncDef),
    /// A static, single-operation effect declaration. `Perform.effect`
    /// resolves to this item; the item itself has no runtime representation.
    Effect {
        args: Vec<ParamDef>,
        result: ConsVal<DataKind>,
        attrs: Lens,
    },
}

/// instr id, multi value id
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueId {
    Instr {
        instr: usize,
        result: usize,
    },
    Arg(usize),
}

#[derive(Debug, Clone)]
pub struct BlockArg {
    pub name: Symbol,
    pub kind: ConsVal<DataKind>,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub struct FnBlock {
    /// The region this basic block belongs to in the region-partitioned CFG
    pub region: RegionId,
    /// arg list, name, kind, attrs
    pub args: Vec<BlockArg>,
    pub attrs: Lens,
    /// Sequential instructions within the block
    pub body: Vec<Instr>,
    /// Every basic block must strictly end with a terminator
    pub term: Terminator,
}

#[derive(Debug, Clone)]
pub struct Instr {
    pub kind: InstrKind,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub struct CallArg {
    pub name: Option<Symbol>,
    pub value: ValueId,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub struct CaptureArg {
    pub value: ValueId,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub enum InstrKind {
    Const {
        value: ConstKind,
        kind: ConsVal<DataKind>,
    },
    Call {
        func: Callee,
        tail: bool,
        args: Vec<CallArg>,
        ret: ConsVal<DataKind>,
    },
    /// op operands values
    Pure {
        op: PureKind,
        args: Vec<ValueId>,
        tys: Vec<ConsVal<DataKind>>,
    },
    Load {
        ptr: ValueId,
        kind: ConsVal<DataKind>,
    },
    Store {
        ptr: ValueId,
        value: ValueId,
        kind: ConsVal<DataKind>,
    },
    /// Allocate in specified space: scalar if count is None, array if Some(count)
    Alloc {
        space: DataSpace,
        kind: ConsVal<DataKind>,
        count: Option<ValueId>,
    },
    Dealloc {
        ptr: ValueId,
    },
    /// In-band cleanup of a continuation (runs slice cleanup returning unit)
    Cleanup {
        cont: ValueId,
    },
    /// Supports allocating non-escaping blocks and escaping closures.
    Closure {
        entry: BlockId,
        captures: Vec<CaptureArg>,
        kind: ConsVal<DataKind>,
        escape: bool,
    },
}

#[derive(Debug, Clone)]
pub struct BranchTarget {
    pub block: BlockId,
    pub args: Vec<ValueId>,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub struct TargetDest {
    pub block: BlockId,
    pub args: Vec<ValueId>,
}

#[derive(Debug, Clone)]
pub enum Terminator {
    Ret {
        value: ValueId,
    },
    Unreachable,
    Br {
        kind: BrKind,
        targets: Vec<BranchTarget>,
    },
    /// Delimited effect invocation: transfers control to handler,
    /// with dual destinations for resumption and in-band cleanup.
    ///
    /// The handler is the innermost enclosing `RegionKind::Handler` region for
    /// `effect`; its `handler_entry` block is entered with the operation value,
    /// the effect arguments and the continuation (`DataKind::Cont`, a pointer).
    /// When the handler resumes, `resume_dest.block` receives the resumed value
    /// first, followed by `resume_dest.args`.
    Perform {
        effect: ValuePath,
        op: ValueId,
        args: Vec<CallArg>,
        ret: ConsVal<DataKind>,
        escape: bool,
        resume_dest: TargetDest,
        cleanup_dest: TargetDest,
    },
    /// Enters a handler scope (`with-alg`).
    ///
    /// The backend pushes an escape frame, installs `handlers`, and continues at
    /// `body`.  If one of those handlers *returns* instead of resuming its
    /// continuation, the returned (boxed) value is unboxed to `ret` and control
    /// continues at `escape` — that is how a handler can leave the `with-alg`
    /// early (`#:fin`, `fail`, ...).  A handler body that resumes never returns.
    Install {
        handlers: Vec<(ValuePath, ValueId)>,
        body: TargetDest,
        escape: TargetDest,
        ret: ConsVal<DataKind>,
    },
    /// Resumes to the given continuation with a value
    Resume {
        cont: ValueId,
        value: ValueId,
        escape: bool,
    },
}

#[derive(Debug, Clone)]
pub enum ConstKind {
    Unit,
    Bool(bool),
    Int(i64),
    Float(f64),
    Bytes(Box<[u8]>),
    Data(Symbol),
    Value(ValuePath),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessMode {
    Value,
    Ref,
}

#[derive(Debug, Clone)]
pub enum PureKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    BAnd,
    BOr,
    BXor,
    BNot,
    Shl,
    ShrA,
    ShrL,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// Project a product field or a coproduct payload (the tag is assumed checked).
    Proj {
        mode: AccessMode,
        field: Symbol,
    },
    Prod,
    /// Inject the single operand into the named coproduct variant.
    Inj {
        variant: Symbol,
    },
    /// Index into slice or array: [base, index] -> element ref (GEP) or value
    Index {
        mode: AccessMode,
    },
    Select,
    Cast {
        kind: CastKind,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum CastKind {
    BitReinterpret,
    SExt,
    ZExt,
    Trunc,
    Int2Ptr,
    Ptr2Int,
}

#[derive(Debug, Clone)]
pub enum Callee {
    /// Instr index
    Value(ValueId),
    /// Block index
    Local(BlockId),
    Mod(Symbol),
    Far(ValuePath),
}

#[derive(Debug, Clone)]
pub enum BrKind {
    Uncond,
    Boolean {
        cond: ValueId,
    },
    Switch {
        scrutinee: ValueId,
        cases: Vec<ValueId>,
    },
    /// Targets are in coproduct variant order: target i handles tag i.
    /// The selected target receives whichever values the frontend passes in
    /// its br arguments (usually the scrutinee, so it can `Proj` the payload).
    SumElim {
        scrutinee: ValueId,
    },
}

#[derive(Debug)]
pub enum BackendError {
    DupDefinition,
    NotFound,
    Unsupported(String),
}

pub trait Backend {
    fn mk_mod(&mut self, path: ValuePath, module: IrMod) -> Result<(), BackendError>;
    fn upd_elem(&mut self, path: ValuePath, elem: ModItem) -> Result<(), BackendError>;
}
