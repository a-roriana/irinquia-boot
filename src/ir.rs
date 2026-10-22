/*! Codegen IR

Designed to be high-level, thus may lack many details. If the details are needed, the attributes may help.
*/

use std::any::TypeId;

use crate::util::{Lens, Symbol};

pub type KindId = usize;
pub type RegionId = usize;
pub type ValuePath = Vec<Symbol>;
pub type VTableEntry = (
    Symbol,
    Vec<(Symbol, DataKind, Lens)>,
    Vec<(DataKind, Lens)>,
    Lens,
);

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
    Lexical(Option<Symbol>),
    Handler {
        effect: ValuePath,
        handler_entry: BlockId,
        exit_block: BlockId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DataKind {
    Nominal(KindId),
    Ref(RefKind),
    /// Dynamic-length array in a specific data space
    Vec(KindId, DataSpace),
    /// First-class continuation with fixed dual entry (resume and in-band cleanup)
    Cont {
        resume_arg: KindId,
        yield_ret: KindId,
        space: DataSpace,
    },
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
    Data(KindId, DataSpace),
    Func(FuncSpace),
    Slice(KindId, DataSpace),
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
    Alien(Option<TypeId>),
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
    ScopedBlock(RegionId),
    /// Alien fn, with optionally type tagged origin
    Alien(Option<TypeId>),
}

#[derive(Debug, Clone)]
pub enum KindDef {
    /// Left for nominal prim
    Prim(NominalPrim),
    Alias(DataKind, Lens),
    Product(Vec<(Symbol, DataKind, Lens)>),
    Coproduct(Vec<(Symbol, DataKind, Lens)>),
    VTable(Vec<VTableEntry>),
}

#[derive(Debug, Clone)]
pub struct IrMod {
    pub ctnt: Vec<(Symbol, ModItem)>,
    pub kinds: Vec<KindDef>,
}

#[derive(Debug, Clone)]
pub struct FuncDef {
    pub blocks: Vec<FnBlock>,
    pub regions: RegionTree,
    pub ret_kind: KindId,
    pub attrs: Lens,
}

#[derive(Debug, Clone)]
pub enum ModItem {
    Data(Box<[u8]>),
    Value(FuncDef),
    Sub(IrMod),
    /// Index to the mod kind table
    Kind(KindId),
    /// Function definition with region-partitioned CFG
    Func(FuncDef),
    /// A static, single-operation effect declaration.  `Perform.effect`
    /// resolves to this item; the item itself has no runtime representation.
    Effect {
        args: Vec<(Symbol, DataKind, Lens)>,
        result: DataKind,
        attrs: Lens,
    },
}

/// instr id, multi value id
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueId {
    Instr(usize, usize),
    Arg(usize),
}
pub type BlockId = usize;

#[derive(Debug, Clone)]
pub struct FnBlock {
    /// The region this basic block belongs to in the region-partitioned CFG
    pub region: RegionId,
    /// arg list, (name, kind, attrs)
    pub args: Vec<(Symbol, DataKind, Lens)>,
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
pub enum InstrKind {
    Const(ConstKind, DataKind),
    Call {
        func: Callee,
        tail: bool,
        args: Vec<(Option<Symbol>, ValueId, Lens)>,
        ret: DataKind,
    },
    /// op operands values
    Pure(PureKind, Vec<ValueId>, Vec<DataKind>),
    Load(ValueId, DataKind),
    Store(ValueId, ValueId, DataKind),
    /// Allocate in specified space: scalar if count is None, array if Some(count)
    Alloc {
        space: DataSpace,
        kind: DataKind,
        count: Option<ValueId>,
    },
    Dealloc(ValueId),
    /// In-band cleanup of a continuation (runs slice cleanup returning unit)
    Cleanup {
        cont: ValueId,
    },
    /// Supports allocating non-escaping blocks and escaping closures.
    Closure(BlockId, Vec<(ValueId, Lens)>, DataKind),
}

#[derive(Debug, Clone)]
pub enum Terminator {
    Ret(ValueId),
    Unreachable,
    Br(BrKind, Vec<(BlockId, Vec<ValueId>, Lens)>),
    /// Delimited effect invocation: transfers control to handler,
    /// with dual destinations for resumption and in-band cleanup.
    Perform {
        effect: ValuePath,
        op: ValueId,
        args: Vec<(Option<Symbol>, ValueId, Lens)>,
        ret: DataKind,
        resume_dest: (BlockId, Vec<ValueId>),
        cleanup_dest: (BlockId, Vec<ValueId>),
    },
    /// Resumes to the given continuation with a value
    Resume {
        cont: ValueId,
        value: ValueId,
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
    Proj(AccessMode, Symbol),
    Prod,
    /// Inject the single operand into the named coproduct variant.
    Inj(Symbol),
    /// Index into slice or array: [base, index] -> element ref (GEP) or value
    Index(AccessMode),
    Select,
    Cast(CastKind),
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
    Boolean(ValueId),
    Switch(ValueId, Vec<ValueId>),
    /// Targets are in coproduct variant order: target i handles tag i.
    /// The selected target receives whichever values the frontend passes in
    /// its br arguments (usually the scrutinee, so it can `Proj` the payload).
    SumElim(ValueId),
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
