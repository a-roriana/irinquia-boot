/*! Codegen IR

Designed to be high-level, thus may lack many details. If the details are needed, the attributes may help.
*/

use crate::util::{Lens, Symbol};
pub type KindId = usize;
pub type ValuePath = Vec<crate::util::Symbol>;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DataKind {
    Nomial(KindId),
    Ref(RefKind),
    /// Dynamic-length array, on native backends maybe lower to a stdlib type
    Vec(KindId),
    /// Fixed-length array, the length is intentionally hidden, including flexible arrays
    Array(KindId),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RefKind {
    Data(DataSpace),
    Func(FuncSpace),
    Slice(KindId),
    Trait(ValuePath),
    /// Don't know anything: should be avoided
    Opaque,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DataSpace {
    Gc,
    Stack,
    Native,
    /// (parent kind, field id)
    Interior(KindId, usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FuncSpace {
    Pure,
    Closure,
    Block,
    Alien,
}

#[derive(Debug)]
pub struct IrMod {
    ctnt: Vec<(Symbol, ModItem)>,
}

#[derive(Debug, Clone)]
pub enum ModItem {
    Data(Box<[u8]>),
}

#[derive(Debug, Clone)]
pub struct FnBlock {
    /// arg list, (name, kind, attrs)
    args: Vec<(Symbol, DataKind, Lens)>,
    attrs: Lens,
    /// must end with one of the terminating instructions
    body: Vec<Instr>,
}

#[derive(Debug, Clone)]
pub struct Instr {
    kind: InstrKind,
    attrs: Lens,
}

#[derive(Debug, Clone)]
pub enum InstrKind {
    Ret(usize),
}

#[derive(Debug, Clone)]
pub enum Callee {
}
