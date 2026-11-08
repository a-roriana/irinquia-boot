//! Runtime values of the irinquia image world.
//!
//! The image world is a garbage-collected evaluator: values are ordinary
//! reference-counted Rust values, references are shared mutable cells, and
//! continuations are reified frame slices captured by delimited prompts.

use std::{
    cell::{Cell as StdCell, RefCell},
    fmt,
    rc::Rc,
};

use crate::{
    image::{
        effects::PromptState,
        env::Env,
        eval::{EvalError, Frame, Interp},
        place::LeaseState,
    },
    parse::Ast,
    util::Symbol,
};

/// A lexical environment shared between closures and frames.
pub type SharedEnv = Rc<Env>;

/// A handler prompt identity. Prompt tags are unique per interpreter.
pub type TagId = u64;

/// A captured delimited stack slice (innermost frame last).
pub type StackSlice = Vec<Frame>;

/// The storage of a reference cell.
///
/// Cells are shared by every handle that aliases the same place; this is the
/// image world's heap object.
#[derive(Clone, Debug)]
pub struct Cell {
    pub value: Value,
}

/// A reference *handle* to a shared [`Cell`].
///
/// `mutable` records the borrow capability (`&` vs `&!`/`lease`), while `valid`
/// is shared by every handle derived from the same borrow and is cleared when a
/// leased place is committed (`transit`). Clearing it yields the runtime
/// "use of invalidated lease reference" error.
pub struct RefHandle {
    pub cell: Rc<RefCell<Cell>>,
    pub mutable: bool,
    pub valid: Rc<StdCell<bool>>,
}

impl fmt::Debug for RefHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RefHandle")
            .field("mutable", &self.mutable)
            .field("valid", &self.valid.get())
            .field("value", &self.cell.borrow().value)
            .finish()
    }
}

impl RefHandle {
    pub fn new(value: Value, mutable: bool) -> Rc<Self> {
        Rc::new(Self {
            cell: Rc::new(RefCell::new(Cell { value })),
            mutable,
            valid: Rc::new(StdCell::new(true)),
        })
    }

    /// Create a handle over existing storage (used by snapshots).
    pub fn over_cell(cell: Rc<RefCell<Cell>>, mutable: bool) -> Rc<Self> {
        Rc::new(Self { cell, mutable, valid: Rc::new(StdCell::new(true)) })
    }

    /// Reborrow: a fresh handle sharing storage *and* the validity flag, so
    /// invalidating either invalidates both.
    pub fn reborrow(self: &Rc<Self>, mutable: bool) -> Rc<Self> {
        Rc::new(Self { cell: self.cell.clone(), mutable, valid: self.valid.clone() })
    }

    /// A shared view of this reference.
    pub fn shared(self: &Rc<Self>) -> Rc<Self> {
        self.reborrow(false)
    }

    /// An exclusive borrow of this reference.
    pub fn exclusive(self: &Rc<Self>) -> Rc<Self> {
        self.reborrow(true)
    }

    pub fn is_valid(&self) -> bool {
        self.valid.get()
    }

    pub fn invalidate(&self) {
        self.valid.set(false);
    }

    pub fn read(&self) -> Result<Value, EvalError> {
        if !self.is_valid() {
            return Err(EvalError::InvalidReference);
        }
        Ok(self.cell.borrow().value.clone())
    }

    /// Read ignoring the validity flag (used internally by `transit` to commit
    /// the staged value before the handle is invalidated).
    pub fn read_raw(&self) -> Value {
        self.cell.borrow().value.clone()
    }

    /// Replace the stored value, returning the previous one.
    pub fn write(&self, value: Value) -> Result<Value, EvalError> {
        if !self.is_valid() {
            return Err(EvalError::InvalidReference);
        }
        if !self.mutable {
            return Err(EvalError::ImmutableReference);
        }
        let mut cell = self.cell.borrow_mut();
        Ok(std::mem::replace(&mut cell.value, value))
    }

    pub fn write_raw(&self, value: Value) {
        self.cell.borrow_mut().value = value;
    }
}

/// A function closure. `body` is evaluated as a sequence; `env` is the
/// captured lexical environment.
pub struct Closure {
    pub params: Vec<Symbol>,
    pub body: Vec<Ast>,
    pub env: SharedEnv,
    pub name: Option<Symbol>,
}

impl fmt::Debug for Closure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Closure")
            .field("params", &self.params)
            .field("body_len", &self.body.len())
            .finish()
    }
}

/// The signature of a native (Rust-implemented) function.
pub type NativeImpl = fn(&mut Interp, &[Value]) -> Result<Value, EvalError>;

/// A native function together with its name (names make image snapshots
/// possible) and arity.
pub struct NativeFn {
    pub name: Symbol,
    pub arity: Option<usize>,
    pub func: NativeImpl,
}

impl fmt::Debug for NativeFn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NativeFn").field("arity", &self.arity).finish()
    }
}

/// One algebra method candidate for dynamic (row) dispatch.
#[derive(Clone)]
pub struct Method {
    /// The concrete type names of the signature parameters (`Self`, `Rhs`, ...).
    pub type_names: Vec<Symbol>,
    pub func: Value,
}

/// The set of algebra methods installed under one method name.
#[derive(Clone)]
pub struct DispatchSet {
    pub name: Symbol,
    pub methods: Vec<Method>,
}

impl fmt::Debug for DispatchSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DispatchSet").field("methods", &self.methods.len()).finish()
    }
}

/// A delimited continuation. Single-shot: `consumed` enforces the
/// anti-reentrancy contract.
pub struct Cont {
    pub stack_slice: StackSlice,
    pub prompt_tag: TagId,
    pub consumed: Rc<StdCell<bool>>,
    /// Frame depth outside the prompt at capture time.
    pub base_depth: usize,
    /// Prompt state to reinstall when resuming a handler continuation.
    pub prompt: Option<Rc<PromptState>>,
    /// Set when this continuation belongs to a `lease` place.
    pub lease: Option<Rc<LeaseState>>,
}

impl fmt::Debug for Cont {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cont")
            .field("prompt_tag", &self.prompt_tag)
            .field("slice_len", &self.stack_slice.len())
            .field("consumed", &self.consumed.get())
            .field("lease", &self.lease.is_some())
            .finish()
    }
}

/// The result of evaluating an irinquia expression in the image world.
#[derive(Clone, Debug)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(i64),
    Float(f64),
    Char(char),
    String(String),
    /// A first-class symbol, produced by quoting.
    Symbol(Symbol),
    /// A product (single-constructor SOP) value.
    Product {
        ctor: Symbol,
        fields: Vec<Value>,
    },
    /// A coproduct (multi-constructor SOP) value.
    Coproduct {
        variant: Symbol,
        payload: Vec<Value>,
    },
    Closure(Rc<Closure>),
    Ref(Rc<RefHandle>),
    Cont(Rc<Cont>),
    NativeFn(Rc<NativeFn>),
    /// A data constructor awaiting its arguments.
    Ctor(Symbol),
    /// An algebra method set resolved by row-based evidence.
    Dispatch(Rc<DispatchSet>),
    /// A quoted list.
    List(Rc<Vec<Value>>),
    /// A handler (prompt) tag, produced by `#:as` handler naming.
    Tag(TagId),
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        self.equal(other)
    }
}

impl Value {
    pub fn unit() -> Self {
        Value::Unit
    }

    pub fn is_unit(&self) -> bool {
        matches!(self, Value::Unit)
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            Value::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_float(&self) -> Option<f64> {
        match self {
            Value::Int(n) => Some(*n as f64),
            Value::Float(f) => Some(*f),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_string(&self) -> Option<&str> {
        match self {
            Value::String(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_char(&self) -> Option<char> {
        match self {
            Value::Char(c) => Some(*c),
            _ => None,
        }
    }

    pub fn as_ref(&self) -> Option<&Rc<RefHandle>> {
        match self {
            Value::Ref(r) => Some(r),
            _ => None,
        }
    }

    pub fn as_cont(&self) -> Option<&Rc<Cont>> {
        match self {
            Value::Cont(c) => Some(c),
            _ => None,
        }
    }

    pub fn as_closure(&self) -> Option<&Rc<Closure>> {
        match self {
            Value::Closure(c) => Some(c),
            _ => None,
        }
    }

    /// Structural equality used by the `=`/`equal?` primitives.
    pub fn equal(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Unit, Value::Unit) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a == b,
            (Value::Int(a), Value::Float(b)) | (Value::Float(b), Value::Int(a)) => {
                (*a as f64) == *b
            }
            (Value::Char(a), Value::Char(b)) => a == b,
            (Value::String(a), Value::String(b)) => a == b,
            (Value::Symbol(a), Value::Symbol(b)) => a == b,
            (Value::Product { ctor: ca, fields: fa }, Value::Product { ctor: cb, fields: fb }) => {
                ca == cb && fa.len() == fb.len() && fa.iter().zip(fb).all(|(a, b)| a.equal(b))
            }
            (
                Value::Coproduct { variant: va, payload: pa },
                Value::Coproduct { variant: vb, payload: pb },
            ) => va == vb && pa.len() == pb.len() && pa.iter().zip(pb).all(|(a, b)| a.equal(b)),
            (Value::List(a), Value::List(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(a, b)| a.equal(b))
            }
            (Value::Ref(a), Value::Ref(b)) => Rc::ptr_eq(&a.cell, &b.cell),
            (Value::Cont(a), Value::Cont(b)) => Rc::ptr_eq(a, b),
            (Value::Closure(a), Value::Closure(b)) => Rc::ptr_eq(a, b),
            (Value::NativeFn(a), Value::NativeFn(b)) => a.name == b.name,
            (Value::Tag(a), Value::Tag(b)) => a == b,
            _ => false,
        }
    }
}
