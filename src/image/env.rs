//! Lexical environments and the image world's compile-time registries.
//!
//! Variable bindings are reference cells so that `(& x)` / `(&! x)` can borrow
//! a variable's storage. Environments form parent-linked chains; each `let`,
//! `lambda` application, and lease body introduces a new frame.

use std::{cell::RefCell, collections::HashMap, rc::Rc};

use super::value::{RefHandle, SharedEnv, Value};
use crate::{parse::Ast, util::Symbol};

/// One lexical scope.
pub struct Env {
    pub parent: Option<SharedEnv>,
    pub vars: RefCell<HashMap<Symbol, Rc<RefHandle>>>,
}

impl Env {
    pub fn root() -> SharedEnv {
        Rc::new(Self { parent: None, vars: RefCell::new(HashMap::new()) })
    }

    pub fn child(parent: &SharedEnv) -> SharedEnv {
        Rc::new(Self { parent: Some(parent.clone()), vars: RefCell::new(HashMap::new()) })
    }

    pub fn with_parent(parent: Option<SharedEnv>) -> SharedEnv {
        Rc::new(Self { parent, vars: RefCell::new(HashMap::new()) })
    }

    /// Bind a fresh cell.
    pub fn define(&self, name: Symbol, value: Value) -> Rc<RefHandle> {
        let handle = RefHandle::new(value, true);
        self.define_handle(name, handle.clone());
        handle
    }

    pub fn define_handle(&self, name: Symbol, handle: Rc<RefHandle>) {
        self.vars.borrow_mut().insert(name, handle);
    }

    pub fn lookup(&self, name: Symbol) -> Option<Rc<RefHandle>> {
        if let Some(handle) = self.vars.borrow().get(&name) {
            return Some(handle.clone());
        }
        self.parent.as_ref().and_then(|p| p.lookup(name))
    }

    pub fn get(&self, name: Symbol) -> Option<Value> {
        self.lookup(name).map(|h| h.read_raw())
    }

    pub fn contains_local(&self, name: Symbol) -> bool {
        self.vars.borrow().contains_key(&name)
    }

    pub fn set(&self, name: Symbol, value: Value) -> bool {
        if let Some(handle) = self.vars.borrow().get(&name) {
            handle.write_raw(value);
            return true;
        }
        match &self.parent {
            Some(parent) => parent.set(name, value),
            None => false,
        }
    }

    /// Bindings of this frame, in unspecified order.
    pub fn bindings(&self) -> Vec<(Symbol, Rc<RefHandle>)> {
        self.vars.borrow().iter().map(|(k, v)| (*k, v.clone())).collect()
    }

    pub fn depth(&self) -> usize {
        match &self.parent {
            Some(parent) => 1 + parent.depth(),
            None => 0,
        }
    }
}

/// Metadata of one SOP constructor.
#[derive(Clone, Debug)]
pub struct CtorInfo {
    pub type_name: Symbol,
    pub ctor: Symbol,
    pub fields: Vec<Symbol>,
    /// True when fields carry explicit names (`[x Int]`) rather than being
    /// positional (`[Int]`).
    pub named: bool,
}

/// Metadata of one `define-type`.
#[derive(Clone, Debug)]
pub struct TypeDef {
    pub name: Symbol,
    pub params: Vec<Symbol>,
    pub ctors: Vec<CtorInfo>,
    /// A product type is a single-constructor SOP.
    pub is_product: bool,
}

/// The type/constructor table of an image.
#[derive(Default, Clone, Debug)]
pub struct TypeRegistry {
    pub types: HashMap<Symbol, TypeDef>,
    pub ctors: HashMap<Symbol, CtorInfo>,
}

impl TypeRegistry {
    pub fn register(&mut self, def: TypeDef) {
        for ctor in &def.ctors {
            self.ctors.insert(ctor.ctor, ctor.clone());
        }
        self.types.insert(def.name, def);
    }

    pub fn ctor(&self, name: Symbol) -> Option<&CtorInfo> {
        self.ctors.get(&name)
    }

    pub fn type_def(&self, name: Symbol) -> Option<&TypeDef> {
        self.types.get(&name)
    }

    pub fn field_index(&self, ctor: Symbol, field: Symbol) -> Option<usize> {
        self.ctors.get(&ctor).and_then(|info| info.fields.iter().position(|f| *f == field))
    }
}

/// One method of a `define-sig`.
#[derive(Clone, Debug)]
pub struct SigMethod {
    pub name: Symbol,
    pub params: Vec<Symbol>,
    pub result: Option<Ast>,
}

/// An ML-style signature.
#[derive(Clone, Debug)]
pub struct SigDef {
    pub name: Symbol,
    pub params: Vec<Symbol>,
    /// Associated types declared with `(#:type ...)`.
    pub assoc: Vec<Symbol>,
    pub methods: Vec<SigMethod>,
}

/// A concrete algebra instance.
#[derive(Clone, Debug)]
pub struct AlgDef {
    pub name: Symbol,
    pub sig: Symbol,
    pub types: Vec<Symbol>,
    pub methods: Vec<Symbol>,
}

/// The algebra row registry.
#[derive(Default, Clone, Debug)]
pub struct AlgRegistry {
    pub algs: HashMap<Symbol, AlgDef>,
    pub by_sig: HashMap<Symbol, Vec<Symbol>>,
}

impl AlgRegistry {
    pub fn register(&mut self, def: AlgDef) {
        self.by_sig.entry(def.sig).or_default().push(def.name);
        self.algs.insert(def.name, def);
    }

    /// Instances inhabiting the row for `sig`.
    pub fn instances(&self, sig: Symbol) -> &[Symbol] {
        self.by_sig.get(&sig).map(Vec::as_slice).unwrap_or(&[])
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProtoSide {
    Body,
    Handler,
}

#[derive(Clone, Debug)]
pub struct ProtoAction {
    pub name: Symbol,
    pub params: Vec<Symbol>,
    pub next: Option<Symbol>,
}

#[derive(Clone, Debug)]
pub struct ProtoNode {
    pub side: ProtoSide,
    pub node: Symbol,
    pub droppable: bool,
    pub actions: Vec<ProtoAction>,
}

/// A bipartite protocol automaton (`define-protocol`).
#[derive(Clone, Debug)]
pub struct ProtocolDef {
    pub name: Symbol,
    pub params: Vec<Symbol>,
    pub nodes: Vec<ProtoNode>,
}

impl ProtocolDef {
    pub fn start(&self) -> Option<&ProtoNode> {
        self.nodes.first()
    }

    pub fn action(&self, name: Symbol) -> Option<&ProtoAction> {
        self.nodes.iter().flat_map(|n| n.actions.iter()).find(|a| a.name == name)
    }
}

/// A `define-effect` abbreviation (single-state protocol).
#[derive(Clone, Debug)]
pub struct EffectDef {
    pub name: Symbol,
    pub params: Vec<Symbol>,
    pub result: Option<Ast>,
}
