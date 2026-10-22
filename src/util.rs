use std::any::{Any, TypeId};
use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::Hash;
use std::marker::PhantomData;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_CONS_ID: AtomicU64 = AtomicU64::new(0);

/// An interned value owned by one `Cons<T>`.
///
/// The type parameter makes values from different cons types distinct at
/// compile time; `cons_id` still rejects values from another `Cons<T>`
/// instance at runtime.
#[derive(Debug)]
pub struct ConsVal<T> {
    cons_id: u64,
    id: u32,
    _marker: PhantomData<fn(T) -> T>,
}

impl<T> Copy for ConsVal<T> {}

impl<T> Clone for ConsVal<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> PartialEq for ConsVal<T> {
    fn eq(&self, other: &Self) -> bool {
        self.cons_id == other.cons_id && self.id == other.id
    }
}

impl<T> Eq for ConsVal<T> {}

impl<T> Hash for ConsVal<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.cons_id.hash(state);
        self.id.hash(state);
    }
}

impl<T> ConsVal<T> {
    fn new(cons_id: u64, id: u32) -> Self {
        Self {
            cons_id,
            id,
            _marker: PhantomData,
        }
    }
}

pub struct Cons<T>
where
    T: Eq + Hash + Clone,
{
    id: u64,
    next: u32,
    cis: HashMap<T, u32>,
    trans: HashMap<u32, T>,
}

impl<T> Default for Cons<T>
where
    T: Eq + Hash + Clone,
{
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Cons<T>
where
    T: Eq + Hash + Clone,
{
    pub fn new() -> Self {
        let id = NEXT_CONS_ID.fetch_add(1, Ordering::Relaxed);
        Self {
            id,
            next: 0,
            cis: HashMap::new(),
            trans: HashMap::new(),
        }
    }

    /// OCaml `MakeCons.mk`。
    pub fn mk(&mut self, value: T) -> ConsVal<T> {
        if let Some(&id) = self.cis.get(&value) {
            return ConsVal::new(self.id, id);
        }

        let id = self.next;
        self.next += 1;
        self.cis.insert(value.clone(), id);
        self.trans.insert(id, value);
        ConsVal::new(self.id, id)
    }

    pub fn proj(&self, symbol: ConsVal<T>) -> Option<&T> {
        if symbol.cons_id != self.id {
            return None;
        }
        self.trans.get(&symbol.id)
    }

    pub fn proj_cloned(&self, symbol: ConsVal<T>) -> Option<T> {
        if symbol.cons_id != self.id {
            return None;
        }
        self.trans.get(&symbol.id).cloned()
    }
}

pub type Symbol = ConsVal<String>;
pub type SymbolCons = Cons<String>;

pub trait LensElem: Any + Debug {
    fn clone_box(&self) -> Box<dyn LensElem>;
}

impl Clone for Box<dyn LensElem> {
    fn clone(&self) -> Self {
        self.clone_box()
    }
}

#[derive(Debug, Default, Clone)]
pub struct Lens {
    ctnt: HashMap<TypeId, Box<dyn LensElem>>,
}

impl Lens {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get<T: Any>(&self) -> Option<&T> {
        self.ctnt
            .get(&TypeId::of::<T>())
            .and_then(|v| <dyn Any>::downcast_ref(v))
    }
    pub fn get_mut<T: Any>(&mut self) -> Option<&mut T> {
        self.ctnt
            .get_mut(&TypeId::of::<T>())
            .and_then(|v| <dyn Any>::downcast_mut(v))
    }
    pub fn contains<T: Any>(&self) -> bool {
        self.ctnt.contains_key(&TypeId::of::<T>())
    }
    pub fn insert<T: LensElem>(&mut self, value: T) -> Option<T> {
        self.ctnt
            .insert(TypeId::of::<T>(), Box::new(value))
            .and_then(|v| Box::<dyn Any>::downcast::<T>(v).ok())
            .map(|v| *v)
    }
    pub fn remove<T: Any>(&mut self) -> Option<T> {
        self.ctnt
            .remove(&TypeId::of::<T>())
            .and_then(|v| Box::<dyn Any>::downcast::<T>(v).ok())
            .map(|v| *v)
    }
}
