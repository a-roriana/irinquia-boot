//! References, places, borrowing, and the `lease`/`transit` place pattern.
//!
//! A `lease` binding `(let (((lease cont ref) target)) body ...)` expands to a
//! handler of the standard bipartite place protocol `std:ref:transit-place`.
//! The body runs with a mutable reference `ref` into the place. Committing the
//! place with `(transit cont [value])`:
//!
//! 1. writes the staged value back into the underlying place,
//! 2. invalidates the lease handle (modality `Zero` / `u_0`), so any later
//!    dereference through it raises `use of invalidated lease reference`, and
//! 3. resumes the place's continuation, skipping the rest of the lease body.

use std::{
    cell::{Cell as StdCell, RefCell},
    rc::Rc,
};

use super::{
    eval::{ContAction, EvalError, Frame, Interp, Mode, non_comment},
    value::{Cell, Cont, RefHandle, SharedEnv, Value},
};
use crate::{parse::Ast, util::Symbol};

/// The runtime state of one active lease.
pub struct LeaseState {
    /// The mutable reference handed to the body.
    pub reference: Rc<RefHandle>,
    /// The underlying place (a reference supplied by the place owner).
    pub place: Option<Rc<RefHandle>>,
    /// Whether `transit` already committed the place.
    pub committed: Rc<StdCell<bool>>,
    /// Whether the lease continuation was consumed; shared with the `Cont`.
    pub consumed: Rc<StdCell<bool>>,
    /// Frame depth of the enclosing `let`, used to leave the lease body.
    pub base_depth: usize,
}

impl std::fmt::Debug for LeaseState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LeaseState")
            .field("committed", &self.committed.get())
            .field("base_depth", &self.base_depth)
            .finish()
    }
}

/// A fresh handle over `cell` with its own validity flag.
pub(crate) fn fresh_handle(cell: Rc<RefCell<Cell>>, mutable: bool) -> Rc<RefHandle> {
    Rc::new(RefHandle { cell, mutable, valid: Rc::new(StdCell::new(true)) })
}

/// Borrow an already-evaluated value (`(. target &)`, `(&* ref)` fallbacks).
pub(crate) fn borrow_value(value: &Value, mutable: bool) -> Value {
    match value {
        Value::Ref(handle) => Value::Ref(handle.reborrow(mutable)),
        other => Value::Ref(RefHandle::new(other.clone(), mutable)),
    }
}

/// Reborrow coercion `(&* v)`: narrows a reference's capability, with identity
/// erasure for non-references.
pub(crate) fn reborrow_value(value: Value) -> Value {
    match value {
        Value::Ref(handle) => {
            let mutable = handle.mutable;
            Value::Ref(handle.reborrow(mutable))
        }
        other => other,
    }
}

/// `(& place)` / `(&! place)`.
pub(crate) fn eval_borrow(
    interp: &mut Interp,
    args: &[Ast],
    env: SharedEnv,
    mutable: bool,
) -> Result<Mode, EvalError> {
    let args = non_comment(args);
    let Some(target) = args.first() else {
        return Err(EvalError::syntax("borrow expects a place"));
    };
    if let Some(name) = target.as_ident() {
        let handle = env.lookup(name).ok_or_else(|| interp.unbound(name))?;
        // Auto-deref: borrowing a variable that already holds a reference
        // borrows the referenced place.
        if let Value::Ref(inner) = handle.read_raw() {
            return Ok(Mode::Ret(Value::Ref(inner.reborrow(mutable))));
        }
        return Ok(Mode::Ret(Value::Ref(fresh_handle(handle.cell.clone(), mutable))));
    }
    interp.frames.push(Frame::Borrow { mutable });
    interp.step(target, env)
}

/// `(let-lease (cont ref) init body...)`, produced by expanding a `lease`
/// pattern in `let`.
pub(crate) fn eval_let_lease(
    interp: &mut Interp,
    args: &[Ast],
    env: SharedEnv,
) -> Result<Mode, EvalError> {
    let args = non_comment(args);
    let Some(names) = args.first().and_then(Ast::as_list) else {
        return Err(EvalError::syntax("let-lease expects (cont ref)"));
    };
    let names = non_comment(names);
    if names.len() != 2 {
        return Err(EvalError::syntax("let-lease expects (cont ref)"));
    }
    let Some(cont) = names[0].as_ident() else {
        return Err(EvalError::syntax("let-lease continuation must be a name"));
    };
    let Some(place) = names[1].as_ident() else {
        return Err(EvalError::syntax("let-lease reference must be a name"));
    };
    let Some(init) = args.get(1) else {
        return Err(EvalError::syntax("let-lease expects an initial place"));
    };
    let body = args[2..].to_vec();
    interp.frames.push(Frame::LeaseInit { cont, place, body, env: env.clone() });
    interp.step(init, env)
}

/// Set up a lease from the evaluated place and bind `cont`/`ref` in `env`.
pub(crate) fn enter_lease(
    interp: &mut Interp,
    env: &SharedEnv,
    cont_name: Symbol,
    place_name: Symbol,
    init: Value,
) -> Result<Rc<LeaseState>, EvalError> {
    let place = match init {
        Value::Ref(handle) => Some(handle),
        Value::Unit => None,
        other => Some(RefHandle::new(other, true)),
    };
    if let Some(place) = &place {
        if !place.mutable {
            return Err(EvalError::type_error(
                "lease requires an exclusive (mutable) place reference",
            ));
        }
        if !place.is_valid() {
            return Err(EvalError::InvalidReference);
        }
    }
    let reference = match &place {
        Some(place) => fresh_handle(place.cell.clone(), true),
        None => RefHandle::new(Value::Unit, true),
    };
    let consumed = Rc::new(StdCell::new(false));
    let lease = Rc::new(LeaseState {
        reference: reference.clone(),
        place,
        committed: Rc::new(StdCell::new(false)),
        consumed: consumed.clone(),
        base_depth: interp.frames.len(),
    });
    let cont = Value::Cont(Rc::new(Cont {
        stack_slice: Vec::new(),
        prompt_tag: 0,
        consumed,
        base_depth: lease.base_depth,
        prompt: None,
        lease: Some(lease.clone()),
    }));
    env.define(cont_name, cont);
    env.define(place_name, Value::Ref(reference));
    Ok(lease)
}

/// `(transit cont [value])`: commit and leave the lease body.
pub(crate) fn do_transit(
    interp: &mut Interp,
    cont_value: Value,
    payload: Option<Value>,
) -> Result<Mode, EvalError> {
    let cont = match cont_value {
        Value::Cont(cont) => cont,
        other => {
            return Err(EvalError::type_error(format!(
                "transit expects a lease continuation, got {}",
                interp.type_name(&other)
            )));
        }
    };
    let Some(lease) = cont.lease.clone() else {
        return Err(EvalError::type_error(
            "transit expects a lease continuation (use continue for handlers)",
        ));
    };
    if cont.consumed.replace(true) {
        return Err(EvalError::Reentrant("lease continuation already committed".to_string()));
    }
    commit_lease(interp, &lease, payload, &cont)
}

/// Shared commit path used by `transit` and by `continue` on a lease
/// continuation.
pub(crate) fn commit_lease(
    interp: &mut Interp,
    lease: &Rc<LeaseState>,
    payload: Option<Value>,
    cont: &Rc<Cont>,
) -> Result<Mode, EvalError> {
    if lease.committed.replace(true) {
        return Err(EvalError::Reentrant("lease place already committed".to_string()));
    }
    let _ = interp;
    if let Some(value) = payload {
        lease.reference.write(value)?;
    }
    let staged = lease.reference.read_raw();
    if let Some(place) = &lease.place {
        if !Rc::ptr_eq(&place.cell, &lease.reference.cell) {
            place.write(staged)?;
        }
    }
    lease.consumed.set(true);
    lease.reference.invalidate();
    Ok(Mode::Jump { target: cont.base_depth, value: Value::Unit })
}

/// `(transit! cont ref value)`: commit an explicitly supplied value and
/// dispose of `ref`. The middle argument is accepted for surface compatibility
/// and must denote the lease reference.
pub(crate) fn eval_transit_bang(
    interp: &mut Interp,
    args: &[Ast],
    env: SharedEnv,
) -> Result<Mode, EvalError> {
    let args = non_comment(args);
    if args.is_empty() {
        return Err(EvalError::syntax("transit! expects a continuation"));
    }
    let payload = if args.len() >= 2 { args.last().cloned() } else { None };
    interp.frames.push(Frame::ContExpr {
        value: payload,
        env: env.clone(),
        action: ContAction::Transit,
        cont: None,
    });
    interp.step(&args[0], env)
}

/// Create a new reference for an already-evaluated value.
pub fn make_ref(value: Value, mutable: bool) -> Value {
    Value::Ref(RefHandle::new(value, mutable))
}

/// A default lease protocol name, exposed for tooling and tests.
pub const TRANSIT_PLACE_PROTOCOL: &str = "std:ref:transit-place";
