//! The irinquia image runtime (GC-based evaluator world).
//!
//! The image world is the interpreter-backed half of irinquia: S-expression
//! programs are evaluated directly over runtime [`Value`]s, with reference
//! cells, sum-of-products data, delimited effect handlers, place leasing, and
//! persistent image snapshots.
//!
//! ```no_run
//! use irinquia_boot::image::{Interp, Value};
//!
//! let mut interp = Interp::new();
//! let value = interp.eval_str("(+ 1 2)").unwrap();
//! assert!(matches!(value, Value::Int(3)));
//! ```
//!
//! The entry points are [`Interp::new`], [`Interp::eval_str`], and
//! [`Interp::eval_program`]; modules mirror the runtime's concerns:
//!
//! - [`value`]: runtime values, references, closures, continuations.
//! - [`env`]: lexical environments and declaration registries.
//! - [`eval`]: the frame-stack evaluator and special forms.
//! - [`effects`]: `with-handler`/`perform`/`continue`/`cleanup`.
//! - [`place`]: `&`/`&!`/`&*`, `lease` and `transit`.
//! - [`snapshot`]: image persistence.
//! - `builtins`: the native prelude.

pub mod builtins;
pub mod effects;
pub mod env;
pub mod eval;
pub mod place;
pub mod snapshot;
pub mod value;

pub use effects::{HandlerClause, PromptState};
pub use env::{
    AlgDef, AlgRegistry, CtorInfo, EffectDef, Env, ProtoAction, ProtoNode, ProtoSide, ProtocolDef,
    SigDef, SigMethod, TypeDef, TypeRegistry,
};
pub use eval::{
    ContAction, ElimClause, EvalError, Frame, Interp, LetSpec, Mode, Pattern, is_special_form,
    make_native,
};
pub use place::LeaseState;
pub use value::{
    Cell, Closure, Cont, DispatchSet, Method, NativeFn, NativeImpl, RefHandle, SharedEnv,
    StackSlice, TagId, Value,
};
