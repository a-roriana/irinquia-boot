//! Delimited effect handlers and bipartite protocols.
//!
//! `with-handler` installs a prompt (a `PromptState`) on the machine's frame
//! stack. `perform` finds the innermost prompt that declares the requested
//! action, captures the frames between the prompt and the perform site as a
//! single-shot continuation, and runs the matching handler clause.
//!
//! Resumption (`continue`) reinstalls the captured slice at its prompt, while
//! `cleanup` discards the slice. Both mark the continuation consumed, enforcing
//! the anti-reentrancy (single-shot) contract of `docs/formal.typ`.

use std::{cell::Cell as StdCell, rc::Rc};

use super::{
    env::Env,
    eval::{ContAction, EvalError, Frame, Interp, Mode, non_comment},
    value::{Cont, SharedEnv, TagId, Value},
};
use crate::{parse::Ast, util::Symbol};

/// One handler clause of a `with-handler` form.
#[derive(Clone, Debug)]
pub struct HandlerClause {
    /// The performed action (effect or protocol action name) this clause handles.
    pub action: Symbol,
    /// Ordinary parameters bound to the performed payload.
    pub params: Vec<Symbol>,
    /// The `#:cont k` continuation parameter.
    pub cont: Option<Symbol>,
    /// The optional `#:as name` handler binding.
    pub tag_name: Option<Symbol>,
    pub body: Vec<Ast>,
}

/// A live prompt installed by `with-handler`.
pub struct PromptState {
    pub tag: TagId,
    pub clauses: Vec<HandlerClause>,
    pub env: SharedEnv,
    pub protocol: Option<Symbol>,
}

impl std::fmt::Debug for PromptState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PromptState")
            .field("tag", &self.tag)
            .field("clauses", &self.clauses.len())
            .finish()
    }
}

impl PromptState {
    pub fn handles(&self, action: Symbol) -> bool {
        self.clauses.iter().any(|clause| clause.action == action) || self.protocol == Some(action)
    }

    pub fn clause_for(&self, action: Symbol) -> Option<&HandlerClause> {
        self.clauses
            .iter()
            .find(|clause| clause.action == action)
            .or_else(|| if self.protocol == Some(action) { self.clauses.first() } else { None })
    }
}

/// `(with-handler (clauses...) body...)`.
pub(crate) fn eval_with_handler(
    interp: &mut Interp,
    args: &[Ast],
    env: SharedEnv,
) -> Result<Mode, EvalError> {
    let Some(clauses_ast) = args.first() else {
        return Err(EvalError::syntax("with-handler expects a clause list and a body"));
    };
    let Some(clause_asts) = clauses_ast.as_list() else {
        return Err(EvalError::syntax("with-handler expects a clause list"));
    };
    let mut clauses = Vec::new();
    for clause in non_comment(clause_asts) {
        clauses.push(parse_clause(interp, &clause)?);
    }
    let tag = interp.next_tag;
    interp.next_tag += 1;
    let tag_names: Vec<Symbol> = clauses.iter().filter_map(|clause| clause.tag_name).collect();
    let state = Rc::new(PromptState { tag, clauses, env: env.clone(), protocol: None });
    interp.frames.push(Frame::Prompt { state });

    // `#:as name` binds the handler tag inside the handled body.
    let body_env = if tag_names.is_empty() {
        env
    } else {
        let child = Env::child(&env);
        for name in tag_names {
            child.define(name, Value::Tag(tag));
        }
        child
    };
    interp.begin_body(&args[1..], body_env)
}

fn parse_clause(interp: &mut Interp, clause: &Ast) -> Result<HandlerClause, EvalError> {
    let Some(items) = clause.as_list() else {
        return Err(EvalError::syntax("handler clause must be a list"));
    };
    let items = non_comment(items);
    let Some(signature) = items.first().and_then(Ast::as_list) else {
        return Err(EvalError::syntax("handler clause expects an action signature"));
    };
    let signature = non_comment(signature);
    let Some(action) = signature.first().and_then(Ast::as_ident) else {
        return Err(EvalError::syntax("handler clause needs an action name"));
    };

    let mut params = Vec::new();
    let mut cont = None;
    let mut i = 1;
    while i < signature.len() {
        if let Some(name) = signature[i].as_ident() {
            if interp.symbol_name(name) == "#:cont" {
                i += 1;
                cont = signature.get(i).and_then(Ast::as_ident);
                if cont.is_none() {
                    return Err(EvalError::syntax("#:cont expects a variable name"));
                }
            } else {
                params.push(name);
            }
        } else if let Some(inner) = signature[i].as_list() {
            let inner = non_comment(inner);
            let Some(name) = inner.first().and_then(Ast::as_ident) else {
                return Err(EvalError::syntax("invalid handler parameter"));
            };
            params.push(name);
        } else {
            return Err(EvalError::syntax("invalid handler parameter"));
        }
        i += 1;
    }

    let mut body = Vec::new();
    let mut tag_name = None;
    let mut i = 1;
    while i < items.len() {
        if interp.sym_is(&items[i], "#:as") {
            i += 1;
            tag_name = items.get(i).and_then(Ast::as_ident);
            if tag_name.is_none() {
                return Err(EvalError::syntax("#:as expects a name"));
            }
            i += 1;
            continue;
        }
        if interp.sym_is(&items[i], "#:escape")
            || interp.sym_is(&items[i], "#:drop")
            || interp.sym_is(&items[i], "#:no-drop")
        {
            i += 1;
            continue;
        }
        body.push(items[i].clone());
        i += 1;
    }
    if body.is_empty() {
        return Err(EvalError::syntax("handler clause needs a body"));
    }
    let tag_name = tag_name;
    Ok(HandlerClause { action, params, cont, tag_name, body })
}

/// `(perform (effect args...))` / `(perform effect args...)`.
pub(crate) fn eval_perform(
    interp: &mut Interp,
    args: &[Ast],
    env: SharedEnv,
) -> Result<Mode, EvalError> {
    let args = non_comment(args);
    let mut i = 0;
    if args.get(i).is_some_and(|a| interp.sym_is(a, "#:escape")) {
        i += 1;
    }
    let Some(spec) = args.get(i) else {
        return Err(EvalError::syntax("perform expects an effect"));
    };
    let (name, op_args): (Symbol, Vec<Ast>) = if let Some(items) = spec.as_list() {
        let items = non_comment(items);
        let Some(name) = items.first().and_then(Ast::as_ident) else {
            return Err(EvalError::syntax("perform expects an effect name"));
        };
        (name, items[1..].to_vec())
    } else if let Some(name) = spec.as_ident() {
        (name, args[i + 1..].to_vec())
    } else {
        return Err(EvalError::syntax("perform expects an effect name"));
    };

    if op_args.is_empty() {
        return do_perform(interp, name, Vec::new());
    }
    interp.frames.push(Frame::PerformArgs {
        name,
        done: Vec::new(),
        rest: op_args[1..].to_vec(),
        env: env.clone(),
    });
    interp.step(&op_args[0], env)
}

/// Deliver a performed action to the innermost matching prompt.
pub(crate) fn do_perform(
    interp: &mut Interp,
    name: Symbol,
    args: Vec<Value>,
) -> Result<Mode, EvalError> {
    let prompt_index = interp
        .frames
        .iter()
        .rposition(|frame| matches!(frame, Frame::Prompt { state } if state.handles(name)));
    let Some(prompt_index) = prompt_index else {
        return Err(EvalError::Effect(format!("unhandled effect: {}", interp.symbol_name(name))));
    };

    let prompt = match interp.frames.remove(prompt_index) {
        Frame::Prompt { state } => state,
        _ => unreachable!("located a prompt frame"),
    };
    let slice = interp.frames.split_off(prompt_index);
    let base_depth = interp.frames.len();

    let Some(clause) = prompt.clause_for(name).cloned() else {
        return Err(EvalError::Effect(format!(
            "no handler clause for {}",
            interp.symbol_name(name)
        )));
    };
    if clause.params.len() != args.len() {
        return Err(EvalError::Arity(format!(
            "handler for {} expects {} arguments, got {}",
            interp.symbol_name(name),
            clause.params.len(),
            args.len()
        )));
    }

    let consumed = Rc::new(StdCell::new(false));
    let cont = Value::Cont(Rc::new(Cont {
        stack_slice: slice,
        prompt_tag: prompt.tag,
        consumed,
        base_depth,
        prompt: Some(prompt.clone()),
        lease: None,
    }));

    let handler_env = Env::child(&prompt.env);
    for (param, value) in clause.params.iter().zip(args) {
        handler_env.define(*param, value);
    }
    if let Some(cont_name) = clause.cont {
        handler_env.define(cont_name, cont);
    }
    if let Some(tag_name) = clause.tag_name {
        handler_env.define(tag_name, Value::Tag(prompt.tag));
    }
    let body = clause.body.clone();
    interp.begin_body(&body, handler_env)
}

/// `(continue k [v])`, `(cleanup k)`, `(transit k [v])`.
pub(crate) fn eval_control(
    interp: &mut Interp,
    args: &[Ast],
    env: SharedEnv,
    action: ContAction,
) -> Result<Mode, EvalError> {
    let args = non_comment(args);
    let Some(cont_ast) = args.first() else {
        return Err(EvalError::syntax("continuation form expects a continuation"));
    };
    let payload = match action {
        ContAction::Cleanup => None,
        _ => args.get(1).cloned(),
    };
    interp.frames.push(Frame::ContExpr { value: payload, env: env.clone(), action, cont: None });
    interp.step(cont_ast, env)
}

/// Resume a captured continuation.
pub(crate) fn do_continue(
    interp: &mut Interp,
    cont_value: Value,
    payload: Option<Value>,
) -> Result<Mode, EvalError> {
    let cont = match cont_value {
        Value::Cont(cont) => cont,
        other => {
            return Err(EvalError::type_error(format!(
                "expected a continuation, got {}",
                interp.type_name(&other)
            )));
        }
    };
    if cont.consumed.replace(true) {
        return Err(EvalError::Reentrant("continuation already resumed or cleaned up".to_string()));
    }

    if let Some(lease) = cont.lease.clone() {
        return super::place::commit_lease(interp, &lease, payload, &cont);
    }

    let Some(prompt) = cont.prompt.clone() else {
        return Err(EvalError::syntax("continuation has no prompt to resume into"));
    };
    if cont.base_depth > interp.frames.len() {
        return Err(EvalError::Reentrant(
            "continuation resumed outside its dynamic extent".to_string(),
        ));
    }

    let value = payload.unwrap_or(Value::Unit);
    let handler_frames = interp.frames.split_off(cont.base_depth);
    interp.frames.push(Frame::Prompt { state: prompt });
    interp.frames.extend(cont.stack_slice.iter().cloned());
    interp.frames.extend(handler_frames);
    Ok(Mode::Ret(value))
}

/// Discard a captured continuation without resuming it.
pub(crate) fn do_cleanup(interp: &mut Interp, cont_value: Value) -> Result<Mode, EvalError> {
    let cont = match cont_value {
        Value::Cont(cont) => cont,
        other => {
            return Err(EvalError::type_error(format!(
                "expected a continuation, got {}",
                interp.type_name(&other)
            )));
        }
    };
    if cont.consumed.replace(true) {
        return Err(EvalError::Reentrant("continuation already resumed or cleaned up".to_string()));
    }
    if let Some(lease) = &cont.lease {
        // In-band slice reclamation: drop the lease without committing.
        lease.reference.invalidate();
        return Ok(Mode::Jump { target: cont.base_depth, value: Value::Unit });
    }
    Ok(Mode::Ret(Value::Unit))
}
