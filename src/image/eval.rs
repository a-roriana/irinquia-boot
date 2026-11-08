//! The image world's evaluator.
//!
//! Evaluation is a small explicit-machine loop (frames + mode) rather than
//! native Rust recursion. Keeping the frame stack reified is what makes
//! delimited continuations (`perform`/`continue`/`cleanup`) and place leasing
//! (`lease`/`transit`) implementable: an effect captures the frames between the
//! `perform` site and its enclosing `with-handler` prompt.
//!
//! Tail calls do not grow the frame stack: applying a closure dispatches its
//! body directly into the current machine, so named-`let` loops run in constant
//! frame space.

use std::{collections::HashMap, fmt, rc::Rc};

use crate::{
    image::{
        builtins,
        effects::PromptState,
        env::{AlgRegistry, EffectDef, Env, ProtocolDef, SigDef, TypeDef, TypeRegistry},
        place::LeaseState,
        value::{Closure, DispatchSet, Method, NativeFn, RefHandle, SharedEnv, TagId, Value},
    },
    parse::{Ast, Elem, Lit, ParseError, Pos, Span, parse},
    util::{Symbol, SymbolCons},
};

/// Errors raised by the image runtime.
#[derive(Debug, Clone, PartialEq)]
pub enum EvalError {
    Parse(ParseError),
    Syntax(String),
    Unbound(String),
    NotCallable(String),
    Arity(String),
    Type(String),
    Effect(String),
    Reentrant(String),
    /// A reference whose lease has already been committed (`transit`).
    InvalidReference,
    /// A write through a shared (`&`) borrow.
    ImmutableReference,
    /// A runtime-raised error from `(error ...)`.
    Raised(String),
    Abort(String),
    Io(String),
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::Parse(err) => write!(f, "parse error: {err}"),
            EvalError::Syntax(msg) => write!(f, "syntax error: {msg}"),
            EvalError::Unbound(name) => write!(f, "unbound variable: {name}"),
            EvalError::NotCallable(name) => write!(f, "value is not callable: {name}"),
            EvalError::Arity(msg) => write!(f, "arity error: {msg}"),
            EvalError::Type(msg) => write!(f, "type error: {msg}"),
            EvalError::Effect(msg) => write!(f, "effect error: {msg}"),
            EvalError::Reentrant(msg) => write!(f, "continuation error: {msg}"),
            EvalError::InvalidReference => {
                write!(f, "use of invalidated lease reference")
            }
            EvalError::ImmutableReference => write!(f, "cannot mutate a shared borrow"),
            EvalError::Raised(msg) => write!(f, "raised: {msg}"),
            EvalError::Abort(msg) => write!(f, "aborted process: {msg}"),
            EvalError::Io(msg) => write!(f, "io error: {msg}"),
        }
    }
}

impl std::error::Error for EvalError {}

impl From<ParseError> for EvalError {
    fn from(err: ParseError) -> Self {
        EvalError::Parse(err)
    }
}

impl EvalError {
    pub fn syntax(msg: impl Into<String>) -> Self {
        EvalError::Syntax(msg.into())
    }

    pub fn type_error(msg: impl Into<String>) -> Self {
        EvalError::Type(msg.into())
    }
}

/// Where the machine is focused.
pub enum Mode {
    Eval(Ast, SharedEnv),
    Ret(Value),
    Jump { target: usize, value: Value },
}

/// A binding pattern of `let`.
#[derive(Clone, Copy, Debug)]
pub enum Pattern {
    Var(Symbol),
    Wildcard,
}

/// One `let` binding: a pattern plus an initializer expression.
#[derive(Clone, Debug)]
pub struct LetSpec {
    pub pattern: Pattern,
    pub init: Ast,
}

/// One coproduct elimination clause.
#[derive(Clone, Debug)]
pub struct ElimClause {
    pub name: Symbol,
    pub vars: Vec<Symbol>,
    pub body: Vec<Ast>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContAction {
    Continue,
    Cleanup,
    Transit,
}

/// One `cond` clause: a test and its body.
#[derive(Clone, Debug)]
pub struct CondClause {
    pub test: Ast,
    pub body: Vec<Ast>,
}

/// Reified evaluation frames (the machine's continuation).
#[derive(Clone)]
pub enum Frame {
    Seq {
        rest: Vec<Ast>,
        env: SharedEnv,
    },
    If {
        conseq: Ast,
        alt: Ast,
        env: SharedEnv,
    },
    DefineValue {
        name: Symbol,
        env: SharedEnv,
    },
    LetNext {
        specs: Vec<LetSpec>,
        index: usize,
        values: Vec<Value>,
        body: Vec<Ast>,
        env: SharedEnv,
    },
    NamedLet {
        name: Symbol,
        params: Vec<Symbol>,
        inits: Vec<Ast>,
        index: usize,
        values: Vec<Value>,
        body: Vec<Ast>,
        env: SharedEnv,
    },
    App {
        func: Option<Value>,
        done: Vec<Value>,
        rest: Vec<Ast>,
        env: SharedEnv,
    },
    CtorArgs {
        ctor: Symbol,
        slots: Vec<Option<Ast>>,
        index: usize,
        values: Vec<Option<Value>>,
        env: SharedEnv,
    },
    Elim {
        clauses: Vec<ElimClause>,
        env: SharedEnv,
    },
    Dot {
        accessors: Vec<Ast>,
        env: SharedEnv,
    },
    DotCall {
        target: Value,
        func: Option<Value>,
        done: Vec<Value>,
        rest: Vec<Ast>,
        remaining: Vec<Ast>,
        env: SharedEnv,
    },
    DotResume {
        remaining: Vec<Ast>,
        env: SharedEnv,
    },
    PerformArgs {
        name: Symbol,
        done: Vec<Value>,
        rest: Vec<Ast>,
        env: SharedEnv,
    },
    ContExpr {
        value: Option<Ast>,
        env: SharedEnv,
        action: ContAction,
        /// For `continue`, the already-evaluated continuation.
        cont: Option<Value>,
    },
    Assign {
        handle: Rc<RefHandle>,
        return_old: bool,
    },
    RefTarget {
        value: Ast,
        env: SharedEnv,
        return_old: bool,
    },
    Deref,
    Borrow {
        mutable: bool,
    },
    Reborrow,
    Prompt {
        state: Rc<PromptState>,
    },
    LeaseInit {
        cont: Symbol,
        place: Symbol,
        body: Vec<Ast>,
        env: SharedEnv,
    },
    LeaseBody {
        lease: Rc<LeaseState>,
    },
    And {
        rest: Vec<Ast>,
        env: SharedEnv,
    },
    Or {
        rest: Vec<Ast>,
        env: SharedEnv,
    },
    Cond {
        current: Box<CondClause>,
        rest: Vec<CondClause>,
        env: SharedEnv,
    },
    DropValue,
    Not,
}

impl fmt::Debug for Frame {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Frame::Seq { .. } => "Seq",
            Frame::If { .. } => "If",
            Frame::DefineValue { .. } => "DefineValue",
            Frame::LetNext { .. } => "LetNext",
            Frame::NamedLet { .. } => "NamedLet",
            Frame::App { .. } => "App",
            Frame::CtorArgs { .. } => "CtorArgs",
            Frame::Elim { .. } => "Elim",
            Frame::Dot { .. } => "Dot",
            Frame::DotCall { .. } => "DotCall",
            Frame::DotResume { .. } => "DotResume",
            Frame::PerformArgs { .. } => "PerformArgs",
            Frame::ContExpr { .. } => "ContExpr",
            Frame::Assign { .. } => "Assign",
            Frame::RefTarget { .. } => "RefTarget",
            Frame::Deref => "Deref",
            Frame::Borrow { .. } => "Borrow",
            Frame::Reborrow => "Reborrow",
            Frame::Prompt { .. } => "Prompt",
            Frame::LeaseInit { .. } => "LeaseInit",
            Frame::LeaseBody { .. } => "LeaseBody",
            Frame::And { .. } => "And",
            Frame::Or { .. } => "Or",
            Frame::Cond { .. } => "Cond",
            Frame::DropValue => "DropValue",
            Frame::Not => "Not",
        };
        f.write_str(name)
    }
}

/// The image world interpreter.
pub struct Interp {
    pub symbols: SymbolCons,
    pub globals: SharedEnv,
    pub types: TypeRegistry,
    pub sigs: HashMap<Symbol, SigDef>,
    pub algs: AlgRegistry,
    pub protocols: HashMap<Symbol, ProtocolDef>,
    pub effects: HashMap<Symbol, EffectDef>,
    pub macros: HashMap<Symbol, Ast>,
    /// Lines emitted by `print`/`println`, useful for tests and tooling.
    pub output: Vec<String>,
    /// Optional fuel limit for runaway programs.
    pub step_limit: Option<u64>,
    pub(crate) frames: Vec<Frame>,
    pub(crate) next_tag: TagId,
    pub(crate) next_tmp: u64,
}

impl Default for Interp {
    fn default() -> Self {
        Self::new()
    }
}

impl Interp {
    /// A fresh image with the native prelude installed.
    pub fn new() -> Self {
        let mut interp = Self {
            symbols: SymbolCons::new(),
            globals: Env::root(),
            types: TypeRegistry::default(),
            sigs: HashMap::new(),
            algs: AlgRegistry::default(),
            protocols: HashMap::new(),
            effects: HashMap::new(),
            macros: HashMap::new(),
            output: Vec::new(),
            step_limit: None,
            frames: Vec::new(),
            next_tag: 1,
            next_tmp: 0,
        };
        builtins::install(&mut interp);
        register_standard_protocol(&mut interp);
        interp
    }

    /// Parse and evaluate every top-level form, returning the last value.
    pub fn eval_str(&mut self, src: &str) -> Result<Value, EvalError> {
        self.eval_program(src)
    }

    pub fn eval_program(&mut self, src: &str) -> Result<Value, EvalError> {
        let forms: Vec<Ast> = {
            let mut parser = parse(src, &mut self.symbols);
            let mut forms = Vec::new();
            for form in parser.by_ref() {
                forms.push(form?);
            }
            forms
        };
        let mut last = Value::Unit;
        for form in &forms {
            last = self.eval(form, self.globals.clone())?;
        }
        Ok(last)
    }

    /// Evaluate one form in the global environment.
    pub fn eval(&mut self, expr: &Ast, env: SharedEnv) -> Result<Value, EvalError> {
        let base = self.frames.len();
        self.run_from(Mode::Eval(expr.clone(), env), base)
    }

    pub(crate) fn run_from(&mut self, mut mode: Mode, base: usize) -> Result<Value, EvalError> {
        let mut steps: u64 = 0;
        loop {
            steps += 1;
            if let Some(limit) = self.step_limit {
                if steps > limit {
                    return Err(EvalError::Abort(format!("step limit of {limit} exhausted")));
                }
            }
            match mode {
                Mode::Eval(expr, env) => mode = self.step(&expr, env)?,
                Mode::Ret(value) => {
                    if self.frames.len() <= base {
                        return Ok(value);
                    }
                    let frame = self.frames.pop().expect("frame stack is non-empty");
                    mode = self.ret(frame, value)?;
                }
                Mode::Jump { target, value } => {
                    let target = target.max(base);
                    while self.frames.len() > target {
                        self.frames.pop();
                    }
                    mode = Mode::Ret(value);
                }
            }
        }
    }

    /// Apply a callable value and wait for its result (used by natives such as
    /// `map` and `apply`).
    pub fn apply(&mut self, func: &Value, args: Vec<Value>) -> Result<Value, EvalError> {
        let base = self.frames.len();
        let mode = self.dispatch(func.clone(), args)?;
        self.run_from(mode, base)
    }

    pub(crate) fn symbol_name(&self, sym: Symbol) -> String {
        self.symbols.proj_cloned(sym).unwrap_or_else(|| "<symbol>".to_string())
    }

    pub(crate) fn intern(&mut self, name: &str) -> Symbol {
        self.symbols.mk(name.to_string())
    }

    pub(crate) fn sym_is(&self, ast: &Ast, name: &str) -> bool {
        match ast.as_ident() {
            Some(sym) => self.symbol_name(sym) == name,
            None => false,
        }
    }

    pub(crate) fn unbound(&self, sym: Symbol) -> EvalError {
        EvalError::Unbound(self.symbol_name(sym))
    }

    pub(crate) fn type_name(&self, value: &Value) -> String {
        match value {
            Value::Unit => "Unit".to_string(),
            Value::Bool(_) => "Bool".to_string(),
            Value::Int(_) => "Int".to_string(),
            Value::Float(_) => "Float".to_string(),
            Value::Char(_) => "Char".to_string(),
            Value::String(_) => "String".to_string(),
            Value::Symbol(_) => "Symbol".to_string(),
            Value::Product { ctor, .. } => self
                .types
                .ctor(*ctor)
                .map(|info| self.symbol_name(info.type_name))
                .unwrap_or_else(|| self.symbol_name(*ctor)),
            Value::Coproduct { variant, .. } => self
                .types
                .ctor(*variant)
                .map(|info| self.symbol_name(info.type_name))
                .unwrap_or_else(|| self.symbol_name(*variant)),
            Value::Closure(_) | Value::NativeFn(_) | Value::Ctor(_) | Value::Dispatch(_) => {
                "fn".to_string()
            }
            Value::Ref(_) => "Ref".to_string(),
            Value::Cont(_) => "Cont".to_string(),
            Value::List(_) => "List".to_string(),
            Value::Tag(_) => "Tag".to_string(),
        }
    }

    /// Render a value for diagnostics and tests.
    pub fn display(&self, value: &Value) -> String {
        self.display_inner(value, 0)
    }

    fn display_inner(&self, value: &Value, depth: usize) -> String {
        if depth > 16 {
            return "#<...>".to_string();
        }
        match value {
            Value::Unit => "()".to_string(),
            Value::Bool(true) => "#t".to_string(),
            Value::Bool(false) => "#f".to_string(),
            Value::Int(n) => n.to_string(),
            Value::Float(f) => {
                if f.fract() == 0.0 && f.is_finite() {
                    format!("{f:.1}")
                } else {
                    f.to_string()
                }
            }
            Value::Char(' ') => "#\\space".to_string(),
            Value::Char('\n') => "#\\newline".to_string(),
            Value::Char('\t') => "#\\tab".to_string(),
            Value::Char(c) => format!("#\\{c}"),
            Value::String(s) => format!("\"{s}\""),
            Value::Symbol(sym) => self.symbol_name(*sym),
            Value::Product { ctor, fields } => {
                let mut out = format!("({}", self.symbol_name(*ctor));
                for field in fields {
                    out.push(' ');
                    out.push_str(&self.display_inner(field, depth + 1));
                }
                out.push(')');
                out
            }
            Value::Coproduct { variant, payload } => {
                let mut out = format!("({}", self.symbol_name(*variant));
                for field in payload {
                    out.push(' ');
                    out.push_str(&self.display_inner(field, depth + 1));
                }
                out.push(')');
                out
            }
            Value::Closure(closure) => match closure.name {
                Some(name) => format!("#<closure {}>", self.symbol_name(name)),
                None => "#<closure>".to_string(),
            },
            Value::NativeFn(f) => format!("#<native {}>", self.symbol_name(f.name)),
            Value::Ctor(name) => format!("#<ctor {}>", self.symbol_name(*name)),
            Value::Dispatch(set) => format!("#<dispatch {}>", self.symbol_name(set.name)),
            Value::Ref(handle) => {
                if handle.is_valid() {
                    format!("#<ref {}>", self.display_inner(&handle.read_raw(), depth + 1))
                } else {
                    "#<invalid-ref>".to_string()
                }
            }
            Value::Cont(cont) => format!("#<continuation {}>", cont.prompt_tag),
            Value::List(items) => {
                let mut out = String::from("(");
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    out.push_str(&self.display_inner(item, depth + 1));
                }
                out.push(')');
                out
            }
            Value::Tag(tag) => format!("#<tag {tag}>"),
        }
    }

    // ------------------------------------------------------------------
    // Machine steps
    // ------------------------------------------------------------------

    pub(crate) fn step(&mut self, expr: &Ast, env: SharedEnv) -> Result<Mode, EvalError> {
        if expr.quoted {
            let datum = self.datum(expr)?;
            return Ok(Mode::Ret(datum));
        }
        match &expr.elem {
            Elem::Comment(..) => Ok(Mode::Ret(Value::Unit)),
            Elem::Lit(lit) => Ok(Mode::Ret(match lit {
                Lit::Int(n) => Value::Int(*n),
                Lit::Float(f) => Value::Float(*f),
                Lit::Bool(b) => Value::Bool(*b),
                Lit::Char(c) => Value::Char(*c),
                Lit::Str(s) => Value::String(s.clone()),
            })),
            Elem::Ident(sym) => {
                let handle = env.lookup(*sym).ok_or_else(|| self.unbound(*sym))?;
                Ok(Mode::Ret(handle.read()?))
            }
            Elem::List(items) | Elem::Bracket(items) => self.step_list(expr, items, env),
        }
    }

    fn step_list(&mut self, _expr: &Ast, items: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        let items = non_comment(items);
        if items.is_empty() {
            return Ok(Mode::Ret(Value::Unit));
        }

        if let Some(head) = items[0].as_ident() {
            let name = self.symbol_name(head);
            if is_special_form(&name) {
                return self.eval_special(&name, &items[1..], env);
            }

            // A constructor with labelled arguments: `(Point #:x 1 #:y 2)`.
            let ctor_value = env.get(head);
            if let Some(Value::Ctor(ctor)) = ctor_value {
                if let Some(info) = self.types.ctor(ctor).cloned() {
                    let args = &items[1..];
                    if args.iter().any(|arg| self.label_name(arg).is_some()) {
                        return self.eval_ctor_args(ctor, &info.fields, args, env);
                    }
                }
            }
        }

        let head = items[0].clone();
        let args = items[1..].to_vec();
        if args.is_empty() {
            self.frames.push(Frame::App {
                func: None,
                done: Vec::new(),
                rest: Vec::new(),
                env: env.clone(),
            });
        } else {
            self.frames.push(Frame::App {
                func: None,
                done: Vec::new(),
                rest: args,
                env: env.clone(),
            });
        }
        self.step(&head, env)
    }

    fn label_name(&self, ast: &Ast) -> Option<String> {
        let name = self.symbol_name(ast.as_ident()?);
        name.strip_prefix("#:").map(str::to_string)
    }

    fn eval_ctor_args(
        &mut self,
        ctor: Symbol,
        fields: &[Symbol],
        args: &[Ast],
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        let mut slots: Vec<Option<Ast>> = vec![None; fields.len()];
        let mut next_plain = 0usize;
        let mut i = 0;
        while i < args.len() {
            if let Some(label) = self.label_name(&args[i]) {
                let label_sym = self.intern(&label);
                let Some(index) = fields.iter().position(|f| *f == label_sym) else {
                    return Err(EvalError::syntax(format!("constructor has no field `{label}`")));
                };
                i += 1;
                let Some(value) = args.get(i) else {
                    return Err(EvalError::syntax("labelled argument without a value"));
                };
                slots[index] = Some(value.clone());
            } else {
                while next_plain < slots.len() && slots[next_plain].is_some() {
                    next_plain += 1;
                }
                if next_plain >= slots.len() {
                    return Err(EvalError::Arity(format!(
                        "too many arguments for constructor {}",
                        self.symbol_name(ctor)
                    )));
                }
                slots[next_plain] = Some(args[i].clone());
                next_plain += 1;
            }
            i += 1;
        }
        if let Some(missing) = slots.iter().position(Option::is_none) {
            return Err(EvalError::Arity(format!(
                "missing field {} for constructor {}",
                self.symbol_name(fields[missing]),
                self.symbol_name(ctor)
            )));
        }
        let values = vec![None; slots.len()];
        self.frames.push(Frame::CtorArgs {
            ctor,
            slots: slots.clone(),
            index: 0,
            values,
            env: env.clone(),
        });
        self.step(slots[0].as_ref().expect("checked"), env)
    }

    pub(crate) fn begin_body(&mut self, body: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        let body = non_comment(body);
        match body.split_first() {
            None => Ok(Mode::Ret(Value::Unit)),
            Some((first, rest)) => {
                if !rest.is_empty() {
                    self.frames.push(Frame::Seq { rest: rest.to_vec(), env: env.clone() });
                }
                self.step(first, env)
            }
        }
    }

    pub(crate) fn ret(&mut self, frame: Frame, value: Value) -> Result<Mode, EvalError> {
        match frame {
            Frame::Seq { rest, env } => {
                let mut rest = rest;
                let next = rest.remove(0);
                if !rest.is_empty() {
                    self.frames.push(Frame::Seq { rest, env: env.clone() });
                }
                self.step(&next, env)
            }
            Frame::If { conseq, alt, env } => {
                let cond = self.expect_bool(&value, "if condition")?;
                let branch = if cond { conseq } else { alt };
                self.step(&branch, env)
            }
            Frame::DefineValue { name, env } => {
                env.define(name, value);
                Ok(Mode::Ret(Value::Unit))
            }
            Frame::LetNext { specs, index, mut values, body, env } => {
                values.push(value);
                let next = index + 1;
                if next < specs.len() {
                    let init = specs[next].init.clone();
                    self.frames.push(Frame::LetNext {
                        specs,
                        index: next,
                        values,
                        body,
                        env: env.clone(),
                    });
                    self.step(&init, env)
                } else {
                    let child = Env::child(&env);
                    for (spec, value) in specs.iter().zip(values) {
                        match spec.pattern {
                            Pattern::Var(name) => {
                                child.define(name, value);
                            }
                            Pattern::Wildcard => {}
                        }
                    }
                    self.begin_body(&body, child)
                }
            }
            Frame::NamedLet { name, params, inits, index, mut values, body, env } => {
                values.push(value);
                let next = index + 1;
                if next < inits.len() {
                    let init = inits[next].clone();
                    self.frames.push(Frame::NamedLet {
                        name,
                        params,
                        inits,
                        index: next,
                        values,
                        body,
                        env: env.clone(),
                    });
                    self.step(&init, env)
                } else {
                    let closure_env = Env::child(&env);
                    let closure = Value::Closure(Rc::new(Closure {
                        params,
                        body,
                        env: closure_env.clone(),
                        name: Some(name),
                    }));
                    closure_env.define(name, closure.clone());
                    self.dispatch(closure, values)
                }
            }
            Frame::App { func, mut done, rest, env } => match func {
                None => self.app_args(value, done, rest, env),
                Some(f) => {
                    done.push(value);
                    self.app_args(f, done, rest, env)
                }
            },
            Frame::CtorArgs { ctor, slots, index, mut values, env } => {
                values[index] = Some(value);
                let next = index + 1;
                if next < slots.len() {
                    self.frames.push(Frame::CtorArgs {
                        ctor,
                        slots: slots.clone(),
                        index: next,
                        values,
                        env: env.clone(),
                    });
                    self.step(slots[next].as_ref().expect("checked slot"), env)
                } else {
                    let fields: Vec<Value> =
                        values.into_iter().map(|v| v.expect("filled")).collect();
                    self.construct(ctor, fields)
                }
            }
            Frame::Elim { clauses, env } => self.eliminate(&value, &clauses, env),
            Frame::Dot { accessors, env } => self.dot_continue(value, &accessors, env),
            Frame::DotCall { target, func, mut done, rest, remaining, env } => match func {
                None => self.dot_call_args(value, target, done, rest, remaining, env),
                Some(f) => {
                    done.push(value);
                    self.dot_call_args(f, target, done, rest, remaining, env)
                }
            },
            Frame::DotResume { remaining, env } => self.dot_continue(value, &remaining, env),
            Frame::PerformArgs { name, mut done, rest, env } => {
                done.push(value);
                if rest.is_empty() {
                    crate::image::effects::do_perform(self, name, done)
                } else {
                    let next = rest[0].clone();
                    let rem = rest[1..].to_vec();
                    self.frames.push(Frame::PerformArgs {
                        name,
                        done,
                        rest: rem,
                        env: env.clone(),
                    });
                    self.step(&next, env)
                }
            }
            Frame::ContExpr { value: payload, env, action, cont } => {
                let Some(cont) = cont else {
                    let Some(payload) = payload else {
                        return self.finish_cont(action, value, None);
                    };
                    self.frames.push(Frame::ContExpr {
                        value: None,
                        env: env.clone(),
                        action,
                        cont: Some(value),
                    });
                    return self.step(&payload, env);
                };
                self.finish_cont(action, cont, Some(value))
            }
            Frame::Assign { handle, return_old } => {
                let old = handle.write(value)?;
                Ok(Mode::Ret(if return_old { old } else { Value::Unit }))
            }
            Frame::RefTarget { value: payload, env, return_old } => {
                let handle = match value {
                    Value::Ref(handle) => handle,
                    other => {
                        return Err(EvalError::type_error(format!(
                            "expected a reference, got {}",
                            self.type_name(&other)
                        )));
                    }
                };
                self.frames.push(Frame::Assign { handle, return_old });
                self.step(&payload, env)
            }
            Frame::Deref => {
                let handle = match value {
                    Value::Ref(handle) => handle,
                    other => {
                        return Err(EvalError::type_error(format!(
                            "expected a reference, got {}",
                            self.type_name(&other)
                        )));
                    }
                };
                Ok(Mode::Ret(handle.read()?))
            }
            Frame::Borrow { mutable } => {
                let borrowed = crate::image::place::borrow_value(&value, mutable);
                Ok(Mode::Ret(borrowed))
            }
            Frame::Reborrow => {
                let value = crate::image::place::reborrow_value(value);
                Ok(Mode::Ret(value))
            }
            Frame::Prompt { .. } => Ok(Mode::Ret(value)),
            Frame::LeaseInit { cont, place, body, env } => {
                let child = Env::child(&env);
                let lease = crate::image::place::enter_lease(self, &child, cont, place, value)?;
                self.frames.push(Frame::LeaseBody { lease });
                self.begin_body(&body, child)
            }
            Frame::LeaseBody { lease } => {
                lease.consumed.set(true);
                Ok(Mode::Ret(value))
            }
            Frame::And { rest, env } => {
                let truthy = self.expect_bool(&value, "and operand")?;
                if !truthy {
                    return Ok(Mode::Ret(Value::Bool(false)));
                }
                match rest.split_first() {
                    None => Ok(Mode::Ret(value)),
                    Some((first, tail)) => {
                        if !tail.is_empty() {
                            self.frames.push(Frame::And { rest: tail.to_vec(), env: env.clone() });
                        }
                        self.step(first, env)
                    }
                }
            }
            Frame::Or { rest, env } => {
                let truthy = self.expect_bool(&value, "or operand")?;
                if truthy {
                    return Ok(Mode::Ret(value));
                }
                match rest.split_first() {
                    None => Ok(Mode::Ret(value)),
                    Some((first, tail)) => {
                        if !tail.is_empty() {
                            self.frames.push(Frame::Or { rest: tail.to_vec(), env: env.clone() });
                        }
                        self.step(first, env)
                    }
                }
            }
            Frame::Cond { current, rest, env } => {
                let truthy = self.expect_bool(&value, "cond clause")?;
                if truthy {
                    self.begin_body(&current.body, env)
                } else {
                    match rest.split_first() {
                        None => Ok(Mode::Ret(Value::Unit)),
                        Some((next, tail)) => {
                            self.frames.push(Frame::Cond {
                                current: Box::new(next.clone()),
                                rest: tail.to_vec(),
                                env: env.clone(),
                            });
                            self.step(&next.test, env)
                        }
                    }
                }
            }
            Frame::DropValue => Ok(Mode::Ret(Value::Unit)),
            Frame::Not => {
                let b = self.expect_bool(&value, "not operand")?;
                Ok(Mode::Ret(Value::Bool(!b)))
            }
        }
    }

    fn app_args(
        &mut self,
        func: Value,
        done: Vec<Value>,
        rest: Vec<Ast>,
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        match rest.split_first() {
            None => self.dispatch(func, done),
            Some((first, tail)) => {
                self.frames.push(Frame::App {
                    func: Some(func),
                    done,
                    rest: tail.to_vec(),
                    env: env.clone(),
                });
                self.step(first, env)
            }
        }
    }

    fn dot_call_args(
        &mut self,
        func: Value,
        target: Value,
        done: Vec<Value>,
        rest: Vec<Ast>,
        remaining: Vec<Ast>,
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        match rest.split_first() {
            None => {
                let mut args = Vec::with_capacity(done.len() + 1);
                args.push(target);
                args.extend(done);
                if remaining.is_empty() {
                    self.dispatch(func, args)
                } else {
                    self.frames.push(Frame::DotResume { remaining, env });
                    self.dispatch(func, args)
                }
            }
            Some((first, tail)) => {
                self.frames.push(Frame::DotCall {
                    target,
                    func: Some(func),
                    done,
                    rest: tail.to_vec(),
                    remaining,
                    env: env.clone(),
                });
                self.step(first, env)
            }
        }
    }

    fn finish_cont(
        &mut self,
        action: ContAction,
        cont: Value,
        value: Option<Value>,
    ) -> Result<Mode, EvalError> {
        match action {
            ContAction::Continue => crate::image::effects::do_continue(self, cont, value),
            ContAction::Cleanup => crate::image::effects::do_cleanup(self, cont),
            ContAction::Transit => crate::image::place::do_transit(self, cont, value),
        }
    }

    fn expect_bool(&self, value: &Value, context: &str) -> Result<bool, EvalError> {
        match value {
            Value::Bool(b) => Ok(*b),
            other => Err(EvalError::type_error(format!(
                "{context} must be Bool, got {}",
                self.type_name(other)
            ))),
        }
    }

    fn construct(&mut self, ctor: Symbol, fields: Vec<Value>) -> Result<Mode, EvalError> {
        let Some(info) = self.types.ctor(ctor).cloned() else {
            return Err(EvalError::syntax(format!(
                "unknown constructor: {}",
                self.symbol_name(ctor)
            )));
        };
        if fields.len() != info.fields.len() {
            return Err(EvalError::Arity(format!(
                "constructor `{}` expects {} fields, got {}",
                self.symbol_name(ctor),
                info.fields.len(),
                fields.len()
            )));
        }
        let is_product =
            self.types.type_def(info.type_name).map(|def| def.is_product).unwrap_or(true);
        let value = if is_product {
            Value::Product { ctor, fields }
        } else {
            Value::Coproduct { variant: ctor, payload: fields }
        };
        Ok(Mode::Ret(value))
    }

    fn eliminate(
        &mut self,
        value: &Value,
        clauses: &[ElimClause],
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        let (tag, payload): (Symbol, Vec<Value>) = match value {
            Value::Coproduct { variant, payload } => (*variant, payload.clone()),
            Value::Product { ctor, fields } => (*ctor, fields.clone()),
            Value::Unit => {
                let Some(clause) = clauses.first() else {
                    return Err(EvalError::type_error("non-exhaustive elim on Unit"));
                };
                (clause.name, Vec::new())
            }
            other => {
                return Err(EvalError::type_error(format!(
                    "elim expects a coproduct, got {}",
                    self.type_name(other)
                )));
            }
        };
        let Some(clause) = clauses.iter().find(|c| c.name == tag) else {
            return Err(EvalError::type_error(format!(
                "non-exhaustive elim: no clause for `{}`",
                self.symbol_name(tag)
            )));
        };
        if clause.vars.len() != payload.len() {
            return Err(EvalError::Arity(format!(
                "elim clause `{}` binds {} variables but the variant carries {}",
                self.symbol_name(tag),
                clause.vars.len(),
                payload.len()
            )));
        }
        let child = Env::child(&env);
        for (name, value) in clause.vars.iter().zip(payload) {
            if self.symbol_name(*name) != "_" {
                child.define(*name, value);
            }
        }
        let body = clause.body.clone();
        self.begin_body(&body, child)
    }

    // ------------------------------------------------------------------
    // Application
    // ------------------------------------------------------------------

    pub(crate) fn dispatch(&mut self, func: Value, args: Vec<Value>) -> Result<Mode, EvalError> {
        match func {
            Value::Closure(closure) => {
                if closure.params.len() != args.len() {
                    return Err(EvalError::Arity(format!(
                        "closure expected {} arguments, got {}",
                        closure.params.len(),
                        args.len()
                    )));
                }
                let env = Env::child(&closure.env);
                for (param, value) in closure.params.iter().zip(args) {
                    env.define(*param, value);
                }
                let body = closure.body.clone();
                self.begin_body(&body, env)
            }
            Value::NativeFn(native) => {
                if let Some(arity) = native.arity {
                    if arity != args.len() {
                        return Err(EvalError::Arity(format!(
                            "native `{}` expected {} arguments, got {}",
                            self.symbol_name(native.name),
                            arity,
                            args.len()
                        )));
                    }
                }
                let result = (native.func)(self, &args)?;
                Ok(Mode::Ret(result))
            }
            Value::Ctor(ctor) => self.construct(ctor, args),
            Value::Dispatch(set) => {
                let chosen = set
                    .methods
                    .iter()
                    .find(|method| {
                        method.type_names.len() == args.len()
                            && method
                                .type_names
                                .iter()
                                .zip(&args)
                                .all(|(ty, arg)| self.matches_type(*ty, arg))
                    })
                    .or_else(|| set.methods.first());
                let Some(method) = chosen else {
                    return Err(EvalError::Effect(format!(
                        "no algebra instance for method `{}`",
                        self.symbol_name(set.name)
                    )));
                };
                let func = method.func.clone();
                self.dispatch(func, args)
            }
            Value::Cont(cont) => {
                let payload = args.into_iter().next();
                crate::image::effects::do_continue(self, Value::Cont(cont), payload)
            }
            other => Err(EvalError::NotCallable(self.display(&other))),
        }
    }

    fn matches_type(&self, ty: Symbol, value: &Value) -> bool {
        let name = self.symbol_name(ty);
        if name == "Self" || name == "T" {
            return true;
        }
        match value {
            Value::Int(_) => matches!(name.as_str(), "Int" | "Int32" | "Int64" | "Integer"),
            Value::Float(_) => matches!(name.as_str(), "Float" | "Float64" | "Float32"),
            Value::Bool(_) => name == "Bool",
            Value::Char(_) => name == "Char",
            Value::String(_) => name == "String",
            Value::Unit => name == "Unit",
            Value::Product { ctor, .. } | Value::Coproduct { variant: ctor, .. } => self
                .types
                .ctor(*ctor)
                .map(|info| self.symbol_name(info.type_name) == name)
                .unwrap_or(false),
            _ => false,
        }
    }

    // ------------------------------------------------------------------
    // Special forms
    // ------------------------------------------------------------------

    fn eval_special(
        &mut self,
        name: &str,
        args: &[Ast],
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        match name {
            "if" => {
                if args.len() != 3 {
                    return Err(EvalError::syntax("if expects a condition and two branches"));
                }
                self.frames.push(Frame::If {
                    conseq: args[1].clone(),
                    alt: args[2].clone(),
                    env: env.clone(),
                });
                self.step(&args[0], env)
            }
            "begin" => self.begin_body(args, env),
            "define" => self.eval_define(args, env),
            "set!" => self.eval_set(args, env),
            "get" | ".*" => {
                let Some(target) = args.first() else {
                    return Err(EvalError::syntax("get expects a reference"));
                };
                self.frames.push(Frame::Deref);
                self.step(target, env)
            }
            "replace" => {
                if args.len() != 2 {
                    return Err(EvalError::syntax("replace expects a reference and a value"));
                }
                self.frames.push(Frame::RefTarget {
                    value: args[1].clone(),
                    env: env.clone(),
                    return_old: true,
                });
                self.step(&args[0], env)
            }
            "drop" => {
                let Some(target) = args.first() else {
                    return Err(EvalError::syntax("drop expects a value"));
                };
                self.frames.push(Frame::DropValue);
                self.step(target, env)
            }
            "&" | ".&" => crate::image::place::eval_borrow(self, args, env, false),
            "&!" | ".&!" => crate::image::place::eval_borrow(self, args, env, true),
            "&*" => {
                let Some(target) = args.first() else {
                    return Err(EvalError::syntax("&* expects a value"));
                };
                self.frames.push(Frame::Reborrow);
                self.step(target, env)
            }
            "." => {
                let Some(target) = args.first() else {
                    return Err(EvalError::syntax(". expects a target"));
                };
                self.frames.push(Frame::Dot { accessors: args[1..].to_vec(), env: env.clone() });
                self.step(target, env)
            }
            "lambda" => self.eval_lambda(args, env),
            "let" => self.eval_let(args, env),
            "let-lease" => crate::image::place::eval_let_lease(self, args, env),
            "elim" => self.eval_elim(args, env),
            "and" => {
                let Some(first) = args.first() else {
                    return Ok(Mode::Ret(Value::Bool(true)));
                };
                if args.len() > 1 {
                    self.frames.push(Frame::And { rest: args[1..].to_vec(), env: env.clone() });
                }
                self.step(first, env)
            }
            "or" => {
                let Some(first) = args.first() else {
                    return Ok(Mode::Ret(Value::Bool(false)));
                };
                if args.len() > 1 {
                    self.frames.push(Frame::Or { rest: args[1..].to_vec(), env: env.clone() });
                }
                self.step(first, env)
            }
            "not" => {
                let Some(first) = args.first() else {
                    return Err(EvalError::syntax("not expects one argument"));
                };
                self.frames.push(Frame::Not);
                self.step(first, env)
            }
            "cond" => self.eval_cond(args, env),
            "when" | "unless" => {
                let Some(cond) = args.first() else {
                    return Err(EvalError::syntax("when/unless expects a condition"));
                };
                let body = args[1..].to_vec();
                let (conseq, alt) =
                    if name == "when" { (body, Vec::new()) } else { (Vec::new(), body) };
                let branch = self.make_begin(conseq);
                let other = self.make_begin(alt);
                self.frames.push(Frame::If { conseq: branch, alt: other, env: env.clone() });
                self.step(cond, env)
            }
            "quote" => {
                let Some(target) = args.first() else {
                    return Err(EvalError::syntax("quote expects one datum"));
                };
                let datum = self.datum(target)?;
                Ok(Mode::Ret(datum))
            }
            "define-type" => {
                self.eval_define_type(args)?;
                Ok(Mode::Ret(Value::Unit))
            }
            "define-sig" => {
                self.eval_define_sig(args)?;
                Ok(Mode::Ret(Value::Unit))
            }
            "define-alg" => {
                self.eval_define_alg(args, env)?;
                Ok(Mode::Ret(Value::Unit))
            }
            "define-effect" => {
                self.eval_define_effect(args)?;
                Ok(Mode::Ret(Value::Unit))
            }
            "define-protocol" => {
                self.eval_define_protocol(args)?;
                Ok(Mode::Ret(Value::Unit))
            }
            "define-macro" => {
                // Surface macro definitions are recorded but not expanded: the
                // image runtime only performs the built-in desugarings.
                if let Some(Ast { elem: Elem::List(items) | Elem::Bracket(items), .. }) =
                    args.first()
                {
                    if let Some(name) = items.first().and_then(Ast::as_ident) {
                        self.macros.insert(name, args[0].clone());
                    }
                }
                Ok(Mode::Ret(Value::Unit))
            }
            "abort-process" => match args.first() {
                Some(target) => {
                    let value = self.eval(target, env)?;
                    Err(EvalError::Abort(self.display(&value)))
                }
                None => Err(EvalError::Abort("unspecified".to_string())),
            },
            "with-handler" => crate::image::effects::eval_with_handler(self, args, env),
            "perform" => crate::image::effects::eval_perform(self, args, env),
            "continue" => {
                crate::image::effects::eval_control(self, args, env, ContAction::Continue)
            }
            "cleanup" => crate::image::effects::eval_control(self, args, env, ContAction::Cleanup),
            "transit" => crate::image::effects::eval_control(self, args, env, ContAction::Transit),
            "transit!" => crate::image::place::eval_transit_bang(self, args, env),
            "->" => {
                let desugared = self.desugar_thread(args)?;
                self.eval_mode(&desugared, env)
            }
            "doto" => {
                let desugared = self.desugar_doto(args)?;
                self.eval_mode(&desugared, env)
            }
            other => Err(EvalError::syntax(format!("unknown special form `{other}`"))),
        }
    }

    fn make_begin(&mut self, body: Vec<Ast>) -> Ast {
        if body.is_empty() {
            return self.ast_lit(Value::Unit);
        }
        if body.len() == 1 {
            return body[0].clone();
        }
        let sym = self.intern("begin");
        let mut items = vec![self.ast_ident(sym)];
        items.extend(body);
        self.ast_list(items)
    }

    pub(crate) fn ast_ident(&self, sym: Symbol) -> Ast {
        Ast { span: dummy_span(), quoted: false, elem: Elem::Ident(sym) }
    }

    pub(crate) fn ast_list(&self, items: Vec<Ast>) -> Ast {
        Ast { span: dummy_span(), quoted: false, elem: Elem::List(items) }
    }

    fn ast_lit(&self, value: Value) -> Ast {
        let elem = match value {
            Value::Unit => return self.ast_list(Vec::new()),
            Value::Bool(b) => Elem::Lit(Lit::Bool(b)),
            Value::Int(n) => Elem::Lit(Lit::Int(n)),
            Value::Float(f) => Elem::Lit(Lit::Float(f)),
            Value::Char(c) => Elem::Lit(Lit::Char(c)),
            Value::String(s) => Elem::Lit(Lit::Str(s)),
            _ => Elem::Lit(Lit::Bool(true)),
        };
        Ast { span: dummy_span(), quoted: false, elem }
    }

    // --- define -------------------------------------------------------

    fn eval_define(&mut self, args: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        let mut i = 0;
        if args.get(i).is_some_and(|a| self.sym_is(a, "#:forall")) {
            i += 1;
            if args.get(i).is_some_and(Ast::is_list) {
                i += 1;
            }
        }
        let Some(target) = args.get(i) else {
            return Err(EvalError::syntax("define expects a binding target"));
        };
        let rest = &args[i + 1..];

        if let Some(name) = target.as_ident() {
            let Some(value) = rest.first() else {
                return Err(EvalError::syntax("define expects a value"));
            };
            self.frames.push(Frame::DefineValue { name, env: env.clone() });
            return self.step(value, env);
        }

        if target.is_bracket() {
            let inner = non_comment(target.as_list().expect("bracket has items"));
            match inner.first() {
                Some(first) if first.is_list() => {
                    // `[(gcd [a T] [b T]) T]` under `#:forall`.
                    let sig = non_comment(first.as_list().expect("signature list"));
                    return self.define_function(&sig, rest, env);
                }
                Some(first) => {
                    let Some(name) = first.as_ident() else {
                        return Err(EvalError::syntax("define expects a name"));
                    };
                    let Some(value) = rest.first() else {
                        return Err(EvalError::syntax("define expects a value"));
                    };
                    self.frames.push(Frame::DefineValue { name, env: env.clone() });
                    return self.step(value, env);
                }
                None => return Err(EvalError::syntax("empty define binding")),
            }
        }

        if target.is_list() {
            let sig = non_comment(target.as_list().expect("signature list"));
            return self.define_function(&sig, rest, env);
        }

        Err(EvalError::syntax("invalid define target"))
    }

    fn define_function(
        &mut self,
        sig: &[Ast],
        rest: &[Ast],
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        let Some(name) = sig.first().and_then(Ast::as_ident) else {
            return Err(EvalError::syntax("function definition needs a name"));
        };
        let params = self.parse_params(&sig[1..])?;
        let mut body = rest.to_vec();
        if body.len() >= 2 && self.looks_like_type(&body[0]) {
            body.remove(0);
        }
        if body.is_empty() {
            return Err(EvalError::syntax("function definition needs a body"));
        }
        let closure =
            Value::Closure(Rc::new(Closure { params, body, env: env.clone(), name: Some(name) }));
        env.define(name, closure);
        Ok(Mode::Ret(Value::Unit))
    }

    pub(crate) fn parse_params(&mut self, params: &[Ast]) -> Result<Vec<Symbol>, EvalError> {
        let mut out = Vec::new();
        for param in params {
            if let Some(name) = param.as_ident() {
                out.push(name);
                continue;
            }
            if param.is_bracket() {
                let inner = non_comment(param.as_list().expect("bracket has items"));
                if let Some(name) = inner.first().and_then(Ast::as_ident) {
                    out.push(name);
                    continue;
                }
            }
            return Err(EvalError::syntax("invalid parameter declaration"));
        }
        Ok(out)
    }

    fn looks_like_type(&self, ast: &Ast) -> bool {
        fn upper_start(name: &str) -> bool {
            name.chars().next().map(|c| c.is_uppercase()).unwrap_or(false)
        }
        match &ast.elem {
            Elem::Ident(sym) => {
                let name = self.symbol_name(*sym);
                upper_start(&name) || matches!(name.as_str(), "Unit" | "Top" | "Bot")
            }
            Elem::List(items) | Elem::Bracket(items) => items
                .first()
                .and_then(Ast::as_ident)
                .map(|sym| upper_start(&self.symbol_name(sym)))
                .unwrap_or(false),
            _ => false,
        }
    }

    // --- set! ---------------------------------------------------------

    fn eval_set(&mut self, args: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        if args.len() != 2 {
            return Err(EvalError::syntax("set! expects a target and a value"));
        }
        if let Some(sym) = args[0].as_ident() {
            let handle = env.lookup(sym).ok_or_else(|| self.unbound(sym))?;
            let target = match handle.read_raw() {
                Value::Ref(inner) => inner,
                _ => handle,
            };
            self.frames.push(Frame::Assign { handle: target, return_old: false });
            return self.step(&args[1], env);
        }
        self.frames.push(Frame::RefTarget {
            value: args[1].clone(),
            env: env.clone(),
            return_old: false,
        });
        self.step(&args[0], env)
    }

    // --- lambda -------------------------------------------------------

    fn eval_lambda(&mut self, args: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        let mut i = 0;
        while i < args.len() {
            if self.sym_is(&args[i], "#:escape") || self.sym_is(&args[i], "#:forall") {
                i += 1;
                if self.sym_is(&args[i - 1], "#:forall") && args.get(i).is_some_and(Ast::is_list) {
                    i += 1;
                }
                continue;
            }
            break;
        }
        let Some(params_ast) = args.get(i) else {
            return Err(EvalError::syntax("lambda expects a parameter list"));
        };
        let Some(param_items) = params_ast.as_list() else {
            return Err(EvalError::syntax("lambda expects a parameter list"));
        };
        let params = self.parse_params(param_items)?;
        let body = args[i + 1..].to_vec();
        if body.is_empty() {
            return Err(EvalError::syntax("lambda expects a body"));
        }
        Ok(Mode::Ret(Value::Closure(Rc::new(Closure { params, body, env, name: None }))))
    }

    // --- let ----------------------------------------------------------

    fn eval_let(&mut self, args: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        let Some(head) = args.first() else {
            return Err(EvalError::syntax("let expects bindings"));
        };

        // Named let: `(let loop ((x 1)) body)`.
        if let Some(name) = head.as_ident() {
            let Some(bindings_ast) = args.get(1) else {
                return Err(EvalError::syntax("named let expects bindings"));
            };
            let bindings = bindings_ast
                .as_list()
                .ok_or_else(|| EvalError::syntax("named let expects a binding list"))?;
            let body = args[2..].to_vec();
            if body.is_empty() {
                return Err(EvalError::syntax("named let expects a body"));
            }
            let (pats, inits) = self.parse_bindings(bindings)?;
            let params: Vec<Symbol> = pats
                .into_iter()
                .map(|pat| match pat {
                    Pattern::Var(sym) => sym,
                    Pattern::Wildcard => self.intern("_"),
                })
                .collect();
            if inits.is_empty() {
                let closure_env = Env::child(&env);
                let closure = Value::Closure(Rc::new(Closure {
                    params,
                    body,
                    env: closure_env.clone(),
                    name: Some(name),
                }));
                closure_env.define(name, closure.clone());
                return self.dispatch(closure, Vec::new());
            }
            self.frames.push(Frame::NamedLet {
                name,
                params,
                inits: inits.clone(),
                index: 0,
                values: Vec::new(),
                body,
                env: env.clone(),
            });
            return self.step(&inits[0], env);
        }

        let Some(bindings) = head.as_list() else {
            return Err(EvalError::syntax("let expects a binding list"));
        };
        let body = args[1..].to_vec();
        if body.is_empty() {
            return Err(EvalError::syntax("let expects a body"));
        }

        // Lease patterns are expanded into the `std:ref:transit-place` handler
        // form; this is the only structured binding pattern.
        if bindings.iter().any(|binding| {
            binding
                .as_list()
                .and_then(|items| items.first())
                .and_then(|pattern| pattern.as_list())
                .and_then(|pattern| pattern.first())
                .is_some_and(|head| self.sym_is(head, "lease"))
        }) {
            let expanded = self.expand_lease_let(bindings, &body)?;
            return self.eval_mode(&expanded, env);
        }

        let (pats, inits) = self.parse_bindings(bindings)?;
        let specs: Vec<LetSpec> = pats
            .into_iter()
            .zip(inits.iter().cloned())
            .map(|(pattern, init)| LetSpec { pattern, init })
            .collect();
        if specs.is_empty() {
            let child = Env::child(&env);
            return self.begin_body(&body, child);
        }
        let first = specs[0].init.clone();
        self.frames.push(Frame::LetNext {
            specs,
            index: 0,
            values: Vec::new(),
            body,
            env: env.clone(),
        });
        self.step(&first, env)
    }

    fn parse_bindings(&mut self, bindings: &[Ast]) -> Result<(Vec<Pattern>, Vec<Ast>), EvalError> {
        let mut pats = Vec::new();
        let mut inits = Vec::new();
        for binding in non_comment(bindings) {
            let items =
                binding.as_list().ok_or_else(|| EvalError::syntax("let binding must be a pair"))?;
            let items = non_comment(items);
            if items.len() != 2 {
                return Err(EvalError::syntax("let binding must be a pattern/value pair"));
            }
            let pattern = if let Some(name) = items[0].as_ident() {
                if self.symbol_name(name) == "_" { Pattern::Wildcard } else { Pattern::Var(name) }
            } else if items[0].is_bracket() {
                let inner = non_comment(items[0].as_list().expect("bracket has items"));
                let Some(name) = inner.first().and_then(Ast::as_ident) else {
                    return Err(EvalError::syntax("invalid typed binding"));
                };
                Pattern::Var(name)
            } else {
                return Err(EvalError::syntax(
                    "unsupported binding pattern (expected an identifier)",
                ));
            };
            pats.push(pattern);
            inits.push(items[1].clone());
        }
        Ok((pats, inits))
    }

    fn expand_lease_let(&mut self, bindings: &[Ast], body: &[Ast]) -> Result<Ast, EvalError> {
        let mut rest = non_comment(bindings);
        if rest.is_empty() {
            return Ok(self.make_begin(body.to_vec()));
        }
        let first = rest.remove(0);
        let items =
            first.as_list().ok_or_else(|| EvalError::syntax("let binding must be a pair"))?;
        let items = non_comment(items);
        if items.len() != 2 {
            return Err(EvalError::syntax("let binding must be a pattern/value pair"));
        }
        let inner_body = if rest.is_empty() {
            self.make_begin(body.to_vec())
        } else {
            self.expand_lease_let(&rest, body)?
        };
        if let Some(pattern) = items[0].as_list() {
            let pattern = non_comment(pattern);
            if pattern.first().is_some_and(|p| self.sym_is(p, "lease")) {
                if pattern.len() != 3 {
                    return Err(EvalError::syntax(
                        "lease pattern expects a continuation and a reference name",
                    ));
                }
                let Some(cont) = pattern[1].as_ident() else {
                    return Err(EvalError::syntax("lease continuation must be a name"));
                };
                let Some(place) = pattern[2].as_ident() else {
                    return Err(EvalError::syntax("lease reference must be a name"));
                };
                let let_lease = self.intern("let-lease");
                return Ok(self.ast_list(vec![
                    self.ast_ident(let_lease),
                    self.ast_list(vec![self.ast_ident(cont), self.ast_ident(place)]),
                    items[1].clone(),
                    inner_body,
                ]));
            }
        }
        let let_sym = self.intern("let");
        Ok(self.ast_list(vec![self.ast_ident(let_sym), self.ast_list(vec![first]), inner_body]))
    }

    // --- elim ---------------------------------------------------------

    fn eval_elim(&mut self, args: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        let Some(scrutinee) = args.first() else {
            return Err(EvalError::syntax("elim expects a value"));
        };
        let mut clauses = Vec::new();
        for clause in &args[1..] {
            let Some(items) = clause.as_list() else {
                continue;
            };
            let items = non_comment(items);
            let Some(pattern) = items.first().and_then(Ast::as_list) else {
                return Err(EvalError::syntax("elim clause expects a variant pattern"));
            };
            let pattern = non_comment(pattern);
            let Some(name) = pattern.first().and_then(Ast::as_ident) else {
                return Err(EvalError::syntax("elim clause expects a variant name"));
            };
            let vars = pattern[1..]
                .iter()
                .map(|var| {
                    var.as_ident().ok_or_else(|| EvalError::syntax("invalid elim pattern variable"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            clauses.push(ElimClause { name, vars, body: items[1..].to_vec() });
        }
        self.frames.push(Frame::Elim { clauses, env: env.clone() });
        self.step(scrutinee, env)
    }

    // --- dot notation -------------------------------------------------

    fn dot_continue(
        &mut self,
        mut current: Value,
        accessors: &[Ast],
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        let accessors = non_comment(accessors);
        let mut index = 0;
        while index < accessors.len() {
            let accessor = &accessors[index];
            match &accessor.elem {
                Elem::Ident(sym) => {
                    let name = self.symbol_name(*sym);
                    match name.as_str() {
                        "*" => {
                            let handle = match &current {
                                Value::Ref(handle) => handle.clone(),
                                other => {
                                    return Err(EvalError::type_error(format!(
                                        "cannot dereference {}",
                                        self.type_name(other)
                                    )));
                                }
                            };
                            current = handle.read()?;
                        }
                        "&" => current = crate::image::place::borrow_value(&current, false),
                        "&!" => current = crate::image::place::borrow_value(&current, true),
                        "&*" => current = crate::image::place::reborrow_value(current),
                        _ => {
                            if let Some(projected) = self.project(&current, *sym, Some(&name))? {
                                current = projected;
                            } else {
                                let func = self.lookup_value(*sym, &env)?;
                                let remaining = accessors[index + 1..].to_vec();
                                return self.finish_dot_call(
                                    current,
                                    func,
                                    Vec::new(),
                                    remaining,
                                    env,
                                );
                            }
                        }
                    }
                }
                Elem::Lit(Lit::Int(idx)) => {
                    current = self.project_index(&current, *idx as usize)?;
                }
                Elem::List(_) | Elem::Bracket(_) => {
                    let items = non_comment(accessor.as_list().expect("accessor list"));
                    let Some(f_ast) = items.first().cloned() else {
                        return Err(EvalError::syntax("empty dot accessor"));
                    };
                    let args = items[1..].to_vec();
                    let remaining = accessors[index + 1..].to_vec();
                    if let Some(sym) = f_ast.as_ident() {
                        let func = self.lookup_value(sym, &env)?;
                        if args.is_empty() {
                            return self.finish_dot_call(current, func, Vec::new(), remaining, env);
                        }
                        self.frames.push(Frame::DotCall {
                            target: current,
                            func: Some(func),
                            done: Vec::new(),
                            rest: args[1..].to_vec(),
                            remaining,
                            env: env.clone(),
                        });
                        return self.step(&args[0], env);
                    }
                    self.frames.push(Frame::DotCall {
                        target: current,
                        func: None,
                        done: Vec::new(),
                        rest: args,
                        remaining,
                        env: env.clone(),
                    });
                    return self.step(&f_ast, env);
                }
                Elem::Comment(..) => {}
                Elem::Lit(_) => {
                    return Err(EvalError::syntax("invalid dot accessor"));
                }
            }
            index += 1;
        }
        Ok(Mode::Ret(current))
    }

    fn finish_dot_call(
        &mut self,
        target: Value,
        func: Value,
        args: Vec<Value>,
        remaining: Vec<Ast>,
        env: SharedEnv,
    ) -> Result<Mode, EvalError> {
        let mut full = Vec::with_capacity(args.len() + 1);
        full.push(target);
        full.extend(args);
        if remaining.is_empty() {
            self.dispatch(func, full)
        } else {
            self.frames.push(Frame::DotResume { remaining, env });
            self.dispatch(func, full)
        }
    }

    fn lookup_value(&self, sym: Symbol, env: &SharedEnv) -> Result<Value, EvalError> {
        let handle = env.lookup(sym).ok_or_else(|| self.unbound(sym))?;
        Ok(handle.read()?)
    }

    fn project(
        &self,
        value: &Value,
        sym: Symbol,
        name: Option<&str>,
    ) -> Result<Option<Value>, EvalError> {
        let fields = match value {
            Value::Product { ctor, fields } => Some((*ctor, fields)),
            Value::Coproduct { variant, payload } => Some((*variant, payload)),
            _ => None,
        };
        let Some((ctor, fields)) = fields else {
            return Ok(None);
        };
        if let Some(info) = self.types.ctor(ctor) {
            if let Some(index) = info.fields.iter().position(|field| *field == sym) {
                return Ok(fields.get(index).cloned());
            }
        }
        if let Some(name) = name {
            if let Ok(index) = name.parse::<usize>() {
                return Ok(fields.get(index).cloned());
            }
        }
        Ok(None)
    }

    fn project_index(&self, value: &Value, index: usize) -> Result<Value, EvalError> {
        let fields = match value {
            Value::Product { fields, .. } => fields,
            Value::Coproduct { payload, .. } => payload,
            Value::List(items) => {
                return items.get(index).cloned().ok_or_else(|| {
                    EvalError::type_error(format!("list index {index} out of bounds"))
                });
            }
            other => {
                return Err(EvalError::type_error(format!(
                    "cannot project field {index} of {}",
                    self.type_name(other)
                )));
            }
        };
        fields
            .get(index)
            .cloned()
            .ok_or_else(|| EvalError::type_error(format!("field index {index} out of bounds")))
    }

    // --- pipelines ----------------------------------------------------

    fn desugar_thread(&mut self, args: &[Ast]) -> Result<Ast, EvalError> {
        let mut args = non_comment(args);
        if args.is_empty() {
            return Err(EvalError::syntax("-> expects an initial value"));
        }
        let mut acc = args.remove(0);
        for step in args {
            acc = match &step.elem {
                Elem::Ident(_) => self.ast_list(vec![step.clone(), acc]),
                Elem::List(items) | Elem::Bracket(items) => {
                    let items = non_comment(items);
                    if items.is_empty() {
                        return Err(EvalError::syntax("-> step cannot be empty"));
                    }
                    let mut call = vec![items[0].clone(), acc];
                    call.extend(items[1..].iter().cloned());
                    self.ast_list(call)
                }
                _ => return Err(EvalError::syntax("invalid -> step")),
            };
        }
        Ok(acc)
    }

    fn desugar_doto(&mut self, args: &[Ast]) -> Result<Ast, EvalError> {
        let mut args = non_comment(args);
        if args.is_empty() {
            return Err(EvalError::syntax("doto expects a target"));
        }
        let target = args.remove(0);
        let tmp = self.intern(&format!("__doto{}", self.next_tmp));
        self.next_tmp += 1;
        let mut body = Vec::new();
        for step in args {
            let (f, extra) = if let Some(items) = step.as_list() {
                let items = non_comment(items);
                let Some(f) = items.first().cloned() else {
                    return Err(EvalError::syntax("doto step cannot be empty"));
                };
                (f, items[1..].to_vec())
            } else if step.as_ident().is_some() {
                (step.clone(), Vec::new())
            } else {
                return Err(EvalError::syntax("doto steps must be call forms"));
            };
            let mut call = vec![f, self.ast_ident(tmp)];
            call.extend(extra);
            body.push(self.ast_list(call));
        }
        body.push(self.ast_ident(tmp));
        let let_sym = self.intern("let");
        let bindings = self.ast_list(vec![self.ast_list(vec![self.ast_ident(tmp), target])]);
        let body = self.make_begin(body);
        Ok(self.ast_list(vec![self.ast_ident(let_sym), bindings, body]))
    }

    /// Evaluate a desugared form and hand its value back to the current
    /// machine. Used by the built-in `->`, `doto`, and `lease` expansions.
    fn eval_mode(&mut self, ast: &Ast, env: SharedEnv) -> Result<Mode, EvalError> {
        let value = self.eval(ast, env)?;
        Ok(Mode::Ret(value))
    }

    fn eval_cond(&mut self, args: &[Ast], env: SharedEnv) -> Result<Mode, EvalError> {
        let mut clauses: Vec<CondClause> = Vec::new();
        for clause in non_comment(args) {
            let Some(items) = clause.as_list() else {
                return Err(EvalError::syntax("cond clause must be a list"));
            };
            let items = non_comment(items);
            let Some(test) = items.first().cloned() else {
                continue;
            };
            if self.sym_is(&test, "else") {
                let mut body = items[1..].to_vec();
                if body.is_empty() {
                    body.push(self.ast_lit(Value::Bool(true)));
                }
                clauses.push(CondClause { test: self.ast_lit(Value::Bool(true)), body });
                break;
            }
            clauses.push(CondClause { test, body: items[1..].to_vec() });
        }
        if clauses.is_empty() {
            return Ok(Mode::Ret(Value::Unit));
        }
        let first = clauses.remove(0);
        let test = first.test.clone();
        self.frames.push(Frame::Cond { current: Box::new(first), rest: clauses, env: env.clone() });
        self.step(&test, env)
    }

    // --- quoting ------------------------------------------------------

    pub(crate) fn datum(&self, ast: &Ast) -> Result<Value, EvalError> {
        match &ast.elem {
            Elem::Lit(Lit::Int(n)) => Ok(Value::Int(*n)),
            Elem::Lit(Lit::Float(f)) => Ok(Value::Float(*f)),
            Elem::Lit(Lit::Bool(b)) => Ok(Value::Bool(*b)),
            Elem::Lit(Lit::Char(c)) => Ok(Value::Char(*c)),
            Elem::Lit(Lit::Str(s)) => Ok(Value::String(s.clone())),
            Elem::Ident(sym) => Ok(Value::Symbol(*sym)),
            Elem::List(items) | Elem::Bracket(items) => {
                let mut out = Vec::new();
                for item in items {
                    if matches!(item.elem, Elem::Comment(..)) {
                        continue;
                    }
                    out.push(self.datum(item)?);
                }
                Ok(Value::List(Rc::new(out)))
            }
            Elem::Comment(..) => Ok(Value::Unit),
        }
    }

    // ------------------------------------------------------------------
    // Declarations
    // ------------------------------------------------------------------

    fn eval_define_type(&mut self, args: &[Ast]) -> Result<(), EvalError> {
        let Some(head) = args.first() else {
            return Err(EvalError::syntax("define-type expects a type head"));
        };
        let bodies = &args[1..];

        let (type_name, params, tuple_ctor) = match &head.elem {
            Elem::Ident(name) => (*name, Vec::new(), false),
            Elem::List(items) | Elem::Bracket(items) => {
                let items = non_comment(items);
                let Some(name) = items.first().and_then(Ast::as_ident) else {
                    return Err(EvalError::syntax("define-type expects a type name"));
                };
                let mut params = Vec::new();
                let mut fields = Vec::new();
                let mut skip_abi_target = false;
                for item in &items[1..] {
                    if skip_abi_target {
                        skip_abi_target = false;
                        continue;
                    }
                    if self.sym_is(item, "#:abi") {
                        skip_abi_target = true;
                        continue;
                    }
                    if item.is_bracket() {
                        fields.push(item.clone());
                    } else if item.is_list() {
                        // Quantifier declarations such as `(T)` are erased.
                    } else if let Some(param) = item.as_ident() {
                        params.push(param);
                    }
                }
                let tuple_ctor = !fields.is_empty() && bodies.is_empty();
                if tuple_ctor {
                    let (field_names, named) = self.parse_field_decls(&fields)?;
                    return self.finish_type(name, params, vec![(name, field_names, named)]);
                }
                (name, params, false)
            }
            _ => return Err(EvalError::syntax("invalid type head")),
        };
        let _ = tuple_ctor;

        let mut ctors = Vec::new();
        let mut skip_abi_target = false;
        for body in bodies {
            if skip_abi_target {
                skip_abi_target = false;
                continue;
            }
            if self.sym_is(body, "#:abi") {
                skip_abi_target = true;
                continue;
            }
            let Some(items) = body.as_list() else {
                return Err(EvalError::syntax("type body must be a constructor"));
            };
            let items = non_comment(items);
            let Some(ctor_name) = items.first().and_then(Ast::as_ident) else {
                return Err(EvalError::syntax("constructor needs a name"));
            };
            let decls: Vec<Ast> = items[1..].to_vec();
            let (field_names, named) = self.parse_field_decls(&decls)?;
            ctors.push((ctor_name, field_names, named));
        }
        self.finish_type(type_name, params, ctors)
    }

    fn finish_type(
        &mut self,
        type_name: Symbol,
        params: Vec<Symbol>,
        ctor_specs: Vec<(Symbol, Vec<Symbol>, bool)>,
    ) -> Result<(), EvalError> {
        let mut ctors = Vec::new();
        for (ctor, fields, named) in ctor_specs {
            ctors.push(crate::image::env::CtorInfo { type_name, ctor, fields, named });
        }
        let is_product = ctors.len() == 1;
        for ctor in &ctors {
            let value = Value::Ctor(ctor.ctor);
            self.globals.define(ctor.ctor, value);
        }
        self.types.register(TypeDef { name: type_name, params, ctors, is_product });
        Ok(())
    }

    fn parse_field_decls(&mut self, decls: &[Ast]) -> Result<(Vec<Symbol>, bool), EvalError> {
        let mut fields = Vec::new();
        let mut named = false;
        for (index, decl) in decls.iter().enumerate() {
            let items = match decl.as_list() {
                Some(items) => non_comment(items),
                None => {
                    let Some(name) = decl.as_ident() else {
                        return Err(EvalError::syntax("invalid field declaration"));
                    };
                    fields.push(name);
                    named = true;
                    continue;
                }
            };
            if items.is_empty() {
                return Err(EvalError::syntax("empty field declaration"));
            }
            if items.len() == 1 {
                let name = self.intern(&index.to_string());
                fields.push(name);
            } else {
                let Some(name) = items[0].as_ident() else {
                    return Err(EvalError::syntax("invalid field name"));
                };
                fields.push(name);
                named = true;
            }
        }
        Ok((fields, named))
    }

    fn eval_define_sig(&mut self, args: &[Ast]) -> Result<(), EvalError> {
        let Some(head) = args.first().and_then(Ast::as_list) else {
            return Err(EvalError::syntax("define-sig expects a signature head"));
        };
        let head = non_comment(head);
        let Some(name) = head.first().and_then(Ast::as_ident) else {
            return Err(EvalError::syntax("signature needs a name"));
        };
        let params = head[1..].iter().filter_map(Ast::as_ident).collect::<Vec<_>>();
        let mut assoc = Vec::new();
        let mut methods = Vec::new();
        for item in non_comment(&args[1..]) {
            let Some(items) = item.as_list() else {
                continue;
            };
            let items = non_comment(items);
            if let Some(signature) = items.first().and_then(Ast::as_list) {
                let signature = non_comment(signature);
                if let Some(method) = signature.first().and_then(Ast::as_ident) {
                    methods.push(crate::image::env::SigMethod {
                        name: method,
                        params: Vec::new(),
                        result: items.last().cloned(),
                    });
                }
                continue;
            }
            match items.first().and_then(Ast::as_ident) {
                Some(sym) if self.symbol_name(sym) == "#:type" => {
                    for ty in &items[1..] {
                        match ty.as_ident() {
                            Some(ty) => assoc.push(ty),
                            None => {
                                if let Some(inner) = ty.as_list().and_then(|l| l.first()) {
                                    if let Some(ty) = inner.as_ident() {
                                        assoc.push(ty);
                                    }
                                }
                            }
                        }
                    }
                }
                Some(method) => {
                    methods.push(crate::image::env::SigMethod {
                        name: method,
                        params: Vec::new(),
                        result: items.last().cloned(),
                    });
                }
                None => {}
            }
        }
        self.sigs.insert(name, SigDef { name, params, assoc, methods });
        Ok(())
    }

    fn eval_define_alg(&mut self, args: &[Ast], env: SharedEnv) -> Result<(), EvalError> {
        let Some(head) = args.first().and_then(Ast::as_list) else {
            return Err(EvalError::syntax("define-alg expects a signature application"));
        };
        let head = non_comment(head);
        let Some(sig) = head.first().and_then(Ast::as_ident) else {
            return Err(EvalError::syntax("algebra needs a signature name"));
        };
        let mut types = Vec::new();
        for ast in &head[1..] {
            match ast.as_ident() {
                Some(sym) => types.push(sym),
                None => {
                    let datum = self.datum(ast)?;
                    let name = self.display(&datum);
                    types.push(self.intern(&name));
                }
            }
        }

        let mut i = 1;
        let mut name = None;
        while i < args.len() {
            if self.sym_is(&args[i], "#:as") {
                i += 1;
                name = args.get(i).and_then(Ast::as_ident);
                i += 1;
                continue;
            }
            i += 1;
        }
        let alg_name = match name {
            Some(name) => name,
            None => {
                let generated = format!("{}-alg{}", self.symbol_name(sig), self.next_tmp);
                self.next_tmp += 1;
                self.intern(&generated)
            }
        };

        // Evaluate the algebra's `define`s in a private frame, then install the
        // resulting closures as row-dispatched methods.
        let alg_env = Env::child(&env);
        let mut methods = Vec::new();
        for item in non_comment(&args[1..]) {
            let Some(items) = item.as_list() else {
                continue;
            };
            let items = non_comment(items);
            if items.first().is_some_and(|a| self.sym_is(a, "define")) {
                self.eval(&item, alg_env.clone())?;
                if let Some(target) = items.get(1) {
                    let method_name = if let Some(sym) = target.as_ident() {
                        Some(sym)
                    } else {
                        target.as_list().and_then(|inner| inner.first()).and_then(Ast::as_ident)
                    };
                    if let Some(method_name) = method_name {
                        methods.push(method_name);
                    }
                }
            }
        }

        for method_name in &methods {
            let Some(handle) = alg_env.lookup(*method_name) else {
                continue;
            };
            let func = handle.read_raw();
            let entry = Method { type_names: types.clone(), func };
            match self.globals.lookup(*method_name) {
                Some(existing) => {
                    let current = existing.read_raw();
                    if let Value::Dispatch(set) = current {
                        let mut methods = set.methods.clone();
                        methods.push(entry);
                        existing.write_raw(Value::Dispatch(Rc::new(DispatchSet {
                            name: *method_name,
                            methods,
                        })));
                    } else {
                        existing.write_raw(Value::Dispatch(Rc::new(DispatchSet {
                            name: *method_name,
                            methods: vec![entry],
                        })));
                    }
                }
                None => {
                    self.globals.define(
                        *method_name,
                        Value::Dispatch(Rc::new(DispatchSet {
                            name: *method_name,
                            methods: vec![entry],
                        })),
                    );
                }
            }
        }

        self.algs.register(crate::image::env::AlgDef { name: alg_name, sig, types, methods });
        Ok(())
    }

    fn eval_define_effect(&mut self, args: &[Ast]) -> Result<(), EvalError> {
        let mut i = 0;
        if args.get(i).is_some_and(|a| self.sym_is(a, "#:forall")) {
            i += 1;
            if args.get(i).is_some_and(Ast::is_list) {
                i += 1;
            }
        }
        let Some(spec) = args.get(i) else {
            return Err(EvalError::syntax("define-effect expects an operation"));
        };
        let (name, params, result) = if let Some(items) = spec.as_list() {
            let items = non_comment(items);
            if items.first().is_some_and(Ast::is_list) {
                // Bracket signature: `[(effect arg...) Result]`.
                let call = non_comment(items[0].as_list().expect("checked list"));
                let Some(name) = call.first().and_then(Ast::as_ident) else {
                    return Err(EvalError::syntax("effect needs a name"));
                };
                (name, self.effect_params(&call[1..]), items.get(1).cloned())
            } else {
                // Plain operation signature: `(effect arg...) Result`.
                let Some(name) = items.first().and_then(Ast::as_ident) else {
                    return Err(EvalError::syntax("effect needs a name"));
                };
                (name, self.effect_params(&items[1..]), args.get(i + 1).cloned())
            }
        } else if let Some(name) = spec.as_ident() {
            (name, Vec::new(), args.get(i + 1).cloned())
        } else {
            return Err(EvalError::syntax("define-effect expects an operation"));
        };
        self.effects.insert(name, EffectDef { name, params, result });
        Ok(())
    }

    fn effect_params(&mut self, params: &[Ast]) -> Vec<Symbol> {
        params
            .iter()
            .filter_map(|param| {
                param
                    .as_ident()
                    .or_else(|| param.as_list().and_then(|p| p.first()).and_then(Ast::as_ident))
            })
            .collect()
    }

    fn eval_define_protocol(&mut self, args: &[Ast]) -> Result<(), EvalError> {
        let mut i = 0;
        if args.get(i).is_some_and(|a| self.sym_is(a, "#:forall")) {
            i += 1;
            if args.get(i).is_some_and(Ast::is_list) {
                i += 1;
            }
        }
        let Some(head) = args.get(i).and_then(Ast::as_list) else {
            return Err(EvalError::syntax("define-protocol expects a protocol head"));
        };
        let head = non_comment(head);
        let Some(name) = head.first().and_then(Ast::as_ident) else {
            return Err(EvalError::syntax("protocol needs a name"));
        };
        let params = head[1..].iter().filter_map(Ast::as_ident).collect::<Vec<_>>();
        let mut nodes = Vec::new();
        for node in non_comment(&args[i + 1..]) {
            let Some(items) = node.as_list() else {
                continue;
            };
            let items = non_comment(items);
            if items.len() < 2 {
                continue;
            }
            let side = match items[0].as_ident().map(|s| self.symbol_name(s)) {
                Some(side) if side == "body" => crate::image::env::ProtoSide::Body,
                _ => crate::image::env::ProtoSide::Handler,
            };
            let Some(node_name) = items[1].as_ident() else {
                continue;
            };
            let mut droppable = true;
            let mut actions = Vec::new();
            for item in &items[2..] {
                if self.sym_is(item, "#:no-drop") {
                    droppable = false;
                } else if self.sym_is(item, "#:drop") {
                    droppable = true;
                } else if let Some(decl) = item.as_list() {
                    let decl = non_comment(decl);
                    // `[(action arg...) dst-state]` (bracket) or `(action arg...)`.
                    let (signature, next) = if decl.first().is_some_and(Ast::is_list) {
                        (decl[0].clone(), decl.get(1).and_then(Ast::as_ident))
                    } else {
                        (item.clone(), None)
                    };
                    let Some(signature) = signature.as_list() else {
                        continue;
                    };
                    let signature = non_comment(signature);
                    let Some(action_name) = signature.first().and_then(Ast::as_ident) else {
                        continue;
                    };
                    let params = self.effect_params(&signature[1..]);
                    actions.push(crate::image::env::ProtoAction {
                        name: action_name,
                        params,
                        next,
                    });
                }
            }
            nodes.push(crate::image::env::ProtoNode { side, node: node_name, droppable, actions });
        }
        self.protocols.insert(name, ProtocolDef { name, params, nodes });
        Ok(())
    }
}

/// All surface forms handled directly by the evaluator.
pub fn is_special_form(name: &str) -> bool {
    matches!(
        name,
        "if" | "begin"
            | "define"
            | "set!"
            | "get"
            | "replace"
            | "drop"
            | "&"
            | "&!"
            | "&*"
            | "."
            | ".*"
            | ".&"
            | ".&!"
            | "lambda"
            | "let"
            | "let-lease"
            | "elim"
            | "and"
            | "or"
            | "not"
            | "cond"
            | "when"
            | "unless"
            | "quote"
            | "define-type"
            | "define-sig"
            | "define-alg"
            | "define-effect"
            | "define-protocol"
            | "define-macro"
            | "abort-process"
            | "with-handler"
            | "perform"
            | "continue"
            | "cleanup"
            | "transit"
            | "transit!"
            | "->"
            | "doto"
    )
}

pub(crate) fn non_comment(items: &[Ast]) -> Vec<Ast> {
    items.iter().filter(|item| !matches!(item.elem, Elem::Comment(..))).cloned().collect()
}

pub(crate) fn dummy_span() -> Span {
    Span::point(Pos { offset: 0, line: 0, col: 0 })
}

/// Convenience constructor used by tests and natives.
pub fn make_native(
    interp: &mut Interp,
    name: &str,
    arity: Option<usize>,
    func: crate::image::value::NativeImpl,
) -> Value {
    let sym = interp.intern(name);
    Value::NativeFn(Rc::new(NativeFn { name: sym, arity, func }))
}

/// A unique prompt tag (helper for custom embeddings).
pub fn fresh_tag(interp: &mut Interp) -> TagId {
    let tag = interp.next_tag;
    interp.next_tag += 1;
    tag
}

/// The standard place protocol is part of the image's initial protocol row:
/// `lease`/`transit` are its surface form.
fn register_standard_protocol(interp: &mut Interp) {
    let protocol = interp.intern(crate::image::place::TRANSIT_PLACE_PROTOCOL);
    let t = interp.intern("T");
    let ref_name = interp.intern("ref");
    let operation = interp.intern("operation");
    let write = interp.intern("write");
    let transit = interp.intern("transit");
    let val = interp.intern("val");
    let done = interp.intern("done");
    let fin = interp.intern("fin");
    let nodes = vec![
        crate::image::env::ProtoNode {
            side: crate::image::env::ProtoSide::Handler,
            node: operation,
            droppable: true,
            actions: vec![crate::image::env::ProtoAction {
                name: transit,
                params: vec![val],
                next: Some(write),
            }],
        },
        crate::image::env::ProtoNode {
            side: crate::image::env::ProtoSide::Body,
            node: write,
            droppable: false,
            actions: vec![crate::image::env::ProtoAction {
                name: done,
                params: Vec::new(),
                next: Some(fin),
            }],
        },
    ];
    interp
        .protocols
        .insert(protocol, ProtocolDef { name: protocol, params: vec![t, ref_name], nodes });
}
