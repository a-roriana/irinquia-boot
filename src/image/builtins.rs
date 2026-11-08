//! The image world's native prelude.
//!
//! Every native is a plain Rust function pointer registered under a symbol. The
//! table is also used by snapshots to re-materialize native bindings by name.

use std::rc::Rc;

use super::{
    eval::{EvalError, Interp},
    value::{NativeFn, NativeImpl, Value},
};

type Entry = (&'static str, Option<usize>, NativeImpl);

const TABLE: &[Entry] = &[
    ("+", None, add),
    ("-", None, sub),
    ("*", None, mul),
    ("/", None, div),
    ("rem", Some(2), rem),
    ("mod", Some(2), rem),
    ("quotient", Some(2), quotient),
    ("min", None, min),
    ("max", None, max),
    ("abs", Some(1), abs),
    ("=", None, eq),
    ("/=", None, ne),
    ("equal?", None, eq),
    ("<", None, lt),
    (">", None, gt),
    ("<=", None, le),
    (">=", None, ge),
    ("not", Some(1), not),
    ("number?", Some(1), number_p),
    ("integer?", Some(1), int_p),
    ("float?", Some(1), float_p),
    ("bool?", Some(1), bool_p),
    ("char?", Some(1), char_p),
    ("string?", Some(1), string_p),
    ("symbol?", Some(1), symbol_p),
    ("list?", Some(1), list_p),
    ("unit?", Some(1), unit_p),
    ("ref?", Some(1), ref_p),
    ("procedure?", Some(1), procedure_p),
    ("continuation?", Some(1), continuation_p),
    ("tag?", Some(1), tag_p),
    ("string-append", None, string_append),
    ("string-length", Some(1), string_length),
    ("string=?", Some(2), string_eq),
    ("to-string", Some(1), to_string_fn),
    ("int->float", Some(1), int_to_float),
    ("float->int", Some(1), float_to_int),
    ("char->int", Some(1), char_to_int),
    ("int->char", Some(1), int_to_char),
    ("list", None, list),
    ("cons", Some(2), cons),
    ("car", Some(1), car),
    ("cdr", Some(1), cdr),
    ("null?", Some(1), null_p),
    ("empty?", Some(1), null_p),
    ("length", Some(1), length),
    ("append", None, append),
    ("reverse", Some(1), reverse),
    ("list-ref", Some(2), list_ref),
    ("map", Some(2), map),
    ("for-each", Some(2), for_each),
    ("apply", None, apply),
    ("deref", Some(1), deref),
    ("set-ref!", Some(2), set_ref),
    ("replace-ref", Some(2), replace_ref),
    ("new-ref", Some(1), new_ref),
    ("identity", Some(1), identity),
    ("print", None, print),
    ("println", None, println),
    ("newline", Some(0), newline),
    ("error", Some(1), error),
];

pub(crate) fn install(interp: &mut Interp) {
    for (name, arity, func) in TABLE {
        let sym = interp.intern(name);
        interp.globals.define(
            sym,
            Value::NativeFn(Rc::new(NativeFn { name: sym, arity: *arity, func: *func })),
        );
    }
}

/// Recover a native binding by name (used when loading images).
pub(crate) fn lookup(name: &str) -> Option<(Option<usize>, NativeImpl)> {
    TABLE.iter().find(|entry| entry.0 == name).map(|entry| (entry.1, entry.2))
}

fn int_arg(interp: &Interp, value: &Value, context: &str) -> Result<i64, EvalError> {
    value.as_int().ok_or_else(|| {
        EvalError::type_error(format!("{context}: expected Int, got {}", interp.type_name(value)))
    })
}

fn float_arg(interp: &Interp, value: &Value, context: &str) -> Result<f64, EvalError> {
    value.as_float().ok_or_else(|| {
        EvalError::type_error(format!(
            "{context}: expected a number, got {}",
            interp.type_name(value)
        ))
    })
}

fn bool_arg(interp: &Interp, value: &Value, context: &str) -> Result<bool, EvalError> {
    value.as_bool().ok_or_else(|| {
        EvalError::type_error(format!("{context}: expected Bool, got {}", interp.type_name(value)))
    })
}

fn list_slice(value: &Value) -> Option<&[Value]> {
    match value {
        Value::List(items) => Some(items.as_slice()),
        _ => None,
    }
}

fn list_arg<'a>(
    interp: &Interp,
    value: &'a Value,
    context: &str,
) -> Result<&'a [Value], EvalError> {
    list_slice(value).ok_or_else(|| {
        EvalError::type_error(format!(
            "{context}: expected a list, got {}",
            interp.type_name(value)
        ))
    })
}

fn has_float(args: &[Value]) -> bool {
    args.iter().any(|value| matches!(value, Value::Float(_)))
}

fn add(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if has_float(args) {
        let mut sum = 0.0;
        for value in args {
            sum += value.as_float().unwrap_or(0.0);
        }
        Ok(Value::Float(sum))
    } else {
        let mut sum: i64 = 0;
        for value in args {
            sum = sum
                .checked_add(value.as_int().unwrap_or(0))
                .ok_or_else(|| EvalError::type_error("integer overflow in +"))?;
        }
        Ok(Value::Int(sum))
    }
}

fn sub(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if args.is_empty() {
        return Err(EvalError::Arity("- expects at least one argument".to_string()));
    }
    if has_float(args) {
        let first = args[0].as_float().unwrap_or(0.0);
        if args.len() == 1 {
            return Ok(Value::Float(-first));
        }
        let mut acc = first;
        for value in &args[1..] {
            acc -= value.as_float().unwrap_or(0.0);
        }
        Ok(Value::Float(acc))
    } else {
        let first = args[0].as_int().unwrap_or(0);
        if args.len() == 1 {
            return Ok(Value::Int(-first));
        }
        let mut acc = first;
        for value in &args[1..] {
            acc = acc
                .checked_sub(value.as_int().unwrap_or(0))
                .ok_or_else(|| EvalError::type_error("integer overflow in -"))?;
        }
        Ok(Value::Int(acc))
    }
}

fn mul(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if has_float(args) {
        let mut acc = 1.0;
        for value in args {
            acc *= value.as_float().unwrap_or(1.0);
        }
        Ok(Value::Float(acc))
    } else {
        let mut acc: i64 = 1;
        for value in args {
            acc = acc
                .checked_mul(value.as_int().unwrap_or(1))
                .ok_or_else(|| EvalError::type_error("integer overflow in *"))?;
        }
        Ok(Value::Int(acc))
    }
}

fn div(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if args.len() < 2 {
        return Err(EvalError::Arity("/ expects at least two arguments".to_string()));
    }
    if has_float(args) {
        let mut acc = float_arg(interp, &args[0], "/")?;
        for value in &args[1..] {
            let divisor = float_arg(interp, value, "/")?;
            if divisor == 0.0 {
                return Err(EvalError::type_error("division by zero"));
            }
            acc /= divisor;
        }
        Ok(Value::Float(acc))
    } else {
        let mut acc = int_arg(interp, &args[0], "/")?;
        for value in &args[1..] {
            let divisor = int_arg(interp, value, "/")?;
            if divisor == 0 {
                return Err(EvalError::type_error("division by zero"));
            }
            acc /= divisor;
        }
        Ok(Value::Int(acc))
    }
}

fn rem(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if has_float(args) {
        let a = float_arg(interp, &args[0], "rem")?;
        let b = float_arg(interp, &args[1], "rem")?;
        if b == 0.0 {
            return Err(EvalError::type_error("division by zero"));
        }
        Ok(Value::Float(a % b))
    } else {
        let a = int_arg(interp, &args[0], "rem")?;
        let b = int_arg(interp, &args[1], "rem")?;
        if b == 0 {
            return Err(EvalError::type_error("division by zero"));
        }
        Ok(Value::Int(a % b))
    }
}

fn quotient(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let a = int_arg(interp, &args[0], "quotient")?;
    let b = int_arg(interp, &args[1], "quotient")?;
    if b == 0 {
        return Err(EvalError::type_error("division by zero"));
    }
    Ok(Value::Int(a / b))
}

fn min(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if args.is_empty() {
        return Err(EvalError::Arity("min expects arguments".to_string()));
    }
    if has_float(args) {
        let mut acc = float_arg(interp, &args[0], "min")?;
        for value in &args[1..] {
            acc = acc.min(float_arg(interp, value, "min")?);
        }
        Ok(Value::Float(acc))
    } else {
        let mut acc = int_arg(interp, &args[0], "min")?;
        for value in &args[1..] {
            acc = acc.min(int_arg(interp, value, "min")?);
        }
        Ok(Value::Int(acc))
    }
}

fn max(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if args.is_empty() {
        return Err(EvalError::Arity("max expects arguments".to_string()));
    }
    if has_float(args) {
        let mut acc = float_arg(interp, &args[0], "max")?;
        for value in &args[1..] {
            acc = acc.max(float_arg(interp, value, "max")?);
        }
        Ok(Value::Float(acc))
    } else {
        let mut acc = int_arg(interp, &args[0], "max")?;
        for value in &args[1..] {
            acc = acc.max(int_arg(interp, value, "max")?);
        }
        Ok(Value::Int(acc))
    }
}

fn abs(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match &args[0] {
        Value::Int(n) => Ok(Value::Int(n.abs())),
        Value::Float(f) => Ok(Value::Float(f.abs())),
        other => Err(EvalError::type_error(format!(
            "abs: expected a number, got {}",
            interp.type_name(other)
        ))),
    }
}

fn compare(
    interp: &Interp,
    a: &Value,
    b: &Value,
    context: &str,
) -> Result<std::cmp::Ordering, EvalError> {
    if let (Some(x), Some(y)) = (a.as_float(), b.as_float()) {
        return Ok(x.partial_cmp(&y).unwrap_or(std::cmp::Ordering::Equal));
    }
    match (a, b) {
        (Value::String(x), Value::String(y)) => Ok(x.cmp(y)),
        (Value::Char(x), Value::Char(y)) => Ok(x.cmp(y)),
        _ => Err(EvalError::type_error(format!(
            "{context}: cannot compare {} and {}",
            interp.type_name(a),
            interp.type_name(b)
        ))),
    }
}

fn eq(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if args.len() < 2 {
        return Ok(Value::Bool(true));
    }
    let first = &args[0];
    Ok(Value::Bool(args[1..].iter().all(|v| first.equal(v))))
}

fn ne(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let result = eq(interp, args)?;
    match result {
        Value::Bool(b) => Ok(Value::Bool(!b)),
        _ => unreachable!(),
    }
}

fn lt(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    ordered(interp, args, |o| o == std::cmp::Ordering::Less, "<")
}

fn gt(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    ordered(interp, args, |o| o == std::cmp::Ordering::Greater, ">")
}

fn le(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    ordered(interp, args, |o| o != std::cmp::Ordering::Greater, "<=")
}

fn ge(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    ordered(interp, args, |o| o != std::cmp::Ordering::Less, ">=")
}

fn ordered(
    interp: &mut Interp,
    args: &[Value],
    accept: impl Fn(std::cmp::Ordering) -> bool,
    context: &str,
) -> Result<Value, EvalError> {
    if args.len() < 2 {
        return Err(EvalError::Arity(format!("{context} expects two arguments")));
    }
    for pair in args.windows(2) {
        if !accept(compare(interp, &pair[0], &pair[1], context)?) {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}

fn not(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Ok(Value::Bool(!bool_arg(interp, &args[0], "not")?))
}

macro_rules! predicate {
    ($name:ident, $pattern:pat) => {
        fn $name(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
            Ok(Value::Bool(matches!(&args[0], $pattern)))
        }
    };
}

predicate!(number_p, Value::Int(_) | Value::Float(_));
predicate!(int_p, Value::Int(_));
predicate!(float_p, Value::Float(_));
predicate!(bool_p, Value::Bool(_));
predicate!(char_p, Value::Char(_));
predicate!(string_p, Value::String(_));
predicate!(symbol_p, Value::Symbol(_));
predicate!(list_p, Value::List(_));
predicate!(unit_p, Value::Unit);
predicate!(ref_p, Value::Ref(_));
predicate!(
    procedure_p,
    Value::Closure(_) | Value::NativeFn(_) | Value::Ctor(_) | Value::Dispatch(_)
);
predicate!(continuation_p, Value::Cont(_));
predicate!(tag_p, Value::Tag(_));

fn string_append(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let mut out = String::new();
    for value in args {
        match value {
            Value::String(s) => out.push_str(s),
            other => {
                return Err(EvalError::type_error(format!(
                    "string-append: expected String, got {}",
                    interp.type_name(other)
                )));
            }
        }
    }
    Ok(Value::String(out))
}

fn string_length(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match &args[0] {
        Value::String(s) => Ok(Value::Int(s.chars().count() as i64)),
        other => Err(EvalError::type_error(format!(
            "string-length: expected String, got {}",
            interp.type_name(other)
        ))),
    }
}

fn string_eq(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match (&args[0], &args[1]) {
        (Value::String(a), Value::String(b)) => Ok(Value::Bool(a == b)),
        (a, b) => Err(EvalError::type_error(format!(
            "string=?: expected Strings, got {} and {}",
            interp.type_name(a),
            interp.type_name(b)
        ))),
    }
}

fn to_string_fn(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Ok(Value::String(interp.display(&args[0])))
}

fn int_to_float(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Ok(Value::Float(int_arg(interp, &args[0], "int->float")? as f64))
}

fn float_to_int(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Ok(Value::Int(float_arg(interp, &args[0], "float->int")? as i64))
}

fn char_to_int(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match &args[0] {
        Value::Char(c) => Ok(Value::Int(*c as u32 as i64)),
        other => Err(EvalError::type_error(format!(
            "char->int: expected Char, got {}",
            interp.type_name(other)
        ))),
    }
}

fn int_to_char(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let code = int_arg(interp, &args[0], "int->char")?;
    u32::try_from(code)
        .ok()
        .and_then(char::from_u32)
        .map(Value::Char)
        .ok_or_else(|| EvalError::type_error(format!("int->char: invalid code point {code}")))
}

fn list(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Ok(Value::List(Rc::new(args.to_vec())))
}

fn cons(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let tail = list_slice(&args[1]).unwrap_or(&[]);
    let mut items = Vec::with_capacity(tail.len() + 1);
    items.push(args[0].clone());
    items.extend(tail.iter().cloned());
    Ok(Value::List(Rc::new(items)))
}

fn car(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let items = list_arg(interp, &args[0], "car")?;
    items.first().cloned().ok_or_else(|| EvalError::type_error("car of an empty list"))
}

fn cdr(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let items = list_arg(interp, &args[0], "cdr")?;
    if items.is_empty() {
        return Ok(Value::List(Rc::new(Vec::new())));
    }
    Ok(Value::List(Rc::new(items[1..].to_vec())))
}

fn null_p(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match &args[0] {
        Value::List(items) => Ok(Value::Bool(items.is_empty())),
        Value::Unit => Ok(Value::Bool(true)),
        _ => Ok(Value::Bool(false)),
    }
}

fn length(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let items = list_arg(interp, &args[0], "length")?;
    Ok(Value::Int(items.len() as i64))
}

fn append(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let mut items = Vec::new();
    for value in args {
        items.extend(list_arg(interp, value, "append")?.iter().cloned());
    }
    Ok(Value::List(Rc::new(items)))
}

fn reverse(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let mut items = list_arg(interp, &args[0], "reverse")?.to_vec();
    items.reverse();
    Ok(Value::List(Rc::new(items)))
}

fn list_ref(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let items = list_arg(interp, &args[0], "list-ref")?;
    let index = int_arg(interp, &args[1], "list-ref")?;
    let index =
        usize::try_from(index).map_err(|_| EvalError::type_error("list-ref: negative index"))?;
    items.get(index).cloned().ok_or_else(|| EvalError::type_error("list-ref: index out of bounds"))
}

fn map(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let items = list_arg(interp, &args[1], "map")?.to_vec();
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(interp.apply(&args[0], vec![item])?);
    }
    Ok(Value::List(Rc::new(out)))
}

fn for_each(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let items = list_arg(interp, &args[1], "for-each")?.to_vec();
    for item in items {
        let _ = interp.apply(&args[0], vec![item])?;
    }
    Ok(Value::Unit)
}

fn apply(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    if args.len() < 2 {
        return Err(EvalError::Arity("apply expects a function and a list".to_string()));
    }
    let items = list_arg(interp, &args[1], "apply")?.to_vec();
    interp.apply(&args[0], items)
}

fn deref(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match &args[0] {
        Value::Ref(handle) => Ok(handle.read()?),
        other => Err(EvalError::type_error(format!(
            "deref: expected a reference, got {}",
            interp.type_name(other)
        ))),
    }
}

fn set_ref(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match &args[0] {
        Value::Ref(handle) => {
            handle.write(args[1].clone())?;
            Ok(Value::Unit)
        }
        other => Err(EvalError::type_error(format!(
            "set-ref!: expected a reference, got {}",
            interp.type_name(other)
        ))),
    }
}

fn replace_ref(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    match &args[0] {
        Value::Ref(handle) => Ok(handle.write(args[1].clone())?),
        other => Err(EvalError::type_error(format!(
            "replace-ref: expected a reference, got {}",
            interp.type_name(other)
        ))),
    }
}

fn new_ref(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Ok(Value::Ref(super::value::RefHandle::new(args[0].clone(), true)))
}

fn identity(_interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Ok(args[0].clone())
}

fn print(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let line = interp.display(&args[0]);
    print!("{line}");
    interp.output.push(line);
    Ok(Value::Unit)
}

fn println(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    let line = if args.is_empty() { String::new() } else { interp.display(&args[0]) };
    println!("{line}");
    interp.output.push(line);
    Ok(Value::Unit)
}

fn newline(_interp: &mut Interp, _args: &[Value]) -> Result<Value, EvalError> {
    println!();
    Ok(Value::Unit)
}

fn error(interp: &mut Interp, args: &[Value]) -> Result<Value, EvalError> {
    Err(EvalError::Raised(interp.display(&args[0])))
}
