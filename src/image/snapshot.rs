//! Image snapshots: serializing and restoring the global heap/environment.
//!
//! An irinquia *image* is the graph of reachable environments, cells, closures,
//! and type metadata below the global frame. Snapshots are written as a
//! self-describing S-expression file and read back with the same reader used
//! for source code, so a saved image can be inspected with ordinary tooling.
//!
//! Continuations cannot be serialized (a captured stack slice has no portable
//! representation); attempting to save an image that still holds one is an
//! error rather than silent corruption.

use std::{cell::RefCell, collections::HashMap, fs, path::Path, rc::Rc};

use super::{
    builtins,
    env::{CtorInfo, Env, TypeDef},
    eval::{EvalError, Interp},
    value::{Cell, Closure, DispatchSet, Method, NativeFn, RefHandle, SharedEnv, Value},
};
use crate::parse::{Ast, Elem, Lit, parse};

const HEADER: &str = "irinquia-image";

impl Interp {
    /// Write the image (global environment, reachable heap cells, closures, and
    /// type metadata) to `path`.
    pub fn save_image(&self, path: impl AsRef<Path>) -> Result<(), EvalError> {
        let text = self.snapshot_string()?;
        fs::write(path.as_ref(), text)
            .map_err(|err| EvalError::Io(format!("{}: {err}", path.as_ref().display())))
    }

    /// Restore an image from `path`, replacing the current global environment.
    pub fn load_image(&mut self, path: impl AsRef<Path>) -> Result<(), EvalError> {
        let text = fs::read_to_string(path.as_ref())
            .map_err(|err| EvalError::Io(format!("{}: {err}", path.as_ref().display())))?;
        self.restore_image(&text)
    }

    /// Serialize the image to a string.
    pub fn snapshot_string(&self) -> Result<String, EvalError> {
        let mut ctx = SaveCtx::default();
        ctx.visit_frame(&self.globals)?;
        ctx.visit_types(self);

        let mut out = String::new();
        ctx.write_image(self, &mut out);
        Ok(out)
    }

    /// Restore an image from its textual representation.
    pub fn restore_image(&mut self, text: &str) -> Result<(), EvalError> {
        let forms: Vec<Ast> = {
            let mut parser = parse(text, &mut self.symbols);
            let mut forms = Vec::new();
            for form in parser.by_ref() {
                forms.push(form?);
            }
            forms
        };
        let Some(root) = forms.first() else {
            return Err(EvalError::syntax("empty image snapshot"));
        };
        let Some(items) = root.as_list() else {
            return Err(EvalError::syntax("image snapshot must be a list"));
        };
        let items = super::eval::non_comment(items);
        if items.first().map(|a| a.as_ident().map(|s| self.symbol_name(s)))
            != Some(Some(HEADER.to_string()))
        {
            return Err(EvalError::syntax("not an irinquia image"));
        }

        let mut globals_id: Option<usize> = None;
        let mut frame_decls: HashMap<usize, FrameDecl> = HashMap::new();
        let mut cell_decls: HashMap<usize, Ast> = HashMap::new();
        let mut type_decls: Vec<Ast> = Vec::new();

        for section in &items[1..] {
            let Some(section_items) = section.as_list() else {
                continue;
            };
            let section_items = super::eval::non_comment(section_items);
            let Some(tag) = section_items.first().and_then(Ast::as_ident) else {
                continue;
            };
            match self.symbol_name(tag).as_str() {
                "globals" => {
                    if let Some(value) = section_items.get(1) {
                        globals_id = Some(self.parse_index(value)?);
                    }
                }
                "frames" => {
                    for frame in &section_items[1..] {
                        let decl = self.parse_frame_decl(frame)?;
                        frame_decls.insert(decl.id, decl);
                    }
                }
                "cells" => {
                    for cell in &section_items[1..] {
                        let Some(cell_items) = cell.as_list() else {
                            continue;
                        };
                        let cell_items = super::eval::non_comment(cell_items);
                        if cell_items.len() != 3 {
                            return Err(EvalError::syntax("cell declaration is malformed"));
                        }
                        let id = self.parse_index(&cell_items[1])?;
                        cell_decls.insert(id, cell_items[2].clone());
                    }
                }
                "types" => {
                    type_decls.extend(section_items[1..].iter().cloned());
                }
                _ => {}
            }
        }

        let globals_id =
            globals_id.ok_or_else(|| EvalError::syntax("image has no global frame"))?;

        // 1. Frame shells (parents first). Frames reachable only through
        //    closure captures are built as well.
        let mut frames: HashMap<usize, SharedEnv> = HashMap::new();
        let frame_ids: Vec<usize> = frame_decls.keys().copied().collect();
        for id in frame_ids {
            self.build_frame(id, &frame_decls, &mut frames)?;
        }
        if !frames.contains_key(&globals_id) {
            return Err(EvalError::syntax("image global frame is missing"));
        }

        // 2. Cell shells.
        let mut cells: HashMap<usize, Rc<RefCell<Cell>>> = HashMap::new();
        for (id, _) in &cell_decls {
            cells.insert(*id, Rc::new(RefCell::new(Cell { value: Value::Unit })));
        }

        // 3. Values, now that frames and cells exist.
        let mut decoder = DecodeCtx { frames: &frames, cells: &cells };
        for (id, ast) in &cell_decls {
            let value = self.decode_value(ast, &mut decoder)?;
            cells[id].borrow_mut().value = value;
        }

        // 4. Bindings.
        for decl in frame_decls.values() {
            let Some(env) = frames.get(&decl.id).cloned() else {
                continue;
            };
            for binding in &decl.bindings {
                let Some(cell) = cells.get(&binding.cell).cloned() else {
                    return Err(EvalError::syntax(format!(
                        "binding `{}` refers to missing cell {}",
                        binding.name, binding.cell
                    )));
                };
                let handle = Rc::new(RefHandle {
                    cell,
                    mutable: binding.mutable,
                    valid: Rc::new(std::cell::Cell::new(binding.valid)),
                });
                let name = self.intern(&binding.name);
                env.define_handle(name, handle);
            }
        }

        // 5. Type metadata.
        for decl in &type_decls {
            self.restore_type(decl)?;
        }

        let globals = frames
            .get(&globals_id)
            .cloned()
            .ok_or_else(|| EvalError::syntax("image global frame is missing"))?;
        self.globals = globals;
        Ok(())
    }

    fn parse_index(&self, ast: &Ast) -> Result<usize, EvalError> {
        match &ast.elem {
            Elem::Lit(Lit::Int(n)) if *n >= 0 => Ok(*n as usize),
            _ => Err(EvalError::syntax("image index must be a non-negative integer")),
        }
    }

    fn parse_frame_decl(&mut self, ast: &Ast) -> Result<FrameDecl, EvalError> {
        let Some(items) = ast.as_list() else {
            return Err(EvalError::syntax("frame declaration must be a list"));
        };
        let items = super::eval::non_comment(items);
        if items.first().and_then(Ast::as_ident).map(|s| self.symbol_name(s))
            != Some("frame".to_string())
        {
            return Err(EvalError::syntax("expected a frame declaration"));
        }
        let id = self.parse_index(
            items.get(1).ok_or_else(|| EvalError::syntax("frame is missing an id"))?,
        )?;
        let mut parent = None;
        let mut bindings = Vec::new();
        for part in &items[2..] {
            let Some(parts) = part.as_list() else {
                continue;
            };
            let parts = super::eval::non_comment(parts);
            let Some(tag) = parts.first().and_then(Ast::as_ident) else {
                continue;
            };
            match self.symbol_name(tag).as_str() {
                "parent" => {
                    if let Some(value) = parts.get(1) {
                        if !self.sym_is(value, "none") {
                            parent = Some(self.parse_index(value)?);
                        }
                    }
                }
                "bindings" => {
                    for binding in &parts[1..] {
                        let Some(binding_items) = binding.as_list() else {
                            continue;
                        };
                        let binding_items = super::eval::non_comment(binding_items);
                        if binding_items.len() != 5 {
                            return Err(EvalError::syntax("malformed binding declaration"));
                        }
                        let Some(name_sym) = binding_items[1].as_ident() else {
                            return Err(EvalError::syntax("binding name must be a symbol"));
                        };
                        let name = self.symbol_name(name_sym);
                        let cell = self.parse_index(&binding_items[2])?;
                        let mutable = self.parse_flag(&binding_items[3])?;
                        let valid = self.parse_flag(&binding_items[4])?;
                        bindings.push(BindingDecl { name, cell, mutable, valid });
                    }
                }
                _ => {}
            }
        }
        Ok(FrameDecl { id, parent, bindings })
    }

    fn parse_flag(&self, ast: &Ast) -> Result<bool, EvalError> {
        match &ast.elem {
            Elem::Lit(Lit::Bool(b)) => Ok(*b),
            Elem::Ident(sym) => match self.symbol_name(*sym).as_str() {
                "#t" | "true" => Ok(true),
                "#f" | "false" => Ok(false),
                _ => Err(EvalError::syntax("expected a boolean flag")),
            },
            _ => Err(EvalError::syntax("expected a boolean flag")),
        }
    }

    fn build_frame(
        &mut self,
        id: usize,
        decls: &HashMap<usize, FrameDecl>,
        frames: &mut HashMap<usize, SharedEnv>,
    ) -> Result<SharedEnv, EvalError> {
        if let Some(env) = frames.get(&id) {
            return Ok(env.clone());
        }
        let Some(decl) = decls.get(&id) else {
            return Err(EvalError::syntax(format!("missing frame {id}")));
        };
        let parent = match decl.parent {
            Some(parent_id) => Some(self.build_frame(parent_id, decls, frames)?),
            None => None,
        };
        let env = Env::with_parent(parent);
        frames.insert(id, env.clone());
        Ok(env)
    }

    fn restore_type(&mut self, ast: &Ast) -> Result<(), EvalError> {
        let Some(items) = ast.as_list() else {
            return Ok(());
        };
        let items = super::eval::non_comment(items);
        if items.first().and_then(Ast::as_ident).map(|s| self.symbol_name(s))
            != Some("type".to_string())
        {
            return Ok(());
        }
        let Some(name) = items.get(1).and_then(Ast::as_ident) else {
            return Ok(());
        };
        let mut params = Vec::new();
        let mut ctors = Vec::new();
        for part in &items[2..] {
            let Some(parts) = part.as_list() else {
                continue;
            };
            let parts = super::eval::non_comment(parts);
            let Some(tag) = parts.first().and_then(Ast::as_ident) else {
                continue;
            };
            match self.symbol_name(tag).as_str() {
                "params" => {
                    for param in &parts[1..] {
                        if let Some(sym) = param.as_ident() {
                            params.push(sym);
                        }
                    }
                }
                "ctor" => {
                    let Some(ctor_name) = parts.get(1).and_then(Ast::as_ident) else {
                        continue;
                    };
                    let mut fields = Vec::new();
                    let mut named = false;
                    for field in &parts[2..] {
                        let Some(field_parts) = field.as_list() else {
                            continue;
                        };
                        let field_parts = super::eval::non_comment(field_parts);
                        if field_parts.first().is_some_and(|f| self.sym_is(f, "named")) {
                            named = self.parse_flag(&field_parts[1])?;
                        } else if let Some(field_name) = field_parts.first().and_then(Ast::as_ident)
                        {
                            fields.push(field_name);
                        }
                    }
                    ctors.push(CtorInfo { type_name: name, ctor: ctor_name, fields, named });
                }
                _ => {}
            }
        }
        let is_product = ctors.len() == 1;
        self.types.register(TypeDef { name, params, ctors, is_product });
        Ok(())
    }

    fn decode_value(&mut self, ast: &Ast, ctx: &mut DecodeCtx<'_>) -> Result<Value, EvalError> {
        match &ast.elem {
            Elem::Lit(Lit::Int(n)) => Ok(Value::Int(*n)),
            Elem::Lit(Lit::Float(f)) => Ok(Value::Float(*f)),
            Elem::Lit(Lit::Bool(b)) => Ok(Value::Bool(*b)),
            Elem::Lit(Lit::Char(c)) => Ok(Value::Char(*c)),
            Elem::Lit(Lit::Str(s)) => Ok(Value::String(s.clone())),
            Elem::Ident(sym) if self.symbol_name(*sym) == "()" => Ok(Value::Unit),
            Elem::List(_) | Elem::Bracket(_) => {
                let Some(items) = ast.as_list() else { unreachable!() };
                let items = super::eval::non_comment(items);
                if items.is_empty() {
                    return Ok(Value::Unit);
                }
                let Some(tag) = items[0].as_ident() else {
                    return Ok(Value::Unit);
                };
                match self.symbol_name(tag).as_str() {
                    "int" => {
                        let n = items
                            .get(1)
                            .and_then(|a| match &a.elem {
                                Elem::Lit(Lit::Int(n)) => Some(*n),
                                _ => None,
                            })
                            .ok_or_else(|| EvalError::syntax("malformed int in image"))?;
                        Ok(Value::Int(n))
                    }
                    "float" => {
                        let text = self.expect_text(&items[1..])?;
                        let f: f64 = text
                            .parse()
                            .map_err(|_| EvalError::syntax("malformed float in image"))?;
                        Ok(Value::Float(f))
                    }
                    "char" => {
                        let text = self.expect_text(&items[1..])?;
                        let c = text
                            .chars()
                            .next()
                            .ok_or_else(|| EvalError::syntax("malformed char in image"))?;
                        Ok(Value::Char(c))
                    }
                    "string" => {
                        let text = self.expect_text(&items[1..])?;
                        Ok(Value::String(text))
                    }
                    "tag" => {
                        let tag = self.parse_index(
                            items
                                .get(1)
                                .ok_or_else(|| EvalError::syntax("malformed tag in image"))?,
                        )?;
                        Ok(Value::Tag(tag as u64))
                    }
                    "symbol" => {
                        let name = self.expect_text(&items[1..])?;
                        Ok(Value::Symbol(self.intern(&name)))
                    }
                    "product" | "variant" => {
                        let name = self.expect_text(&items[1..])?;
                        let ctor = self.intern(&name);
                        let mut fields = Vec::new();
                        for item in &items[2..] {
                            fields.push(self.decode_value(item, ctx)?);
                        }
                        if self.symbol_name(tag) == "product" {
                            Ok(Value::Product { ctor, fields })
                        } else {
                            Ok(Value::Coproduct { variant: ctor, payload: fields })
                        }
                    }
                    "data" => {
                        let mut values = Vec::new();
                        for item in &items[1..] {
                            values.push(self.decode_value(item, ctx)?);
                        }
                        Ok(Value::List(Rc::new(values)))
                    }
                    "handle" => {
                        let cell_id = self.parse_index(&items[1])?;
                        let mutable = self.parse_flag(&items[2])?;
                        let valid = self.parse_flag(&items[3])?;
                        let Some(cell) = ctx.cells.get(&cell_id).cloned() else {
                            return Err(EvalError::syntax(format!("missing cell {cell_id}")));
                        };
                        Ok(Value::Ref(Rc::new(RefHandle {
                            cell,
                            mutable,
                            valid: Rc::new(std::cell::Cell::new(valid)),
                        })))
                    }
                    "closure" => {
                        let mut params = Vec::new();
                        let mut env = self.globals.clone();
                        let mut body = Vec::new();
                        let mut name = None;
                        for part in &items[1..] {
                            let Some(parts) = part.as_list() else {
                                continue;
                            };
                            let parts = super::eval::non_comment(parts);
                            let Some(part_tag) = parts.first().and_then(Ast::as_ident) else {
                                continue;
                            };
                            match self.symbol_name(part_tag).as_str() {
                                "params" => {
                                    for param in &parts[1..] {
                                        let text = self.expect_text(std::slice::from_ref(param))?;
                                        params.push(self.intern(&text));
                                    }
                                }
                                "name" => {
                                    let text = self.expect_text(&parts[1..])?;
                                    let sym = self.intern(&text);
                                    name = Some(sym);
                                }
                                "env" => {
                                    let id = self.parse_index(&parts[1])?;
                                    env = ctx.frames.get(&id).cloned().ok_or_else(|| {
                                        EvalError::syntax(format!(
                                            "closure captures missing frame {id}"
                                        ))
                                    })?;
                                }
                                "body" => {
                                    for form in &parts[1..] {
                                        body.push(self.parse_embedded_ast(form)?);
                                    }
                                }
                                _ => {}
                            }
                        }
                        Ok(Value::Closure(Rc::new(Closure { params, body, env, name })))
                    }
                    "native" => {
                        let name = self.expect_text(&items[1..])?;
                        let Some((arity, func)) = builtins::lookup(&name) else {
                            return Err(EvalError::syntax(format!(
                                "unknown native function in image: {name}"
                            )));
                        };
                        let sym = self.intern(&name);
                        Ok(Value::NativeFn(Rc::new(NativeFn { name: sym, arity, func })))
                    }
                    "ctor" => {
                        let name = self.expect_text(&items[1..])?;
                        Ok(Value::Ctor(self.intern(&name)))
                    }
                    "dispatch" => {
                        let name = self.expect_text(&items[1..])?;
                        let name = self.intern(&name);
                        let mut methods = Vec::new();
                        for method in &items[2..] {
                            let Some(method_items) = method.as_list() else {
                                continue;
                            };
                            let method_items = super::eval::non_comment(method_items);
                            let mut type_names = Vec::new();
                            let mut func = Value::Unit;
                            for part in &method_items {
                                if let Some(part_items) = part.as_list() {
                                    let part_items = super::eval::non_comment(part_items);
                                    if part_items.first().is_some_and(|p| self.sym_is(p, "types")) {
                                        for ty in &part_items[1..] {
                                            let text =
                                                self.expect_text(std::slice::from_ref(ty))?;
                                            type_names.push(self.intern(&text));
                                        }
                                    } else if part_items
                                        .first()
                                        .is_some_and(|p| self.sym_is(p, "func"))
                                    {
                                        func = self.decode_value(&part_items[1], ctx)?;
                                    }
                                }
                            }
                            methods.push(Method { type_names, func });
                        }
                        Ok(Value::Dispatch(Rc::new(DispatchSet { name, methods })))
                    }
                    _ => Ok(Value::Unit),
                }
            }
            Elem::Ident(sym) => Ok(Value::Symbol(*sym)),
            Elem::Comment(..) => Ok(Value::Unit),
        }
    }

    fn expect_text(&self, items: &[Ast]) -> Result<String, EvalError> {
        match items.first().map(|a| &a.elem) {
            Some(Elem::Lit(Lit::Str(s))) => Ok(s.clone()),
            Some(Elem::Ident(sym)) => Ok(self.symbol_name(*sym)),
            _ => Err(EvalError::syntax("expected a string in the image")),
        }
    }

    fn parse_embedded_ast(&mut self, ast: &Ast) -> Result<Ast, EvalError> {
        let text = self.print_ast(ast);
        let mut parser = parse(&text, &mut self.symbols);
        let mut forms = Vec::new();
        for form in parser.by_ref() {
            forms.push(form?);
        }
        forms.into_iter().next().ok_or_else(|| EvalError::syntax("empty embedded syntax"))
    }

    /// Render an AST back to source syntax (used for closure bodies).
    pub fn print_ast(&self, ast: &Ast) -> String {
        let mut out = String::new();
        self.write_ast(ast, &mut out);
        out
    }

    fn write_ast(&self, ast: &Ast, out: &mut String) {
        if ast.quoted {
            out.push('\'');
        }
        match &ast.elem {
            Elem::Lit(Lit::Int(n)) => out.push_str(&n.to_string()),
            Elem::Lit(Lit::Float(f)) => {
                if f.is_finite() {
                    out.push_str(&format!("{f:?}"));
                } else {
                    out.push_str("0.0");
                }
            }
            Elem::Lit(Lit::Bool(b)) => out.push_str(if *b { "#t" } else { "#f" }),
            Elem::Lit(Lit::Char(c)) => out.push_str(&char_literal(*c)),
            Elem::Lit(Lit::Str(s)) => {
                out.push('"');
                for ch in s.chars() {
                    match ch {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        other => out.push(other),
                    }
                }
                out.push('"');
            }
            Elem::Ident(sym) => out.push_str(&self.symbol_name(*sym)),
            Elem::List(items) => self.write_items(items, '(', ')', out),
            Elem::Bracket(items) => self.write_items(items, '[', ']', out),
            Elem::Comment(..) => {}
        }
    }

    fn write_items(&self, items: &[Ast], open: char, close: char, out: &mut String) {
        let items: Vec<&Ast> =
            items.iter().filter(|item| !matches!(item.elem, Elem::Comment(..))).collect();
        out.push(open);
        for (index, item) in items.iter().enumerate() {
            if index > 0 {
                out.push(' ');
            }
            self.write_ast(item, out);
        }
        out.push(close);
    }
}

fn char_literal(c: char) -> String {
    match c {
        ' ' => "#\\space".to_string(),
        '\n' => "#\\newline".to_string(),
        '\t' => "#\\tab".to_string(),
        '\0' => "#\\null".to_string(),
        '\r' => "#\\return".to_string(),
        c if c.is_alphanumeric() => format!("#\\{c}"),
        c => format!("#\\x{:04x}", c as u32),
    }
}

fn escape_text(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

#[derive(Default)]
struct SaveCtx {
    frames: Vec<SharedEnv>,
    frame_ids: HashMap<usize, usize>,
    cells: Vec<Rc<RefCell<Cell>>>,
    cell_ids: HashMap<usize, usize>,
    types: Vec<TypeDef>,
}

impl SaveCtx {
    fn frame_id(&self, env: &SharedEnv) -> usize {
        self.frame_ids[&(Rc::as_ptr(env) as usize)]
    }

    fn cell_id(&self, cell: &Rc<RefCell<Cell>>) -> usize {
        self.cell_ids[&(Rc::as_ptr(cell) as usize)]
    }

    fn visit_frame(&mut self, env: &SharedEnv) -> Result<(), EvalError> {
        let key = Rc::as_ptr(env) as usize;
        if self.frame_ids.contains_key(&key) {
            return Ok(());
        }
        let id = self.frames.len();
        self.frame_ids.insert(key, id);
        self.frames.push(env.clone());
        if let Some(parent) = &env.parent {
            self.visit_frame(parent)?;
        }
        for (_, handle) in env.bindings() {
            self.visit_handle(&handle)?;
        }
        Ok(())
    }

    fn visit_handle(&mut self, handle: &Rc<RefHandle>) -> Result<(), EvalError> {
        let key = Rc::as_ptr(&handle.cell) as usize;
        if !self.cell_ids.contains_key(&key) {
            let id = self.cells.len();
            self.cell_ids.insert(key, id);
            self.cells.push(handle.cell.clone());
        }
        let value = handle.cell.borrow().value.clone();
        self.visit_value(&value)
    }

    fn visit_value(&mut self, value: &Value) -> Result<(), EvalError> {
        match value {
            Value::Ref(handle) => self.visit_handle(handle),
            Value::Closure(closure) => self.visit_frame(&closure.env),
            Value::Product { fields, .. } => {
                for field in fields {
                    self.visit_value(field)?;
                }
                Ok(())
            }
            Value::Coproduct { payload, .. } => {
                for field in payload {
                    self.visit_value(field)?;
                }
                Ok(())
            }
            Value::List(items) => {
                for item in items.iter() {
                    self.visit_value(item)?;
                }
                Ok(())
            }
            Value::Dispatch(set) => {
                for method in &set.methods {
                    self.visit_value(&method.func)?;
                }
                Ok(())
            }
            Value::Cont(_) => {
                Err(EvalError::syntax("cannot serialize an image while a continuation is live"))
            }
            _ => Ok(()),
        }
    }

    fn visit_types(&mut self, interp: &Interp) {
        let mut defs: Vec<TypeDef> = interp.types.types.values().cloned().collect();
        defs.sort_by_key(|def| interp.symbol_name(def.name));
        self.types = defs;
    }

    fn write_image(&self, interp: &Interp, out: &mut String) {
        out.push_str(&format!("({HEADER}\n  (version 1)\n"));
        out.push_str(&format!("  (globals {})\n", self.frame_id(&interp.globals)));

        out.push_str("  (frames\n");
        for (index, frame) in self.frames.iter().enumerate() {
            let parent = match &frame.parent {
                Some(parent) => self.frame_id(parent).to_string(),
                None => "none".to_string(),
            };
            out.push_str(&format!("    (frame {index} (parent {parent}) (bindings"));
            let mut bindings = frame.bindings();
            bindings.sort_by_key(|(name, _)| interp.symbol_name(*name));
            for (name, handle) in bindings {
                out.push_str(&format!(
                    " (bind {} {} {} {})",
                    interp.symbol_name(name),
                    self.cell_id(&handle.cell),
                    handle.mutable,
                    handle.is_valid()
                ));
            }
            out.push_str("))\n");
        }
        out.push_str("  )\n");

        out.push_str("  (cells\n");
        for (index, cell) in self.cells.iter().enumerate() {
            out.push_str(&format!("    (cell {index} "));
            let value = cell.borrow().value.clone();
            self.write_value(interp, &value, out);
            out.push_str(")\n");
        }
        out.push_str("  )\n");

        if !self.types.is_empty() {
            out.push_str("  (types\n");
            for def in &self.types {
                out.push_str(&format!("    (type {} (params", interp.symbol_name(def.name)));
                for param in &def.params {
                    out.push_str(&format!(" {}", interp.symbol_name(*param)));
                }
                out.push_str(")");
                for ctor in &def.ctors {
                    out.push_str(&format!(
                        " (ctor {} (named {})",
                        interp.symbol_name(ctor.ctor),
                        ctor.named
                    ));
                    for field in &ctor.fields {
                        out.push_str(&format!(" ({})", interp.symbol_name(*field)));
                    }
                    out.push_str(")");
                }
                out.push_str(")\n");
            }
            out.push_str("  )\n");
        }
        out.push_str(")\n");
    }

    fn write_value(&self, interp: &Interp, value: &Value, out: &mut String) {
        match value {
            Value::Unit => out.push_str("()"),
            Value::Bool(true) => out.push_str("#t"),
            Value::Bool(false) => out.push_str("#f"),
            Value::Int(n) => out.push_str(&format!("(int {n})")),
            Value::Float(f) => out.push_str(&format!("(float {})", escape_text(&format!("{f:?}")))),
            Value::Char(c) => out.push_str(&format!("(char {})", escape_text(&c.to_string()))),
            Value::String(s) => {
                out.push_str(&format!("(string {})", escape_text(s)));
            }
            Value::Symbol(sym) => {
                out.push_str(&format!("(symbol {})", escape_text(&interp.symbol_name(*sym))));
            }
            Value::Product { ctor, fields } => {
                out.push_str(&format!("(product {}", escape_text(&interp.symbol_name(*ctor))));
                for field in fields {
                    out.push(' ');
                    self.write_value(interp, field, out);
                }
                out.push(')');
            }
            Value::Coproduct { variant, payload } => {
                out.push_str(&format!("(variant {}", escape_text(&interp.symbol_name(*variant))));
                for field in payload {
                    out.push(' ');
                    self.write_value(interp, field, out);
                }
                out.push(')');
            }
            Value::List(items) => {
                out.push_str("(data");
                for item in items.iter() {
                    out.push(' ');
                    self.write_value(interp, item, out);
                }
                out.push(')');
            }
            Value::Ref(handle) => out.push_str(&format!(
                "(handle {} {} {})",
                self.cell_id(&handle.cell),
                handle.mutable,
                handle.is_valid()
            )),
            Value::Closure(closure) => {
                out.push_str("(closure");
                if let Some(name) = closure.name {
                    out.push_str(&format!(" (name {})", escape_text(&interp.symbol_name(name))));
                }
                out.push_str(&format!(" (env {})", self.frame_id(&closure.env)));
                out.push_str(" (params");
                for param in &closure.params {
                    out.push_str(&format!(" {}", escape_text(&interp.symbol_name(*param))));
                }
                out.push_str(") (body");
                for form in &closure.body {
                    out.push(' ');
                    interp.write_ast(form, out);
                }
                out.push_str("))");
            }
            Value::NativeFn(native) => {
                out.push_str(&format!("(native {})", escape_text(&interp.symbol_name(native.name))))
            }
            Value::Ctor(name) => {
                out.push_str(&format!("(ctor {})", escape_text(&interp.symbol_name(*name))))
            }
            Value::Dispatch(set) => {
                out.push_str(&format!("(dispatch {}", escape_text(&interp.symbol_name(set.name))));
                for method in &set.methods {
                    out.push_str(" ((types");
                    for ty in &method.type_names {
                        out.push_str(&format!(" {}", escape_text(&interp.symbol_name(*ty))));
                    }
                    out.push_str(") (func ");
                    self.write_value(interp, &method.func, out);
                    out.push_str("))");
                }
                out.push(')');
            }
            Value::Cont(_) => out.push_str("(continuation)"),
            Value::Tag(tag) => out.push_str(&format!("(tag {tag})")),
        }
    }
}

struct FrameDecl {
    id: usize,
    parent: Option<usize>,
    bindings: Vec<BindingDecl>,
}

struct BindingDecl {
    name: String,
    cell: usize,
    mutable: bool,
    valid: bool,
}

struct DecodeCtx<'a> {
    frames: &'a HashMap<usize, SharedEnv>,
    cells: &'a HashMap<usize, Rc<RefCell<Cell>>>,
}
