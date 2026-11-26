//! The bootstrap driver: source loading, imports, and native artefacts.
//!
//! `irq` and the end-to-end tests share this so both exercise exactly the same
//! pipeline: `parse::parse` -> `lower::lower_program` -> `ir::IrMod` ->
//! `llvm::LlvmBackend::write_object` -> link with the embedded C runtime.
//!
//! Module loading is deliberately flat: `(import a:b:c)` reads `c.irq` from the
//! directory of the importing file and splices its top-level forms into the same
//! module.  There is no separate compilation unit per file yet.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{
    ir::Backend,
    llvm::LlvmBackend,
    lower::lower_program,
    parse::{Ast, Elem, parse},
    runtime,
    util::{Symbol, SymbolCons},
};

/// The root module path used for every program (`root::name`).
pub const ROOT: &str = "root";

#[derive(Default, Clone, Copy)]
pub struct Options {
    /// Print the generated LLVM IR to stdout.
    pub emit_ir: bool,
    /// Keep the intermediate object files (for debugging).
    pub keep_objects: bool,
}

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn scratch_dir() -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("irq-{}-{id}", std::process::id()))
}

/// Compile `source` into an executable at `output`, importing sibling `.irq`
/// files from `dir`.
pub fn compile_text(
    dir: &Path,
    source: &str,
    output: &Path,
    options: Options,
) -> Result<(), String> {
    let mut symbols = SymbolCons::new();
    let root: Symbol = symbols.mk(ROOT.to_string());
    let mut forms: Vec<Ast> = Vec::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    load_forms(dir, source, &mut symbols, &mut forms, &mut visited)?;
    // Must be decided before `symbols` moves into the backend.
    let uses_shim = uses_llvm_shim(&symbols, &forms);

    let lowered = lower_program(&mut symbols, &[root], &forms).map_err(|err| err.to_string())?;
    let mut backend = LlvmBackend::new(symbols, lowered.kinds);
    backend
        .mk_mod(vec![root], lowered.module)
        .map_err(|err| format!("backend rejected the module: {err:?}"))?;

    if options.emit_ir {
        println!("{}", backend.emit_ir().map_err(|err| err.to_string())?);
    }

    let scratch = scratch_dir();
    fs::create_dir_all(&scratch)
        .map_err(|err| format!("cannot create {}: {err}", scratch.display()))?;
    let program_object = scratch.join("program.o");
    backend
        .write_object(&program_object)
        .map_err(|err| err.to_string())?;
    let runtime_object = runtime::build_runtime(&scratch).map_err(|err| err.to_string())?;

    // A program that drives LLVM-C through the flat `irq_llvm_*` shim needs
    // the shim object and `-lLLVM` at link time; everything else stays free
    // of an LLVM dependency.
    let mut extra_objects = vec![runtime_object];
    let mut extra_flags = Vec::new();
    if uses_shim {
        extra_objects.push(runtime::build_llvm_shim(&scratch).map_err(|err| err.to_string())?);
        extra_flags.extend(runtime::llvm_link_flags().map_err(|err| err.to_string())?);
    }

    runtime::link_executable_with(&program_object, &extra_objects, &extra_flags, output)
        .map_err(|err| err.to_string())?;

    if options.keep_objects {
        eprintln!("irq: kept objects in {}", scratch.display());
    } else {
        let _ = fs::remove_dir_all(&scratch);
    }
    Ok(())
}

/// Compile a `.irq` file into an executable.
pub fn compile_file(source: &Path, output: &Path, options: Options) -> Result<(), String> {
    let text = fs::read_to_string(source)
        .map_err(|err| format!("cannot read {}: {err}", source.display()))?;
    let dir = source.parent().unwrap_or_else(|| Path::new("."));
    compile_text(dir, &text, output, options)
}

/// Parse `source` and recursively splice in imported files.
fn load_forms(
    dir: &Path,
    source: &str,
    symbols: &mut SymbolCons,
    forms: &mut Vec<Ast>,
    visited: &mut BTreeSet<String>,
) -> Result<(), String> {
    let parsed = parse(source, symbols)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|err| err.to_string())?;

    let mut imports = Vec::new();
    let mut body = Vec::new();
    for form in parsed {
        if let Some(name) = import_target(symbols, &form) {
            imports.push(name);
        } else {
            body.push(form);
        }
    }
    for name in imports {
        if !visited.insert(name.clone()) {
            continue;
        }
        let file = dir.join(format!("{name}.irq"));
        let text = fs::read_to_string(&file)
            .map_err(|err| format!("cannot read imported module {}: {err}", file.display()))?;
        load_forms(dir, &text, symbols, forms, visited)?;
    }
    forms.extend(body);
    Ok(())
}

/// `(import a:b)` -> `b` (flat module loading).
fn import_target(symbols: &SymbolCons, form: &Ast) -> Option<String> {
    let items = match &form.elem {
        Elem::List(items) | Elem::Bracket(items) => items,
        _ => return None,
    };
    let head = items.first()?.as_ident()?;
    if symbols.proj_cloned(head)? != "import" {
        return None;
    }
    let target = items.get(1)?.as_ident()?;
    let name = symbols.proj_cloned(target)?;
    Some(name.rsplit(':').next().unwrap_or(&name).to_string())
}

/// Does the program call the LLVM-C shim?  Drives whether the shim object and
/// `-lLLVM` are added to the link line.
fn uses_llvm_shim(symbols: &SymbolCons, forms: &[Ast]) -> bool {
    fn walk(symbols: &SymbolCons, form: &Ast) -> bool {
        match &form.elem {
            Elem::Ident(symbol) => symbols
                .proj_cloned(*symbol)
                .is_some_and(|name| name.starts_with("irq_llvm")),
            Elem::List(items) | Elem::Bracket(items) => {
                items.iter().any(|item| walk(symbols, item))
            }
            Elem::Lit(_) | Elem::Comment(..) => false,
        }
    }
    forms.iter().any(|form| walk(symbols, form))
}
