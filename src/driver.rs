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
    env,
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

#[derive(Default, Clone)]
pub struct Options {
    /// Print the generated LLVM IR to stdout.
    pub emit_ir: bool,
    /// Keep the intermediate object files (for debugging).
    pub keep_objects: bool,
    /// `-M <prefix>=<dir>` module-root mappings (repeatable).
    pub module_paths: Vec<(String, PathBuf)>,
    /// `-I <dir>` flat include dirs (repeatable).
    pub include_dirs: Vec<PathBuf>,
}

/// The last segment of an import name, split on both separators an `(import ...)`
/// may use: `:` for a canonical path (`std:build`) and `/` for a source path
/// (`api/base`).
fn last_segment(name: &str) -> &str {
    name.rsplit([':', '/']).next().unwrap_or(name)
}

/// `std:foo/bar` -> `std/foo/bar` (canonical paths become source paths).
fn slash_path(name: &str) -> String {
    name.replace(':', "/")
}

/// Every candidate file for `(import name)` read from a file in `dir`, in
/// resolution order:
///
/// 1. registered `-M <prefix>=<dir>` mappings (canonical prefix imports),
/// 2. `IRQ_STD_DIR` / `<cwd>/std` / sibling `std/` fallbacks for `std:` imports,
/// 3. `-I` include dirs (and `IRQ_STD_DIR` as one of them),
/// 4. the importing file's directory — the legacy flat rule last, so every
///    existing flat import (`lex`, `../std/box`) resolves exactly as before.
///
/// A flat `std/box` is the `std:` import `std:box` written with a slash, so the
/// same `-M std=<dir>` / `IRQ_STD_DIR` / sibling-`std/` paths resolve it: an
/// external repository never needs a relative path into this one.
fn import_candidates(dir: &Path, name: &str, options: &Options) -> Vec<PathBuf> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut push = |candidates: &mut Vec<PathBuf>, path: PathBuf| {
        if seen.insert(path.to_string_lossy().into_owned()) {
            candidates.push(path);
        }
    };

    let std_dir = env::var("IRQ_STD_DIR").ok().map(PathBuf::from);
    let has_prefix = name.contains(':');
    let prefix = name.split(':').next().unwrap_or(name);
    let rest = name.split(':').skip(1).collect::<Vec<_>>().join("/");
    let last = last_segment(name);
    let full = slash_path(name);

    if has_prefix {
        // 1. registered prefix mappings: `-M std=<dir>` resolves `std:build`
        //    to `<dir>/build.irq` (and `std:a:b` to `<dir>/a/b.irq`).
        for (p, mdir) in &options.module_paths {
            if p == prefix {
                push(&mut candidates, mdir.join(format!("{rest}.irq")));
                push(&mut candidates, mdir.join(format!("{last}.irq")));
            }
        }
        // 2. `std:` fallbacks: the env var first, then `<cwd>/std` and the
        //    `std/` directory next to (or above) the importing file.
        if prefix == "std" {
            if let Some(sd) = &std_dir {
                push(&mut candidates, sd.join(format!("{rest}.irq")));
                push(&mut candidates, sd.join(format!("{last}.irq")));
            }
            if let Ok(cwd) = env::current_dir() {
                push(&mut candidates, cwd.join("std").join(format!("{rest}.irq")));
            }
            push(&mut candidates, dir.join("std").join(format!("{rest}.irq")));
            push(&mut candidates, dir.join("../std").join(format!("{rest}.irq")));
        }
    }

    if !has_prefix {
        // Flat imports keep the legacy rule first: the importing directory.
        push(&mut candidates, dir.join(format!("{name}.irq")));
        // `std/box` is a `std:` import written with a slash, so the same
        // `-M std=<dir>` / `IRQ_STD_DIR` / sibling-`std/` fallbacks apply: an
        // external repo writes `(import std/box)` instead of a relative path
        // into `irinquia-boot/std/`.
        if let Some(rest) = name.strip_prefix("std/") {
            for (p, mdir) in &options.module_paths {
                if p == "std" {
                    push(&mut candidates, mdir.join(format!("{rest}.irq")));
                }
            }
            if let Some(sd) = &std_dir {
                push(&mut candidates, sd.join(format!("{rest}.irq")));
            }
            if let Ok(cwd) = env::current_dir() {
                push(&mut candidates, cwd.join("std").join(format!("{rest}.irq")));
            }
            push(&mut candidates, dir.join("std").join(format!("{rest}.irq")));
            push(&mut candidates, dir.join("../std").join(format!("{rest}.irq")));
            for idir in &options.include_dirs {
                push(&mut candidates, idir.join(format!("{rest}.irq")));
            }
        }
    } else {
        // 3. include dirs.
        for idir in &options.include_dirs {
            push(&mut candidates, idir.join(format!("{full}.irq")));
            push(&mut candidates, idir.join(format!("{last}.irq")));
        }
        // 4. the importing file's directory (full path, then legacy flat).
        push(&mut candidates, dir.join(format!("{full}.irq")));
        push(&mut candidates, dir.join(format!("{last}.irq")));
    }

    if !has_prefix {
        for idir in &options.include_dirs {
            push(&mut candidates, idir.join(format!("{name}.irq")));
        }
        if let Some(sd) = &std_dir {
            push(&mut candidates, sd.join(format!("{name}.irq")));
        }
    } else if let Some(sd) = &std_dir {
        // `IRQ_STD_DIR` also works as a plain include dir.
        push(&mut candidates, sd.join(format!("{full}.irq")));
        push(&mut candidates, sd.join(format!("{last}.irq")));
    }

    candidates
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
    compile_text_with_self(dir, None, source, output, options)
}

fn compile_text_with_self(
    dir: &Path,
    self_path: Option<&Path>,
    source: &str,
    output: &Path,
    options: Options,
) -> Result<(), String> {
    let mut symbols = SymbolCons::new();
    let root: Symbol = symbols.mk(ROOT.to_string());
    let mut forms: Vec<Ast> = Vec::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    // The entry file itself is never re-imported, even if some `(import ...)`
    // resolves back to it (e.g. `build.irq` importing `std:build`).
    if let Some(self_path) = self_path {
        visited.insert(self_path.to_string_lossy().into_owned());
    }
    load_forms(dir, source, &options, &mut symbols, &mut forms, &mut visited)?;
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
    // `IRQ_RUNTIME_O` reuses a prebuilt `irq_runtime.o` (the self-hosted
    // driver reads the same variable), saving a rebuild per compilation.
    let runtime_object = match std::env::var("IRQ_RUNTIME_O") {
        Ok(path) if !path.trim().is_empty() => PathBuf::from(path),
        _ => runtime::build_runtime(&scratch).map_err(|err| err.to_string())?,
    };

    // A program that drives LLVM-C through the flat `irq_llvm_*` shim needs
    // the shim object and `-lLLVM` at link time; everything else stays free
    // of an LLVM dependency.
    let mut extra_objects = vec![runtime_object];
    let mut extra_flags = Vec::new();
    if uses_shim {
        extra_objects.push(runtime::build_llvm_shim(&scratch).map_err(|err| err.to_string())?);
        extra_flags.extend(runtime::llvm_link_flags().map_err(|err| err.to_string())?);
    }

    // `IRQ_LD_EXTRA` (the self-hosted driver's variable) splices extra
    // objects and linker flags into the link.  It goes through `sh -c` so
    // `$(llvm-config ...)` substitutions still expand.
    let ld_extra = std::env::var("IRQ_LD_EXTRA").unwrap_or_default();
    if ld_extra.trim().is_empty() {
        runtime::link_executable_with(&program_object, &extra_objects, &extra_flags, output)
            .map_err(|err| err.to_string())?;
    } else {
        let mut words = vec![program_object.display().to_string()];
        words.extend(extra_objects.iter().map(|object| object.display().to_string()));
        words.extend(extra_flags.iter().cloned());
        let command = format!(
            "{} -o {} {} {}",
            runtime::cc(),
            shell_quote(&output.display().to_string()),
            words.iter().map(|word| shell_quote(word)).collect::<Vec<_>>().join(" "),
            ld_extra,
        );
        let status = std::process::Command::new("sh")
            .arg("-c")
            .arg(&command)
            .status()
            .map_err(|err| format!("failed to run the link command: {err}"))?;
        if !status.success() {
            return Err(format!("link command failed: {command}"));
        }
    }

    if options.keep_objects {
        eprintln!("irq: kept objects in {}", scratch.display());
    } else {
        let _ = fs::remove_dir_all(&scratch);
    }
    Ok(())
}

/// Double-quote a word for `sh -c` (debug formatting escapes the usual
/// characters, which is exactly what the shell needs).
fn shell_quote(word: &str) -> String {
    format!("{word:?}")
}

/// Compile a `.irq` file into an executable.
pub fn compile_file(source: &Path, output: &Path, options: Options) -> Result<(), String> {
    let text = fs::read_to_string(source)
        .map_err(|err| format!("cannot read {}: {err}", source.display()))?;
    let dir = source.parent().unwrap_or_else(|| Path::new("."));
    compile_text_with_self(dir, Some(source), &text, output, options)
}

/// Parse `source` and recursively splice in imported files.
fn load_forms(
    dir: &Path,
    source: &str,
    options: &Options,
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
        let candidates = import_candidates(dir, &name, options);
        let mut loaded = false;
        let mut first_err = String::new();
        for file in &candidates {
            let key = file.to_string_lossy().into_owned();
            if visited.contains(&key) {
                loaded = true;
                break;
            }
            match fs::read_to_string(file) {
                Ok(text) => {
                    visited.insert(key);
                    load_forms(
                        file.parent().unwrap_or(dir),
                        &text,
                        options,
                        symbols,
                        forms,
                        visited,
                    )?;
                    loaded = true;
                    break;
                }
                Err(err) => {
                    if first_err.is_empty() {
                        first_err = format!("cannot read imported module {}: {err}", file.display());
                    }
                }
            }
        }
        if !loaded {
            return Err(if first_err.is_empty() {
                format!("cannot resolve imported module {name}")
            } else {
                first_err
            });
        }
    }
    forms.extend(body);
    Ok(())
}

/// `(import a:b:c)` -> `a:b:c` (the full canonical name; resolution happens in
/// `import_candidates`).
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
    symbols.proj_cloned(target)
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
