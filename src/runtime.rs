//! Native artefacts: the embedded C runtime, object emission and linking.
//!
//! The bootstrap keeps the runtime as one embedded C file so a built `irq`
//! binary is self-contained: it writes the runtime next to the emitted object,
//! compiles it with the system C compiler, and links both into an executable.
//! This is deliberately disposable scaffolding for the self-hosted compiler.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

/// The C runtime linked into every produced executable.
pub const RUNTIME_C: &str = include_str!("../runtime/irq_runtime.c");

/// The flat LLVM-C shim the self-hosted compiler drives via `extern`.
pub const LLVM_SHIM_C: &str = include_str!("../runtime/irq_llvm.c");

#[derive(Debug)]
pub struct NativeError(pub String);

impl std::fmt::Display for NativeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::error::Error for NativeError {}

pub type NativeResult<T> = Result<T, NativeError>;

fn fail(message: impl Into<String>) -> NativeError {
    NativeError(message.into())
}

/// The C compiler used to build the runtime and to link executables.
pub fn cc() -> String {
    std::env::var("IRQ_CC").unwrap_or_else(|_| "cc".to_string())
}

fn run(command: &mut Command) -> NativeResult<()> {
    let output = command
        .output()
        .map_err(|err| fail(format!("failed to run {:?}: {err}", command)))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(fail(format!(
            "{:?} failed with {}:\n{}",
            command, output.status, stderr
        )));
    }
    Ok(())
}

/// A prebuilt object inside `IRQ_RUNTIME_DIR`, when that variable names an
/// installed share directory (`$out/share/irq` of `packages.stage2`).  Both
/// artefacts are looked up there so a built `irq` works from any directory and
/// does not need a C compiler for them.
fn prebuilt(name: &str) -> Option<PathBuf> {
    let dir = std::env::var("IRQ_RUNTIME_DIR").ok()?;
    if dir.trim().is_empty() {
        return None;
    }
    let candidate = PathBuf::from(dir).join(name);
    candidate.is_file().then_some(candidate)
}

/// Write the embedded runtime next to `dir` and compile it into an object.
pub fn build_runtime(dir: &Path) -> NativeResult<PathBuf> {
    if let Some(object) = prebuilt("irq_runtime.o") {
        return Ok(object);
    }
    fs::create_dir_all(dir).map_err(|err| fail(format!("cannot create {dir:?}: {err}")))?;
    let source = dir.join("irq_runtime.c");
    let object = dir.join("irq_runtime.o");
    fs::write(&source, RUNTIME_C)
        .map_err(|err| fail(format!("cannot write {source:?}: {err}")))?;
    run(Command::new(cc())
        .arg("-c")
        .arg("-O2")
        .arg("-fno-strict-aliasing")
        .arg("-o")
        .arg(&object)
        .arg(&source))?;
    Ok(object)
}

/// Link the emitted program object with the runtime object.
pub fn link_executable(program: &Path, runtime: &Path, output: &Path) -> NativeResult<()> {
    link_executable_with(program, &[runtime.to_path_buf()], &[], output)
}

/// Link with extra objects and extra linker flags (used when the program
/// drives LLVM-C through the `irq_llvm_*` shim).
pub fn link_executable_with(
    program: &Path,
    extra_objects: &[PathBuf],
    extra_flags: &[String],
    output: &Path,
) -> NativeResult<()> {
    if let Some(parent) = output.parent() {
        fs::create_dir_all(parent)
            .map_err(|err| fail(format!("cannot create {parent:?}: {err}")))?;
    }
    let mut command = Command::new(cc());
    command.arg("-o").arg(output).arg(program);
    for object in extra_objects {
        command.arg(object);
    }
    for flag in extra_flags {
        command.arg(flag);
    }
    run(&mut command)?;
    Ok(())
}

/// Locate `llvm-config` (preferring the `llvm-sys` prefix the build used).
fn llvm_config() -> String {
    if let Ok(prefix) = std::env::var("LLVM_SYS_211_PREFIX") {
        let candidate = PathBuf::from(prefix).join("bin/llvm-config");
        if candidate.is_file() {
            return candidate.to_string_lossy().into_owned();
        }
    }
    "llvm-config".to_string()
}

/// Run `llvm-config` with `args` and return its whitespace-split output.
fn llvm_config_args(args: &[&str]) -> NativeResult<Vec<String>> {
    let program = llvm_config();
    let mut command = Command::new(&program);
    command.args(args);
    let output = command
        .output()
        .map_err(|err| fail(format!("failed to run {program}: {err}")))?;
    if !output.status.success() {
        return Err(fail(format!(
            "{program} {args:?} failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .map(str::to_string)
        .collect())
}

/// Compile the LLVM-C shim into an object next to `dir`.
///
/// The shim includes `<llvm-c/*.h>`, so it is compiled with the include path
/// from `llvm-config`.
pub fn build_llvm_shim(dir: &Path) -> NativeResult<PathBuf> {
    if let Some(object) = prebuilt("irq_llvm.o") {
        return Ok(object);
    }
    fs::create_dir_all(dir).map_err(|err| fail(format!("cannot create {dir:?}: {err}")))?;
    let source = dir.join("irq_llvm.c");
    let object = dir.join("irq_llvm.o");
    fs::write(&source, LLVM_SHIM_C)
        .map_err(|err| fail(format!("cannot write {source:?}: {err}")))?;
    let mut command = Command::new(cc());
    command.arg("-c").arg("-O2").arg("-fno-strict-aliasing");
    let include = llvm_config_args(&["--includedir"])?;
    if let Some(path) = include.first() {
        command.arg(format!("-I{path}"));
    }
    command.arg("-o").arg(&object).arg(&source);
    run(&mut command)?;
    Ok(object)
}

/// Link flags for a program that calls into LLVM-C (`-L... -lLLVM-...`, plus
/// an rpath so the produced binary finds `libLLVM` at run time).
pub fn llvm_link_flags() -> NativeResult<Vec<String>> {
    let mut flags = llvm_config_args(&["--ldflags", "--libs"])?;
    if let Ok(libdir) = llvm_config_args(&["--libdir"]).and_then(|v| {
        v.into_iter()
            .next()
            .ok_or_else(|| fail("llvm-config --libdir printed nothing"))
    }) {
        flags.push(format!("-Wl,-rpath,{libdir}"));
    }
    Ok(flags)
}
