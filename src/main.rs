//! `irq`: the native bootstrap driver.
//!
//! ```text
//! irq <source.irq> [-o <output>] [-M <prefix>=<dir>] [-I <dir>]
//!     [--emit-llvm] [--keep-objects]
//! ```
//!
//! It reads the source (plus flat `(import name)` files), lowers it to IR,
//! emits an object file and links it against the embedded C runtime.
//! `-M std=<dir>` maps the canonical `std:...` import prefix to `<dir>`;
//! `IRQ_STD_DIR` does the same from the environment.

use std::{path::PathBuf, process::ExitCode};

use irinquia_boot::driver::{Options, compile_file};

fn usage() -> ExitCode {
    eprintln!(
        "usage: irq <source.irq> [-o <output>] [-M <prefix>=<dir>] [-I <dir>] \
         [--emit-llvm] [--keep-objects]"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let mut source: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut options = Options::default();

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                let _ = usage();
                return ExitCode::SUCCESS;
            }
            "--emit-llvm" => options.emit_ir = true,
            "--keep-objects" => options.keep_objects = true,
            // Building is the default here, so `--build` is accepted as a
            // no-op: one command line works for both drivers.
            "--build" => {}
            "-o" | "--output" => match args.next() {
                Some(path) => output = Some(PathBuf::from(path)),
                None => return usage(),
            },
            "-M" => match args.next() {
                Some(spec) => match spec.split_once('=') {
                    Some((prefix, dir)) if !prefix.is_empty() && !dir.is_empty() => {
                        options.module_paths.push((prefix.to_string(), PathBuf::from(dir)));
                    }
                    _ => {
                        eprintln!("irq: -M expects <prefix>=<dir>, got {spec}");
                        return usage();
                    }
                },
                None => return usage(),
            },
            "-I" => match args.next() {
                Some(dir) => options.include_dirs.push(PathBuf::from(dir)),
                None => return usage(),
            },
            other if other.starts_with('-') => {
                eprintln!("irq: unknown flag {other}");
                return usage();
            }
            other => {
                if source.is_some() {
                    eprintln!("irq: more than one source file given");
                    return usage();
                }
                source = Some(PathBuf::from(other));
            }
        }
    }

    let Some(source) = source else {
        return usage();
    };
    let output = output.unwrap_or_else(|| {
        source.with_extension("").with_extension("").to_path_buf().with_extension("bin")
    });

    match compile_file(&source, &output, options) {
        Ok(()) => {
            println!("irq: wrote {}", output.display());
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("irq: {err}");
            ExitCode::FAILURE
        }
    }
}
