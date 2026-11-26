//! The temporary Rust bootstrap host for the self-hosted `irinquia` compiler.
//!
//! There is exactly one world: the native (LLVM) backend.  The pipeline is
//! `parse::parse` -> `lower::lower_program` -> `ir::IrMod` -> `llvm::LlvmBackend`
//! and the `irq` driver in `src/main.rs` turns that into an executable linked
//! against the small C runtime in `runtime/`.
//!
//! Read [`docs/boot.md`](../docs/boot.md) before touching this crate: the Rust
//! host intentionally hardcodes everything and will be retired once the
//! self-hosted compiler bootstraps.

pub mod driver;
pub mod ir;
pub mod lower;
pub mod llvm;
pub mod parse;
pub mod runtime;
pub mod util;

pub use parse::{
    Ast, CommentKind, Elem, Lit, ParseError, Parser, Pos, Span, Token, TokenKind, Tokenizer, parse,
    tokenize,
};
pub use util::{Cons, ConsVal, Symbol, SymbolCons};
