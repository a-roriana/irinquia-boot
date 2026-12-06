/**
 * Tree-sitter grammar for Irinquia — "record the common things, don't chase
 * every extension".  Lexical coverage: `;` line comments, nested `#| ... |#`
 * block comments (nested up to three levels), `#;` datum comments, `(...)` and `[...]`
 * pairs, `'` quote, booleans, `#\c` characters, strings, integers/floats with
 * radix and width suffixes, `#:keyword` tags, identifiers/operators.
 *
 * Grammar coverage: the special forms the compiler and stdlib use in practice
 * (`module`, `import`, `export`, `define`, `define-type`, `define-sig`,
 * `define-alg`, `extern`, `with-alg`, `alg`, `call/alg`, `continue`, `let`,
 * `letrec`, `elim`, `if`, `when`, `cond`, `and`/`or`, `begin`, `lambda`/`fn`,
 * `->`, `doto`, `manual-proof`, `project`, `:`, `set!`, ...).  Heads are
 * literal tokens, so queries can treat them as keywords; a generic `list`
 * still accepts every other call.
 */
const NESTED_CHUNK = String.raw`[^|#]|\|[^#]|#[^|]`;
const BLOCK0 = String.raw`#\|(?:${NESTED_CHUNK})*\|#`;
const BLOCK1 = String.raw`#\|(?:${NESTED_CHUNK}|${BLOCK0})*\|#`;
const BLOCK2 = String.raw`#\|(?:${NESTED_CHUNK}|${BLOCK1})*\|#`;

module.exports = grammar({
  name: "irinquia",

  extras: ($) => [/\s/, $.line_comment, $.block_comment],

  word: ($) => $.identifier,

  rules: {
    source_file: ($) => repeat($._form),

    _form: ($) =>
      choice(
        $.list,
        $.bracket_list,
        $.special_form,
        $.quote,
        $.datum_comment,
        $.string,
        $.character,
        $.number,
        $.boolean,
        $.keyword,
        $.operator,
        $.special_head,
        $.identifier,
      ),

    list: ($) => seq("(", repeat($._form), ")"),
    bracket_list: ($) => seq("[", repeat($._form), "]"),
    // `;` line comments and `#| ... |#` block comments (three nesting levels;
    // a real reader would use a scanner, but the common case is covered).
    line_comment: ($) => token(seq(";", /[^\n]*/)),
    block_comment: ($) => token(choice(new RegExp(BLOCK2), new RegExp(BLOCK1), new RegExp(BLOCK0))),


    // `'datum`
    quote: ($) => seq("'", $._form),

    // `#;datum` — the next datum is commented out.
    datum_comment: ($) => seq("#;", $._form),

    special_form: ($) =>
      prec(1, seq("(", field("head", $.special_head), repeat($._form), ")")),

    special_head: ($) =>
      choice(
        "module",
        "import",
        "export",
        "define",
        "define-type",
        "define-sig",
        "define-alg",
        "extern",
        "with-alg",
        "with-alg*",
        "alg",
        "call/alg",
        "continue",
        "let",
        "letrec",
        "elim",
        "if",
        "when",
        "unless",
        "cond",
        "and",
        "or",
        "begin",
        "lambda",
        "fn",
        "->",
        "doto",
        "manual-proof",
        "project",
        ":",
        "set!",
        "continue",
        "match",
        "do",
        "else",
      ),

    string: ($) => token(seq('"', repeat(choice(/[^"\\]/, /\\./)), '"')),

    character: ($) => token(/#\\[A-Za-z0-9]+|#\\[^\s]/),

    boolean: ($) => token(choice("#t", "#f")),

    keyword: ($) => token(seq("#:", /[A-Za-z][A-Za-z0-9?!*+\-<>=&%$^\/]*/)),

    number: ($) =>
      token(
        choice(
          /-?#[xX][0-9A-Fa-f]+(?:u8|u16|u32|u64|i8|i16|i32|i64)?/,
          /-?#[bB][01]+(?:u8|u16|u32|u64|i8|i16|i32|i64)?/,
          /-?#[oO][0-7]+(?:u8|u16|u32|u64|i8|i16|i32|i64)?/,
          /-?0[xX][0-9A-Fa-f]+(?:u8|u16|u32|u64|i8|i16|i32|i64)?/,
          /-?0[bB][01]+(?:u8|u16|u32|u64|i8|i16|i32|i64)?/,
          /-?0[oO][0-7]+(?:u8|u16|u32|u64|i8|i16|i32|i64)?/,
          /-?\d+\.\d+(?:[eE][+-]?\d+)?(?:f32|f64)?/,
          /-?\d+[eE][+-]?\d+(?:f32|f64)?/,
          /-?\d+(?:u8|u16|u32|u64|i8|i16|i32|i64)?/,
        ),
      ),

    identifier: ($) =>
      token(
        choice(
          /[A-Za-z_][A-Za-z0-9_?!*+\-<>=&%$^\/:]*/,
          /[.&][A-Za-z0-9_?!*+\-<>=&%$^\/:]+/,
        ),
      ),

    operator: ($) =>
      token(
        choice(
          "|-v",
          "|-",
          "::=",
          "->",
          "<:",
          "...",
          "+",
          "-",
          "*",
          "/",
          "=",
          "<",
          ">",
          "|",
          "&",
          "%",
          "^",
          "$",
          "~",
          ".",
          "@",
          ":",
        ),
      ),
  },
});
