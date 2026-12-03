use std::{iter::Peekable, str::Chars};

use crate::util::{Symbol, SymbolCons};

/// 1-based line/column，0-based character offset。
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Pos {
    pub offset: usize,
    pub line: usize,
    pub col: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Span {
    pub start_pos: Pos,
    pub end_pos: Pos,
}

impl Span {
    pub fn point(pos: Pos) -> Self {
        Self { start_pos: pos, end_pos: pos }
    }
}

/// From Parse.ml `Token.t`
///
/// `Float` carries an `f64`, so this type is `PartialEq` but not `Eq`/`Hash`.
///
/// `(`/`[` and `)`/`]` compare equal: the surface syntax treats the delimiter
/// styles as interchangeable.
#[derive(Clone, Debug)]
pub enum TokenKind {
    Ident(Symbol),
    Int(i64),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comment(String),
    Quote,
}

/// The surface spelling of a delimiter token, for diagnostics.  `(`/`[` and
/// `)`/`]` are the same list form, so the parser only ever needs the spelling
/// to tell the user which closer it expected.
fn delimiter_text(kind: &TokenKind) -> &'static str {
    match kind {
        TokenKind::LParen => "(",
        TokenKind::RParen => ")",
        TokenKind::LBracket => "[",
        TokenKind::RBracket => "]",
        _ => "delimiter",
    }
}

impl PartialEq for TokenKind {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (TokenKind::Ident(a), TokenKind::Ident(b)) => a == b,
            (TokenKind::Int(a), TokenKind::Int(b)) => a == b,
            (TokenKind::Float(a), TokenKind::Float(b)) => a == b,
            (TokenKind::Bool(a), TokenKind::Bool(b)) => a == b,
            (TokenKind::Char(a), TokenKind::Char(b)) => a == b,
            (TokenKind::Str(a), TokenKind::Str(b)) => a == b,
            (TokenKind::LParen | TokenKind::LBracket, TokenKind::LParen | TokenKind::LBracket) => {
                true
            }
            (TokenKind::RParen | TokenKind::RBracket, TokenKind::RParen | TokenKind::RBracket) => {
                true
            }
            (TokenKind::Comment(a), TokenKind::Comment(b)) => a == b,
            (TokenKind::Quote, TokenKind::Quote) => true,
            _ => false,
        }
    }
}

/// From Parse.ml `type token = { kind : Token.t; span : span }`
#[derive(Clone, PartialEq, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// From Parse.ml `Ast.t`
#[derive(Clone, PartialEq, Debug)]
pub struct Ast {
    pub span: Span,
    pub quoted: bool,
    pub elem: Elem,
}

#[derive(Clone, Debug)]
pub enum Elem {
    Lit(Lit),
    Ident(Symbol),
    /// A list. `(...)` and `[...]` are strictly equivalent and interchangeable:
    /// the delimiter style never disambiguates a form, so both parse into this
    /// single list element (only pairwise matching of the delimiters is kept).
    List(Vec<Ast>),
    Comment(CommentKind, String),
}

impl PartialEq for Elem {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Elem::Lit(a), Elem::Lit(b)) => a == b,
            (Elem::Ident(a), Elem::Ident(b)) => a == b,
            (Elem::List(a), Elem::List(b)) => a == b,
            (Elem::Comment(k1, s1), Elem::Comment(k2, s2)) => k1 == k2 && s1 == s2,
            _ => false,
        }
    }
}

impl Ast {
    /// Payload of a list, for either delimiter style.
    pub fn as_list(&self) -> Option<&[Ast]> {
        match &self.elem {
            Elem::List(items) => Some(items),
            _ => None,
        }
    }

    pub fn is_list(&self) -> bool {
        self.as_list().is_some()
    }

    pub fn as_ident(&self) -> Option<Symbol> {
        match &self.elem {
            Elem::Ident(sym) => Some(*sym),
            _ => None,
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum Lit {
    Int(i64),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CommentKind {
    Normal,
    Doc,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ParseError {
    Lexer { span: Span, message: String },
    UnexpectedToken { token: Token, message: String },
    MissingToken { expected: TokenKind, span: Span, message: String },
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ParseError::Lexer { span, message } => write!(
                f,
                "{}:{} (@{}): {}",
                span.start_pos.line, span.start_pos.col, span.start_pos.offset, message
            ),
            ParseError::UnexpectedToken { token, message } => write!(
                f,
                "{}:{} (@{}): {} ({:?})",
                token.span.start_pos.line,
                token.span.start_pos.col,
                token.span.start_pos.offset,
                message,
                token.kind
            ),
            ParseError::MissingToken { expected, span, message } => write!(
                f,
                "{}:{} (@{}): {} (expected {:?})",
                span.start_pos.line, span.start_pos.col, span.start_pos.offset, message, expected
            ),
        }
    }
}

impl std::error::Error for ParseError {}

fn lexer_error<T>(span: Span, message: impl Into<String>) -> Result<T, ParseError> {
    Err(ParseError::Lexer { span, message: message.into() })
}

// OCaml 64-bit int: -2^62 .. 2^62 - 1
const OCAML_INT_MIN: i64 = -(1i64 << 62);
const OCAML_INT_MAX: i64 = (1i64 << 62) - 1;

/// From Parse.ml `tokenize`.
pub fn tokenize<'src, 'cons>(
    src: &'src str,
    cons: &'cons mut SymbolCons,
) -> Tokenizer<'src, 'cons> {
    Tokenizer::new(src, cons)
}

pub struct Tokenizer<'src, 'cons> {
    chars: Peekable<Chars<'src>>,
    cons: &'cons mut SymbolCons,
    offset: usize,
    line_no: usize,
    col_no: usize,
}

impl<'src, 'cons> Tokenizer<'src, 'cons> {
    pub fn new(src: &'src str, cons: &'cons mut SymbolCons) -> Self {
        Self { chars: src.chars().peekable(), cons, offset: 0, line_no: 1, col_no: 1 }
    }

    fn scan_token(&mut self) -> Result<Option<Token>, ParseError> {
        loop {
            let Some(c) = self.peek_char() else {
                return Ok(None);
            };

            let start_pos = self.pos();
            let kind = match c {
                ';' => TokenKind::Comment(self.comment()?),
                c if c.is_ascii_whitespace() => {
                    let _ = self.next_char();
                    continue;
                }
                '\'' => {
                    let _ = self.next_char();
                    TokenKind::Quote
                }
                '(' => {
                    let _ = self.next_char();
                    TokenKind::LParen
                }
                ')' => {
                    let _ = self.next_char();
                    TokenKind::RParen
                }
                '[' => {
                    let _ = self.next_char();
                    TokenKind::LBracket
                }
                ']' => {
                    let _ = self.next_char();
                    TokenKind::RBracket
                }
                '"' => TokenKind::Str(self.rd_str()?),
                '#' => match self.peek_second() {
                    // `#;` s-expression comment: drop the following datum.
                    Some(';') => {
                        let _ = self.next_char();
                        let _ = self.next_char();
                        self.skip_sexp()?;
                        continue;
                    }
                    // `#| ... |#` nested block comment.
                    Some('|') => TokenKind::Comment(self.hash_block_comment()?),
                    // `#\a`, `#\newline`, `#\x0041`, ...
                    Some('\\') => TokenKind::Char(self.rd_char()?),
                    _ => self.rd_atom()?,
                },
                _ => self.rd_atom()?,
            };
            let end_pos = self.pos();
            return Ok(Some(Token { kind, span: Span { start_pos, end_pos } }));
        }
    }

    fn pos(&self) -> Pos {
        Pos { offset: self.offset, line: self.line_no, col: self.col_no }
    }

    fn next_char(&mut self) -> Option<char> {
        let c = self.chars.next()?;
        self.offset += 1;
        if c == '\n' {
            self.line_no += 1;
            self.col_no = 1;
        } else {
            self.col_no += 1;
        }
        Some(c)
    }

    fn peek_char(&mut self) -> Option<char> {
        self.chars.peek().copied()
    }

    /// The character after the currently peeked one, without consuming anything.
    fn peek_second(&mut self) -> Option<char> {
        let mut chars = self.chars.clone();
        let _ = chars.next();
        chars.next()
    }

    /// `#| ... |#`, nesting-aware, preserving the comment text.
    fn hash_block_comment(&mut self) -> Result<String, ParseError> {
        let start = self.pos();
        let mut buf = String::new();
        let _ = self.next_char(); // '#'
        let _ = self.next_char(); // '|'
        buf.push_str("#|");
        let mut depth = 1usize;

        while depth > 0 {
            let Some(c) = self.next_char() else {
                return lexer_error(
                    Span { start_pos: start, end_pos: self.pos() },
                    "unterminated block comment",
                );
            };
            buf.push(c);
            match (c, self.peek_char()) {
                ('|', Some('#')) => {
                    buf.push(self.next_char().expect("peeked '#'"));
                    depth -= 1;
                }
                ('#', Some('|')) => {
                    buf.push(self.next_char().expect("peeked '|'"));
                    depth += 1;
                }
                _ => {}
            }
        }
        Ok(buf)
    }

    /// Skip exactly one s-expression, used by `#;` comments.
    fn skip_sexp(&mut self) -> Result<(), ParseError> {
        loop {
            match self.peek_char() {
                Some(c) if c.is_ascii_whitespace() => {
                    let _ = self.next_char();
                }
                Some(';') => {
                    let _ = self.comment()?;
                }
                Some('#') if self.peek_second() == Some('|') => {
                    let _ = self.hash_block_comment()?;
                }
                _ => break,
            }
        }

        let start = self.pos();
        let Some(c) = self.peek_char() else {
            return lexer_error(
                Span { start_pos: start, end_pos: self.pos() },
                "`#;` at end of input",
            );
        };

        match c {
            '(' | '[' => {
                let mut depth = 0usize;
                loop {
                    let Some(c) = self.next_char() else {
                        return lexer_error(
                            Span { start_pos: start, end_pos: self.pos() },
                            "unterminated s-expression comment",
                        );
                    };
                    match c {
                        '(' | '[' => depth += 1,
                        ')' | ']' => {
                            depth -= 1;
                            if depth == 0 {
                                return Ok(());
                            }
                        }
                        '"' => {
                            let _ = self.rd_str()?;
                        }
                        ';' => {
                            let _ = self.comment()?;
                        }
                        '#' => match self.peek_char() {
                            Some('|') => {
                                let _ = self.hash_block_comment()?;
                            }
                            Some('\\') => {
                                let _ = self.rd_char()?;
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                }
            }
            '\'' => {
                let _ = self.next_char();
                self.skip_sexp()
            }
            '"' => {
                let _ = self.rd_str()?;
                Ok(())
            }
            '#' => {
                let _ = self.rd_atom()?;
                Ok(())
            }
            _ => {
                let _ = self.rd_atom()?;
                Ok(())
            }
        }
    }

    /// `#\a`, `#\newline`, `#\space`, `#\x0041`, ...
    fn rd_char(&mut self) -> Result<char, ParseError> {
        let start = self.pos();
        let _ = self.next_char(); // '#'
        let _ = self.next_char(); // '\\'
        let Some(first) = self.next_char() else {
            return lexer_error(
                Span { start_pos: start, end_pos: self.pos() },
                "unterminated character literal",
            );
        };

        if !first.is_alphabetic() {
            return Ok(first);
        }

        let mut name = String::new();
        name.push(first);
        while let Some(c) = self.peek_char() {
            if c.is_alphanumeric() || c == '-' || c == '_' {
                name.push(self.next_char().expect("peeked name char"));
            } else {
                break;
            }
        }

        match name.as_str() {
            "newline" => Ok('\n'),
            "space" => Ok(' '),
            "tab" => Ok('\t'),
            "null" => Ok('\0'),
            "return" => Ok('\r'),
            _ => {
                if let Some(hex) = name.strip_prefix('x') {
                    u32::from_str_radix(hex, 16).ok().and_then(char::from_u32).ok_or_else(|| {
                        ParseError::Lexer {
                            span: Span { start_pos: start, end_pos: self.pos() },
                            message: format!("invalid character code: #{name}"),
                        }
                    })
                } else if name.chars().count() == 1 {
                    Ok(name.chars().next().expect("one char"))
                } else {
                    lexer_error(
                        Span { start_pos: start, end_pos: self.pos() },
                        format!("unknown character name: #{name}"),
                    )
                }
            }
        }
    }

    fn comment(&mut self) -> Result<String, ParseError> {
        let start = self.pos();
        let mut buf = String::new();
        let mut line = false;
        let mut lv = 0usize;

        let _ = self.next_char(); // ';'
        buf.push(';');

        if self.peek_char() == Some('(') {
            lv = 1;
        } else {
            line = true;
        }

        loop {
            if !(lv > 0 || line) {
                break;
            }

            let Some(c) = self.next_char() else {
                if lv > 0 {
                    return lexer_error(
                        Span { start_pos: start, end_pos: self.pos() },
                        "unterminated block comment",
                    );
                }
                break;
            };

            if line {
                buf.push(c);
                if c == '\n' {
                    line = false;
                }
            } else if c == ';' {
                buf.push(c);
                match self.peek_char() {
                    Some('(') => {
                        buf.push(self.next_char().expect("peeked '('"));
                        lv += 1;
                    }
                    Some(')') => {
                        buf.push(self.next_char().expect("peeked ')'"));
                        lv -= 1;
                    }
                    _ => line = true,
                }
            } else {
                buf.push(c);
            }
        }

        // 不 strip：保留开头和结尾的注释终止符，嵌套内容原样保留。
        Ok(buf)
    }

    fn rd_str(&mut self) -> Result<String, ParseError> {
        let start = self.pos();
        let _ = self.next_char(); // opening quote

        let mut buf = String::new();
        loop {
            let Some(c) = self.next_char() else {
                return lexer_error(
                    Span { start_pos: start, end_pos: self.pos() },
                    "unterminated string",
                );
            };

            match c {
                '"' => return Ok(buf),
                '\\' => {
                    let Some(escaped) = self.next_char() else {
                        return lexer_error(
                            Span { start_pos: start, end_pos: self.pos() },
                            "unterminated escape",
                        );
                    };
                    match escaped {
                        'n' => buf.push('\n'),
                        't' => buf.push('\t'),
                        'r' => buf.push('\r'),
                        '"' => buf.push('"'),
                        '\\' => buf.push('\\'),
                        other => buf.push(other),
                    }
                }
                other => buf.push(other),
            }
        }
    }

    fn rd_atom(&mut self) -> Result<TokenKind, ParseError> {
        fn is_delim(c: char) -> bool {
            matches!(c, '(' | ')' | '[' | ']' | '"' | ';') || c.is_ascii_whitespace()
        }

        fn is_int_lexeme(s: &str) -> bool {
            let mut chars = s.chars().peekable();
            if matches!(chars.peek().copied(), Some('-' | '+')) {
                let _ = chars.next();
            }
            let mut any = false;
            for c in chars {
                if !c.is_ascii_digit() {
                    return false;
                }
                any = true;
            }
            any
        }

        fn is_float_lexeme(s: &str) -> bool {
            if !(s.contains('.') || s.contains('e') || s.contains('E')) {
                return false;
            }
            if s.starts_with("#x") || s.starts_with("#b") || s.starts_with("#o") {
                return false;
            }
            let mut has_digit = false;
            for c in s.chars() {
                if c.is_ascii_digit() {
                    has_digit = true;
                } else if !matches!(c, '.' | 'e' | 'E' | '+' | '-') {
                    return false;
                }
            }
            has_digit && s.parse::<f64>().is_ok()
        }

        fn is_radix_int_lexeme(s: &str) -> bool {
            let (prefix, rest) = match s.get(..2) {
                Some("#x") => (16, &s[2..]),
                Some("#b") => (2, &s[2..]),
                Some("#o") => (8, &s[2..]),
                _ => return false,
            };
            !rest.is_empty() && rest.chars().all(|c| c.to_digit(prefix).is_some())
        }

        fn starts_like_int(s: &str) -> bool {
            let mut chars = s.chars();
            match chars.next() {
                Some(c) if c.is_ascii_digit() => true,
                Some('-' | '+') => chars.next().is_some_and(|c| c.is_ascii_digit()),
                _ => false,
            }
        }

        let start = self.pos();
        let mut buf = String::new();
        while let Some(c) = self.peek_char() {
            if c == '\'' {
                let _ = self.next_char();
                let what = if starts_like_int(&buf) { "integer literal" } else { "identifier" };
                return lexer_error(
                    Span { start_pos: start, end_pos: self.pos() },
                    format!("quote inside {what}: {buf}'"),
                );
            }
            if is_delim(c) {
                break;
            }
            let _ = self.next_char();
            buf.push(c);
        }

        if buf == "#t" {
            Ok(TokenKind::Bool(true))
        } else if buf == "#f" {
            Ok(TokenKind::Bool(false))
        } else if is_radix_int_lexeme(&buf) {
            let (radix, digits) = match buf.get(..2) {
                Some("#x") => (16, &buf[2..]),
                Some("#b") => (2, &buf[2..]),
                Some("#o") => (8, &buf[2..]),
                _ => unreachable!("checked radix prefix"),
            };
            match i64::from_str_radix(digits, radix) {
                Ok(n) => Ok(TokenKind::Int(n)),
                Err(_) => lexer_error(
                    Span { start_pos: start, end_pos: self.pos() },
                    format!("integer literal out of range: {buf}"),
                ),
            }
        } else if is_float_lexeme(&buf) {
            match buf.parse::<f64>() {
                Ok(f) => Ok(TokenKind::Float(f)),
                Err(_) => lexer_error(
                    Span { start_pos: start, end_pos: self.pos() },
                    format!("invalid float literal: {buf}"),
                ),
            }
        } else if is_int_lexeme(&buf) {
            match buf.parse::<i64>() {
                Ok(n) if (OCAML_INT_MIN..=OCAML_INT_MAX).contains(&n) => Ok(TokenKind::Int(n)),
                _ => lexer_error(
                    Span { start_pos: start, end_pos: self.pos() },
                    format!("integer literal out of range: {buf}"),
                ),
            }
        } else if starts_like_int(&buf) {
            lexer_error(
                Span { start_pos: start, end_pos: self.pos() },
                format!("invalid integer literal: {buf}"),
            )
        } else {
            Ok(TokenKind::Ident(self.cons.mk(buf)))
        }
    }
}

impl<'src, 'cons> Iterator for Tokenizer<'src, 'cons> {
    type Item = Result<Token, ParseError>;

    fn next(&mut self) -> Option<Self::Item> {
        match self.scan_token() {
            Ok(Some(token)) => Some(Ok(token)),
            Ok(None) => None,
            Err(err) => Some(Err(err)),
        }
    }
}

/// From Parse.ml `parse`，返回逐 form 的 iterator。
pub fn parse<'src, 'cons>(
    src: &'src str,
    cons: &'cons mut SymbolCons,
) -> Parser<Tokenizer<'src, 'cons>> {
    Parser::new(tokenize(src, cons))
}

pub struct Parser<I: Iterator> {
    tokens: Peekable<I>,
    done: bool,
}

impl<I: Iterator> Parser<I> {
    pub fn new(tokens: I) -> Self {
        Self { tokens: tokens.peekable(), done: false }
    }
}

impl<I> Parser<I>
where
    I: Iterator<Item = Result<Token, ParseError>>,
{
    fn next_token(&mut self) -> Result<Option<Token>, ParseError> {
        self.tokens.next().transpose()
    }

    fn top(&mut self) -> Result<Option<Ast>, ParseError> {
        let is_quote = matches!(
            self.tokens.peek(),
            Some(Ok(token)) if matches!(token.kind, TokenKind::Quote)
        );

        if is_quote {
            let token = self.next_token()?.expect("peeked quote");
            let Some(elem) = self.elem()? else {
                return Err(ParseError::MissingToken {
                    expected: TokenKind::Quote,
                    span: Span::point(token.span.end_pos),
                    message: "quote at end of input".to_string(),
                });
            };
            let span = Span { start_pos: token.span.start_pos, end_pos: elem.span.end_pos };
            Ok(Some(Ast { span, quoted: true, elem: elem.elem }))
        } else {
            self.elem()
        }
    }

    fn elem(&mut self) -> Result<Option<Ast>, ParseError> {
        let Some(token) = self.next_token()? else {
            return Ok(None);
        };

        let Token { kind, span } = token;
        let node = |span: Span, elem: Elem| Ast { span, quoted: false, elem };

        match kind {
            TokenKind::Quote => Err(ParseError::UnexpectedToken {
                token: Token { kind: TokenKind::Quote, span },
                message: "duplicated quotes".to_string(),
            }),
            TokenKind::Int(n) => Ok(Some(node(span, Elem::Lit(Lit::Int(n))))),
            TokenKind::Float(f) => Ok(Some(node(span, Elem::Lit(Lit::Float(f))))),
            TokenKind::Bool(b) => Ok(Some(node(span, Elem::Lit(Lit::Bool(b))))),
            TokenKind::Char(c) => Ok(Some(node(span, Elem::Lit(Lit::Char(c))))),
            TokenKind::Str(s) => Ok(Some(node(span, Elem::Lit(Lit::Str(s))))),
            TokenKind::Ident(symbol) => Ok(Some(node(span, Elem::Ident(symbol)))),
            TokenKind::Comment(text) => {
                let kind = if text.starts_with(";(#") || text.starts_with(";#") {
                    CommentKind::Doc
                } else {
                    CommentKind::Normal
                };
                Ok(Some(node(span, Elem::Comment(kind, text))))
            }
            TokenKind::LParen | TokenKind::LBracket => {
                let open_bracket = matches!(kind, TokenKind::LBracket);
                let close = if open_bracket { TokenKind::RBracket } else { TokenKind::RParen };
                let mut items = Vec::new();
                loop {
                    if let Some(Ok(tok)) = self.tokens.peek() {
                        let is_close = match (&tok.kind, open_bracket) {
                            (TokenKind::RParen, false) | (TokenKind::RBracket, true) => true,
                            _ => false,
                        };
                        if is_close {
                            let closer = self.next_token()?.expect("peeked closer");
                            let list_span =
                                Span { start_pos: span.start_pos, end_pos: closer.span.end_pos };
                            // `(...)` and `[...]` are the same list form.
                            return Ok(Some(node(list_span, Elem::List(items))));
                        }
                        if matches!(tok.kind, TokenKind::RParen | TokenKind::RBracket) {
                            let token = self.next_token()?.expect("peeked closer");
                            return Err(ParseError::UnexpectedToken {
                                token,
                                message: format!(
                                    "mismatched delimiter: expected '{}'",
                                    delimiter_text(&close)
                                ),
                            });
                        }
                    }

                    let Some(value) = self.top()? else {
                        let last = items.last().map(|ast| ast.span.end_pos).unwrap_or(span.end_pos);
                        let message = format!(
                            "unclosed delimiter: expected '{}' to end the list",
                            delimiter_text(&close)
                        );
                        return Err(ParseError::MissingToken {
                            expected: close,
                            span: Span::point(last),
                            message,
                        });
                    };
                    items.push(value);
                }
            }
            TokenKind::RParen | TokenKind::RBracket => Err(ParseError::UnexpectedToken {
                token: Token { kind, span },
                message: "unexpected closing delimiter".to_string(),
            }),
        }
    }
}

impl<I> Iterator for Parser<I>
where
    I: Iterator<Item = Result<Token, ParseError>>,
{
    type Item = Result<Ast, ParseError>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }

        match self.top() {
            Ok(Some(ast)) => Some(Ok(ast)),
            Ok(None) => {
                self.done = true;
                None
            }
            Err(err) => {
                self.done = true;
                Some(Err(err))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::SymbolCons;

    fn parse_all(src: &str) -> Result<Vec<Ast>, ParseError> {
        let mut cons = SymbolCons::new();
        let mut parser = parse(src, &mut cons);
        let mut forms = Vec::new();
        for form in parser.by_ref() {
            forms.push(form?);
        }
        Ok(forms)
    }

    #[test]
    fn bracket_and_paren_delimiters_are_the_same_list_form() {
        let mut cons = SymbolCons::new();
        // The nested `[b (c)]` parses exactly like `(b (c))` would: both
        // delimiter styles produce the same `Elem::List` tree.
        let mut bracketed = parse("(a [b (c)])", &mut cons);
        let left = bracketed.next().unwrap().unwrap();
        let mut paren = parse("(a (b (c)))", &mut cons);
        let right = paren.next().unwrap().unwrap();
        assert_eq!(left, right);
        let Elem::List(items) = &left.elem else {
            panic!("expected a list");
        };
        assert!(items[1].is_list());
    }

    #[test]
    fn typed_literals_are_tokenized() {
        let forms = parse_all("#t #f 1.5 -0.25 #x1F #b101 #o17 #\\newline #\\x0041").unwrap();
        assert_eq!(forms[0].elem, Elem::Lit(Lit::Bool(true)));
        assert_eq!(forms[1].elem, Elem::Lit(Lit::Bool(false)));
        assert_eq!(forms[2].elem, Elem::Lit(Lit::Float(1.5)));
        assert_eq!(forms[3].elem, Elem::Lit(Lit::Float(-0.25)));
        assert_eq!(forms[4].elem, Elem::Lit(Lit::Int(31)));
        assert_eq!(forms[5].elem, Elem::Lit(Lit::Int(5)));
        assert_eq!(forms[6].elem, Elem::Lit(Lit::Int(15)));
        assert_eq!(forms[7].elem, Elem::Lit(Lit::Char('\n')));
        assert_eq!(forms[8].elem, Elem::Lit(Lit::Char('A')));
    }

    #[test]
    fn comments_are_handled_at_the_lexical_level() {
        let forms = parse_all("#; (dropped) 1 #| a #| nested |# b |# 2").unwrap();
        let literals: Vec<&Elem> =
            forms.iter().map(|ast| &ast.elem).filter(|elem| matches!(elem, Elem::Lit(_))).collect();
        assert_eq!(literals, vec![&Elem::Lit(Lit::Int(1)), &Elem::Lit(Lit::Int(2))]);
    }

    #[test]
    fn delimiter_styles_compare_equal() {
        let mut cons = SymbolCons::new();
        let mut paren = parse("(a b)", &mut cons);
        let left = paren.next().unwrap().unwrap();
        let mut bracket = parse("[a b]", &mut cons);
        let right = bracket.next().unwrap().unwrap();
        assert_eq!(left, right);
    }

    #[test]
    fn mismatched_delimiters_are_errors() {
        assert!(parse_all("(a]").is_err());
        assert!(parse_all("[a)").is_err());
    }

    #[test]
    fn mismatched_delimiters_name_the_expected_closer() {
        // The diagnostic spells the delimiter, never the Rust enum variant.
        let err = parse_all("[a)").unwrap_err();
        let text = format!("{err:?}");
        assert!(text.contains("mismatched delimiter: expected ']'"), "{text}");
        assert!(!text.contains("RBracket"), "{text}");
    }

    #[test]
    fn quote_marks_the_following_form() {
        let forms = parse_all("'(a b)").unwrap();
        assert!(forms[0].quoted);
    }
}
