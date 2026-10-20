use std::iter::Peekable;
use std::str::Chars;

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
        Self {
            start_pos: pos,
            end_pos: pos,
        }
    }
}

/// From Parse.ml `Token.t`
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum TokenKind {
    Ident(Symbol),
    Int(i64),
    Str(String),
    LParen,
    RParen,
    Comment(String),
    Quote,
}

/// From Parse.ml `type token = { kind : Token.t; span : span }`
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// From Parse.ml `Ast.t`
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Ast {
    pub span: Span,
    pub quoted: bool,
    pub elem: Elem,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Elem {
    Lit(Lit),
    Ident(Symbol),
    List(Vec<Ast>),
    Comment(CommentKind, String),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Lit {
    Int(i64),
    Str(String),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CommentKind {
    Normal,
    Doc,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseError {
    Lexer {
        span: Span,
        message: String,
    },
    UnexpectedToken {
        token: Token,
        message: String,
    },
    MissingToken {
        expected: TokenKind,
        span: Span,
        message: String,
    },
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
            ParseError::MissingToken {
                expected,
                span,
                message,
            } => write!(
                f,
                "{}:{} (@{}): {} (expected {:?})",
                span.start_pos.line, span.start_pos.col, span.start_pos.offset, message, expected
            ),
        }
    }
}

impl std::error::Error for ParseError {}

fn lexer_error<T>(span: Span, message: impl Into<String>) -> Result<T, ParseError> {
    Err(ParseError::Lexer {
        span,
        message: message.into(),
    })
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
        Self {
            chars: src.chars().peekable(),
            cons,
            offset: 0,
            line_no: 1,
            col_no: 1,
        }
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
                '"' => TokenKind::Str(self.rd_str()?),
                _ => self.rd_atom()?,
            };
            let end_pos = self.pos();
            return Ok(Some(Token {
                kind,
                span: Span { start_pos, end_pos },
            }));
        }
    }

    fn pos(&self) -> Pos {
        Pos {
            offset: self.offset,
            line: self.line_no,
            col: self.col_no,
        }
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
                        Span {
                            start_pos: start,
                            end_pos: self.pos(),
                        },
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
                    Span {
                        start_pos: start,
                        end_pos: self.pos(),
                    },
                    "unterminated string",
                );
            };

            match c {
                '"' => return Ok(buf),
                '\\' => {
                    let Some(escaped) = self.next_char() else {
                        return lexer_error(
                            Span {
                                start_pos: start,
                                end_pos: self.pos(),
                            },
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
            matches!(c, '(' | ')' | '"' | ';') || c.is_ascii_whitespace()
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
                let what = if starts_like_int(&buf) {
                    "integer literal"
                } else {
                    "identifier"
                };
                return lexer_error(
                    Span {
                        start_pos: start,
                        end_pos: self.pos(),
                    },
                    format!("quote inside {what}: {buf}'"),
                );
            }
            if is_delim(c) {
                break;
            }
            let _ = self.next_char();
            buf.push(c);
        }

        if is_int_lexeme(&buf) {
            match buf.parse::<i64>() {
                Ok(n) if (OCAML_INT_MIN..=OCAML_INT_MAX).contains(&n) => Ok(TokenKind::Int(n)),
                _ => lexer_error(
                    Span {
                        start_pos: start,
                        end_pos: self.pos(),
                    },
                    format!("integer literal out of range: {buf}"),
                ),
            }
        } else if starts_like_int(&buf) {
            lexer_error(
                Span {
                    start_pos: start,
                    end_pos: self.pos(),
                },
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
        Self {
            tokens: tokens.peekable(),
            done: false,
        }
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
            let span = Span {
                start_pos: token.span.start_pos,
                end_pos: elem.span.end_pos,
            };
            Ok(Some(Ast {
                span,
                quoted: true,
                elem: elem.elem,
            }))
        } else {
            self.elem()
        }
    }

    fn elem(&mut self) -> Result<Option<Ast>, ParseError> {
        let Some(token) = self.next_token()? else {
            return Ok(None);
        };

        let Token { kind, span } = token;
        let node = |span: Span, elem: Elem| Ast {
            span,
            quoted: false,
            elem,
        };

        match kind {
            TokenKind::Quote => Err(ParseError::UnexpectedToken {
                token: Token {
                    kind: TokenKind::Quote,
                    span,
                },
                message: "duplicated quotes".to_string(),
            }),
            TokenKind::Int(n) => Ok(Some(node(span, Elem::Lit(Lit::Int(n))))),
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
            TokenKind::LParen => {
                let mut items = Vec::new();
                loop {
                    if matches!(
                        self.tokens.peek(),
                        Some(Ok(token)) if matches!(token.kind, TokenKind::RParen)
                    ) {
                        let rparen = self.next_token()?.expect("peeked rparen");
                        let list_span = Span {
                            start_pos: span.start_pos,
                            end_pos: rparen.span.end_pos,
                        };
                        return Ok(Some(node(list_span, Elem::List(items))));
                    }

                    let Some(value) = self.top()? else {
                        let last = items
                            .last()
                            .map(|ast| ast.span.end_pos)
                            .unwrap_or(span.end_pos);
                        return Err(ParseError::MissingToken {
                            expected: TokenKind::RParen,
                            span: Span::point(last),
                            message: "expected rparen to end the list".to_string(),
                        });
                    };
                    items.push(value);
                }
            }
            TokenKind::RParen => Err(ParseError::UnexpectedToken {
                token: Token {
                    kind: TokenKind::RParen,
                    span,
                },
                message: "unexpected rparen".to_string(),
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
