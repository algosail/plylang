use crate::span::Span;

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    /// True when only whitespace separates this token from the start of the line.
    pub line_start: bool,
    pub col: u32,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    Ident(String),
    /// `.name` or `.Alias/name` symbol literal (directive, variable, method, field, alias).
    Sym(String),
    Int(String),
    Number(String),
    String(String),
    /// `..name`
    Tail(String),
    /// `name>>` reads a field or unpacks a constructor (`Sum>>`).
    Field(String),
    /// `>>name` replaces a field and returns a new value.
    FieldSet(String),
    /// Bare `..` inside parentheses or patterns.
    All,
    /// Standalone `.` (empty stack or trailing quantifier `a.`).
    Dot,
    /// `/` qualifies an alias member (`Alias/name`, `Alias/Type`).
    Slash,
    /// `;` terminates every directive declaration.
    Semi,
    /// `--`
    StackArrow,
    /// `->` separates a pattern from its body.
    Arrow,
    /// `=>` in a scheme, class, or instance header.
    FatArrow,
    /// `:` declares a local variable (`.x :`).
    Colon,
    /// `=` separates LHS/RHS in `.alias`/`.newtype`/`.def =` or updates a variable (`.x =`).
    Eq,
    /// `==` forwards an instance through a newtype (`.impl Eq Age == ;`).
    EqEq,
    /// `*` imports all exports in `.use "Mod" * ;`.
    Star,
    Pipe,
    Comma,
    LParen,
    RParen,
    /// `[` opens a quotation or match block.
    LBrack,
    /// `]` closes a quotation or match block.
    RBrack,
    /// `{` opens a record literal or multi-field update.
    LBrace,
    /// `}` closes a record literal or multi-field update.
    RBrace,
    /// `<` opens an array or test picture.
    LAngle,
    /// `>` closes an array or test picture.
    RAngle,
    True,
    False,
    /// The one value of type `Unit`. JavaScript emits `undefined`.
    Unit,
    /// A `''` doc comment line. One leading space is already stripped.
    Doc(String),
    Eof,
}

pub fn keyword(name: &str) -> Option<TokenKind> {
    Some(match name {
        "true" => TokenKind::True,
        "false" => TokenKind::False,
        "unit" => TokenKind::Unit,
        _ => return None,
    })
}
