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
    /// `.name` or `.Alias:name` symbol literal (declaration name, variable, method, field, alias).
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
    /// `--`
    StackArrow,
    /// `->` separates a pattern from its body.
    Arrow,
    /// `=>` in a scheme, class, or instance header.
    FatArrow,
    /// `:` declares a variable or annotates a rename.
    Colon,
    /// `::` defines a word.
    ColonColon,
    /// `=` updates a variable.
    Eq,
    /// `==` declares a newtype or forwards an instance through a newtype.
    EqEq,
    /// `*` declares a foreign type.
    Star,
    /// `**` declares a foreign word.
    StarStar,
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
    /// `<` opens an array or check picture.
    LAngle,
    /// `>` closes an array or check picture.
    RAngle,
    /// `@` declares the module's export list.
    Export,
    /// `~` declares an import.
    Import,
    Language,
    /// `;` declares a data type.
    Data,
    /// `-` declares a type synonym.
    Type,
    /// `&` declares a type class.
    Class,
    /// `#` declares an instance.
    Instance,
    /// `?` declares a check.
    Probe,
    /// `??` declares a doc-example check shown in docs and editor hover.
    ExampleProbe,
    True,
    False,
    /// The one value of type `Unit`. JavaScript emits `undefined`.
    Unit,
    /// A `//` doc comment line. One leading space is already stripped.
    Doc(String),
    Eof,
}

pub fn keyword(name: &str) -> Option<TokenKind> {
    Some(match name {
        "language" => TokenKind::Language,
        "true" => TokenKind::True,
        "false" => TokenKind::False,
        "unit" => TokenKind::Unit,
        _ => return None,
    })
}
