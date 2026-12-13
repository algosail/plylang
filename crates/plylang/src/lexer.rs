use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;
use crate::token::{keyword, Token, TokenKind};

pub fn tokenize(source: &str) -> Result<Vec<Token>, Diagnostic> {
    let mut lexer = Lexer {
        source,
        index: 0,
        line_start_at: 0,
        at_line_start: true,
    };
    let mut tokens: Vec<Token> = Vec::new();
    loop {
        lexer.skip_ignored(&mut tokens);
        if lexer.eof() {
            tokens.push(lexer.make(TokenKind::Eof, lexer.index, lexer.index));
            break;
        }
        tokens.push(lexer.next_token()?);
    }
    Ok(tokens)
}

struct Lexer<'a> {
    source: &'a str,
    index: usize,
    line_start_at: usize,
    at_line_start: bool,
}

impl<'a> Lexer<'a> {
    fn eof(&self) -> bool {
        self.index >= self.source.len()
    }

    fn peek(&self) -> Option<char> {
        self.source[self.index..].chars().next()
    }

    fn peek_at(&self, offset: usize) -> Option<char> {
        let mut index = self.index;
        for _ in 0..offset {
            let ch = self.source[index..].chars().next()?;
            index += ch.len_utf8();
        }
        self.source[index..].chars().next()
    }

    fn bump(&mut self) -> char {
        let ch = self.peek().expect("bump at eof");
        self.index += ch.len_utf8();
        ch
    }

    fn only_indent_before(&self, start: usize) -> bool {
        self.source[self.line_start_at..start]
            .chars()
            .all(|ch| ch == ' ' || ch == '\t')
    }

    fn skip_ignored(&mut self, tokens: &mut Vec<Token>) {
        loop {
            match self.peek() {
                Some(' ' | '\t') => {
                    self.bump();
                }
                Some('\n' | '\r') => {
                    let start = self.index;
                    let ch = self.bump();
                    if ch == '\r' && self.peek() == Some('\n') {
                        self.bump();
                    }
                    let line_blank = self.source[self.line_start_at..start]
                        .chars()
                        .all(|c| c == ' ' || c == '\t');
                    if line_blank {
                        // A blank line detaches any pending `''` doc comment block.
                        while matches!(tokens.last().map(|t| &t.kind), Some(TokenKind::Doc(_))) {
                            tokens.pop();
                        }
                    }
                    self.line_start_at = self.index;
                    self.at_line_start = true;
                }
                Some('\'') if self.peek_at(1) == Some('\'') && self.only_indent_before(self.index) => {
                    break;
                }
                Some('\'') => {
                    self.bump();
                    while let Some(ch) = self.peek() {
                        if ch == '\n' || ch == '\r' {
                            break;
                        }
                        self.bump();
                    }
                }
                _ => break,
            }
        }
    }

    fn make(&mut self, kind: TokenKind, start: usize, end: usize) -> Token {
        let line_start = self.at_line_start;
        let col = start.saturating_sub(self.line_start_at) as u32;
        if !matches!(kind, TokenKind::Eof) {
            self.at_line_start = false;
        }
        Token {
            kind,
            span: Span::new(start, end),
            line_start,
            col,
        }
    }

    fn error(&self, start: usize, error: Error) -> Diagnostic {
        Diagnostic::new(
            Span::new(
                start,
                self.index
                    .max(start + 1)
                    .min(self.source.len().max(start + 1)),
            ),
            error,
        )
    }

    fn next_token(&mut self) -> Result<Token, Diagnostic> {
        let start = self.index;
        let ch = self.bump();
        let kind = match ch {
            '(' => TokenKind::LParen,
            ')' => TokenKind::RParen,
            '[' => TokenKind::LBrack,
            ']' => TokenKind::RBrack,
            '{' => TokenKind::LBrace,
            '}' => TokenKind::RBrace,
            ':' if self.peek() == Some(':') => {
                self.bump();
                TokenKind::ColonColon
            }
            ':' => TokenKind::Colon,
            '*' if self.peek() == Some('*') => {
                self.bump();
                TokenKind::StarStar
            }
            '*' => TokenKind::Star,
            ',' => TokenKind::Comma,
            '|' => TokenKind::Pipe,
            '=' if self.peek() == Some('>') => {
                self.bump();
                TokenKind::FatArrow
            }
            '=' if self.peek() == Some('=') => {
                self.bump();
                TokenKind::EqEq
            }
            '=' => TokenKind::Eq,
            '<' => TokenKind::LAngle,
            // `>>name` replaces a field. `>` and `>>` without a name stay angles.
            '>' if self.peek() == Some('>') && self.peek_at(1).is_some_and(is_ident_start) => {
                self.bump();
                let name_at = self.index;
                while self.peek().is_some_and(is_ident_continue) {
                    self.bump();
                }
                let name = self.source[name_at..self.index].to_string();
                return Ok(self.make(TokenKind::FieldSet(name), start, self.index));
            }
            '>' => TokenKind::RAngle,
            '@' => TokenKind::Export,
            '~' => TokenKind::Import,
            ';' => TokenKind::Data,
            '&' => TokenKind::Class,
            '#' => TokenKind::Instance,
            '?' if self.peek() == Some('?') => {
                self.bump();
                TokenKind::ExampleProbe
            }
            '?' => TokenKind::Probe,
            '\'' => return self.doc_line(start),
            '.' => return self.dot(start),
            '"' => return self.string(start),
            '-' => return self.dash(start),
            ch if ch.is_ascii_digit() => return self.number(start),
            ch if is_ident_start(ch) => {
                while self.peek().is_some_and(is_ident_continue) {
                    self.bump();
                }
                // `name>>` reads a field or unpacks a constructor (`Sum>>`).
                if self.peek() == Some('>') && self.peek_at(1) == Some('>') {
                    let text = self.source[start..self.index].to_string();
                    self.bump();
                    self.bump();
                    return Ok(self.make(TokenKind::Field(text), start, self.index));
                }
                let text = self.source[start..self.index].to_string();
                keyword(&text).unwrap_or(TokenKind::Ident(text))
            }
            _ => {
                return Err(self.error(start, Error::UnexpectedCharacter));
            }
        };
        Ok(self.make(kind, start, self.index))
    }

    /// `''` at the first non-space of a line. One leading space is stripped.
    fn doc_line(&mut self, start: usize) -> Result<Token, Diagnostic> {
        if self.peek() != Some('\'') {
            return Err(self.error(start, Error::UnexpectedCharacter));
        }
        self.bump();
        if self.peek() == Some(' ') {
            self.bump();
        }
        let mut text = String::new();
        while let Some(ch) = self.peek() {
            if ch == '\n' || ch == '\r' {
                break;
            }
            text.push(self.bump());
        }
        Ok(self.make(TokenKind::Doc(text), start, self.index))
    }

    fn string(&mut self, start: usize) -> Result<Token, Diagnostic> {
        let mut value = String::new();
        loop {
            let Some(ch) = self.peek() else {
                return Err(Diagnostic::new(
                    Span::new(start, self.index),
                    Error::UnterminatedString,
                ));
            };
            self.bump();
            match ch {
                '"' => break,
                '\\' => {
                    let Some(escaped) = self.peek() else {
                        return Err(Diagnostic::new(
                            Span::new(start, self.index),
                            Error::UnterminatedString,
                        ));
                    };
                    self.bump();
                    let mapped = match escaped {
                        '\\' => '\\',
                        '"' => '"',
                        'n' => '\n',
                        't' => '\t',
                        'r' => '\r',
                        _ => {
                            return Err(Diagnostic::new(
                                Span::new(self.index - escaped.len_utf8(), self.index),
                                Error::UnknownStringEscape,
                            ));
                        }
                    };
                    value.push(mapped);
                }
                other => value.push(other),
            }
        }
        Ok(self.make(TokenKind::String(value), start, self.index))
    }

    fn dot(&mut self, start: usize) -> Result<Token, Diagnostic> {
        if self.peek() == Some('.') {
            self.bump();
            if self.peek().is_some_and(is_ident_start) {
                let name_at = self.index;
                while self.peek().is_some_and(is_ident_continue) {
                    self.bump();
                }
                let name = self.source[name_at..self.index].to_string();
                if !name
                    .chars()
                    .next()
                    .is_some_and(|ch| ch.is_ascii_lowercase())
                {
                    return Err(Diagnostic::new(
                        Span::new(start, self.index),
                        Error::TypeVariableCase,
                    ));
                }
                return Ok(self.make(TokenKind::Tail(name), start, self.index));
            }
            return Ok(self.make(TokenKind::All, start, self.index));
        }
        if self.peek().is_some_and(is_ident_start) {
            let name_at = self.index;
            while self.peek().is_some_and(is_ident_continue) {
                self.bump();
            }
            let mut name = self.source[name_at..self.index].to_string();
            let upper = name
                .chars()
                .next()
                .is_some_and(|ch| ch.is_ascii_uppercase());
            if upper && self.peek() == Some(':') && self.peek_at(1).is_some_and(is_ident_start) {
                self.bump();
                name.push(':');
                let rest_at = self.index;
                while self.peek().is_some_and(is_ident_continue) {
                    self.bump();
                }
                name.push_str(&self.source[rest_at..self.index]);
            }
            return Ok(self.make(TokenKind::Sym(name), start, self.index));
        }
        Ok(self.make(TokenKind::Dot, start, self.index))
    }

    fn dash(&mut self, start: usize) -> Result<Token, Diagnostic> {
        if self.peek() == Some('-') {
            self.bump();
            return Ok(self.make(TokenKind::StackArrow, start, self.index));
        }
        if self.peek() == Some('>') {
            self.bump();
            return Ok(self.make(TokenKind::Arrow, start, self.index));
        }
        if self.peek().is_some_and(|ch| ch.is_ascii_digit()) {
            return self.number(start);
        }
        Ok(self.make(TokenKind::Type, start, self.index))
    }

    fn number(&mut self, start: usize) -> Result<Token, Diagnostic> {
        let signed = self.source[start..].starts_with('-');
        if signed {
            if self.peek() == Some('0') {
                if let Some(radix) = Radix::from_marker(self.peek_at(1)) {
                    self.bump();
                    self.bump();
                    return self.radix_number(start, radix);
                }
            }
        } else if self.source[start..].starts_with('0') {
            if let Some(radix) = Radix::from_marker(self.peek()) {
                self.bump();
                return self.radix_number(start, radix);
            }
        }
        self.separated_digits(start, |ch| ch.is_ascii_digit())?;
        let mut float = false;
        if self.peek() == Some('.') && self.peek_at(1).is_some_and(|ch| ch.is_ascii_digit()) {
            float = true;
            self.bump();
            self.separated_digits(start, |ch| ch.is_ascii_digit())?;
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            float = true;
            self.bump();
            if matches!(self.peek(), Some('+' | '-')) {
                self.bump();
            }
            if !self.peek().is_some_and(|ch| ch.is_ascii_digit()) {
                return Err(self.error(start, Error::ExpectedExponentDigits));
            }
            self.separated_digits(start, |ch| ch.is_ascii_digit())?;
        }
        self.finish_number(start, float)
    }

    /// `0b1010`, `0o10`, `0xFF`. The marker is already consumed.
    fn radix_number(&mut self, start: usize, radix: Radix) -> Result<Token, Diagnostic> {
        if !self.peek().is_some_and(|ch| radix.digit(ch)) {
            if self
                .peek()
                .is_some_and(|ch| ch.is_ascii_digit() || ch == '_')
            {
                self.bump();
            }
            return Err(self.error(start, Error::ExpectedRadixDigits(radix.label())));
        }
        self.separated_digits(start, |ch| radix.digit(ch))?;
        // `0b12` is one bad literal. `0xfg` is `0xf` and the name `g`.
        if self.peek().is_some_and(|ch| ch.is_ascii_digit()) {
            self.bump();
            return Err(self.error(start, Error::ExpectedRadixDigits(radix.label())));
        }
        self.finish_number(start, false)
    }

    fn separated_digits(
        &mut self,
        start: usize,
        accept: impl Fn(char) -> bool,
    ) -> Result<(), Diagnostic> {
        loop {
            if self.peek() == Some('_') && self.peek_at(1).is_some_and(&accept) {
                self.bump();
                continue;
            }
            if self.peek().is_some_and(&accept) {
                self.bump();
                continue;
            }
            if self.peek() == Some('_') {
                self.bump();
                return Err(self.error(start, Error::ExpectedSeparatorDigit));
            }
            break;
        }
        Ok(())
    }

    /// `1n` is Int. `1name` stays the number `1` and the name `name`.
    fn finish_number(&mut self, start: usize, float: bool) -> Result<Token, Diagnostic> {
        if !float && self.peek() == Some('n') && !self.peek_at(1).is_some_and(is_ident_continue) {
            let digits_end = self.index;
            self.bump();
            let lexeme = self.source[start..digits_end].to_string();
            return Ok(self.make(TokenKind::Int(lexeme), start, self.index));
        }
        let lexeme = self.source[start..self.index].to_string();
        Ok(self.make(TokenKind::Number(lexeme), start, self.index))
    }
}

#[derive(Clone, Copy)]
enum Radix {
    Binary,
    Octal,
    Hex,
}

impl Radix {
    fn from_marker(ch: Option<char>) -> Option<Self> {
        match ch {
            Some('b' | 'B') => Some(Self::Binary),
            Some('o' | 'O') => Some(Self::Octal),
            Some('x' | 'X') => Some(Self::Hex),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Binary => "binary",
            Self::Octal => "octal",
            Self::Hex => "hex",
        }
    }

    fn digit(self, ch: char) -> bool {
        match self {
            Self::Binary => ch == '0' || ch == '1',
            Self::Octal => matches!(ch, '0'..='7'),
            Self::Hex => ch.is_ascii_hexdigit(),
        }
    }
}

fn is_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

#[cfg(test)]
mod tests {
    use super::tokenize;

    fn spell(source: &str) -> Vec<String> {
        tokenize(source)
            .unwrap_or_else(|error| panic!("{}", error.message))
            .into_iter()
            .map(|token| format!("{:?}", token.kind))
            .filter(|kind| kind != "Eof")
            .collect()
    }

    #[test]
    fn comments_docs_and_symbols() {
        let kinds = spell("Int -- Int ' gone\n");
        assert_eq!(
            kinds,
            vec![
                "Ident(\"Int\")".to_string(),
                "StackArrow".to_string(),
                "Ident(\"Int\")".to_string(),
            ]
        );
        let quoted = &tokenize("\"keep ' this\"").unwrap()[0];
        assert_eq!(
            quoted.kind,
            crate::token::TokenKind::String("keep ' this".to_string())
        );
        assert_eq!(
            spell("'' Copy the top.\n' note\n.double\n"),
            vec![
                "Doc(\"Copy the top.\")".to_string(),
                "Sym(\"double\")".to_string(),
            ]
        );
        assert_eq!(
            spell("  '' The remainder.\n.rem\n"),
            vec![
                "Doc(\"The remainder.\")".to_string(),
                "Sym(\"rem\")".to_string(),
            ]
        );
        let mid = spell("eq '' gone\n");
        assert_eq!(mid, vec!["Ident(\"eq\")".to_string()]);
        // Blank line detaches preceding doc block.
        assert_eq!(
            spell("'' dropped\n\n.kept\n"),
            vec!["Sym(\"kept\")".to_string()]
        );
        // Empty doc line keeps the doc block attached.
        assert_eq!(
            spell("'' Line 1.\n''\n'' Line 2.\n.kept\n"),
            vec![
                "Doc(\"Line 1.\")".to_string(),
                "Doc(\"\")".to_string(),
                "Doc(\"Line 2.\")".to_string(),
                "Sym(\"kept\")".to_string(),
            ]
        );
        assert_eq!(
            spell(".inc .Maybe .Mod:counter :: : * ** ; == - & # ~ @ ?"),
            vec![
                "Sym(\"inc\")".to_string(),
                "Sym(\"Maybe\")".to_string(),
                "Sym(\"Mod:counter\")".to_string(),
                "ColonColon".to_string(),
                "Colon".to_string(),
                "Star".to_string(),
                "StarStar".to_string(),
                "Data".to_string(),
                "EqEq".to_string(),
                "Type".to_string(),
                "Class".to_string(),
                "Instance".to_string(),
                "Import".to_string(),
                "Export".to_string(),
                "Probe".to_string(),
            ]
        );
    }

    #[test]
    fn literals_and_tails() {
        let kinds = spell("-42 1.5 1e10 name>> (..s . ..)");
        assert!(kinds.iter().any(|kind| kind == "Number(\"-42\")"));
        assert!(kinds.iter().any(|kind| kind == "Number(\"1.5\")"));
        assert!(kinds.iter().any(|kind| kind == "Number(\"1e10\")"));
        assert_eq!(
            spell("(a.) 1n -1n 1name >>age"),
            vec![
                "LParen".to_string(),
                "Ident(\"a\")".to_string(),
                "Dot".to_string(),
                "RParen".to_string(),
                "Int(\"1\")".to_string(),
                "Int(\"-1\")".to_string(),
                "Number(\"1\")".to_string(),
                "Ident(\"name\")".to_string(),
                "FieldSet(\"age\")".to_string(),
            ]
        );
        assert!(kinds.iter().any(|kind| kind == "Tail(\"s\")"));
        assert!(kinds.iter().any(|kind| kind == "Field(\"name\")"));
        assert_eq!(
            spell(">>age name>> Sum>>"),
            vec![
                "FieldSet(\"age\")".to_string(),
                "Field(\"name\")".to_string(),
                "Field(\"Sum\")".to_string(),
            ]
        );
        for source in ["+city", "+ city", "+", "+1", "+=", "++"] {
            let error = tokenize(source).unwrap_err();
            assert_eq!(error.message, "unexpected character", "{source}");
        }
        assert_eq!(
            spell("{ 1 .a } >>"),
            vec![
                "LBrace".to_string(),
                "Number(\"1\")".to_string(),
                "Sym(\"a\")".to_string(),
                "RBrace".to_string(),
                "RAngle".to_string(),
                "RAngle".to_string(),
            ]
        );
        assert!(kinds.iter().any(|kind| kind == "Dot"));
        assert!(kinds.iter().any(|kind| kind == "All"));
        assert_eq!(
            spell("< < dup > > <= => >>age name>> eq = eqInt"),
            vec![
                "LAngle".to_string(),
                "LAngle".to_string(),
                "Ident(\"dup\")".to_string(),
                "RAngle".to_string(),
                "RAngle".to_string(),
                "LAngle".to_string(),
                "Eq".to_string(),
                "FatArrow".to_string(),
                "FieldSet(\"age\")".to_string(),
                "Field(\"name\")".to_string(),
                "Ident(\"eq\")".to_string(),
                "Eq".to_string(),
                "Ident(\"eqInt\")".to_string(),
            ]
        );
    }

    #[test]
    fn based_literals_and_separators() {
        assert_eq!(
            spell("0b1010 0B11 0o10 0O7 0xFF 0Xff -0x10 0b1010n -0o10n 0xFF_FFn 1_000 1_000n 1.5_0 1e1_2 0b1010name 0xfg 00 0n"),
            vec![
                "Number(\"0b1010\")".to_string(),
                "Number(\"0B11\")".to_string(),
                "Number(\"0o10\")".to_string(),
                "Number(\"0O7\")".to_string(),
                "Number(\"0xFF\")".to_string(),
                "Number(\"0Xff\")".to_string(),
                "Number(\"-0x10\")".to_string(),
                "Int(\"0b1010\")".to_string(),
                "Int(\"-0o10\")".to_string(),
                "Int(\"0xFF_FF\")".to_string(),
                "Number(\"1_000\")".to_string(),
                "Int(\"1_000\")".to_string(),
                "Number(\"1.5_0\")".to_string(),
                "Number(\"1e1_2\")".to_string(),
                "Number(\"0b1010\")".to_string(),
                "Ident(\"name\")".to_string(),
                "Number(\"0xf\")".to_string(),
                "Ident(\"g\")".to_string(),
                "Number(\"00\")".to_string(),
                "Int(\"0\")".to_string(),
            ]
        );
        for (source, message) in [
            ("0b", "expected binary digits"),
            ("0b2", "expected binary digits"),
            ("0b12", "expected binary digits"),
            ("0b_1", "expected binary digits"),
            ("0o8", "expected octal digits"),
            ("0x", "expected hex digits"),
            ("0xG", "expected hex digits"),
            ("1_", "numeric separator needs a digit"),
            ("1__0", "numeric separator needs a digit"),
            ("0b1_", "numeric separator needs a digit"),
            ("1e+_2", "expected exponent digits"),
        ] {
            let error = tokenize(source).unwrap_err();
            assert_eq!(error.message, message, "{source}");
        }
    }

    #[test]
    fn string_escapes_and_errors() {
        let token = &tokenize(r#""a\nb""#).unwrap()[0];
        assert_eq!(
            token.kind,
            crate::token::TokenKind::String("a\nb".to_string())
        );
        let error = tokenize("\"hi").unwrap_err();
        assert_eq!(error.message, "unterminated string");
        let error = tokenize(r#""\q""#).unwrap_err();
        assert_eq!(error.message, "unknown string escape");
        assert_eq!(
            spell("x y -> y"),
            vec![
                "Ident(\"x\")".to_string(),
                "Ident(\"y\")".to_string(),
                "Arrow".to_string(),
                "Ident(\"y\")".to_string(),
            ]
        );
        assert_eq!(
            spell(".Human ( Person ) -"),
            vec![
                "Sym(\"Human\")".to_string(),
                "LParen".to_string(),
                "Ident(\"Person\")".to_string(),
                "RParen".to_string(),
                "Type".to_string(),
            ]
        );
    }
}
