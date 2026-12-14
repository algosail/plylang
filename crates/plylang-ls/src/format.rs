//! Lossless, idempotent Ply v3 spaced-style formatter (`textDocument/formatting`).
//!
//! Enforces Ply v3 spacing conventions without discarding comments or intentional
//! line breaks:
//! - Non-empty `( ... )`, `[ ... ]`, `< ... >`, `{ ... }` have a single interior space on each side.
//! - Empty delimiters stay compact: `()`, `[]`, `<>`, `{}`.
//! - Glued forms stay glued: `Mod/name`, `Mod/Type`, `Mod/Ctor>>`, `.Mod/var`,
//!   `name>>`, `>>name`, `Ctor>>`, `a.`, `..s`, `.inc`, `.Maybe`, `{ ... } >>`.
//! - Commas have no leading space (except after `->` in an empty match arm: `Just -> ,`)
//!   and one trailing space when followed by another token on the same line.
//! - Indentation follows open delimiter nesting (`(`, `[`, `<`, `{`) and multi-line
//!   directive declarations (`.def`, `..def`, `.val`, `..val`, `.var`, `..var`, `.run`,
//!   `.data`, `..data`, `.newtype`, `..newtype`, `..opaque`, `.alias`, `..alias`,
//!   `.class`, `..class`, `.impl`, `.foreign`, `..foreign`, `.test`, `.example`, `.use`, `..use`).
//! - Returns `None` if lexing fails or delimiters are unbalanced so broken code is never mangled.

use plylang::lexer::tokenize;
use plylang::span::Span;
use plylang::token::{Token, TokenKind};
use plylang::{is_lower, is_upper};

#[derive(Clone, Copy, Debug)]
pub struct FormatOptions {
    pub tab_size: usize,
    pub insert_spaces: bool,
}

impl Default for FormatOptions {
    fn default() -> Self {
        Self {
            tab_size: 2,
            insert_spaces: true,
        }
    }
}

#[derive(Clone, Debug)]
enum Piece {
    Token {
        kind: TokenKind,
        text: String,
        span: Span,
    },
    Comment {
        text: String,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DirKind {
    Body,
    Decl,
}

fn classify_top_directive(name: &str) -> Option<DirKind> {
    match name {
        "def" | "val" | "var" | "run" | "test" | "example" => Some(DirKind::Body),
        "use" | "data" | "newtype" | "alias" | "class" | "impl" | "foreign" | "language" => {
            Some(DirKind::Decl)
        }
        _ => None,
    }
}

fn classify_pub_directive(name: &str) -> Option<DirKind> {
    match name {
        "def" | "val" | "var" => Some(DirKind::Body),
        "use" | "data" | "newtype" | "opaque" | "alias" | "class" | "foreign" => {
            Some(DirKind::Decl)
        }
        _ => None,
    }
}

fn next_token_in_line(line: &[Piece], idx: usize) -> Option<&TokenKind> {
    line[idx + 1..].iter().find_map(|p| match p {
        Piece::Token { kind, .. } => Some(kind),
        Piece::Comment { .. } => None,
    })
}

/// Format `source` in Ply v3 spaced style. Returns `None` if the source has a
/// lexer error or unbalanced delimiters.
pub fn format_document(source: &str, options: FormatOptions) -> Option<String> {
    if source.trim().is_empty() {
        return Some(String::new());
    }
    let tokens = tokenize(source).ok()?;
    if !delimiters_balanced(&tokens) {
        return None;
    }

    let lines = collect_lines(source, &tokens);
    let indent_unit = if options.insert_spaces {
        " ".repeat(options.tab_size.max(1))
    } else {
        "\t".to_string()
    };

    let mut out = String::with_capacity(source.len() + 64);
    let mut delim_stack: Vec<char> = Vec::new();
    let mut dir_stack: Vec<DirKind> = Vec::new();
    let mut blank_run: usize = 0;
    let mut wrote_any = false;

    for line in &lines {
        if line.is_empty() {
            if wrote_any {
                blank_run += 1;
            }
            continue;
        }
        if blank_run > 0 {
            out.push('\n');
            blank_run = 0;
        }
        let depth = delim_stack.len() + dir_stack.len();
        let leading_close = count_leading_closers(line, dir_stack.len());
        let line_depth = depth.saturating_sub(leading_close);
        for _ in 0..line_depth {
            out.push_str(&indent_unit);
        }
        format_line(line, &mut out);
        out.push('\n');
        wrote_any = true;

        let mut idx = 0;
        while idx < line.len() {
            if let Piece::Token { kind, span, .. } = &line[idx] {
                if matches!(kind, TokenKind::RAngle)
                    && is_record_update_gt_in_line(line, idx, *span)
                {
                    idx += 2;
                    continue;
                }
                match kind {
                    TokenKind::LParen => delim_stack.push('('),
                    TokenKind::LBrack => delim_stack.push('['),
                    TokenKind::LAngle => delim_stack.push('<'),
                    TokenKind::LBrace => delim_stack.push('{'),
                    TokenKind::RParen
                    | TokenKind::RBrack
                    | TokenKind::RAngle
                    | TokenKind::RBrace => {
                        delim_stack.pop();
                    }
                    TokenKind::Semi => {
                        dir_stack.pop();
                    }
                    TokenKind::Tail(name) => {
                        if delim_stack.is_empty() && dir_stack.is_empty() {
                            if let Some(dir_kind) = classify_pub_directive(name) {
                                dir_stack.push(dir_kind);
                            }
                        }
                    }
                    TokenKind::Sym(name) => {
                        if delim_stack.is_empty() && dir_stack.is_empty() {
                            if let Some(dir_kind) = classify_top_directive(name) {
                                dir_stack.push(dir_kind);
                            }
                        } else if delim_stack.last() == Some(&'[')
                            || (delim_stack.is_empty() && dir_stack.last() == Some(&DirKind::Body))
                        {
                            let next = next_token_in_line(line, idx);
                            match name.as_str() {
                                "def" if matches!(next, Some(TokenKind::Ident(_))) => {
                                    dir_stack.push(DirKind::Body);
                                }
                                "data" | "newtype" | "alias"
                                    if matches!(next, Some(TokenKind::Ident(n)) if is_upper(n)) =>
                                {
                                    dir_stack.push(DirKind::Decl);
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
            idx += 1;
        }
    }

    Some(out)
}

fn is_record_update_gt_in_line(line: &[Piece], idx: usize, span: Span) -> bool {
    let prev_is_rbrace = line[..idx]
        .iter()
        .rev()
        .find(|p| matches!(p, Piece::Token { .. }))
        .is_some_and(|p| matches!(p, Piece::Token { kind: TokenKind::RBrace, .. }));
    prev_is_rbrace
        && matches!(
            line.get(idx + 1),
            Some(Piece::Token {
                kind: TokenKind::RAngle,
                span: nspan,
                ..
            }) if span.end == nspan.start
        )
}

fn delimiters_balanced(tokens: &[Token]) -> bool {
    let mut stack: Vec<char> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let token = &tokens[i];
        if matches!(token.kind, TokenKind::RAngle)
            && i > 0
            && matches!(tokens[i - 1].kind, TokenKind::RBrace)
            && tokens.get(i + 1).is_some_and(|next| {
                matches!(next.kind, TokenKind::RAngle) && token.span.end == next.span.start
            })
        {
            i += 2;
            continue;
        }
        match token.kind {
            TokenKind::LParen => stack.push('('),
            TokenKind::LBrack => stack.push('['),
            TokenKind::LAngle => stack.push('<'),
            TokenKind::LBrace => stack.push('{'),
            TokenKind::RParen => {
                if stack.pop() != Some('(') {
                    return false;
                }
            }
            TokenKind::RBrack => {
                if stack.pop() != Some('[') {
                    return false;
                }
            }
            TokenKind::RAngle => {
                if stack.pop() != Some('<') {
                    return false;
                }
            }
            TokenKind::RBrace => {
                if stack.pop() != Some('{') {
                    return false;
                }
            }
            _ => {}
        }
        i += 1;
    }
    stack.is_empty()
}

/// Partition `source` into lines of tokens and comments, preserving both `''`
/// doc comments and `'` line comments in exact source order.
fn collect_lines(source: &str, tokens: &[Token]) -> Vec<Vec<Piece>> {
    let mut all: Vec<(usize, Piece)> = Vec::with_capacity(tokens.len());
    let mut cursor: usize = 0;

    for token in tokens {
        if matches!(token.kind, TokenKind::Eof) {
            break;
        }
        let start = token.span.start as usize;
        let end = token.span.end as usize;
        if start > cursor {
            scan_comments(source, cursor, start, &mut all);
        }
        let raw = source[start..end].to_string();
        if matches!(token.kind, TokenKind::Doc(_)) {
            all.push((start, Piece::Comment { text: raw.trim_end().to_string() }));
        } else {
            all.push((
                start,
                Piece::Token {
                    kind: token.kind.clone(),
                    text: raw,
                    span: token.span,
                },
            ));
        }
        cursor = end;
    }
    if cursor < source.len() {
        scan_comments(source, cursor, source.len(), &mut all);
    }

    let line_starts = compute_line_starts(source);
    let mut lines: Vec<Vec<Piece>> = vec![Vec::new(); line_starts.len()];
    for (offset, piece) in all {
        let line_idx = line_index_of(&line_starts, offset);
        lines[line_idx].push(piece);
    }
    lines
}

/// Scan ordinary `'` (and trailing `''`) comments in the gap `from..to` between tokens.
fn scan_comments(source: &str, from: usize, to: usize, out: &mut Vec<(usize, Piece)>) {
    let bytes = source.as_bytes();
    let mut i = from;
    while i < to {
        if bytes[i] == b'\'' {
            let start = i;
            while i < to && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
            let text = source[start..i].trim_end().to_string();
            out.push((start, Piece::Comment { text }));
        } else {
            i += 1;
        }
    }
}

fn compute_line_starts(source: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (i, b) in source.bytes().enumerate() {
        if b == b'\n' && i + 1 < source.len() {
            starts.push(i + 1);
        }
    }
    starts
}

fn line_index_of(line_starts: &[usize], offset: usize) -> usize {
    match line_starts.binary_search(&offset) {
        Ok(idx) => idx,
        Err(idx) => idx.saturating_sub(1),
    }
}

fn count_leading_closers(line: &[Piece], mut open_dirs: usize) -> usize {
    let mut count = 0;
    let mut idx = 0;
    while idx < line.len() {
        match &line[idx] {
            Piece::Token {
                kind: TokenKind::RAngle,
                span,
                ..
            } if is_record_update_gt_in_line(line, idx, *span) => break,
            Piece::Token {
                kind:
                    TokenKind::RParen | TokenKind::RBrack | TokenKind::RAngle | TokenKind::RBrace,
                ..
            } => count += 1,
            Piece::Token {
                kind: TokenKind::Semi,
                ..
            } if open_dirs > 0 => {
                count += 1;
                open_dirs -= 1;
            }
            _ => break,
        }
        idx += 1;
    }
    count
}

fn format_line(line: &[Piece], out: &mut String) {
    for (i, piece) in line.iter().enumerate() {
        if i > 0 && needs_space(line, i - 1, i) {
            out.push(' ');
        }
        match piece {
            Piece::Token { text, .. } => out.push_str(text),
            Piece::Comment { text } => out.push_str(text),
        }
    }
}

fn needs_space(line: &[Piece], prev_idx: usize, curr_idx: usize) -> bool {
    let (prev, curr) = (&line[prev_idx], &line[curr_idx]);
    match (prev, curr) {
        (_, Piece::Comment { .. }) => true,
        (Piece::Comment { .. }, _) => true,
        (
            Piece::Token {
                kind: pk,
                span: pspan,
                ..
            },
            Piece::Token {
                kind: ck,
                span: cspan,
                ..
            },
        ) => {
            // Empty delimiters stay compact: `()`, `[]`, `<>`, `{}`.
            if matches!(
                (pk, ck),
                (TokenKind::LParen, TokenKind::RParen)
                    | (TokenKind::LBrack, TokenKind::RBrack)
                    | (TokenKind::LAngle, TokenKind::RAngle)
                    | (TokenKind::LBrace, TokenKind::RBrace)
            ) {
                return false;
            }
            // Keep `>>` glued after `}` for multi-field record update `{ ... } >>`.
            if matches!((pk, ck), (TokenKind::RAngle, TokenKind::RAngle))
                && pspan.end == cspan.start
                && is_record_update_gt_in_line(line, prev_idx, *pspan)
            {
                return false;
            }
            // No space before comma, except right after `->` (`Just -> ,`).
            if matches!(ck, TokenKind::Comma) {
                return matches!(pk, TokenKind::Arrow);
            }
            // Glued quantifier dot (`a.`).
            if matches!(ck, TokenKind::Dot)
                && matches!(pk, TokenKind::Ident(name) if is_lower(name))
                && pspan.end == cspan.start
            {
                return false;
            }
            // Glued module qualifier (`Alias/name`, `Alias/Type`, `Alias/Ctor>>`).
            if matches!(ck, TokenKind::Slash)
                && matches!(pk, TokenKind::Ident(name) if is_upper(name))
            {
                if matches!(
                    line.get(curr_idx + 1),
                    Some(Piece::Token {
                        kind: TokenKind::Ident(_) | TokenKind::Field(_),
                        ..
                    })
                ) {
                    return false;
                }
            }
            if matches!(pk, TokenKind::Slash)
                && matches!(ck, TokenKind::Ident(_) | TokenKind::Field(_))
            {
                if let Some(Piece::Token {
                    kind: TokenKind::Ident(name),
                    ..
                }) = prev_idx.checked_sub(1).and_then(|idx| line.get(idx))
                {
                    if is_upper(name) {
                        return false;
                    }
                }
            }
            // Everything else — including spaces inside non-empty `( ... )`, `[ ... ]`, `< ... >` — gets one space.
            true
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{format_document, FormatOptions};

    fn fmt(src: &str) -> String {
        format_document(src, FormatOptions::default()).expect("format succeeded")
    }

    #[test]
    fn enforces_ply_v3_spaced_style() {
        let input = "\
.use \"Data/Maybe\" Maybe fromMaybe .unwrap ;
..data Maybe a|Just a|Nothing;
..def fromJust ((Maybe a)--a)
Just->Just>>,
_->\"err\" throw
;
.test \"q\" <<\"a\" \"b\">> <\"a\" Just> justs;
";
        let got = fmt(input);
        let expected = "\
.use \"Data/Maybe\" Maybe fromMaybe .unwrap ;
..data Maybe a | Just a | Nothing ;
..def fromJust ( ( Maybe a ) -- a )
  Just -> Just>>,
  _ -> \"err\" throw
;
.test \"q\" < < \"a\" \"b\" > > < \"a\" Just > justs ;
";
        assert_eq!(got, expected);
        // Idempotent!
        assert_eq!(fmt(&got), got);

        let rec = ".def f ( User -- User )\n{\"Ada\" .name 42 .age} >>\n;\n";
        assert_eq!(
            fmt(rec),
            ".def f ( User -- User )\n  { \"Ada\" .name 42 .age } >>\n;\n"
        );
    }

    #[test]
    fn preserves_empty_delimiters_qualifiers_fields_and_comments() {
        let input = "\
'' Doc comment.
.foreign Gate ;
.def zero ( . -- Num ) ' inline
0
;
.def f ( (Array Num) -- (Array Num) ) [] traverse <> M/fromMaybe M / Sum>> name>> >>age .M/counter = ;
";
        let got = fmt(input);
        let expected = "\
'' Doc comment.
.foreign Gate ;
.def zero ( . -- Num ) ' inline
  0
;
.def f ( ( Array Num ) -- ( Array Num ) ) [] traverse <> M/fromMaybe M/Sum>> name>> >>age .M/counter = ;
";
        assert_eq!(got, expected);
        assert_eq!(fmt(&got), got);
    }

    #[test]
    fn indents_multiline_directives_and_nested_local_defs() {
        let input = "\
..data Box a
.done ( ..s -- ..s a )
.run Num
;

..opaque User
.id Str
.name Str
;

..class Eq a
'' Equality.
.eq ( a a -- Bool )
;

.impl Eq User
.eq [
drop drop true
]
;

.def outer ( Int -- Int )
.def helper ( Int -- Int ) dup ;
.def multi ( Int -- Int )
dup drop
;
dup drop
;
";
        let got = fmt(input);
        let expected = "\
..data Box a
  .done ( ..s -- ..s a )
  .run Num
;

..opaque User
  .id Str
  .name Str
;

..class Eq a
  '' Equality.
  .eq ( a a -- Bool )
;

.impl Eq User
  .eq [
    drop drop true
  ]
;

.def outer ( Int -- Int )
  .def helper ( Int -- Int ) dup ;
  .def multi ( Int -- Int )
    dup drop
  ;
  dup drop
;
";
        assert_eq!(got, expected);
        assert_eq!(fmt(&got), got);
    }

    #[test]
    fn returns_none_on_unbalanced_delimiters() {
        assert!(format_document(".def bad ( Num -- Num ) [ 1 add ;", FormatOptions::default()).is_none());
    }

    #[test]
    fn formats_real_module_idempotently_and_stays_parseable() {
        let source = concat!(
            "' Module comment\n",
            "'' Optional value.\n",
            "..data Maybe a|Just a|Nothing;\n",
            "\n",
            "..def fromJust ((Maybe a)--a)\n",
            "  (Just _)->Just>>,\n",
            "  _->\"fromJust :: value is Nothing\" throw\n",
            ";\n",
            "\n",
            ".def keepFirst (Int Int--Int)\n",
            "  ' drop second\n",
            "  .b:\n",
            "  .a:\n",
            "  a\n",
            ";\n",
            "\n",
            ".test \"fromJust\" <42> 42 Just fromJust;\n",
        );
        let formatted = fmt(source);
        assert_eq!(fmt(&formatted), formatted, "formatter must be idempotent");
        assert!(
            plylang::parse(&formatted, plylang::ParseMode::Source).is_ok(),
            "formatted output must parse cleanly:\n{formatted}"
        );
        assert!(formatted.contains("..data Maybe a | Just a | Nothing ;"));
        assert!(formatted.contains("  ( Just _ ) -> Just>>,"));
        assert!(formatted.contains("  ' drop second"));
        assert!(formatted.contains("  .b :"));
        assert!(formatted.contains(".test \"fromJust\" < 42 > 42 Just fromJust ;"));
    }
}
