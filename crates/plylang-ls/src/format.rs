//! Lossless, idempotent Ply v2 spaced-style formatter (`textDocument/formatting`).
//!
//! Enforces Ply v2 spacing conventions without discarding comments or intentional
//! line breaks:
//! - Non-empty `( ... )`, `[ ... ]`, `< ... >` have a single interior space on each side.
//! - Empty delimiters stay compact: `()`, `[]`, `<>`.
//! - Glued forms stay glued: `Mod:name`, `Mod:Type`, `Mod:Ctor>>`, `.Mod:var`,
//!   `name>>`, `>>name`, `Ctor>>`, `a.`, `..s`, `.inc`, `.Maybe`.
//! - Commas have no leading space (except after `->` in an empty match arm: `Just -> ,`)
//!   and one trailing space when followed by another token on the same line.
//! - Indentation follows open delimiter nesting (`(`, `[`, `<`).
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

/// Format `source` in Ply v2 spaced style. Returns `None` if the source has a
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
    let mut depth: usize = 0;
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
        let leading_close = count_leading_closers(line);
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
                    TokenKind::LParen
                    | TokenKind::LBrack
                    | TokenKind::LAngle
                    | TokenKind::LBrace => depth += 1,
                    TokenKind::RParen
                    | TokenKind::RBrack
                    | TokenKind::RAngle
                    | TokenKind::RBrace => {
                        depth = depth.saturating_sub(1);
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

fn count_leading_closers(line: &[Piece]) -> usize {
    let mut count = 0;
    for piece in line {
        match piece {
            Piece::Token {
                kind:
                    TokenKind::RParen | TokenKind::RBrack | TokenKind::RAngle | TokenKind::RBrace,
                ..
            } => count += 1,
            _ => break,
        }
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
            // Glued module qualifier (`Mod:name`, `Mod:Type`, `Mod:Ctor>>`).
            if matches!(ck, TokenKind::Colon)
                && matches!(pk, TokenKind::Ident(name) if is_upper(name))
                && pspan.end == cspan.start
            {
                if let Some(Piece::Token {
                    kind: TokenKind::Ident(_) | TokenKind::Field(_),
                    span: nspan,
                    ..
                }) = line.get(curr_idx + 1)
                {
                    if cspan.end == nspan.start {
                        return false;
                    }
                }
            }
            if matches!(pk, TokenKind::Colon)
                && matches!(ck, TokenKind::Ident(_) | TokenKind::Field(_))
                && pspan.end == cspan.start
            {
                if let Some(Piece::Token {
                    kind: TokenKind::Ident(name),
                    span: ppspan,
                    ..
                }) = prev_idx.checked_sub(1).and_then(|idx| line.get(idx))
                {
                    if is_upper(name) && ppspan.end == pspan.start {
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
    fn enforces_ply_v2_spaced_style() {
        let input = "(Maybe,Just,Nothing)@\n\"Data/Maybe\" (Maybe,fromMaybe .unwrap)~\n.Maybe (a. Just a|Nothing);\n.fromJust ((Maybe a)--a) [\nJust->Just>>,\n_->\"err\" throw\n]::\n\"q\" <<\"a\" \"b\">> [ <\"a\" Just> justs ]?\n";
        let got = fmt(input);
        let expected = "\
( Maybe, Just, Nothing ) @
\"Data/Maybe\" ( Maybe, fromMaybe .unwrap ) ~
.Maybe ( a. Just a | Nothing ) ;
.fromJust ( ( Maybe a ) -- a ) [
  Just -> Just>>,
  _ -> \"err\" throw
] ::
\"q\" < < \"a\" \"b\" > > [ < \"a\" Just > justs ] ?
";
        assert_eq!(got, expected);
        // Idempotent!
        assert_eq!(fmt(&got), got);

        let rec = ".f ( User -- User ) [\n{\"Ada\" .name 42 .age} >>\n] ::\n";
        assert_eq!(
            fmt(rec),
            ".f ( User -- User ) [\n  { \"Ada\" .name 42 .age } >>\n] ::\n"
        );
    }

    #[test]
    fn preserves_empty_delimiters_qualifiers_fields_and_comments() {
        let input = "'' Doc comment.\n.Gate () *\n.zero ( . -- Num ) [ ' inline\n  0\n] ::\n.f ( (Array Num) -- (Array Num) ) [ [] traverse <> M:fromMaybe M:Sum>> name>> >>age ] ::\n";
        let got = fmt(input);
        let expected = "\
'' Doc comment.
.Gate () *
.zero ( . -- Num ) [ ' inline
  0
] ::
.f ( ( Array Num ) -- ( Array Num ) ) [ [] traverse <> M:fromMaybe M:Sum>> name>> >>age ] ::
";
        assert_eq!(got, expected);
        assert_eq!(fmt(&got), got);
    }

    #[test]
    fn returns_none_on_unbalanced_delimiters() {
        assert!(format_document(".bad ( Num -- Num ) [ 1 add", FormatOptions::default()).is_none());
    }

    #[test]
    fn formats_real_module_idempotently_and_stays_parseable() {
        let source = concat!(
            "' Module comment\n",
            "(Maybe,Just,Nothing,fromJust)@\n",
            "\n",
            "'' Optional value.\n",
            ".Maybe (a. Just a|Nothing);\n",
            "\n",
            ".fromJust ((Maybe a)--a) [\n",
            "  (Just _)->Just>>,\n",
            "  _->\"fromJust :: value is Nothing\" throw\n",
            "]::\n",
            "\n",
            ".keepFirst (Int Int--Int) [\n",
            "  ' drop second\n",
            "  .b:\n",
            "  .a:\n",
            "  a\n",
            "]::\n",
            "\n",
            "\"fromJust\" <42> [42 Just fromJust]?\n",
        );
        let formatted = fmt(source);
        assert_eq!(fmt(&formatted), formatted, "formatter must be idempotent");
        assert!(
            plylang::parse(&formatted, plylang::ParseMode::Source).is_ok(),
            "formatted output must parse cleanly:\n{formatted}"
        );
        assert!(formatted.contains("( Maybe, Just, Nothing, fromJust ) @"));
        assert!(formatted.contains(".Maybe ( a. Just a | Nothing ) ;"));
        assert!(formatted.contains("  ( Just _ ) -> Just>>,"));
        assert!(formatted.contains("  ' drop second"));
        assert!(formatted.contains("  .b :"));
        assert!(formatted.contains("\"fromJust\" < 42 > [ 42 Just fromJust ] ?"));
    }
}
