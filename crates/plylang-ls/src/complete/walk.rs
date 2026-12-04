use plylang::span::Span;
use plylang::token::{Token, TokenKind};
use plylang::{is_lower, is_upper};

pub(super) struct Walk {
    pub(super) state: Place,
    pub(super) path: String,
    pub(super) seen: Vec<String>,
    pub(super) closed: bool,
    /// The next identifier is a local spelling, not a name from the provider.
    pub(super) rename: bool,
    pub(super) vars: Vec<String>,
    pub(super) params: Vec<String>,
    pub(super) binders: bool,
    pub(super) depth: i32,
    pub(super) saw_foreign: bool,
    /// Class names already written on this instance, including `Alias:Name`.
    pub(super) classes: Vec<String>,
    /// Method names already bound on this instance.
    pub(super) bound: Vec<String>,
    /// The method name before `=`.
    method: Option<String>,
    /// The alias of a glued `Alias:name` that has not taken its name yet.
    qualifier: Option<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    Top,
    Vis,
    Import,
    ImportString,
    ImportList,
    DefName,
    DefParen,
    Signature,
    Body,
    /// After `?`, before `<`.
    ProbeHead,
    /// Inside the picture, including a nested array.
    ProbePicture,
    /// After `>`, before the program quotation.
    ProbeBetween,
    /// Inside the program, including a nested quotation.
    ProbeProgram,
    DataName,
    DataParams,
    DataCtor,
    DataFields,
    DataGap,
    /// After `#`, on a class name. A comma returns here for the next class.
    InstanceClass,
    /// Types of the instance head, on the same line as the last class.
    InstanceHead,
    /// An indented `method = word` line, on the method name.
    InstanceBody,
    /// After the method name, before `=`.
    InstanceEq,
    /// After `=`, on the implementation word.
    InstanceWord,
    /// After `@`, on a name this module publishes. A column-0 declaration ends it.
    Export,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum NameSpace {
    Type,
    Value,
    Either,
    /// A class name. An alias member here is a class, not a type or a word.
    Class,
}

/// The place of the tokens before `index`. A type name and a constructor can share a name.
pub(crate) fn name_space_at(tokens: &[Token], index: usize) -> NameSpace {
    match walk(&prefix(tokens, index)).state {
        Place::Signature
        | Place::DataFields
        | Place::DataName
        | Place::DataParams
        | Place::InstanceHead => NameSpace::Type,
        Place::InstanceClass => NameSpace::Class,
        Place::Body
        | Place::DefName
        | Place::DataCtor
        | Place::Vis
        | Place::DefParen
        | Place::ProbePicture
        | Place::ProbeProgram
        | Place::InstanceBody
        | Place::InstanceEq
        | Place::InstanceWord => NameSpace::Value,
        Place::Top
        | Place::Import
        | Place::ImportString
        | Place::ImportList
        | Place::DataGap
        | Place::ProbeHead
        | Place::ProbeBetween
        | Place::Export => NameSpace::Either,
    }
}

/// The cursor is on the string of `~ "..."`.
pub(crate) fn is_import_path(tokens: &[Token], index: usize) -> bool {
    walk(&prefix(tokens, index)).state == Place::Import
}

fn prefix(tokens: &[Token], index: usize) -> Vec<&Token> {
    tokens[..index.min(tokens.len())]
        .iter()
        .filter(|token| !matches!(token.kind, TokenKind::Eof))
        .collect()
}

pub(super) fn walk(tokens: &[&Token]) -> Walk {
    let mut walked = Walk {
        state: Place::Top,
        path: String::new(),
        seen: Vec::new(),
        closed: false,
        rename: false,
        vars: Vec::new(),
        params: Vec::new(),
        binders: true,
        depth: 0,
        saw_foreign: false,
        classes: Vec::new(),
        bound: Vec::new(),
        method: None,
        qualifier: None,
    };
    let mut index = 0;
    while index < tokens.len() {
        let token = tokens[index];
        let next = tokens.get(index + 1);
        // A word body already completes. Leave it, so a place after the check
        // keeps the body state it had. Anywhere else, `< >` and `[ ]` are words.
        if is_probe_start(token) && walked.state != Place::Body {
            walked.state = Place::ProbeHead;
            walked.depth = 0;
            walked.saw_foreign = false;
            walked.rename = false;
            index += 1;
            continue;
        }
        if resets(walked.state, token) {
            walked.state = Place::Top;
            walked.depth = 0;
            walked.saw_foreign = false;
            walked.rename = false;
            walked.classes.clear();
            walked.bound.clear();
            walked.method = None;
            walked.qualifier = None;
        }
        step(&mut walked, token, next);
        index += 1;
    }
    walked
}

fn followed_by_colon(next: Option<&&Token>) -> bool {
    next.is_some_and(|token| matches!(token.kind, TokenKind::Colon))
}

fn resets(state: Place, token: &Token) -> bool {
    let declaration = is_item(token);
    if !declaration {
        return false;
    }
    matches!(
        state,
        Place::Body
            | Place::Signature
            | Place::ImportList
            | Place::ImportString
            | Place::DataName
            | Place::DataParams
            | Place::DataCtor
            | Place::DataFields
            | Place::DataGap
            | Place::ProbeHead
            | Place::ProbePicture
            | Place::ProbeBetween
            | Place::ProbeProgram
            | Place::InstanceClass
            | Place::InstanceHead
            | Place::InstanceBody
            | Place::InstanceEq
            | Place::InstanceWord
            | Place::Export
    )
}

fn is_probe_start(token: &Token) -> bool {
    token.col == 0 && token.line_start && matches!(token.kind, TokenKind::Probe)
}

fn step(walked: &mut Walk, token: &Token, next: Option<&&Token>) {
    match walked.state {
        Place::Top => match &token.kind {
            TokenKind::Import => {
                walked.path.clear();
                walked.seen.clear();
                walked.closed = false;
                walked.rename = false;
                walked.state = Place::Import;
            }
            TokenKind::Instance => {
                walked.classes.clear();
                walked.bound.clear();
                walked.method = None;
                walked.qualifier = None;
                walked.vars.clear();
                walked.depth = 0;
                walked.state = Place::InstanceClass;
            }
            TokenKind::Colon => {
                walked.saw_foreign = false;
                walked.state = Place::DefName;
            }
            TokenKind::Data => walked.state = Place::DataName,
            TokenKind::Export => {
                walked.seen.clear();
                walked.state = Place::Export;
            }
            _ => {}
        },
        Place::Export => match &token.kind {
            TokenKind::Ident(name) => walked.seen.push(name.clone()),
            TokenKind::Comma | TokenKind::Newline => {}
            TokenKind::Eq if token.col == 0 && token.line_start => {
                walked.seen.clear();
                walked.state = Place::Top;
            }
            TokenKind::Doc(_) => {
                walked.seen.clear();
                walked.state = Place::Top;
            }
            _ => {}
        },
        Place::Vis => match &token.kind {
            TokenKind::Ident(_) => walked.state = Place::DefParen,
            TokenKind::Foreign => walked.saw_foreign = true,
            TokenKind::Newline => {
                walked.saw_foreign = false;
                walked.state = Place::Top;
            }
            _ => {}
        },
        Place::Import => match &token.kind {
            TokenKind::String(path) => {
                walked.path = path.clone();
                walked.state = Place::ImportString;
            }
            TokenKind::Newline => walked.state = Place::Top,
            _ => {}
        },
        Place::ImportString => match &token.kind {
            TokenKind::Ident(name) => {
                walked.seen.clear();
                walked.closed = false;
                walked.seen.push(name.clone());
                walked.state = Place::ImportList;
            }
            TokenKind::Colon => {
                walked.seen.clear();
                walked.closed = true;
                walked.rename = true;
                walked.state = Place::ImportList;
            }
            TokenKind::LParen | TokenKind::Newline => {}
            _ => {}
        },
        Place::ImportList => match &token.kind {
            TokenKind::RParen => walked.state = Place::Top,
            TokenKind::Ident(name) => {
                if walked.rename {
                    walked.rename = false;
                } else {
                    walked.seen.push(name.clone());
                }
            }
            TokenKind::Colon => walked.rename = true,
            TokenKind::Comma => walked.rename = false,
            _ => {}
        },
        Place::DefName => match &token.kind {
            TokenKind::Ident(_) => walked.state = Place::DefParen,
            TokenKind::Foreign => {
                walked.saw_foreign = true;
                walked.state = Place::Vis;
            }
            TokenKind::Newline => {
                walked.saw_foreign = false;
                walked.state = Place::Top;
            }
            _ => {}
        },
        Place::DefParen => match &token.kind {
            TokenKind::LParen => {
                walked.vars.clear();
                walked.binders = true;
                walked.depth = 0;
                walked.state = Place::Signature;
            }
            TokenKind::Newline => walked.state = Place::Top,
            _ => {}
        },
        Place::Signature => match &token.kind {
            TokenKind::LParen => {
                walked.depth += 1;
                walked.binders = false;
            }
            TokenKind::RParen if walked.depth == 0 => walked.state = Place::Body,
            TokenKind::RParen => {
                walked.depth = walked.depth.saturating_sub(1);
            }
            TokenKind::Dot | TokenKind::StackArrow if walked.depth == 0 => walked.binders = false,
            TokenKind::Ident(name) if is_lower(name) => {
                let field = followed_by_colon(next);
                if !field && !walked.vars.iter().any(|var| var == name) {
                    walked.vars.push(name.clone());
                }
                if !(walked.binders && walked.depth == 0 && !field) {
                    walked.binders = false;
                }
            }
            TokenKind::Ident(_) => walked.binders = false,
            _ => {}
        },
        Place::Body => {}
        Place::ProbeHead => {
            if matches!(token.kind, TokenKind::LAngle) {
                walked.depth = 1;
                walked.state = Place::ProbePicture;
            }
        }
        Place::ProbePicture => match &token.kind {
            TokenKind::LParen | TokenKind::LBrack | TokenKind::LAngle => {
                walked.depth += 1;
            }
            TokenKind::RParen | TokenKind::RBrack => {
                walked.depth = walked.depth.saturating_sub(1);
            }
            TokenKind::RAngle => {
                walked.depth = walked.depth.saturating_sub(1);
                if walked.depth == 0 {
                    walked.state = Place::ProbeBetween;
                }
            }
            _ => {}
        },
        Place::ProbeBetween => {
            if matches!(token.kind, TokenKind::LBrack) {
                walked.depth = 1;
                walked.state = Place::ProbeProgram;
            }
        }
        Place::ProbeProgram => match &token.kind {
            TokenKind::LParen | TokenKind::LBrack | TokenKind::LAngle => {
                walked.depth += 1;
            }
            TokenKind::RParen | TokenKind::RAngle => {
                walked.depth = walked.depth.saturating_sub(1);
            }
            TokenKind::RBrack => {
                walked.depth = walked.depth.saturating_sub(1);
                if walked.depth == 0 {
                    walked.state = Place::Top;
                }
            }
            _ => {}
        },
        Place::DataName => match &token.kind {
            TokenKind::Ident(_) => walked.state = Place::DataParams,
            TokenKind::Newline => walked.state = Place::Top,
            _ => {}
        },
        Place::DataParams => match &token.kind {
            TokenKind::Ident(name) if is_lower(name) && !token.line_start => {
                if !walked.params.iter().any(|param| param == name) {
                    walked.params.push(name.clone());
                }
            }
            TokenKind::Eq | TokenKind::EqEq => walked.state = Place::DataCtor,
            _ => {}
        },
        Place::DataCtor => match &token.kind {
            TokenKind::Ident(name) if is_upper(name) => {
                walked.depth = 0;
                walked.state = Place::DataFields;
            }
            TokenKind::Newline => walked.state = Place::DataGap,
            _ => {}
        },
        Place::DataFields => match &token.kind {
            TokenKind::LParen => walked.depth += 1,
            TokenKind::RParen => {
                walked.depth = walked.depth.saturating_sub(1);
            }
            TokenKind::Pipe if walked.depth == 0 => walked.state = Place::DataCtor,
            TokenKind::Newline if walked.depth == 0 => walked.state = Place::DataGap,
            _ => {}
        },
        Place::DataGap => match &token.kind {
            TokenKind::Pipe => walked.state = Place::DataCtor,
            _ => {}
        },
        Place::InstanceClass => match &token.kind {
            TokenKind::Ident(name) if glued_colon(token, next) => {
                walked.qualifier = Some(name.clone());
            }
            TokenKind::Colon => {}
            TokenKind::Ident(name) => {
                let full = match walked.qualifier.take() {
                    Some(alias) => format!("{alias}:{name}"),
                    None => name.clone(),
                };
                walked.classes.push(full);
                walked.vars.clear();
                walked.depth = 0;
                walked.state = Place::InstanceHead;
            }
            TokenKind::Newline => {}
            _ => {}
        },
        Place::InstanceHead => match &token.kind {
            TokenKind::LParen => walked.depth += 1,
            TokenKind::RParen => {
                walked.depth = walked.depth.saturating_sub(1);
            }
            TokenKind::Comma if walked.depth == 0 => {
                walked.vars.clear();
                walked.state = Place::InstanceClass;
            }
            TokenKind::FatArrow if walked.depth == 0 => {
                walked.classes.clear();
                walked.vars.clear();
                walked.state = Place::InstanceClass;
            }
            TokenKind::EqEq if walked.depth == 0 => {
                walked.classes.clear();
                walked.vars.clear();
                walked.state = Place::Top;
            }
            TokenKind::Newline if walked.depth == 0 => {
                walked.method = None;
                walked.qualifier = None;
                walked.state = Place::InstanceBody;
            }
            TokenKind::Ident(name) if is_lower(name) && !followed_by_colon(next) => {
                if !walked.vars.iter().any(|var| var == name) {
                    walked.vars.push(name.clone());
                }
            }
            _ => {}
        },
        Place::InstanceBody => match &token.kind {
            TokenKind::Ident(name) => {
                walked.method = Some(name.clone());
                walked.qualifier = None;
                walked.state = Place::InstanceEq;
            }
            TokenKind::Eq if token.col == 0 && token.line_start => {
                walked.classes.clear();
                walked.bound.clear();
                walked.method = None;
                walked.qualifier = None;
                walked.state = Place::Top;
            }
            TokenKind::Newline => {}
            _ => {}
        },
        Place::InstanceEq => match &token.kind {
            TokenKind::Eq => walked.state = Place::InstanceWord,
            TokenKind::Newline => {
                walked.method = None;
                walked.state = Place::InstanceBody;
            }
            _ => {}
        },
        Place::InstanceWord => match &token.kind {
            TokenKind::Ident(name) if glued_colon(token, next) => {
                walked.qualifier = Some(name.clone());
            }
            TokenKind::Colon => {}
            TokenKind::Ident(_) => {
                walked.qualifier = None;
                if let Some(name) = walked.method.take() {
                    walked.bound.push(name);
                }
                walked.state = Place::InstanceBody;
            }
            TokenKind::Newline => {
                walked.qualifier = None;
                walked.method = None;
                walked.state = Place::InstanceBody;
            }
            _ => {}
        },
    }
}

/// `Alias:` with no space, and not a colon that starts a word.
pub(super) fn glued_colon(token: &Token, next: Option<&&Token>) -> bool {
    next.is_some_and(|next| {
        matches!(next.kind, TokenKind::Colon)
            && token.span.end == next.span.start
            && !(next.line_start && next.col == 0)
    })
}

fn is_item(token: &Token) -> bool {
    token.col == 0
        && token.line_start
        && matches!(
            token.kind,
            TokenKind::Import
                | TokenKind::Data
                | TokenKind::Type
                | TokenKind::Class
                | TokenKind::Instance
                | TokenKind::Colon
                | TokenKind::Export
        )
}

pub(super) fn is_partial(token: &Token, offset: usize) -> bool {
    let start = token.span.start as usize;
    let end = token.span.end as usize;
    if start >= end {
        return false;
    }
    match &token.kind {
        TokenKind::Ident(_) | TokenKind::Field(_) => start <= offset && offset <= end,
        TokenKind::String(_) => start < offset && offset < end,
        _ => false,
    }
}

pub(super) fn tokens_before<'a>(
    tokens: &'a [Token],
    offset: usize,
    partial: Option<&Token>,
) -> Vec<&'a Token> {
    let mut before = Vec::new();
    for token in tokens {
        if matches!(token.kind, TokenKind::Eof) {
            continue;
        }
        if partial.is_some_and(|partial| std::ptr::eq(token, partial)) {
            break;
        }
        if token.span.start as usize >= offset || token.span.end as usize > offset {
            break;
        }
        before.push(token);
    }
    before
}

pub(super) fn at_decl_column(source: &str, offset: usize, partial: Option<&Token>) -> bool {
    if let Some(token) = partial {
        return token.col == 0 && token.line_start;
    }
    let line_start = source[..offset]
        .rfind('\n')
        .map(|index| index + 1)
        .unwrap_or(0);
    offset == line_start
}

pub(super) fn replace_span(source: &str, offset: usize, partial: Option<&Token>) -> Span {
    let Some(token) = partial else {
        return Span::new(offset, offset);
    };
    match &token.kind {
        TokenKind::Ident(_) | TokenKind::Field(_) => token.span,
        TokenKind::String(_) => string_interior(source, token),
        _ => Span::new(offset, offset),
    }
}

pub(super) fn string_interior(source: &str, token: &Token) -> Span {
    let start = token.span.start as usize + 1;
    let mut end = token.span.end as usize;
    if end > start && source.as_bytes().get(end - 1) == Some(&b'"') {
        end -= 1;
    }
    Span::new(start.min(end), end)
}

/// A `.` comment outside parentheses, before the cursor.
pub(super) fn in_comment(source: &str, offset: usize) -> bool {
    scan_line(source, offset).0
}

/// The cursor sits inside a string on this line.
pub(super) fn in_string(source: &str, offset: usize) -> bool {
    scan_line(source, offset).1
}

/// `(in_comment, in_string)` for the source prefix ending at `offset`.
/// A `.` outside parentheses comments out the rest of its line. A dot between
/// digits is a decimal, and a dot inside `()` is scheme syntax.
fn scan_line(source: &str, offset: usize) -> (bool, bool) {
    let mut chars = source[..offset].chars().peekable();
    let mut in_string = false;
    let mut in_comment = false;
    let mut depth = 0u32;
    let mut prev_digit = false;
    while let Some(ch) = chars.next() {
        if ch == '\n' || ch == '\r' {
            in_comment = false;
            prev_digit = false;
            continue;
        }
        if in_comment {
            continue;
        }
        if in_string {
            if ch == '\\' {
                chars.next();
            } else if ch == '"' {
                in_string = false;
            }
            prev_digit = false;
            continue;
        }
        if ch == '"' {
            in_string = true;
            prev_digit = false;
            continue;
        }
        if ch == '(' {
            depth += 1;
            prev_digit = false;
            continue;
        }
        if ch == ')' {
            depth = depth.saturating_sub(1);
            prev_digit = false;
            continue;
        }
        if ch == '.' && depth == 0 {
            let decimal = prev_digit && chars.peek().is_some_and(|next| next.is_ascii_digit());
            if !decimal {
                in_comment = true;
                prev_digit = false;
                continue;
            }
        }
        prev_digit = ch.is_ascii_digit();
    }
    (in_comment, in_string)
}
