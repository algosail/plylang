use plylang::span::Span;
use plylang::token::{Token, TokenKind};
use plylang::{is_lower, is_upper};

pub(super) struct Walk {
    pub(super) state: Place,
    pub(super) path: String,
    pub(super) seen: Vec<String>,
    pub(super) closed: bool,
    pub(super) vars: Vec<String>,
    pub(super) params: Vec<String>,
    /// Class names already written on this instance, including `Alias:Name`.
    pub(super) classes: Vec<String>,
    /// Method names already bound on this instance.
    pub(super) bound: Vec<String>,
    /// Target constructor after `}` for `{ ... } Ctor`, when present.
    pub(super) record_ctor: Option<String>,
    /// Byte offset of the opening `{` for `Place::Record` or `Place::RecordTarget`.
    pub(super) record_open: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Place {
    Top,
    ImportList,
    Signature,
    Body,
    Record,
    RecordTarget,
    DataCtor,
    DataFields,
    InstanceClass,
    InstanceHead,
    InstanceBody,
    InstanceWord,
    Export,
    ProbePicture,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NameSpace {
    Type,
    Value,
    Either,
    /// A class name. An alias member here is a class, not a type or a word.
    Class,
}

/// The cursor is on the string of `"Path" ... ~`.
pub(crate) fn is_import_path(tokens: &[Token], index: usize) -> bool {
    if !matches!(tokens.get(index).map(|t| &t.kind), Some(TokenKind::String(_))) {
        return false;
    }
    match tokens.get(index + 1).map(|t| &t.kind) {
        Some(TokenKind::Import | TokenKind::Export) => true,
        Some(TokenKind::Sym(_)) => matches!(
            tokens.get(index + 2).map(|t| &t.kind),
            Some(TokenKind::Import)
        ),
        Some(TokenKind::LParen) => skip_balanced(tokens, index + 1, &TokenKind::LParen, &TokenKind::RParen)
            .is_some_and(|after| {
                matches!(
                    tokens.get(after).map(|t| &t.kind),
                    Some(TokenKind::Import | TokenKind::Export)
                )
            }),
        _ => false,
    }
}

/// Like [`is_import_path`], plus an incomplete top-level string being typed
/// left-to-right before `~` or `@` has been written (e.g. `""` or `"@plylang/"`
/// on its own line, or `"Mod" ( ... )` / `"Mod" .Alias` before `~`).
pub(super) fn is_import_path_completion(
    tokens: &[Token],
    index: usize,
    walked: &Walk,
) -> bool {
    if is_import_path(tokens, index) {
        return true;
    }
    if walked.state != Place::Top {
        return false;
    }
    let Some(token) = tokens.get(index) else {
        return false;
    };
    if !matches!(token.kind, TokenKind::String(_)) || !token.line_start {
        return false;
    }
    match tokens.get(index + 1) {
        None => true,
        Some(next) if matches!(next.kind, TokenKind::Eof) || next.line_start => true,
        Some(next) if matches!(next.kind, TokenKind::LParen) => true,
        Some(next) if matches!(next.kind, TokenKind::Sym(_)) => match tokens.get(index + 2) {
            None => true,
            Some(after) => {
                matches!(after.kind, TokenKind::Eof | TokenKind::Import) || after.line_start
            }
        },
        _ => false,
    }
}

/// The namespace of the token at `index` in a Ply v2 token stream.
pub(crate) fn name_space_at(tokens: &[Token], index: usize) -> NameSpace {
    let tok = match tokens.get(index) {
        Some(tok) => tok,
        None => return NameSpace::Either,
    };
    // `.Name` symbol directly:
    if let TokenKind::Sym(name) = &tok.kind {
        // Inside an instance method block `[ .method word ] #`:
        if is_inside_instance_methods(tokens, index) {
            return NameSpace::Value;
        }
        // `.Upper ( ... ) ; / == / - / * / &`:
        if is_upper(name) {
            if matches!(tokens.get(index + 1).map(|t| &t.kind), Some(TokenKind::LParen)) {
                return NameSpace::Type;
            }
            return NameSpace::Either;
        }
        return NameSpace::Value;
    }

    // Find the innermost enclosing `(` ... `)` or `[` ... `]` containing `index`.
    let before = prefix(tokens, index);
    let walked = walk_full(tokens, index);
    match walked.state {
        Place::Signature | Place::DataFields | Place::InstanceHead => NameSpace::Type,
        Place::InstanceClass => NameSpace::Class,
        Place::Body
        | Place::Record
        | Place::RecordTarget
        | Place::DataCtor
        | Place::InstanceBody
        | Place::InstanceWord
        | Place::ProbePicture => NameSpace::Value,
        Place::ImportList | Place::Export | Place::Top => {
            let _ = before;
            NameSpace::Either
        }
    }
}

fn is_inside_instance_methods(tokens: &[Token], index: usize) -> bool {
    let mut depth = 0i32;
    let mut i = index;
    while i > 0 {
        i -= 1;
        match tokens[i].kind {
            TokenKind::RBrack => depth += 1,
            TokenKind::LBrack => {
                if depth == 0 {
                    // Check if `[` is directly after `)` of an instance head and closed by `] #`.
                    if i > 0 && matches!(tokens[i - 1].kind, TokenKind::RParen) {
                        if let Some(after) =
                            skip_balanced(tokens, i, &TokenKind::LBrack, &TokenKind::RBrack)
                        {
                            return matches!(
                                tokens.get(after).map(|t| &t.kind),
                                Some(TokenKind::Instance)
                            );
                        }
                    }
                    return false;
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    false
}

fn skip_balanced(
    tokens: &[Token],
    start: usize,
    open: &TokenKind,
    close: &TokenKind,
) -> Option<usize> {
    let mut depth = 0i32;
    let mut i = start;
    while i < tokens.len() {
        if &tokens[i].kind == open {
            depth += 1;
        } else if &tokens[i].kind == close {
            if matches!(close, TokenKind::RAngle)
                && i > 0
                && matches!(tokens[i - 1].kind, TokenKind::RBrace)
                && tokens.get(i + 1).is_some_and(|next| {
                    matches!(next.kind, TokenKind::RAngle) && tokens[i].span.end == next.span.start
                })
            {
                i += 2;
                continue;
            }
            depth -= 1;
            if depth == 0 {
                return Some(i + 1);
            }
        }
        i += 1;
    }
    None
}

fn prefix(tokens: &[Token], index: usize) -> Vec<&Token> {
    tokens[..index.min(tokens.len())]
        .iter()
        .filter(|token| !matches!(token.kind, TokenKind::Eof))
        .collect()
}

pub(super) fn walk(tokens: &[&Token]) -> Walk {
    let owned: Vec<Token> = tokens.iter().map(|t| (*t).clone()).collect();
    walk_full(&owned, owned.len())
}

pub(super) fn walk_full(tokens: &[Token], cursor_idx: usize) -> Walk {
    let mut walked = Walk {
        state: Place::Top,
        path: String::new(),
        seen: Vec::new(),
        closed: false,
        vars: Vec::new(),
        params: Vec::new(),
        classes: Vec::new(),
        bound: Vec::new(),
        record_ctor: None,
        record_open: 0,
    };

    // Find the innermost open delimiter before `cursor_idx`: `(`, `[`, `<`, or `{`.
    let mut paren_stack: Vec<usize> = Vec::new();
    let mut brack_stack: Vec<usize> = Vec::new();
    let mut angle_stack: Vec<usize> = Vec::new();
    let mut brace_stack: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < cursor_idx && i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokenKind::LParen => paren_stack.push(i),
            TokenKind::RParen => {
                paren_stack.pop();
            }
            TokenKind::LBrack => brack_stack.push(i),
            TokenKind::RBrack => {
                brack_stack.pop();
            }
            TokenKind::LBrace => brace_stack.push(i),
            TokenKind::RBrace => {
                brace_stack.pop();
            }
            TokenKind::LAngle => angle_stack.push(i),
            TokenKind::RAngle => {
                // Skip `} >>` multi-field record update operator.
                if i > 0
                    && matches!(tokens[i - 1].kind, TokenKind::RBrace)
                    && tokens.get(i + 1).is_some_and(|next| {
                        matches!(next.kind, TokenKind::RAngle) && tok.span.end == next.span.start
                    })
                {
                    i += 2;
                    continue;
                }
                angle_stack.pop();
            }
            _ => {}
        }
        i += 1;
    }

    let last_paren = paren_stack.last().copied();
    let last_brack = brack_stack.last().copied();
    let last_angle = angle_stack.last().copied();
    let last_brace = brace_stack.last().copied();

    // Innermost delimiter wins.
    let innermost = [
        last_paren.map(|p| (p, '(')),
        last_brack.map(|p| (p, '[')),
        last_angle.map(|p| (p, '<')),
        last_brace.map(|p| (p, '{')),
    ]
    .into_iter()
    .flatten()
    .max_by_key(|(pos, _)| *pos);

    match innermost {
        Some((open, '{')) => {
            walked.state = Place::Record;
            walked.record_open = tokens[open].span.start as usize;
            let after_brace = skip_balanced(tokens, open, &TokenKind::LBrace, &TokenKind::RBrace);
            let end_idx = after_brace.map(|p| p - 1).unwrap_or(tokens.len());
            walked.seen = collect_record_fields(tokens, open + 1, end_idx, cursor_idx);
            if let Some(after) = after_brace {
                walked.record_ctor = read_ctor_after(tokens, after);
            }
            return walked;
        }
        Some((open, '<')) => {
            walked.state = Place::ProbePicture;
            let _ = open;
            return walked;
        }
        Some((open, '[')) => {
            // Check if this `[` is an instance method block: `( ... ) [ ... ] #`
            // (and not a nested `[ ... ]` inside an inline method body).
            if open > 0 && matches!(tokens[open - 1].kind, TokenKind::RParen) {
                if let Some(head_open) = find_matching_open(tokens, open - 1, &TokenKind::LParen, &TokenKind::RParen) {
                    let is_inst_head = head_open == 0
                        || !matches!(
                            tokens[head_open - 1].kind,
                            TokenKind::Sym(_) | TokenKind::String(_)
                        );
                    if is_inst_head {
                        let classes = extract_instance_classes(&tokens[head_open + 1..open - 1]);
                        if !classes.is_empty() {
                            walked.classes = classes;
                            let end_idx = skip_balanced(tokens, open, &TokenKind::LBrack, &TokenKind::RBrack)
                                .map(|p| p - 1)
                                .unwrap_or(tokens.len());
                            classify_instance_body(
                                &tokens[open + 1..cursor_idx],
                                &tokens[open + 1..end_idx],
                                cursor_idx.saturating_sub(open + 1),
                                &mut walked,
                            );
                            return walked;
                        }
                    }
                }
            }
            // Right after `}` inside a body: `{ ... } |` -> suggest constructors / `>>`.
            if let Some(prev_idx) = cursor_idx.checked_sub(1) {
                if matches!(tokens.get(prev_idx).map(|t| &t.kind), Some(TokenKind::RBrace)) {
                    if let Some(brace_open) =
                        find_matching_open(tokens, prev_idx, &TokenKind::LBrace, &TokenKind::RBrace)
                    {
                        walked.state = Place::RecordTarget;
                        walked.record_open = tokens[brace_open].span.start as usize;
                        walked.seen =
                            collect_record_fields(tokens, brace_open + 1, prev_idx, cursor_idx);
                        return walked;
                    }
                }
            }
            walked.state = Place::Body;
            return walked;
        }
        Some((_open, '(')) => {
            // Find the outermost `(` inside the enclosing non-paren delimiter (e.g. local def inside `[ ... ]`).
            let enclosing = [last_brack, last_angle, last_brace]
                .into_iter()
                .flatten()
                .max();
            let outer_paren = paren_stack
                .iter()
                .copied()
                .find(|p| enclosing.is_none_or(|e| *p > e))
                .unwrap_or(paren_stack[0]);
            let prev = outer_paren.checked_sub(1).and_then(|p| tokens.get(p));
            let after_outer = skip_balanced(tokens, outer_paren, &TokenKind::LParen, &TokenKind::RParen);
            let after_kind = after_outer.and_then(|pos| tokens.get(pos)).map(|t| &t.kind);
            let list_end = after_outer.map(|p| p - 1).unwrap_or(tokens.len());

            // 1. `"Path" ( ... ) ~` -> import list
            if let Some(Token {
                kind: TokenKind::String(path),
                ..
            }) = prev
            {
                walked.path = path.clone();
                walked.state = Place::ImportList;
                let mut rename = false;
                for (idx, tok) in tokens[outer_paren + 1..list_end].iter().enumerate() {
                    let abs = outer_paren + 1 + idx;
                    match &tok.kind {
                        TokenKind::Ident(name) => {
                            if !rename && abs != cursor_idx {
                                walked.seen.push(name.clone());
                            }
                            rename = false;
                        }
                        TokenKind::Sym(_) => rename = false,
                        TokenKind::Comma => rename = false,
                        _ => {}
                    }
                }
                return walked;
            }

            // 2. `( ... ) @` -> export list
            if matches!(after_kind, Some(TokenKind::Export)) {
                walked.state = Place::Export;
                for (idx, tok) in tokens[outer_paren + 1..list_end].iter().enumerate() {
                    let abs = outer_paren + 1 + idx;
                    if abs != cursor_idx {
                        if let TokenKind::Ident(name) = &tok.kind {
                            walked.seen.push(name.clone());
                        }
                    }
                }
                return walked;
            }

            // 3. `.Sym ( ... )` -> data / newtype / synonym / class / word / var
            if let Some(Token {
                kind: TokenKind::Sym(sym_name),
                ..
            }) = prev
            {
                if is_upper(sym_name) {
                    // Check if we're inside a class method signature `.method ( ... )`
                    let active_parens: Vec<usize> = paren_stack
                        .iter()
                        .copied()
                        .filter(|p| *p >= outer_paren)
                        .collect();
                    if active_parens.len() >= 2 {
                        let inner_open = *active_parens.last().unwrap();
                        if inner_open > 0 && matches!(tokens[inner_open - 1].kind, TokenKind::Sym(_)) {
                            walked.state = Place::Signature;
                            collect_type_vars(&tokens[outer_paren + 1..cursor_idx], &mut walked.vars);
                            return walked;
                        }
                    }
                    // Data/newtype/synonym/class body:
                    let inner = &tokens[outer_paren + 1..cursor_idx];
                    collect_quant_params(inner, &mut walked.params);
                    // Determine if we're at a constructor name or field type in a data decl:
                    if matches!(after_kind, Some(TokenKind::Type | TokenKind::Class | TokenKind::Star)) {
                        walked.state = Place::Signature;
                        walked.vars = walked.params.clone();
                        return walked;
                    }
                    // Inside `.Maybe ( a. Nothing | Just a ) ;`:
                    // Check if we are right after `(`, `a.`, or `|` at depth 0 inside outer_paren.
                    if is_at_ctor_position(tokens, outer_paren, cursor_idx) {
                        walked.state = Place::DataCtor;
                    } else {
                        walked.state = Place::DataFields;
                    }
                    return walked;
                } else {
                    // `.word ( ... )` -> word signature or var type
                    walked.state = Place::Signature;
                    collect_type_vars(&tokens[outer_paren + 1..cursor_idx], &mut walked.vars);
                    return walked;
                }
            }

            // 4. Bare `( ... )`: could be instance head `( Eq Int ) [ ... ] #` or unfinished export list.
            let before_cursor = &tokens[outer_paren + 1..cursor_idx];
            let is_instance = matches!(
                after_kind,
                Some(TokenKind::Instance | TokenKind::LBrack | TokenKind::EqEq)
            );
            let space_after_class = !before_cursor.is_empty()
                && !before_cursor.iter().any(|t| matches!(t.kind, TokenKind::Comma))
                && matches!(
                    before_cursor.first().map(|t| &t.kind),
                    Some(TokenKind::Ident(name)) if is_upper(name)
                );
            if is_instance || has_instance_hint(before_cursor) || space_after_class {
                classify_instance_head(before_cursor, &mut walked);
                return walked;
            }
            // Fallback: inside an unclosed `(` at top level (e.g. typing `( a, ` before `@`)
            walked.state = Place::Export;
            for (idx, tok) in tokens[outer_paren + 1..list_end].iter().enumerate() {
                let abs = outer_paren + 1 + idx;
                if abs != cursor_idx {
                    if let TokenKind::Ident(name) = &tok.kind {
                        walked.seen.push(name.clone());
                    }
                }
            }
            return walked;
        }
        _ => {}
    }

    // At top level (outside any delimiter):
    // Check if cursor is right on a string before `~` or inside a string at top level.
    if let Some(prev) = cursor_idx.checked_sub(1).and_then(|i| tokens.get(i)) {
        if matches!(prev.kind, TokenKind::String(_)) {
            if let TokenKind::String(path) = &prev.kind {
                walked.path = path.clone();
            }
        }
    }
    walked.state = Place::Top;
    walked
}

fn find_matching_open(
    tokens: &[Token],
    close: usize,
    open_kind: &TokenKind,
    close_kind: &TokenKind,
) -> Option<usize> {
    let mut depth = 0i32;
    let mut i = close + 1;
    while i > 0 {
        i -= 1;
        if &tokens[i].kind == close_kind {
            depth += 1;
        } else if &tokens[i].kind == open_kind {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn collect_quant_params(tokens: &[Token], out: &mut Vec<String>) {
    let mut i = 0;
    let mut candidate = Vec::new();
    while i < tokens.len() {
        match &tokens[i].kind {
            TokenKind::Ident(name) if is_lower(name) => candidate.push(name.clone()),
            TokenKind::Dot => {
                for name in candidate {
                    if !out.contains(&name) {
                        out.push(name);
                    }
                }
                return;
            }
            _ => return,
        }
        i += 1;
    }
}

fn collect_type_vars(tokens: &[Token], out: &mut Vec<String>) {
    for tok in tokens {
        if let TokenKind::Ident(name) = &tok.kind {
            if is_lower(name) && !out.contains(name) {
                out.push(name.clone());
            }
        }
    }
}

fn is_at_ctor_position(tokens: &[Token], outer_paren: usize, cursor_idx: usize) -> bool {
    let slice = &tokens[outer_paren + 1..cursor_idx];
    let mut depth = 0i32;
    let mut last_top: Option<&TokenKind> = None;
    for tok in slice {
        match &tok.kind {
            TokenKind::LParen => depth += 1,
            TokenKind::RParen => depth = depth.saturating_sub(1),
            other if depth == 0 => last_top = Some(other),
            _ => {}
        }
    }
    if depth > 0 {
        return false;
    }
    matches!(last_top, None | Some(TokenKind::Dot) | Some(TokenKind::Pipe))
}

fn has_instance_hint(tokens: &[Token]) -> bool {
    tokens
        .iter()
        .any(|t| matches!(t.kind, TokenKind::FatArrow | TokenKind::LParen))
}

fn extract_instance_classes(tokens: &[Token]) -> Vec<String> {
    let mut classes = Vec::new();
    let mut depth = 0i32;
    let mut expect_class = true;
    let mut qualifier: Option<String> = None;
    let mut i = 0;
    while i < tokens.len() {
        let tok = &tokens[i];
        let next = tokens.get(i + 1);
        match &tok.kind {
            TokenKind::LParen => {
                depth += 1;
                expect_class = false;
            }
            TokenKind::RParen => depth = depth.saturating_sub(1),
            TokenKind::FatArrow if depth == 0 => {
                classes.clear();
                expect_class = true;
                qualifier = None;
            }
            TokenKind::Comma if depth == 0 => {
                expect_class = true;
                qualifier = None;
            }
            TokenKind::Ident(name) if depth == 0 && expect_class => {
                if glued_colon(tok, next.as_ref()) {
                    qualifier = Some(name.clone());
                } else {
                    let full = match qualifier.take() {
                        Some(alias) => format!("{alias}:{name}"),
                        None => name.clone(),
                    };
                    if is_upper(name) {
                        classes.push(full);
                        expect_class = false;
                    }
                }
            }
            TokenKind::Colon if depth == 0 => {}
            _ if depth == 0 => {
                expect_class = false;
            }
            _ => {}
        }
        i += 1;
    }
    classes
}

fn classify_instance_head(tokens: &[Token], walked: &mut Walk) {
    let mut depth = 0i32;
    let mut state = Place::InstanceClass;
    let mut qualifier: Option<String> = None;
    for (i, tok) in tokens.iter().enumerate() {
        let next = tokens.get(i + 1);
        match state {
            Place::InstanceClass => match &tok.kind {
                TokenKind::Ident(name) if glued_colon(tok, next.as_ref()) => {
                    qualifier = Some(name.clone());
                }
                TokenKind::Colon => {}
                TokenKind::Ident(name) => {
                    let full = match qualifier.take() {
                        Some(alias) => format!("{alias}:{name}"),
                        None => name.clone(),
                    };
                    walked.classes.push(full);
                    walked.vars.clear();
                    depth = 0;
                    state = Place::InstanceHead;
                }
                _ => {}
            },
            Place::InstanceHead => match &tok.kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth = depth.saturating_sub(1),
                TokenKind::Comma if depth == 0 => {
                    walked.vars.clear();
                    state = Place::InstanceClass;
                }
                TokenKind::FatArrow if depth == 0 => {
                    walked.classes.clear();
                    walked.vars.clear();
                    state = Place::InstanceClass;
                }
                TokenKind::Ident(name) if is_lower(name) => {
                    if !walked.vars.contains(name) {
                        walked.vars.push(name.clone());
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    walked.state = state;
}

fn classify_instance_body(
    before: &[Token],
    full: &[Token],
    cursor_rel: usize,
    walked: &mut Walk,
) {
    // Collect all bound methods across the entire `[ ... ]` block (excluding cursor).
    let mut depth = 0i32;
    for (idx, tok) in full.iter().enumerate() {
        match &tok.kind {
            TokenKind::LBrack => depth += 1,
            TokenKind::RBrack => depth = depth.saturating_sub(1),
            TokenKind::Sym(method) if depth == 0 && idx != cursor_rel => {
                if !walked.bound.contains(method) {
                    walked.bound.push(method.clone());
                }
            }
            _ => {}
        }
    }
    let mut state = Place::InstanceBody;
    let mut i = 0;
    while i < before.len() {
        match state {
            Place::InstanceBody => {
                if matches!(before[i].kind, TokenKind::Sym(_)) {
                    state = Place::InstanceWord;
                }
            }
            Place::InstanceWord => match &before[i].kind {
                TokenKind::Ident(name) if glued_colon(&before[i], before.get(i + 1).as_ref()) => {
                    let _ = name;
                }
                TokenKind::Colon => {}
                TokenKind::Ident(_) => {
                    state = Place::InstanceBody;
                }
                TokenKind::LBrack => {
                    if let Some(after) =
                        skip_balanced(before, i, &TokenKind::LBrack, &TokenKind::RBrack)
                    {
                        i = after;
                        state = Place::InstanceBody;
                        continue;
                    } else {
                        state = Place::Body;
                        break;
                    }
                }
                _ => {}
            },
            _ => {}
        }
        i += 1;
    }
    walked.state = state;
}

/// Collect top-level `.field` names already assigned inside `{ ... }` (ignoring local `:`, `=`, `::` forms).
fn collect_record_fields(
    tokens: &[Token],
    start: usize,
    end: usize,
    cursor_idx: usize,
) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let end = end.min(tokens.len());
    for (rel, tok) in tokens[start..end].iter().enumerate() {
        let abs = start + rel;
        match &tok.kind {
            TokenKind::LBrace | TokenKind::LBrack | TokenKind::LParen | TokenKind::LAngle => {
                depth += 1;
            }
            TokenKind::RBrace | TokenKind::RBrack | TokenKind::RParen | TokenKind::RAngle => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Sym(name) if depth == 0 && abs != cursor_idx && is_lower(name) => {
                let next_is_decl = matches!(
                    tokens.get(abs + 1).map(|t| &t.kind),
                    Some(TokenKind::Colon | TokenKind::Eq | TokenKind::LParen)
                );
                if !next_is_decl && !out.contains(name) {
                    out.push(name.clone());
                }
            }
            _ => {}
        }
    }
    out
}

/// Read an uppercase (optionally `Alias:Ctor`) constructor name right after `}`.
fn read_ctor_after(tokens: &[Token], index: usize) -> Option<String> {
    let TokenKind::Ident(first) = &tokens.get(index)?.kind else {
        return None;
    };
    if !is_upper(first) {
        return None;
    }
    if glued_colon(&tokens[index], tokens.get(index + 1).as_ref()) {
        if let Some(TokenKind::Ident(member)) = tokens.get(index + 2).map(|t| &t.kind) {
            if is_upper(member) {
                return Some(format!("{first}:{member}"));
            }
        }
    }
    Some(first.clone())
}

/// `Alias:` with no space.
pub(super) fn glued_colon(token: &Token, next: Option<&&Token>) -> bool {
    next.is_some_and(|next| {
        matches!(next.kind, TokenKind::Colon) && token.span.end == next.span.start
    })
}

pub(super) fn is_partial(token: &Token, offset: usize) -> bool {
    let start = token.span.start as usize;
    let end = token.span.end as usize;
    if start >= end {
        return false;
    }
    match &token.kind {
        TokenKind::Ident(_) | TokenKind::Sym(_) | TokenKind::Field(_) | TokenKind::Dot => {
            start <= offset && offset <= end
        }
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

pub(super) fn replace_span(source: &str, offset: usize, partial: Option<&Token>) -> Span {
    let Some(token) = partial else {
        return Span::new(offset, offset);
    };
    match &token.kind {
        TokenKind::Ident(_) | TokenKind::Sym(_) | TokenKind::Field(_) | TokenKind::Dot => {
            token.span
        }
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

/// A `'` comment before the cursor.
pub(super) fn in_comment(source: &str, offset: usize) -> bool {
    scan_line(source, offset).0
}

/// The cursor sits inside a string on this line.
pub(super) fn in_string(source: &str, offset: usize) -> bool {
    scan_line(source, offset).1
}

/// `(in_comment, in_string)` for the source prefix ending at `offset`.
/// `'` outside strings comments out the rest of its line.
fn scan_line(source: &str, offset: usize) -> (bool, bool) {
    let mut chars = source[..offset].chars();
    let mut in_string = false;
    let mut in_comment = false;
    while let Some(ch) = chars.next() {
        if ch == '\n' || ch == '\r' {
            in_comment = false;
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
            continue;
        }
        if ch == '"' {
            in_string = true;
            continue;
        }
        if ch == '\'' {
            in_comment = true;
            continue;
        }
    }
    (in_comment, in_string)
}
