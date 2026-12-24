use plylang::span::Span;
use plylang::token::{Token, TokenKind};
use plylang::{is_lower, is_upper};

const TOP_DIRECTIVES: &[&str] = &[
    "use", "def", "val", "var", "run", "data", "newtype", "alias", "class", "impl", "foreign",
    "test", "example", "language",
];

const PUB_DIRECTIVES: &[&str] = &[
    "use", "def", "val", "var", "data", "newtype", "opaque", "alias", "class", "foreign",
];

const NON_LOCAL_DIRECTIVES: &[&str] = &[
    "use", "val", "var", "run", "class", "impl", "foreign", "test", "example", "language",
];

pub(super) struct Walk {
    pub(super) state: Place,
    pub(super) path: String,
    pub(super) seen: Vec<String>,
    pub(super) closed: bool,
    pub(super) vars: Vec<String>,
    pub(super) params: Vec<String>,
    /// Class names already written on this instance, including `Alias/Name`.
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
    UsePath,
    ImportList,
    DeclName,
    DeclParams,
    TestName,
    Signature,
    TypeExpr,
    Body,
    Record,
    RecordTarget,
    DataCtor,
    DataFields,
    InstanceClass,
    InstanceHead,
    InstanceBody,
    InstanceWord,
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

/// The cursor is on the string of `.use "Path" ... ;` or `..use "Path" ... ;`.
pub(crate) fn is_import_path(tokens: &[Token], index: usize) -> bool {
    if !matches!(
        tokens.get(index).map(|t| &t.kind),
        Some(TokenKind::String(_))
    ) {
        return false;
    }
    walk_full(tokens, index, None).state == Place::UsePath
}

/// Like [`is_import_path`], using an already-computed `Walk` at `index`.
pub(super) fn is_import_path_completion(tokens: &[Token], index: usize, walked: &Walk) -> bool {
    matches!(
        tokens.get(index).map(|t| &t.kind),
        Some(TokenKind::String(_))
    ) && walked.state == Place::UsePath
}

/// The namespace of the token at `index` in a Ply v3 token stream.
pub(crate) fn name_space_at(tokens: &[Token], index: usize) -> NameSpace {
    let Some(tok) = tokens.get(index) else {
        return NameSpace::Either;
    };
    let walked = walk_full(tokens, index, None);
    if matches!(&tok.kind, TokenKind::Sym(_)) {
        return match walked.state {
            Place::Body
            | Place::Record
            | Place::ProbePicture
            | Place::InstanceBody
            | Place::InstanceHead
            | Place::Signature => NameSpace::Value,
            _ => NameSpace::Either,
        };
    }
    match walked.state {
        Place::Signature | Place::DataFields | Place::TypeExpr | Place::InstanceHead => {
            NameSpace::Type
        }
        Place::InstanceClass => NameSpace::Class,
        Place::Body
        | Place::Record
        | Place::RecordTarget
        | Place::DataCtor
        | Place::InstanceBody
        | Place::InstanceWord
        | Place::ProbePicture => NameSpace::Value,
        Place::Top
        | Place::UsePath
        | Place::ImportList
        | Place::DeclName
        | Place::DeclParams
        | Place::TestName => NameSpace::Either,
    }
}

pub(super) fn walk(tokens: &[&Token]) -> Walk {
    let owned: Vec<Token> = tokens.iter().map(|t| (*t).clone()).collect();
    walk_full(&owned, owned.len(), None)
}

#[derive(Debug)]
enum Frame {
    Use(UseState),
    Def(DefState),
    Val(ValState),
    Run,
    Test(TestState),
    Foreign(ForeignState),
    Alias(AliasState),
    Newtype(NewtypeState),
    Data(DataState),
    Opaque(OpaqueState),
    Class(ClassState),
    Impl(ImplFrame),
    Language,
    Brack,
    Angle,
    Brace { open_idx: usize },
    ParenSig { vars: Vec<String>, depth: u32 },
    ParenType { vars: Vec<String>, depth: u32 },
    ParenImplHead { depth: u32 },
}

#[derive(Debug)]
enum UseState {
    Path,
    Items {
        path: String,
        path_idx: usize,
        closed: bool,
        has_ident: bool,
    },
}

#[derive(Debug)]
enum DefState {
    Name,
    BeforeSig,
    Body,
}

#[derive(Debug)]
enum ValState {
    Name,
    BeforeSig,
    Body,
}

#[derive(Debug)]
enum TestState {
    Name,
    BeforePicture,
    Body,
}

#[derive(Debug)]
enum ForeignState {
    Name,
    TypeParams,
    WordSig,
}

#[derive(Debug)]
enum AliasState {
    Name,
    Params { params: Vec<String> },
    Rhs { params: Vec<String> },
}

#[derive(Debug)]
enum NewtypeState {
    Name,
    Params { params: Vec<String> },
    CtorName { params: Vec<String> },
    Rhs { params: Vec<String> },
}

#[derive(Debug)]
enum DataState {
    Name,
    Params { params: Vec<String> },
    CtorName { params: Vec<String> },
    Fields { params: Vec<String> },
}

#[derive(Debug)]
enum OpaqueState {
    Name,
    Params { params: Vec<String> },
    CtorName { params: Vec<String> },
    Fields { params: Vec<String> },
    Rhs { params: Vec<String> },
}

#[derive(Debug)]
enum ClassState {
    Header {
        params: Vec<String>,
        in_super: bool,
    },
    MethodSig {
        params: Vec<String>,
    },
}

#[derive(Debug)]
struct ImplFrame {
    start_idx: usize,
    classes: Vec<String>,
    vars: Vec<String>,
    qualifier: Option<String>,
    phase: ImplPhase,
    has_arg: bool,
    last_header_end: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ImplPhase {
    Class,
    Head,
    Body,
    MethodWord,
    NewtypeEq,
}

pub(super) fn walk_full(
    tokens: &[Token],
    cursor_idx: usize,
    source_and_offset: Option<(&str, usize)>,
) -> Walk {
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

    let limit = cursor_idx.min(tokens.len());
    let mut stack: Vec<Frame> = Vec::new();
    let mut i = 0;

    while i < limit {
        let tok = &tokens[i];
        if matches!(tok.kind, TokenKind::Doc(_) | TokenKind::Eof) {
            i += 1;
            continue;
        }

        // Recover if an unclosed top-level declaration is followed by a column-0 top-level directive.
        if tok.line_start && tok.col == 0 && !stack.is_empty() && !in_delimiter(&stack) {
            let should_recover = match &tok.kind {
                TokenKind::Sym(dir) => match stack.last() {
                    Some(
                        Frame::Def(DefState::Body)
                        | Frame::Val(ValState::Body)
                        | Frame::Run
                        | Frame::Test(TestState::Body),
                    ) => NON_LOCAL_DIRECTIVES.contains(&dir.as_str()),
                    _ => TOP_DIRECTIVES.contains(&dir.as_str()),
                },
                TokenKind::Tail(dir) => PUB_DIRECTIVES.contains(&dir.as_str()),
                _ => false,
            };
            if should_recover {
                stack.clear();
            }
        }

        // Handle top-level (empty stack).
        if stack.is_empty() {
            match &tok.kind {
                TokenKind::Sym(dir) => {
                    if let Some(frame) = start_top_directive(dir, false, tokens, i) {
                        stack.push(frame);
                    }
                }
                TokenKind::Tail(dir) => {
                    if let Some(frame) = start_top_directive(dir, true, tokens, i) {
                        stack.push(frame);
                    }
                }
                _ => {}
            }
            i += 1;
            continue;
        }

        // Handle delimiter frames first.
        match stack.last_mut().unwrap() {
            Frame::ParenSig { vars, depth } => {
                match &tok.kind {
                    TokenKind::LParen => *depth += 1,
                    TokenKind::RParen => {
                        if *depth == 0 {
                            stack.pop();
                        } else {
                            *depth -= 1;
                        }
                    }
                    TokenKind::Ident(name) if is_lower(name) => {
                        if !vars.contains(name) {
                            vars.push(name.clone());
                        }
                    }
                    _ => {}
                }
                i += 1;
                continue;
            }
            Frame::ParenType { vars, depth } => {
                match &tok.kind {
                    TokenKind::LParen => *depth += 1,
                    TokenKind::RParen => {
                        if *depth == 0 {
                            stack.pop();
                        } else {
                            *depth -= 1;
                        }
                    }
                    TokenKind::Ident(name) if is_lower(name) => {
                        if !vars.contains(name) {
                            vars.push(name.clone());
                        }
                    }
                    _ => {}
                }
                i += 1;
                continue;
            }
            Frame::ParenImplHead { depth } => {
                match &tok.kind {
                    TokenKind::LParen => *depth += 1,
                    TokenKind::RParen => {
                        let end = tok.span.end as usize;
                        if *depth == 0 {
                            stack.pop();
                            if let Some(Frame::Impl(imp)) = stack.last_mut() {
                                imp.last_header_end = end;
                            }
                        } else {
                            *depth -= 1;
                        }
                    }
                    TokenKind::Ident(name) if is_lower(name) => {
                        let name = name.clone();
                        let len = stack.len();
                        if len >= 2 {
                            if let Some(Frame::Impl(imp)) = stack.get_mut(len - 2) {
                                if !imp.vars.contains(&name) {
                                    imp.vars.push(name);
                                }
                            }
                        }
                    }
                    _ => {}
                }
                i += 1;
                continue;
            }
            Frame::Brace { .. } => {
                match &tok.kind {
                    TokenKind::RBrace => {
                        stack.pop();
                    }
                    TokenKind::LBrack => stack.push(Frame::Brack),
                    TokenKind::LAngle => stack.push(Frame::Angle),
                    TokenKind::LBrace => stack.push(Frame::Brace { open_idx: i }),
                    TokenKind::LParen => stack.push(Frame::ParenSig {
                        vars: Vec::new(),
                        depth: 0,
                    }),
                    TokenKind::Sym(dir) if is_local_directive_ahead(tokens, i) => {
                        if let Some(frame) = start_local_directive(dir) {
                            stack.push(frame);
                        }
                    }
                    _ => {}
                }
                i += 1;
                continue;
            }
            Frame::Brack => {
                match &tok.kind {
                    TokenKind::RBrack => {
                        stack.pop();
                    }
                    TokenKind::LBrack => stack.push(Frame::Brack),
                    TokenKind::LAngle => stack.push(Frame::Angle),
                    TokenKind::LBrace => stack.push(Frame::Brace { open_idx: i }),
                    TokenKind::LParen => stack.push(Frame::ParenSig {
                        vars: Vec::new(),
                        depth: 0,
                    }),
                    TokenKind::Sym(dir) if is_body_local_directive(tokens, i, limit) => {
                        if let Some(frame) = start_local_directive(dir) {
                            stack.push(frame);
                        }
                    }
                    _ => {}
                }
                i += 1;
                continue;
            }
            Frame::Angle => {
                match &tok.kind {
                    TokenKind::RAngle => {
                        if is_record_update_arrows(tokens, i) {
                            i += 2;
                            continue;
                        }
                        stack.pop();
                    }
                    TokenKind::LBrack => stack.push(Frame::Brack),
                    TokenKind::LAngle => stack.push(Frame::Angle),
                    TokenKind::LBrace => stack.push(Frame::Brace { open_idx: i }),
                    TokenKind::LParen => stack.push(Frame::ParenSig {
                        vars: Vec::new(),
                        depth: 0,
                    }),
                    TokenKind::Sym(dir) if is_body_local_directive(tokens, i, limit) => {
                        if let Some(frame) = start_local_directive(dir) {
                            stack.push(frame);
                        }
                    }
                    _ => {}
                }
                i += 1;
                continue;
            }
            _ => {}
        }

        // Declaration frames at delimiter depth 0.
        match stack.last_mut().unwrap() {
            Frame::Language => {
                if matches!(tok.kind, TokenKind::Semi) {
                    stack.pop();
                }
            }
            Frame::Use(state) => match state {
                UseState::Path => match &tok.kind {
                    TokenKind::String(path) => {
                        *state = UseState::Items {
                            path: path.clone(),
                            path_idx: i,
                            closed: false,
                            has_ident: false,
                        };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                UseState::Items {
                    closed, has_ident, ..
                } => match &tok.kind {
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    TokenKind::Star => {
                        *closed = true;
                    }
                    TokenKind::Sym(_) => {
                        if !*has_ident {
                            *closed = true;
                        }
                    }
                    TokenKind::Ident(_) => {
                        *has_ident = true;
                    }
                    _ => {}
                },
            },
            Frame::Def(state) => match state {
                DefState::Name => match &tok.kind {
                    TokenKind::Ident(_) => *state = DefState::BeforeSig,
                    TokenKind::LParen => {
                        *state = DefState::Body;
                        stack.push(Frame::ParenSig {
                            vars: Vec::new(),
                            depth: 0,
                        });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                DefState::BeforeSig => match &tok.kind {
                    TokenKind::LParen => {
                        *state = DefState::Body;
                        stack.push(Frame::ParenSig {
                            vars: Vec::new(),
                            depth: 0,
                        });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                DefState::Body => {
                    if step_body_token(tokens, i, limit, &mut stack) {
                        i += 2;
                        continue;
                    }
                }
            },
            Frame::Val(state) => match state {
                ValState::Name => match &tok.kind {
                    TokenKind::Ident(_) => *state = ValState::BeforeSig,
                    TokenKind::LParen => {
                        *state = ValState::Body;
                        stack.push(Frame::ParenSig {
                            vars: Vec::new(),
                            depth: 0,
                        });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                ValState::BeforeSig => match &tok.kind {
                    TokenKind::LParen => {
                        *state = ValState::Body;
                        stack.push(Frame::ParenSig {
                            vars: Vec::new(),
                            depth: 0,
                        });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                ValState::Body => {
                    if step_body_token(tokens, i, limit, &mut stack) {
                        i += 2;
                        continue;
                    }
                }
            },
            Frame::Run => {
                if step_body_token(tokens, i, limit, &mut stack) {
                    i += 2;
                    continue;
                }
            }
            Frame::Test(state) => match state {
                TestState::Name => match &tok.kind {
                    TokenKind::String(_) => *state = TestState::BeforePicture,
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                TestState::BeforePicture => match &tok.kind {
                    TokenKind::LAngle => {
                        *state = TestState::Body;
                        stack.push(Frame::Angle);
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                TestState::Body => {
                    if step_body_token(tokens, i, limit, &mut stack) {
                        i += 2;
                        continue;
                    }
                }
            },
            Frame::Foreign(state) => match state {
                ForeignState::Name => match &tok.kind {
                    TokenKind::Ident(name) if is_upper(name) => {
                        *state = ForeignState::TypeParams;
                    }
                    TokenKind::Ident(_) => {
                        *state = ForeignState::WordSig;
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                ForeignState::TypeParams => {
                    if matches!(tok.kind, TokenKind::Semi) {
                        stack.pop();
                    }
                }
                ForeignState::WordSig => match &tok.kind {
                    TokenKind::LParen => {
                        stack.push(Frame::ParenSig {
                            vars: Vec::new(),
                            depth: 0,
                        });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
            },
            Frame::Alias(state) => match state {
                AliasState::Name => match &tok.kind {
                    TokenKind::Ident(_) => *state = AliasState::Params { params: Vec::new() },
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                AliasState::Params { params } => match &tok.kind {
                    TokenKind::Ident(p) if is_lower(p) => {
                        if !params.contains(p) {
                            params.push(p.clone());
                        }
                    }
                    TokenKind::Eq => {
                        let params = std::mem::take(params);
                        *state = AliasState::Rhs { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                AliasState::Rhs { params } => match &tok.kind {
                    TokenKind::LParen => {
                        let vars = params.clone();
                        stack.push(Frame::ParenType { vars, depth: 0 });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
            },
            Frame::Newtype(state) => match state {
                NewtypeState::Name => match &tok.kind {
                    TokenKind::Ident(_) => *state = NewtypeState::Params { params: Vec::new() },
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                NewtypeState::Params { params } => match &tok.kind {
                    TokenKind::Ident(p) if is_lower(p) => {
                        if !params.contains(p) {
                            params.push(p.clone());
                        }
                    }
                    TokenKind::Eq => {
                        let params = std::mem::take(params);
                        *state = NewtypeState::Rhs { params };
                    }
                    TokenKind::Pipe => {
                        let params = std::mem::take(params);
                        *state = NewtypeState::CtorName { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                NewtypeState::CtorName { params } => match &tok.kind {
                    TokenKind::Ident(_) => {
                        let params = std::mem::take(params);
                        *state = NewtypeState::Rhs { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                NewtypeState::Rhs { params } => match &tok.kind {
                    TokenKind::LParen => {
                        let vars = params.clone();
                        stack.push(Frame::ParenType { vars, depth: 0 });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
            },
            Frame::Data(state) => match state {
                DataState::Name => match &tok.kind {
                    TokenKind::Ident(_) => *state = DataState::Params { params: Vec::new() },
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                DataState::Params { params } => match &tok.kind {
                    TokenKind::Ident(p) if is_lower(p) => {
                        if !params.contains(p) {
                            params.push(p.clone());
                        }
                    }
                    TokenKind::Pipe => {
                        let params = std::mem::take(params);
                        *state = DataState::CtorName { params };
                    }
                    TokenKind::Sym(_) => {
                        let params = std::mem::take(params);
                        *state = DataState::Fields { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                DataState::CtorName { params } => match &tok.kind {
                    TokenKind::Ident(_) => {
                        let params = std::mem::take(params);
                        *state = DataState::Fields { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                DataState::Fields { params } => match &tok.kind {
                    TokenKind::Pipe => {
                        let params = std::mem::take(params);
                        *state = DataState::CtorName { params };
                    }
                    TokenKind::LParen => {
                        let vars = params.clone();
                        stack.push(Frame::ParenType { vars, depth: 0 });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
            },
            Frame::Opaque(state) => match state {
                OpaqueState::Name => match &tok.kind {
                    TokenKind::Ident(_) => *state = OpaqueState::Params { params: Vec::new() },
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                OpaqueState::Params { params } => match &tok.kind {
                    TokenKind::Ident(p) if is_lower(p) => {
                        if !params.contains(p) {
                            params.push(p.clone());
                        }
                    }
                    TokenKind::Eq => {
                        let params = std::mem::take(params);
                        *state = OpaqueState::Rhs { params };
                    }
                    TokenKind::Pipe => {
                        let params = std::mem::take(params);
                        *state = OpaqueState::CtorName { params };
                    }
                    TokenKind::Sym(_) => {
                        let params = std::mem::take(params);
                        *state = OpaqueState::Fields { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                OpaqueState::CtorName { params } => match &tok.kind {
                    TokenKind::Ident(_) => {
                        let params = std::mem::take(params);
                        *state = OpaqueState::Fields { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                OpaqueState::Fields { params } => match &tok.kind {
                    TokenKind::Pipe => {
                        let params = std::mem::take(params);
                        *state = OpaqueState::CtorName { params };
                    }
                    TokenKind::LParen => {
                        let vars = params.clone();
                        stack.push(Frame::ParenType { vars, depth: 0 });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                OpaqueState::Rhs { params } => match &tok.kind {
                    TokenKind::LParen => {
                        let vars = params.clone();
                        stack.push(Frame::ParenType { vars, depth: 0 });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
            },
            Frame::Class(state) => match state {
                ClassState::Header { params, in_super } => match &tok.kind {
                    TokenKind::FatArrow => {
                        params.clear();
                        *in_super = false;
                    }
                    TokenKind::Ident(p) if is_lower(p) => {
                        if !*in_super && !params.contains(p) {
                            params.push(p.clone());
                        }
                    }
                    TokenKind::Sym(_) => {
                        let params = std::mem::take(params);
                        *state = ClassState::MethodSig { params };
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
                ClassState::MethodSig { params } => match &tok.kind {
                    TokenKind::LParen => {
                        let vars = params.clone();
                        stack.push(Frame::ParenSig { vars, depth: 0 });
                    }
                    TokenKind::Semi => {
                        stack.pop();
                    }
                    _ => {}
                },
            },
            Frame::Impl(imp) => {
                if matches!(tok.kind, TokenKind::Semi) {
                    stack.pop();
                } else {
                    let next = tokens.get(i + 1);
                    match imp.phase {
                        ImplPhase::Class => match &tok.kind {
                            TokenKind::Ident(name) if glued_slash(tok, next.as_ref()) => {
                                imp.qualifier = Some(name.clone());
                                imp.last_header_end = tok.span.end as usize;
                            }
                            TokenKind::Slash => {
                                imp.last_header_end = tok.span.end as usize;
                            }
                            TokenKind::Ident(name) => {
                                let full = match imp.qualifier.take() {
                                    Some(alias) => format!("{alias}/{name}"),
                                    None => name.clone(),
                                };
                                imp.classes.push(full);
                                imp.has_arg = false;
                                imp.last_header_end = tok.span.end as usize;
                                imp.phase = ImplPhase::Head;
                            }
                            TokenKind::EqEq => imp.phase = ImplPhase::NewtypeEq,
                            TokenKind::Sym(_) => imp.phase = ImplPhase::MethodWord,
                            _ => {}
                        },
                        ImplPhase::Head => match &tok.kind {
                            TokenKind::LParen => {
                                imp.has_arg = true;
                                imp.last_header_end = tok.span.end as usize;
                                stack.push(Frame::ParenImplHead { depth: 0 });
                            }
                            TokenKind::Comma => {
                                imp.qualifier = None;
                                imp.last_header_end = tok.span.end as usize;
                                imp.phase = ImplPhase::Class;
                            }
                            TokenKind::FatArrow => {
                                imp.classes.clear();
                                imp.qualifier = None;
                                imp.has_arg = false;
                                imp.last_header_end = tok.span.end as usize;
                                imp.phase = ImplPhase::Class;
                            }
                            TokenKind::EqEq => imp.phase = ImplPhase::NewtypeEq,
                            TokenKind::Sym(_) => imp.phase = ImplPhase::MethodWord,
                            TokenKind::Ident(name) => {
                                imp.has_arg = true;
                                imp.last_header_end = tok.span.end as usize;
                                if is_lower(name) && !imp.vars.contains(name) {
                                    imp.vars.push(name.clone());
                                }
                            }
                            TokenKind::Slash => {
                                imp.last_header_end = tok.span.end as usize;
                            }
                            _ => {}
                        },
                        ImplPhase::Body => {
                            if matches!(tok.kind, TokenKind::Sym(_)) {
                                imp.phase = ImplPhase::MethodWord;
                            }
                        }
                        ImplPhase::MethodWord => match &tok.kind {
                            TokenKind::LBrack => {
                                imp.phase = ImplPhase::Body;
                                stack.push(Frame::Brack);
                            }
                            TokenKind::Ident(_) if glued_slash(tok, next.as_ref()) => {}
                            TokenKind::Slash => {}
                            TokenKind::Ident(_) => {
                                imp.phase = ImplPhase::Body;
                            }
                            TokenKind::Sym(_) => {}
                            _ => {}
                        },
                        ImplPhase::NewtypeEq => {}
                    }
                }
            }
            Frame::Brack
            | Frame::Angle
            | Frame::Brace { .. }
            | Frame::ParenSig { .. }
            | Frame::ParenType { .. }
            | Frame::ParenImplHead { .. } => unreachable!(),
        }
        i += 1;
    }

    // Translate the final frame stack into `Walk`.
    match stack.last() {
        None => {
            walked.state = Place::Top;
        }
        Some(Frame::Language) => {
            walked.state = Place::DeclParams;
        }
        Some(Frame::Use(UseState::Path)) => {
            walked.state = Place::UsePath;
        }
        Some(Frame::Use(UseState::Items {
            path,
            path_idx,
            closed,
            ..
        })) => {
            walked.state = Place::ImportList;
            walked.path = path.clone();
            walked.closed = *closed;
            walked.seen = collect_import_seen(tokens, *path_idx + 1, cursor_idx);
        }
        Some(
            Frame::Def(DefState::Name)
            | Frame::Val(ValState::Name)
            | Frame::Foreign(ForeignState::Name)
            | Frame::Alias(AliasState::Name)
            | Frame::Newtype(NewtypeState::Name)
            | Frame::Data(DataState::Name)
            | Frame::Opaque(OpaqueState::Name),
        ) => {
            walked.state = Place::DeclName;
        }
        Some(
            Frame::Def(DefState::BeforeSig)
            | Frame::Val(ValState::BeforeSig)
            | Frame::Foreign(ForeignState::TypeParams | ForeignState::WordSig)
            | Frame::Alias(AliasState::Params { .. })
            | Frame::Newtype(NewtypeState::Params { .. })
            | Frame::Data(DataState::Params { .. })
            | Frame::Opaque(OpaqueState::Params { .. })
            | Frame::Class(ClassState::MethodSig { .. }),
        ) => {
            walked.state = Place::DeclParams;
        }
        Some(Frame::Class(ClassState::Header { in_super, .. })) => {
            walked.state = if *in_super {
                Place::InstanceClass
            } else {
                Place::DeclName
            };
        }
        Some(Frame::Test(TestState::Name | TestState::BeforePicture)) => {
            walked.state = Place::TestName;
        }
        Some(
            Frame::Alias(AliasState::Rhs { params })
            | Frame::Newtype(NewtypeState::Rhs { params })
            | Frame::Opaque(OpaqueState::Rhs { params }),
        ) => {
            walked.state = Place::TypeExpr;
            walked.vars = params.clone();
        }
        Some(
            Frame::Newtype(NewtypeState::CtorName { params })
            | Frame::Data(DataState::CtorName { params })
            | Frame::Opaque(OpaqueState::CtorName { params }),
        ) => {
            walked.state = Place::DataCtor;
            walked.params = params.clone();
        }
        Some(Frame::Data(DataState::Fields { params }) | Frame::Opaque(OpaqueState::Fields { params })) => {
            walked.state = Place::DataFields;
            walked.params = params.clone();
        }
        Some(Frame::ParenSig { vars, .. }) => {
            walked.state = Place::Signature;
            walked.vars = vars.clone();
        }
        Some(Frame::ParenType { vars, .. }) => {
            walked.state = Place::TypeExpr;
            walked.vars = vars.clone();
        }
        Some(Frame::ParenImplHead { .. }) => {
            walked.state = Place::InstanceHead;
            if stack.len() >= 2 {
                if let Some(Frame::Impl(imp)) = stack.get(stack.len() - 2) {
                    walked.classes = imp.classes.clone();
                    walked.vars = imp.vars.clone();
                }
            }
        }
        Some(Frame::Impl(imp)) => {
            walked.classes = imp.classes.clone();
            walked.vars = imp.vars.clone();
            walked.bound = collect_impl_bound(tokens, imp.start_idx, cursor_idx);
            walked.state = match imp.phase {
                ImplPhase::Class => Place::InstanceClass,
                ImplPhase::Head => {
                    let on_new_line = if let Some((source, offset)) = source_and_offset {
                        imp.last_header_end <= offset
                            && source[imp.last_header_end..offset].contains('\n')
                    } else {
                        tokens
                            .get(cursor_idx)
                            .is_some_and(|t| !matches!(t.kind, TokenKind::Eof) && t.line_start)
                    };
                    if imp.has_arg && on_new_line {
                        Place::InstanceBody
                    } else {
                        Place::InstanceHead
                    }
                }
                ImplPhase::Body => Place::InstanceBody,
                ImplPhase::MethodWord => Place::InstanceWord,
                ImplPhase::NewtypeEq => Place::DeclParams,
            };
        }
        Some(Frame::Brace { open_idx }) => {
            let open = *open_idx;
            walked.state = Place::Record;
            walked.record_open = tokens[open].span.start as usize;
            let after_brace = skip_balanced(tokens, open, &TokenKind::LBrace, &TokenKind::RBrace);
            let end_idx = after_brace.map(|p| p - 1).unwrap_or(tokens.len());
            walked.seen = collect_record_fields(tokens, open + 1, end_idx, cursor_idx);
            if let Some(after) = after_brace {
                walked.record_ctor = read_ctor_after(tokens, after);
            }
        }
        Some(Frame::Angle) => {
            if !set_record_target_if_after_rbrace(tokens, cursor_idx, &mut walked) {
                walked.state = Place::ProbePicture;
            }
        }
        Some(Frame::Def(DefState::Body) | Frame::Val(ValState::Body) | Frame::Run | Frame::Test(TestState::Body) | Frame::Brack) => {
            if !set_record_target_if_after_rbrace(tokens, cursor_idx, &mut walked) {
                walked.state = Place::Body;
            }
        }
    }

    walked
}

fn in_delimiter(stack: &[Frame]) -> bool {
    stack.iter().any(|frame| {
        matches!(
            frame,
            Frame::Brack
                | Frame::Angle
                | Frame::Brace { .. }
                | Frame::ParenSig { .. }
                | Frame::ParenType { .. }
                | Frame::ParenImplHead { .. }
        )
    })
}

fn start_top_directive(dir: &str, is_pub: bool, tokens: &[Token], index: usize) -> Option<Frame> {
    Some(match (dir, is_pub) {
        ("language", false) => Frame::Language,
        ("use", _) => Frame::Use(UseState::Path),
        ("def", _) => Frame::Def(DefState::Name),
        ("val" | "var", _) => Frame::Val(ValState::Name),
        ("run", false) => Frame::Run,
        ("test" | "example", false) => Frame::Test(TestState::Name),
        ("foreign", _) => Frame::Foreign(ForeignState::Name),
        ("alias", _) => Frame::Alias(AliasState::Name),
        ("newtype", _) => Frame::Newtype(NewtypeState::Name),
        ("data", _) => Frame::Data(DataState::Name),
        ("opaque", true) => Frame::Opaque(OpaqueState::Name),
        ("class", _) => Frame::Class(ClassState::Header {
            params: Vec::new(),
            in_super: fat_arrow_ahead_in_header(tokens, index + 1),
        }),
        ("impl", false) => Frame::Impl(ImplFrame {
            start_idx: index + 1,
            classes: Vec::new(),
            vars: Vec::new(),
            qualifier: None,
            phase: ImplPhase::Class,
            has_arg: false,
            last_header_end: tokens[index].span.end as usize,
        }),
        _ => return None,
    })
}

fn start_local_directive(dir: &str) -> Option<Frame> {
    Some(match dir {
        "def" => Frame::Def(DefState::Name),
        "data" => Frame::Data(DataState::Name),
        "newtype" => Frame::Newtype(NewtypeState::Name),
        "alias" => Frame::Alias(AliasState::Name),
        _ => return None,
    })
}

/// Process a token inside a body frame (`Def::Body`, `Val::Body`, `Run`, `Test::Body`).
/// Returns `true` when `i` should advance by 2 (for `} >>`).
fn step_body_token(tokens: &[Token], i: usize, limit: usize, stack: &mut Vec<Frame>) -> bool {
    match &tokens[i].kind {
        TokenKind::Semi => {
            stack.pop();
        }
        TokenKind::LBrack => stack.push(Frame::Brack),
        TokenKind::LAngle => stack.push(Frame::Angle),
        TokenKind::LBrace => stack.push(Frame::Brace { open_idx: i }),
        TokenKind::LParen => stack.push(Frame::ParenSig {
            vars: Vec::new(),
            depth: 0,
        }),
        TokenKind::RAngle if is_record_update_arrows(tokens, i) => {
            return true;
        }
        TokenKind::Sym(dir) if is_body_local_directive(tokens, i, limit) => {
            if let Some(frame) = start_local_directive(dir) {
                stack.push(frame);
            }
        }
        _ => {}
    }
    false
}

fn is_record_update_arrows(tokens: &[Token], i: usize) -> bool {
    i > 0
        && matches!(tokens[i - 1].kind, TokenKind::RBrace)
        && tokens.get(i + 1).is_some_and(|next| {
            matches!(next.kind, TokenKind::RAngle) && tokens[i].span.end == next.span.start
        })
}

fn is_var_sym(tokens: &[Token], index: usize) -> bool {
    let Some(next) = tokens.get(index + 1) else {
        return false;
    };
    match next.kind {
        TokenKind::Colon | TokenKind::Eq => true,
        TokenKind::LParen => skip_balanced(tokens, index + 1, &TokenKind::LParen, &TokenKind::RParen)
            .is_some_and(|after| matches!(tokens.get(after).map(|t| &t.kind), Some(TokenKind::Colon))),
        _ => false,
    }
}

fn is_local_directive_ahead(tokens: &[Token], index: usize) -> bool {
    let Some(TokenKind::Sym(dir)) = tokens.get(index).map(|t| &t.kind) else {
        return false;
    };
    if is_var_sym(tokens, index) {
        return false;
    }
    let next = tokens.get(index + 1).map(|t| &t.kind);
    match dir.as_str() {
        "def" => matches!(next, Some(TokenKind::Ident(_))),
        "data" | "newtype" | "alias" => {
            matches!(next, Some(TokenKind::Ident(n)) if is_upper(n))
        }
        _ => false,
    }
}

fn is_body_local_directive(tokens: &[Token], index: usize, limit: usize) -> bool {
    let Some(TokenKind::Sym(dir)) = tokens.get(index).map(|t| &t.kind) else {
        return false;
    };
    if !matches!(dir.as_str(), "def" | "data" | "newtype" | "alias") {
        return false;
    }
    if is_var_sym(tokens, index) {
        return false;
    }
    is_local_directive_ahead(tokens, index) || index + 1 == limit
}

fn fat_arrow_ahead_in_header(tokens: &[Token], start: usize) -> bool {
    let mut index = start;
    let mut depth = 0u32;
    while let Some(token) = tokens.get(index) {
        match token.kind {
            TokenKind::LParen => depth += 1,
            TokenKind::RParen => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            TokenKind::FatArrow if depth == 0 => return true,
            TokenKind::Sym(_) | TokenKind::EqEq | TokenKind::Semi | TokenKind::Eof
                if depth == 0 =>
            {
                return false;
            }
            _ => {}
        }
        index += 1;
    }
    false
}

fn set_record_target_if_after_rbrace(tokens: &[Token], cursor_idx: usize, walked: &mut Walk) -> bool {
    let Some(prev_idx) = cursor_idx.checked_sub(1) else {
        return false;
    };
    if !matches!(tokens.get(prev_idx).map(|t| &t.kind), Some(TokenKind::RBrace)) {
        return false;
    }
    let Some(brace_open) =
        find_matching_open(tokens, prev_idx, &TokenKind::LBrace, &TokenKind::RBrace)
    else {
        return false;
    };
    walked.state = Place::RecordTarget;
    walked.record_open = tokens[brace_open].span.start as usize;
    walked.seen = collect_record_fields(tokens, brace_open + 1, prev_idx, cursor_idx);
    true
}

fn collect_import_seen(tokens: &[Token], start: usize, cursor_idx: usize) -> Vec<String> {
    let mut seen = Vec::new();
    let mut i = start;
    while i < tokens.len() {
        let tok = &tokens[i];
        match &tok.kind {
            TokenKind::Semi | TokenKind::Eof => break,
            TokenKind::Sym(s)
                if tok.line_start && tok.col == 0 && TOP_DIRECTIVES.contains(&s.as_str()) =>
            {
                break;
            }
            TokenKind::Tail(s)
                if tok.line_start && tok.col == 0 && PUB_DIRECTIVES.contains(&s.as_str()) =>
            {
                break;
            }
            TokenKind::Ident(name) if i != cursor_idx => {
                if !seen.contains(name) {
                    seen.push(name.clone());
                }
            }
            _ => {}
        }
        i += 1;
    }
    seen
}

fn collect_impl_bound(tokens: &[Token], start: usize, cursor_idx: usize) -> Vec<String> {
    let mut bound = Vec::new();
    let mut depth = 0i32;
    let mut i = start;
    while i < tokens.len() {
        let tok = &tokens[i];
        match &tok.kind {
            TokenKind::Eof => break,
            TokenKind::Semi if depth == 0 => break,
            TokenKind::Sym(s)
                if depth == 0
                    && tok.line_start
                    && tok.col == 0
                    && TOP_DIRECTIVES.contains(&s.as_str()) =>
            {
                break;
            }
            TokenKind::Tail(s)
                if depth == 0
                    && tok.line_start
                    && tok.col == 0
                    && PUB_DIRECTIVES.contains(&s.as_str()) =>
            {
                break;
            }
            TokenKind::LBrack | TokenKind::LParen | TokenKind::LBrace | TokenKind::LAngle => {
                depth += 1;
            }
            TokenKind::RBrack | TokenKind::RParen | TokenKind::RBrace => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::RAngle => {
                if is_record_update_arrows(tokens, i) {
                    i += 2;
                    continue;
                }
                depth = depth.saturating_sub(1);
            }
            TokenKind::Sym(method) if depth == 0 && i != cursor_idx => {
                if !bound.contains(method) {
                    bound.push(method.clone());
                }
            }
            _ => {}
        }
        i += 1;
    }
    bound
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
            if matches!(close, TokenKind::RAngle) && is_record_update_arrows(tokens, i) {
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

/// Collect top-level `.field` names already assigned inside `{ ... }` (ignoring local `:`, `=`, directives).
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
                let next_is_decl = is_var_sym(tokens, abs) || is_local_directive_ahead(tokens, abs);
                if !next_is_decl && !out.contains(name) {
                    out.push(name.clone());
                }
            }
            _ => {}
        }
    }
    out
}

/// Read an uppercase (optionally `Alias/Ctor`) constructor name right after `}`.
fn read_ctor_after(tokens: &[Token], index: usize) -> Option<String> {
    let TokenKind::Ident(first) = &tokens.get(index)?.kind else {
        return None;
    };
    if !is_upper(first) {
        return None;
    }
    if glued_slash(&tokens[index], tokens.get(index + 1).as_ref()) {
        if let Some(TokenKind::Ident(member)) = tokens.get(index + 2).map(|t| &t.kind) {
            if is_upper(member) {
                return Some(format!("{first}/{member}"));
            }
        }
    }
    Some(first.clone())
}

/// `Alias/` with no space.
pub(super) fn glued_slash(token: &Token, next: Option<&&Token>) -> bool {
    next.is_some_and(|next| {
        matches!(next.kind, TokenKind::Slash) && token.span.end == next.span.start
    })
}

pub(super) fn is_partial(token: &Token, offset: usize) -> bool {
    let start = token.span.start as usize;
    let end = token.span.end as usize;
    if start >= end {
        return false;
    }
    match &token.kind {
        TokenKind::Ident(_)
        | TokenKind::Sym(_)
        | TokenKind::Tail(_)
        | TokenKind::Field(_)
        | TokenKind::Dot
        | TokenKind::All => start <= offset && offset <= end,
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
        TokenKind::Ident(_)
        | TokenKind::Sym(_)
        | TokenKind::Tail(_)
        | TokenKind::Field(_)
        | TokenKind::Dot
        | TokenKind::All => token.span,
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
