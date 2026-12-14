use std::collections::HashSet;

use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::lexer::tokenize;
use crate::paths::ParseMode;
use crate::span::Span;
use crate::token::{Token, TokenKind};
use crate::LANGUAGE_VERSION;

mod patterns;
mod scheme;
mod terms;
#[cfg(test)]
mod tests;

pub fn parse(source: &str, mode: ParseMode) -> Result<Module, Diagnostic> {
    let tokens = tokenize(source)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        last_span: Span::new(0, 0),
        mode,
        recover: false,
        errors: Vec::new(),
    };
    parser.parse_module()
}

/// Editor-oriented parser that recovers across top-level declaration errors so
/// valid declarations above and below a syntax error are still checked and hovered.
pub fn parse_recovering(source: &str, mode: ParseMode) -> (Option<Module>, Vec<Diagnostic>) {
    let tokens = match tokenize(source) {
        Ok(tokens) => tokens,
        Err(error) => return (None, vec![error]),
    };
    let mut parser = Parser {
        tokens,
        pos: 0,
        last_span: Span::new(0, 0),
        mode,
        recover: true,
        errors: Vec::new(),
    };
    match parser.parse_module() {
        Ok(module) => (Some(module), parser.errors),
        Err(error) => {
            parser.errors.push(error);
            (None, parser.errors)
        }
    }
}

pub(crate) struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    last_span: Span,
    mode: ParseMode,
    recover: bool,
    errors: Vec<Diagnostic>,
}

const TOP_DIRECTIVES: &[&str] = &[
    "use", "def", "val", "var", "run", "data", "newtype", "opaque", "alias", "class", "impl",
    "foreign", "test", "example", "language",
];

const PUB_DIRECTIVES: &[&str] = &[
    "use", "def", "val", "var", "data", "newtype", "opaque", "alias", "class", "foreign",
];

impl Parser {
    fn parse_module(&mut self) -> Result<Module, Diagnostic> {
        let start = self.cur().span;
        let language = if matches!(&self.cur().kind, TokenKind::Sym(s) if s == "language") {
            let lang_span = self.cur().span;
            self.bump();
            if self.mode != ParseMode::Interface {
                return Err(self.error_at(lang_span, Error::LanguageDirectiveInSource));
            }
            let version = match &self.cur().kind {
                TokenKind::Number(text) => text
                    .parse::<u32>()
                    .map_err(|_| self.error(Error::ExpectedLanguageVersion))?,
                _ => return Err(self.error(Error::ExpectedLanguageVersion)),
            };
            let version_span = self.cur().span;
            self.bump();
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            if version > LANGUAGE_VERSION {
                return Err(self.error_at(
                    version_span,
                    Error::LanguageTooNew {
                        version,
                        compiler: LANGUAGE_VERSION,
                    },
                ));
            }
            Some(version)
        } else {
            if self.mode == ParseMode::Interface {
                return Err(self.error(Error::ExpectedLanguageDirective));
            }
            None
        };

        let mut exported_names: Vec<ExportedName> = Vec::new();
        let mut first_pub_span: Option<Span> = None;
        let mut imports = Vec::new();
        let mut items = Vec::new();
        let mut seen_defs = HashSet::new();
        let mut seen_types = HashSet::new();
        let mut seen_classes = HashSet::new();
        let mut seen_ctors = HashSet::new();

        while !self.is_eof() {
            let item_start = self.pos;
            let doc_span = self.cur().span;
            let doc = self.take_doc();
            if self.is_eof() {
                break;
            }
            let step: Result<(), Diagnostic> = (|| {
                let decl_start = self.cur().span;
                let (dir, is_pub) = match self.cur().kind.clone() {
                    TokenKind::Sym(dir) => (dir, false),
                    TokenKind::Tail(dir) => {
                        if first_pub_span.is_none() {
                            first_pub_span = Some(decl_start);
                        }
                        (dir, true)
                    }
                    _ => return Err(self.error(Error::ExpectedDeclaration)),
                };

                match dir.as_str() {
                    "language" => {
                        return Err(self.error(Error::LanguageDirectiveInSource));
                    }
                    "use" => {
                        if !doc.is_empty() {
                            return Err(self.error_at(doc_span, Error::DocNotOnDeclaration));
                        }
                        self.bump();
                        imports.push(self.parse_use(decl_start, is_pub)?);
                    }
                    "def" => {
                        self.bump();
                        let (mut def, stack_expr) = self.parse_def_body(decl_start, doc)?;
                        if !seen_defs.insert(def.name.clone()) {
                            return Err(self.error_at(
                                def.name_span,
                                Error::DuplicateDefinition(def.name.clone()),
                            ));
                        }
                        if is_pub {
                            push_export(&mut exported_names, def.name_span, &def.name);
                        }
                        if let Some(mut expr_terms) = stack_expr {
                            def.from_stack = true;
                            def.has_body = false;
                            let span = def.span;
                            expr_terms.push(self.term(span, TermNode::LocalDef(Box::new(def))));
                            items.push(Item::Exec(expr_terms));
                        } else {
                            items.push(Item::Def(def));
                        }
                    }
                    "val" | "var" => {
                        let mutable = dir == "var";
                        self.bump();
                        let item = self.parse_val_or_var(
                            decl_start,
                            mutable,
                            doc,
                            is_pub,
                            &mut exported_names,
                            &mut seen_defs,
                        )?;
                        items.push(item);
                    }
                    "run" => {
                        if is_pub || self.mode == ParseMode::Interface {
                            return Err(self.error(Error::ExpectedDeclaration));
                        }
                        if !doc.is_empty() {
                            return Err(self.error_at(doc_span, Error::DocNotOnDeclaration));
                        }
                        self.bump();
                        let terms = self.parse_terms_until_semi(decl_start)?;
                        items.push(Item::Exec(terms));
                    }
                    "data" => {
                        self.bump();
                        let mut data = self.parse_data_decl(decl_start, false)?;
                        data.doc = doc;
                        if !seen_types.insert(data.name.clone()) {
                            return Err(self.error_at(
                                data.name_span,
                                Error::DuplicateDefinition(data.name.clone()),
                            ));
                        }
                        for ctor in &data.ctors {
                            if !seen_ctors.insert(ctor.name.clone()) {
                                return Err(self.error_at(
                                    ctor.span,
                                    Error::DuplicateDefinition(ctor.name.clone()),
                                ));
                            }
                        }
                        if is_pub {
                            push_export(&mut exported_names, data.name_span, &data.name);
                            for ctor in &data.ctors {
                                push_export(&mut exported_names, ctor.span, &ctor.name);
                            }
                        }
                        items.push(Item::Data(data));
                    }
                    "newtype" => {
                        self.bump();
                        let mut data = self.parse_newtype_decl(decl_start, false)?;
                        data.doc = doc;
                        if !seen_types.insert(data.name.clone()) {
                            return Err(self.error_at(
                                data.name_span,
                                Error::DuplicateDefinition(data.name.clone()),
                            ));
                        }
                        for ctor in &data.ctors {
                            if !seen_ctors.insert(ctor.name.clone()) {
                                return Err(self.error_at(
                                    ctor.span,
                                    Error::DuplicateDefinition(ctor.name.clone()),
                                ));
                            }
                        }
                        if is_pub {
                            push_export(&mut exported_names, data.name_span, &data.name);
                            for ctor in &data.ctors {
                                push_export(&mut exported_names, ctor.span, &ctor.name);
                            }
                        }
                        items.push(Item::Data(data));
                    }
                    "opaque" => {
                        if !is_pub {
                            return Err(self.error(Error::ExpectedDeclaration));
                        }
                        self.bump();
                        let mut data = self.parse_opaque_decl(decl_start)?;
                        data.doc = doc;
                        if !seen_types.insert(data.name.clone()) {
                            return Err(self.error_at(
                                data.name_span,
                                Error::DuplicateDefinition(data.name.clone()),
                            ));
                        }
                        for ctor in &data.ctors {
                            if !seen_ctors.insert(ctor.name.clone()) {
                                return Err(self.error_at(
                                    ctor.span,
                                    Error::DuplicateDefinition(ctor.name.clone()),
                                ));
                            }
                        }
                        push_export(&mut exported_names, data.name_span, &data.name);
                        items.push(Item::Data(data));
                    }
                    "alias" => {
                        self.bump();
                        let mut syn = self.parse_alias_decl(decl_start)?;
                        syn.doc = doc;
                        if !seen_types.insert(syn.name.clone()) {
                            return Err(self.error_at(
                                syn.name_span,
                                Error::DuplicateDefinition(syn.name.clone()),
                            ));
                        }
                        if is_pub {
                            push_export(&mut exported_names, syn.name_span, &syn.name);
                        }
                        items.push(Item::Synonym(syn));
                    }
                    "class" => {
                        self.bump();
                        let mut class = self.parse_class_decl(decl_start)?;
                        class.doc = doc;
                        if !seen_classes.insert(class.name.clone()) {
                            return Err(self.error_at(
                                class.name_span,
                                Error::DuplicateDefinition(class.name.clone()),
                            ));
                        }
                        for method in &class.methods {
                            if !seen_defs.insert(method.name.clone()) {
                                return Err(self.error_at(
                                    method.name_span,
                                    Error::DuplicateDefinition(method.name.clone()),
                                ));
                            }
                        }
                        if is_pub {
                            push_export(&mut exported_names, class.name_span, &class.name);
                            for method in &class.methods {
                                push_export(&mut exported_names, method.name_span, &method.name);
                            }
                        }
                        items.push(Item::Class(class));
                    }
                    "impl" => {
                        if is_pub {
                            return Err(self.error(Error::ExpectedDeclaration));
                        }
                        if !doc.is_empty() {
                            return Err(self.error_at(doc_span, Error::DocNotOnDeclaration));
                        }
                        self.bump();
                        items.push(Item::Instance(self.parse_instance_decl(decl_start)?));
                    }
                    "foreign" => {
                        self.bump();
                        if self.is_upper_ident() {
                            let mut data = self.parse_foreign_data(decl_start)?;
                            data.doc = doc;
                            if !seen_types.insert(data.name.clone()) {
                                return Err(self.error_at(
                                    data.name_span,
                                    Error::DuplicateDefinition(data.name.clone()),
                                ));
                            }
                            if is_pub {
                                push_export(&mut exported_names, data.name_span, &data.name);
                            }
                            items.push(Item::Data(data));
                        } else {
                            let mut def = self.parse_foreign_def(decl_start)?;
                            def.doc = doc;
                            if !seen_defs.insert(def.name.clone()) {
                                return Err(self.error_at(
                                    def.name_span,
                                    Error::DuplicateDefinition(def.name.clone()),
                                ));
                            }
                            if is_pub {
                                push_export(&mut exported_names, def.name_span, &def.name);
                            }
                            items.push(Item::Def(def));
                        }
                    }
                    "test" | "example" => {
                        if is_pub {
                            return Err(self.error(Error::ExpectedDeclaration));
                        }
                        let example = dir == "example";
                        self.bump();
                        let mut probe = self.parse_probe(decl_start, example)?;
                        probe.doc = doc;
                        items.push(Item::Probe(probe));
                    }
                    _ => return Err(self.error(Error::ExpectedDeclaration)),
                }
                Ok(())
            })();
            if let Err(error) = step {
                if !self.recover {
                    return Err(error);
                }
                self.errors.push(error);
                self.recover_top_level(item_start);
            }
        }

        let exports = if exported_names.is_empty() {
            Exports::Closed
        } else {
            Exports::List(PublicList {
                span: first_pub_span.unwrap_or(start),
                names: exported_names,
            })
        };

        Ok(Module {
            span: start.merge(self.last_span),
            language,
            exports,
            imports,
            items,
        })
    }

    fn recover_top_level(&mut self, item_start: usize) {
        if self.pos <= item_start && !self.is_eof() {
            self.bump();
        }
        let mut depth = 0u32;
        while !self.is_eof() {
            if depth == 0 && self.eat(&TokenKind::Semi) {
                return;
            }
            if depth == 0
                && self.cur().line_start
                && (matches!(&self.cur().kind, TokenKind::Sym(s) if TOP_DIRECTIVES.contains(&s.as_str()))
                    || matches!(&self.cur().kind, TokenKind::Tail(s) if PUB_DIRECTIVES.contains(&s.as_str())))
            {
                return;
            }
            match self.cur().kind {
                TokenKind::LParen | TokenKind::LBrack | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBrack | TokenKind::RBrace => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
            self.bump();
        }
    }

    /// `..opaque Name params = Type ;` (opaque newtype) or
    /// `..opaque Name params .f T ... ;` / `| Ctor ... ;` / `;` (opaque data).
    fn parse_opaque_decl(&mut self, _start: Span) -> Result<Data, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedTypeName)?;
        let params = self.parse_type_params()?;
        if self.eat(&TokenKind::Eq) {
            let ty = self.parse_type_expr(&[TokenKind::Semi])?;
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            return Ok(Data {
                name_span,
                name: name.clone(),
                params,
                ctors: vec![Ctor {
                    span: name_span,
                    name,
                    fields: vec![CtorField { name: None, ty }],
                }],
                foreign: false,
                newtype: true,
                opaque: true,
                doc: String::new(),
            });
        }
        let mut ctors = Vec::new();
        if self.eat(&TokenKind::Semi) {
            return Ok(Data {
                name_span,
                name,
                params,
                ctors,
                foreign: false,
                newtype: false,
                opaque: true,
                doc: String::new(),
            });
        }
        if matches!(self.cur().kind, TokenKind::Sym(_)) {
            let fields = self.parse_named_ctor_fields(&[TokenKind::Semi])?;
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            ctors.push(Ctor {
                span: name_span,
                name: name.clone(),
                fields,
            });
            return Ok(Data {
                name_span,
                name,
                params,
                ctors,
                foreign: false,
                newtype: false,
                opaque: true,
                doc: String::new(),
            });
        }
        if !self.is(TokenKind::Pipe) {
            return Err(self.error(Error::ExpectedConstructor));
        }
        while self.eat(&TokenKind::Pipe) {
            let ctor_span = self.cur().span;
            let ctor_name = self.expect_upper(Error::ExpectedConstructor)?;
            let fields = if matches!(self.cur().kind, TokenKind::Sym(_)) {
                self.parse_named_ctor_fields(&[TokenKind::Pipe, TokenKind::Semi])?
            } else {
                let mut pos_fields = Vec::new();
                while !self.is(TokenKind::Pipe) && !self.is(TokenKind::Semi) && !self.is_eof() {
                    if matches!(self.cur().kind, TokenKind::Sym(_)) {
                        return Err(self.error(Error::ExpectedFieldName));
                    }
                    pos_fields.push(CtorField {
                        name: None,
                        ty: self.parse_type_item()?,
                    });
                }
                pos_fields
            };
            ctors.push(Ctor {
                span: ctor_span,
                name: ctor_name,
                fields,
            });
        }
        self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
        Ok(Data {
            name_span,
            name,
            params,
            ctors,
            foreign: false,
            newtype: false,
            opaque: true,
            doc: String::new(),
        })
    }

    fn take_doc(&mut self) -> String {
        let mut lines = Vec::new();
        while let TokenKind::Doc(text) = &self.cur().kind {
            lines.push(text.clone());
            self.bump();
        }
        lines.join("\n")
    }

    /// `.use "Mod" a b ;` / `.use "Mod" old .new ;` / `.use "Mod" .Alias ;` / `.use "Mod" * ;` / `.use "Mod" ;`
    fn parse_use(&mut self, start: Span, reexport: bool) -> Result<Import, Diagnostic> {
        let path_span = self.cur().span;
        let TokenKind::String(path) = self.cur().kind.clone() else {
            return Err(self.error(Error::ExpectedImportPath));
        };
        self.bump();
        let kind = if self.eat(&TokenKind::Semi) {
            return Ok(Import {
                span: start.merge(self.last_span),
                path,
                kind: ImportKind::List(Vec::new()),
                reexport,
            });
        } else if self.eat(&TokenKind::Star) {
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            return Ok(Import {
                span: start.merge(self.last_span),
                path,
                kind: ImportKind::All,
                reexport,
            });
        } else if let TokenKind::Sym(name) = self.cur().kind.clone() {
            let alias_span = self.cur().span;
            if !is_upper(&name) || name.contains('/') {
                return Err(self.error_at(alias_span, Error::TypeConstructorCase));
            }
            self.bump();
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            return Ok(Import {
                span: start.merge(self.last_span),
                path,
                kind: ImportKind::Alias {
                    name,
                    span: alias_span,
                },
                reexport,
            });
        } else {
            let mut names = Vec::new();
            let mut seen_local = HashSet::new();
            while !self.eat(&TokenKind::Semi) {
                if self.is_eof() {
                    return Err(self.error_at(path_span, Error::ExpectedSemi));
                }
                let remote_span = self.cur().span;
                let remote = self.expect_ident(Error::ExpectedImportedName)?;
                let (local, span) = if let TokenKind::Sym(alias) = self.cur().kind.clone() {
                    let sym_span = self.cur().span;
                    if alias.contains('/') {
                        return Err(self.error_at(sym_span, Error::ExpectedImportedName));
                    }
                    self.bump();
                    (alias, sym_span)
                } else {
                    (remote.clone(), remote_span)
                };
                if !seen_local.insert(local.clone()) {
                    return Err(self.error_at(span, Error::DuplicateDefinition(local)));
                }
                names.push(ImportedName {
                    remote,
                    local,
                    span,
                });
            }
            ImportKind::List(names)
        };
        Ok(Import {
            span: start.merge(self.last_span),
            path,
            kind,
            reexport,
        })
    }

    /// `.def name ( sig ) body ;` / `.def name ( sig ) pat -> body, ... ;` / `.def name ( sig ) = expr ;`
    pub(super) fn parse_def_body(
        &mut self,
        start: Span,
        doc: String,
    ) -> Result<(Def, Option<Vec<Term>>), Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_ident(Error::ExpectedDefinitionName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let (scheme, param_names) = if self.mode == ParseMode::Source {
            self.parse_scheme_with_params()?
        } else {
            (self.parse_scheme()?, Vec::new())
        };
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;

        if self.mode == ParseMode::Interface {
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            return Ok((
                Def {
                    span: start.merge(self.last_span),
                    name_span,
                    vis: Vis::PUBLIC,
                    name,
                    scheme,
                    param_names,
                    body: Vec::new(),
                    clauses: Vec::new(),
                    from_stack: false,
                    has_body: false,
                    doc,
                },
                None,
            ));
        }

        if self.eat(&TokenKind::Semi) {
            return Ok((
                Def {
                    span: start.merge(self.last_span),
                    name_span,
                    vis: Vis::PUBLIC,
                    name,
                    scheme,
                    param_names,
                    body: Vec::new(),
                    clauses: Vec::new(),
                    from_stack: false,
                    has_body: true,
                    doc,
                },
                None,
            ));
        }

        if self.eat(&TokenKind::Eq) {
            let expr = self.parse_terms_until_semi(start)?;
            return Ok((
                Def {
                    span: start.merge(self.last_span),
                    name_span,
                    vis: Vis::PUBLIC,
                    name,
                    scheme,
                    param_names,
                    body: Vec::new(),
                    clauses: Vec::new(),
                    from_stack: true,
                    has_body: false,
                    doc,
                },
                Some(expr),
            ));
        }

        if self.match_block_starts_until(&TokenKind::Semi) {
            let clauses = self.parse_match_clauses_until(start, &TokenKind::Semi)?;
            return Ok((
                Def {
                    span: start.merge(self.last_span),
                    name_span,
                    vis: Vis::PUBLIC,
                    name,
                    scheme,
                    param_names,
                    body: Vec::new(),
                    clauses,
                    from_stack: false,
                    has_body: true,
                    doc,
                },
                None,
            ));
        }

        let body = self.parse_terms_until_semi(start)?;
        Ok((
            Def {
                span: start.merge(self.last_span),
                name_span,
                vis: Vis::PUBLIC,
                name,
                scheme,
                param_names,
                body,
                clauses: Vec::new(),
                from_stack: false,
                has_body: true,
                doc,
            },
            None,
        ))
    }

    fn parse_val_or_var(
        &mut self,
        start: Span,
        mutable: bool,
        doc: String,
        is_pub: bool,
        exported_names: &mut Vec<ExportedName>,
        seen_defs: &mut HashSet<String>,
    ) -> Result<Item, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_ident(Error::ExpectedDefinitionName)?;
        if !seen_defs.insert(name.clone()) {
            return Err(self.error_at(name_span, Error::DuplicateDefinition(name)));
        }
        let ty = if self.eat(&TokenKind::LParen) {
            let ty = self.parse_paren_type_body()?;
            self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
            Some(ty)
        } else {
            None
        };
        if is_pub {
            push_export(exported_names, name_span, &name);
        }
        if self.mode == ParseMode::Interface {
            let ty = ty.ok_or_else(|| self.error(Error::ExpectedLParen))?;
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            return Ok(Item::Var(Var {
                span: start.merge(self.last_span),
                name_span,
                name,
                ty,
                mutable,
                doc,
            }));
        }
        let mut terms = self.parse_terms_until_semi(start)?;
        terms.push(self.term(
            start.merge(self.last_span),
            TermNode::VarDecl {
                name,
                name_span,
                ty,
                mutable,
                doc,
            },
        ));
        Ok(Item::Exec(terms))
    }

    fn parse_terms_until_semi(&mut self, start: Span) -> Result<Vec<Term>, Diagnostic> {
        let mut terms = Vec::new();
        loop {
            let checkpoint = self.pos;
            let doc = self.take_doc();
            if self.eat(&TokenKind::Semi) {
                break;
            }
            if !doc.is_empty() {
                self.pos = checkpoint;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::ExpectedSemi));
            }
            self.parse_term_into(&mut terms)?;
        }
        Ok(terms)
    }

    /// `.data Name params .f1 T1 .f2 T2 ;` or `.data Name params | Ctor1 ... | Ctor2 ... ;` or `.data Name params ;`
    pub(super) fn parse_data_decl(
        &mut self,
        _start: Span,
        opaque: bool,
    ) -> Result<Data, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedTypeName)?;
        let params = self.parse_type_params()?;
        let mut ctors = Vec::new();

        if self.eat(&TokenKind::Semi) {
            return Ok(Data {
                name_span,
                name,
                params,
                ctors,
                foreign: false,
                newtype: false,
                opaque,
                doc: String::new(),
            });
        }

        if matches!(self.cur().kind, TokenKind::Sym(_)) {
            let fields = self.parse_named_ctor_fields(&[TokenKind::Semi])?;
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
            ctors.push(Ctor {
                span: name_span,
                name: name.clone(),
                fields,
            });
            return Ok(Data {
                name_span,
                name,
                params,
                ctors,
                foreign: false,
                newtype: false,
                opaque,
                doc: String::new(),
            });
        }

        if !self.is(TokenKind::Pipe) {
            return Err(self.error(Error::ExpectedConstructor));
        }

        while self.eat(&TokenKind::Pipe) {
            let ctor_span = self.cur().span;
            let ctor_name = self.expect_upper(Error::ExpectedConstructor)?;
            let fields = if matches!(self.cur().kind, TokenKind::Sym(_)) {
                self.parse_named_ctor_fields(&[TokenKind::Pipe, TokenKind::Semi])?
            } else {
                let mut pos_fields = Vec::new();
                while !self.is(TokenKind::Pipe) && !self.is(TokenKind::Semi) && !self.is_eof() {
                    if matches!(self.cur().kind, TokenKind::Sym(_)) {
                        return Err(self.error(Error::ExpectedFieldName));
                    }
                    pos_fields.push(CtorField {
                        name: None,
                        ty: self.parse_type_item()?,
                    });
                }
                pos_fields
            };
            ctors.push(Ctor {
                span: ctor_span,
                name: ctor_name,
                fields,
            });
        }
        self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
        Ok(Data {
            name_span,
            name,
            params,
            ctors,
            foreign: false,
            newtype: false,
            opaque,
            doc: String::new(),
        })
    }

    fn parse_named_ctor_fields(
        &mut self,
        stops: &[TokenKind],
    ) -> Result<Vec<CtorField>, Diagnostic> {
        let mut fields = Vec::new();
        let mut seen = HashSet::new();
        while !self.is_eof() && !stops.iter().any(|s| self.is(s.clone())) {
            let (fspan, fname) = self.expect_sym(Error::ExpectedFieldName)?;
            if fname.contains('/') || !is_lower(&fname) {
                return Err(self.error_at(fspan, Error::ExpectedFieldName));
            }
            if !seen.insert(fname.clone()) {
                return Err(self.error_at(fspan, Error::DuplicateFieldName));
            }
            let mut field_stops = stops.to_vec();
            field_stops.push(TokenKind::Sym(String::new()));
            let ty = self.parse_type_expr(&field_stops)?;
            fields.push(CtorField {
                name: Some(fname),
                ty,
            });
        }
        Ok(fields)
    }

    /// `.newtype Name params = Type ;` or `.newtype Name params | Ctor Type ;` or (interface) `.newtype Name params ;`
    pub(super) fn parse_newtype_decl(
        &mut self,
        _start: Span,
        opaque: bool,
    ) -> Result<Data, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedTypeName)?;
        let params = self.parse_type_params()?;
        if self.mode == ParseMode::Interface && self.eat(&TokenKind::Semi) {
            return Ok(Data {
                name_span,
                name,
                params,
                ctors: Vec::new(),
                foreign: false,
                newtype: true,
                opaque,
                doc: String::new(),
            });
        }
        let (ctor_span, ctor_name) = if self.eat(&TokenKind::Eq) {
            (name_span, name.clone())
        } else if self.eat(&TokenKind::Pipe) {
            let cspan = self.cur().span;
            let cname = self.expect_upper(Error::ExpectedConstructor)?;
            (cspan, cname)
        } else {
            return Err(self.error(Error::ExpectedEq));
        };
        let ty = self.parse_type_expr(&[TokenKind::Semi])?;
        self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
        Ok(Data {
            name_span,
            name,
            params,
            ctors: vec![Ctor {
                span: ctor_span,
                name: ctor_name,
                fields: vec![CtorField { name: None, ty }],
            }],
            foreign: false,
            newtype: true,
            opaque,
            doc: String::new(),
        })
    }

    /// `.alias Name params = Type ;`
    pub(super) fn parse_alias_decl(&mut self, _start: Span) -> Result<Synonym, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedTypeName)?;
        let params = self.parse_type_params()?;
        self.expect(&TokenKind::Eq, Error::ExpectedEq)?;
        let rhs = self.parse_type_expr(&[TokenKind::Semi])?;
        self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
        Ok(Synonym {
            name_span,
            name,
            params,
            rhs,
            doc: String::new(),
        })
    }

    /// `.foreign Name params ;`
    fn parse_foreign_data(&mut self, _start: Span) -> Result<Data, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedTypeName)?;
        let params = self.parse_type_params()?;
        self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
        Ok(Data {
            name_span,
            name,
            params,
            ctors: Vec::new(),
            foreign: true,
            newtype: false,
            opaque: false,
            doc: String::new(),
        })
    }

    /// `.foreign name ( sig ) ;`
    fn parse_foreign_def(&mut self, start: Span) -> Result<Def, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_ident(Error::ExpectedDefinitionName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let scheme = self.parse_scheme()?;
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
        Ok(Def {
            span: start.merge(self.last_span),
            name_span,
            vis: Vis { foreign: true },
            name,
            scheme,
            param_names: Vec::new(),
            body: Vec::new(),
            clauses: Vec::new(),
            from_stack: false,
            has_body: false,
            doc: String::new(),
        })
    }

    /// `.class [Super a, ... =>] Name params .method ( sig ) ... ;`
    fn parse_class_decl(&mut self, _start: Span) -> Result<Class, Diagnostic> {
        let mut supers = Vec::new();
        if self.fat_arrow_ahead_in_header() {
            loop {
                let class_name = self.expect_qualified(Error::ExpectedClassName)?;
                let mut args = Vec::new();
                while !self.is(TokenKind::FatArrow) && !self.is(TokenKind::Comma) && !self.is_eof()
                {
                    args.push(self.parse_type_item()?);
                }
                if args.is_empty() {
                    return Err(self.error(Error::ExpectedClassArgument));
                }
                supers.push(Constraint { class_name, args });
                if self.eat(&TokenKind::Comma) {
                    continue;
                }
                break;
            }
            self.expect(&TokenKind::FatArrow, Error::ExpectedFatArrow)?;
        }
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedClassName)?;
        let params = self.parse_type_params()?;
        let mut methods = Vec::new();
        let mut seen = HashSet::new();
        loop {
            let mdoc = self.take_doc();
            if self.eat(&TokenKind::Semi) {
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(name_span, Error::ExpectedSemi));
            }
            let (mspan, mname) = self.expect_sym(Error::ExpectedMethodName)?;
            if !seen.insert(mname.clone()) {
                return Err(self.error_at(mspan, Error::DuplicateDefinition(mname)));
            }
            self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
            let scheme = self.parse_scheme()?;
            self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
            methods.push(MethodSig {
                name: mname,
                name_span: mspan,
                scheme,
                doc: mdoc,
            });
        }
        Ok(Class {
            name_span,
            name,
            supers,
            params,
            methods,
            doc: String::new(),
        })
    }

    /// `.impl [C a =>] Class args .m [ ... ] ... ;` or `.impl [C a =>] Class args == ;`
    fn parse_instance_decl(&mut self, start: Span) -> Result<Instance, Diagnostic> {
        let mut constraints = Vec::new();
        if self.fat_arrow_ahead_in_header() {
            loop {
                let class_name = self.expect_qualified(Error::ExpectedClassName)?;
                let mut args = Vec::new();
                while !self.is(TokenKind::FatArrow) && !self.is(TokenKind::Comma) && !self.is_eof()
                {
                    args.push(self.parse_type_item()?);
                }
                if args.is_empty() {
                    return Err(self.error(Error::ExpectedClassArgument));
                }
                constraints.push(Constraint { class_name, args });
                if self.eat(&TokenKind::Comma) {
                    continue;
                }
                break;
            }
            self.expect(&TokenKind::FatArrow, Error::ExpectedFatArrow)?;
        }
        let mut class_names = vec![self.expect_qualified(Error::ExpectedClassName)?];
        while self.eat(&TokenKind::Comma) {
            class_names.push(self.expect_qualified(Error::ExpectedClassName)?);
        }
        let mut args = Vec::new();
        while !self.is(TokenKind::Semi)
            && !self.is(TokenKind::EqEq)
            && !matches!(self.cur().kind, TokenKind::Sym(_) | TokenKind::Doc(_))
            && !self.is_eof()
        {
            args.push(self.parse_type_item()?);
        }
        let newtype = self.eat(&TokenKind::EqEq);
        let mut methods = Vec::new();
        if newtype {
            let _ = self.take_doc();
            if matches!(self.cur().kind, TokenKind::Sym(_)) {
                return Err(self.error(Error::NewtypeInstanceHasMethods));
            }
            self.expect(&TokenKind::Semi, Error::ExpectedSemi)?;
        } else {
            loop {
                let _ = self.take_doc();
                if self.eat(&TokenKind::Semi) {
                    break;
                }
                if self.is_eof() {
                    return Err(self.error_at(start, Error::ExpectedSemi));
                }
                let (mspan, mname) = self.expect_sym(Error::ExpectedMethodName)?;
                let body = if self.is(TokenKind::LBrack) {
                    let qstart = self.cur().span;
                    self.bump();
                    MethodImpl::Quote(self.parse_quote_or_match(qstart)?)
                } else {
                    let word = self.expect_ident(Error::ExpectedWord)?;
                    let word = if is_upper(&word) {
                        self.qualify(word)
                    } else {
                        word
                    };
                    MethodImpl::Word(word)
                };
                methods.push(MethodBind {
                    name: mname,
                    name_span: mspan,
                    body,
                });
            }
        }
        Ok(Instance {
            span: start.merge(self.last_span),
            constraints,
            class_names,
            args,
            newtype,
            methods,
        })
    }

    /// `.test "name" < picture > body ;` / `.example "name" < picture > body ;`
    fn parse_probe(&mut self, start: Span, example: bool) -> Result<Probe, Diagnostic> {
        let name_span = self.cur().span;
        let TokenKind::String(name) = self.cur().kind.clone() else {
            return Err(self.error(Error::ExpectedProbeName));
        };
        self.bump();
        if !self.eat(&TokenKind::LAngle) {
            return Err(self.error(Error::ExpectedProbePicture));
        }
        let picture_start = self.last_span;
        let mut picture = Vec::new();
        loop {
            if self.eat(&TokenKind::RAngle) {
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::UnterminatedArray));
            }
            self.parse_term_into(&mut picture)?;
        }
        let picture_span = picture_start.merge(self.last_span);
        let body_start = self.cur().span;
        let body = self.parse_terms_until_semi(start)?;
        let body_span = body
            .first()
            .map(|first| first.span.merge(body.last().unwrap().span))
            .unwrap_or(body_start);
        Ok(Probe {
            span: start.merge(self.last_span),
            name_span,
            name,
            picture_span,
            picture,
            body_span,
            body,
            example,
            doc: String::new(),
        })
    }

    fn parse_type_params(&mut self) -> Result<Vec<String>, Diagnostic> {
        let mut params = Vec::new();
        let mut seen = HashSet::new();
        while self.is_lower_ident() {
            let span = self.cur().span;
            let name = self.expect_lower(Error::ExpectedTypeVariable)?;
            if !seen.insert(name.clone()) {
                return Err(self.error_at(span, Error::DuplicateTypeVariable(name)));
            }
            params.push(name);
        }
        Ok(params)
    }

    fn fat_arrow_ahead_in_header(&self) -> bool {
        let mut index = self.pos;
        let mut depth = 0u32;
        while let Some(token) = self.tokens.get(index) {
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
                    return false
                }
                _ => {}
            }
            index += 1;
        }
        false
    }

    fn cur(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn bump(&mut self) -> TokenKind {
        let token = self.cur().clone();
        self.last_span = token.span;
        if !matches!(token.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        token.kind
    }

    fn is(&self, kind: TokenKind) -> bool {
        std::mem::discriminant(&self.cur().kind) == std::mem::discriminant(&kind)
    }

    fn is_eof(&self) -> bool {
        matches!(self.cur().kind, TokenKind::Eof)
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.is(kind.clone()) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: &TokenKind, error: Error) -> Result<(), Diagnostic> {
        if self.eat(kind) {
            Ok(())
        } else {
            Err(self.error(error))
        }
    }

    fn expect_ident(&mut self, error: Error) -> Result<String, Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::Ident(name) => {
                self.bump();
                Ok(name)
            }
            _ => Err(self.error(error)),
        }
    }

    fn expect_sym(&mut self, error: Error) -> Result<(Span, String), Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::Sym(name) => {
                let span = self.cur().span;
                self.bump();
                Ok((span, name))
            }
            _ => Err(self.error(error)),
        }
    }

    fn expect_upper(&mut self, error: Error) -> Result<String, Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::Ident(name) if is_upper(&name) => {
                self.bump();
                Ok(name)
            }
            TokenKind::Ident(_) => Err(self.error(Error::TypeConstructorCase)),
            _ => Err(self.error(error)),
        }
    }

    /// `Alias/name` when `name` is an uppercase alias followed by `/member`.
    fn qualify(&mut self, name: String) -> String {
        if !self.is(TokenKind::Slash) {
            return name;
        }
        let Some(TokenKind::Ident(member)) = self.tokens.get(self.pos + 1).map(|token| &token.kind)
        else {
            return name;
        };
        let member = member.clone();
        self.bump();
        self.bump();
        format!("{name}/{member}")
    }

    fn expect_qualified(&mut self, error: Error) -> Result<String, Diagnostic> {
        let name = self.expect_upper(error)?;
        Ok(self.qualify(name))
    }

    fn expect_lower(&mut self, error: Error) -> Result<String, Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::Ident(name) if is_lower(&name) => {
                self.bump();
                Ok(name)
            }
            TokenKind::Ident(_) => Err(self.error(Error::TypeVariableCase)),
            _ => Err(self.error(error)),
        }
    }

    fn is_lower_ident(&self) -> bool {
        matches!(&self.cur().kind, TokenKind::Ident(name) if is_lower(name))
    }

    fn is_upper_ident(&self) -> bool {
        matches!(&self.cur().kind, TokenKind::Ident(name) if is_upper(name))
    }

    fn is_tail_token(&self) -> bool {
        matches!(self.cur().kind, TokenKind::Tail(_) | TokenKind::Dot)
    }

    fn starts_atom(&self) -> bool {
        self.is_lower_ident() || self.is_upper_ident() || self.is(TokenKind::LParen)
    }

    fn starts_type_item(&self) -> bool {
        self.starts_atom()
    }

    fn error(&self, error: Error) -> Diagnostic {
        Diagnostic::new(self.cur().span, error)
    }

    fn error_at(&self, span: Span, error: Error) -> Diagnostic {
        Diagnostic::new(span, error)
    }
}

fn push_export(out: &mut Vec<ExportedName>, span: Span, name: &str) {
    if !out.iter().any(|existing| existing.name == name) {
        out.push(ExportedName {
            span,
            name: name.to_string(),
        });
    }
}

pub fn is_upper(name: &str) -> bool {
    name.chars()
        .next()
        .is_some_and(|ch| ch.is_ascii_uppercase())
}

pub fn is_lower(name: &str) -> bool {
    name.chars()
        .next()
        .is_some_and(|ch| ch.is_ascii_lowercase())
}
