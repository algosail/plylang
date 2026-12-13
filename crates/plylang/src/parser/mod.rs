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

use terms::SymForm;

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

impl Parser {
    fn parse_module(&mut self) -> Result<Module, Diagnostic> {
        let start = self.cur().span;
        let language = if self.eat(&TokenKind::Language) {
            if self.mode != ParseMode::Interface {
                return Err(self.error_at(self.last_span, Error::LanguageDirectiveInSource));
            }
            let version = match &self.cur().kind {
                TokenKind::Number(text) => text
                    .parse::<u32>()
                    .map_err(|_| self.error(Error::ExpectedLanguageVersion))?,
                _ => return Err(self.error(Error::ExpectedLanguageVersion)),
            };
            let version_span = self.cur().span;
            self.bump();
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

        let mut exports = Exports::Closed;
        let mut imports = Vec::new();
        let mut items = Vec::new();
        let mut seen_defs = HashSet::new();
        let mut seen_types = HashSet::new();
        let mut seen_classes = HashSet::new();
        let mut seen_ctors = HashSet::new();
        let mut pending_exec: Vec<Term> = Vec::new();
        let mut pending_doc = String::new();

        while !self.is_eof() {
            let item_start = self.pos;
            let doc_span = self.cur().span;
            let doc = self.take_doc();
            if self.is_eof() {
                break;
            }
            let step: Result<(), Diagnostic> = (|| {
                // Check top-level non-executable declarations first.
                if self.is_exports_ahead() {
                    if !doc.is_empty() {
                        return Err(self.error_at(doc_span, Error::DocNotOnDeclaration));
                    }
                    pending_doc.clear();
                    if !pending_exec.is_empty() {
                        items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                    }
                    if !matches!(exports, Exports::Closed) {
                        return Err(self.error(Error::DuplicateDefinition("@".to_string())));
                    }
                    exports = Exports::List(self.parse_exports()?);
                    return Ok(());
                }
                if self.is_import_ahead() {
                    if !doc.is_empty() {
                        return Err(self.error_at(doc_span, Error::DocNotOnDeclaration));
                    }
                    if !pending_exec.is_empty() {
                        items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                    }
                    imports.push(self.parse_import()?);
                    return Ok(());
                }
                if self.is_instance_ahead() {
                    if !pending_exec.is_empty() {
                        items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                    }
                    items.push(Item::Instance(self.parse_instance()?));
                    return Ok(());
                }
                if self.is_probe_ahead() {
                    if !pending_exec.is_empty() {
                        items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                    }
                    let mut probe = self.parse_probe()?;
                    probe.doc = doc;
                    items.push(Item::Probe(probe));
                    return Ok(());
                }
                // Literal quotation directly followed by `.name ( sig ) ::` at top level:
                // parse as a regular `Item::Def` so recursion and `=>` constraints work identically!
                if self.mode == ParseMode::Source && self.is_literal_quote_def_ahead() {
                    if !pending_exec.is_empty() {
                        items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                    }
                    let mut def = self.parse_literal_quote_def()?;
                    def.doc = doc;
                    if !seen_defs.insert(def.name.clone()) {
                        return Err(
                            self.error_at(def.name_span, Error::DuplicateDefinition(def.name))
                        );
                    }
                    items.push(Item::Def(def));
                    return Ok(());
                }
                // Symbol-led top-level declarations (`.` followed by `( ... )` and a declaration rune).
                if self.is(TokenKind::Sym(String::new())) {
                    match self.classify_sym_form(self.pos) {
                        Some(SymForm::Data | SymForm::Newtype | SymForm::ForeignData) => {
                            if !pending_exec.is_empty() {
                                items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                            }
                            let mut data = self.parse_data_decl()?;
                            data.doc = doc;
                            if !seen_types.insert(data.name.clone()) {
                                return Err(self.error_at(
                                    data.name_span,
                                    Error::DuplicateDefinition(data.name),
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
                            items.push(Item::Data(data));
                            return Ok(());
                        }
                        Some(SymForm::Synonym) => {
                            if !pending_exec.is_empty() {
                                items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                            }
                            let mut syn = self.parse_synonym_decl()?;
                            syn.doc = doc;
                            if !seen_types.insert(syn.name.clone()) {
                                return Err(self.error_at(
                                    syn.name_span,
                                    Error::DuplicateDefinition(syn.name),
                                ));
                            }
                            items.push(Item::Synonym(syn));
                            return Ok(());
                        }
                        Some(SymForm::Class) => {
                            if !pending_exec.is_empty() {
                                items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                            }
                            let mut class = self.parse_class_decl()?;
                            class.doc = doc;
                            if !seen_classes.insert(class.name.clone()) {
                                return Err(self.error_at(
                                    class.name_span,
                                    Error::DuplicateDefinition(class.name),
                                ));
                            }
                            items.push(Item::Class(class));
                            return Ok(());
                        }
                        Some(SymForm::ForeignDef) => {
                            if !pending_exec.is_empty() {
                                items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                            }
                            let mut def = self.parse_foreign_def_decl()?;
                            def.doc = doc;
                            if !seen_defs.insert(def.name.clone()) {
                                return Err(self.error_at(
                                    def.name_span,
                                    Error::DuplicateDefinition(def.name),
                                ));
                            }
                            items.push(Item::Def(def));
                            return Ok(());
                        }
                        Some(SymForm::DefBody) => {
                            if !pending_exec.is_empty() {
                                items.push(Item::Exec(std::mem::take(&mut pending_exec)));
                            }
                            if self.mode == ParseMode::Interface {
                                return Err(self.error(Error::InterfaceHasBody));
                            }
                            let mut def = self.parse_def_decl(true)?;
                            def.doc = doc;
                            if !seen_defs.insert(def.name.clone()) {
                                return Err(self.error_at(
                                    def.name_span,
                                    Error::DuplicateDefinition(def.name),
                                ));
                            }
                            items.push(Item::Def(def));
                            return Ok(());
                        }
                        Some(SymForm::DefStack) if self.mode == ParseMode::Interface => {
                            let mut def = self.parse_def_decl(false)?;
                            def.from_stack = false;
                            def.doc = doc;
                            if !seen_defs.insert(def.name.clone()) {
                                return Err(self.error_at(
                                    def.name_span,
                                    Error::DuplicateDefinition(def.name),
                                ));
                            }
                            items.push(Item::Def(def));
                            return Ok(());
                        }
                        Some(SymForm::VarDecl) if self.mode == ParseMode::Interface => {
                            let mut var = self.parse_interface_var()?;
                            var.doc = doc;
                            if !seen_defs.insert(var.name.clone()) {
                                return Err(self.error_at(
                                    var.name_span,
                                    Error::DuplicateDefinition(var.name),
                                ));
                            }
                            items.push(Item::Var(var));
                            return Ok(());
                        }
                        _ => {}
                    }
                }

                if self.mode == ParseMode::Interface {
                    return Err(self.error(Error::ExpectedDeclaration));
                }

                // Otherwise, parse a top-level executable term (part of the module's root program).
                if !doc.is_empty() {
                    pending_doc = doc;
                }
                let mut term = self.parse_term()?;
                match &mut term.node {
                    TermNode::VarDecl {
                        name,
                        name_span,
                        doc: target,
                        ..
                    } => {
                        if target.is_empty() && !pending_doc.is_empty() {
                            *target = std::mem::take(&mut pending_doc);
                        }
                        if !seen_defs.insert(name.clone()) {
                            return Err(
                                self.error_at(*name_span, Error::DuplicateDefinition(name.clone()))
                            );
                        }
                    }
                    TermNode::LocalDef(def) => {
                        if def.doc.is_empty() && !pending_doc.is_empty() {
                            def.doc = std::mem::take(&mut pending_doc);
                        }
                        if !seen_defs.insert(def.name.clone()) {
                            return Err(self.error_at(
                                def.name_span,
                                Error::DuplicateDefinition(def.name.clone()),
                            ));
                        }
                    }
                    _ => {}
                }
                pending_exec.push(term);
                Ok(())
            })();

            if let Err(error) = step {
                if !self.recover {
                    return Err(error);
                }
                self.errors.push(error);
                pending_exec.clear();
                pending_doc.clear();
                self.recover_to_next_top_level(item_start);
            }
        }

        if !pending_exec.is_empty() {
            items.push(Item::Exec(pending_exec));
        }

        Ok(Module {
            span: start.merge(self.last_span),
            language,
            exports,
            imports,
            items,
        })
    }

    /// Advance past a broken top-level item to the next clean declaration boundary.
    fn recover_to_next_top_level(&mut self, item_start: usize) {
        if self.is_eof() || self.pos <= item_start {
            self.pos = (item_start + 1).min(self.tokens.len().saturating_sub(1));
        }
        let mut depth = 0i32;
        while !self.is_eof() {
            if depth == 0 && self.starts_top_level_decl() {
                return;
            }
            let open_pos = self.pos;
            let kind = self.cur().kind.clone();
            self.bump();
            match kind {
                TokenKind::LParen => {
                    if self.skip_balanced(open_pos, &TokenKind::LParen, &TokenKind::RParen).is_some() {
                        depth += 1;
                    }
                }
                TokenKind::LBrack => {
                    if self.skip_balanced(open_pos, &TokenKind::LBrack, &TokenKind::RBrack).is_some() {
                        depth += 1;
                    }
                }
                TokenKind::LAngle => {
                    if self.skip_balanced(open_pos, &TokenKind::LAngle, &TokenKind::RAngle).is_some() {
                        depth += 1;
                    }
                }
                TokenKind::LBrace => {
                    if self.skip_balanced(open_pos, &TokenKind::LBrace, &TokenKind::RBrace).is_some() {
                        depth += 1;
                    }
                }
                TokenKind::RParen | TokenKind::RBrack | TokenKind::RAngle | TokenKind::RBrace => {
                    depth = (depth - 1).max(0);
                }
                TokenKind::Export
                | TokenKind::Import
                | TokenKind::Data
                | TokenKind::EqEq
                | TokenKind::Type
                | TokenKind::Star
                | TokenKind::Class
                | TokenKind::Instance
                | TokenKind::ColonColon
                | TokenKind::StarStar
                | TokenKind::Probe
                | TokenKind::ExampleProbe
                    if depth == 0 =>
                {
                    return;
                }
                _ => {}
            }
        }
    }

    fn starts_top_level_decl(&self) -> bool {
        if !self.cur().line_start {
            return false;
        }
        matches!(self.cur().kind, TokenKind::Doc(_))
            || self.is_exports_ahead()
            || self.is_import_ahead()
            || self.is_instance_ahead()
            || self.is_probe_ahead()
            || (self.mode == ParseMode::Source && self.is_literal_quote_def_ahead())
            || (matches!(self.cur().kind, TokenKind::Sym(_))
                && self.classify_sym_form(self.pos).is_some())
    }

    /// Lookahead classifiers for whitespace-independent postfix forms.
    fn is_exports_ahead(&self) -> bool {
        if !self.is(TokenKind::LParen) {
            return false;
        }
        let Some(after) = self.skip_balanced(self.pos, &TokenKind::LParen, &TokenKind::RParen)
        else {
            return false;
        };
        matches!(
            self.tokens.get(after).map(|t| &t.kind),
            Some(TokenKind::Export)
        )
    }

    fn is_import_ahead(&self) -> bool {
        if !matches!(self.cur().kind, TokenKind::String(_)) {
            return false;
        }
        let next = self.pos + 1;
        match self.tokens.get(next).map(|t| &t.kind) {
            Some(TokenKind::Import | TokenKind::Export) => true,
            Some(TokenKind::Sym(_)) => matches!(
                self.tokens.get(next + 1).map(|t| &t.kind),
                Some(TokenKind::Import)
            ),
            Some(TokenKind::LParen) => self
                .skip_balanced(next, &TokenKind::LParen, &TokenKind::RParen)
                .is_some_and(|after| {
                    matches!(
                        self.tokens.get(after).map(|t| &t.kind),
                        Some(TokenKind::Import | TokenKind::Export)
                    )
                }),
            _ => false,
        }
    }

    fn is_instance_ahead(&self) -> bool {
        if !self.is(TokenKind::LParen) {
            return false;
        }
        let Some(after) = self.skip_balanced(self.pos, &TokenKind::LParen, &TokenKind::RParen)
        else {
            return false;
        };
        match self.tokens.get(after).map(|t| &t.kind) {
            Some(TokenKind::Instance) => true,
            Some(TokenKind::EqEq) => match self.tokens.get(after + 1).map(|t| &t.kind) {
                Some(TokenKind::Instance) => true,
                Some(TokenKind::LBrack) => self
                    .skip_balanced(after + 1, &TokenKind::LBrack, &TokenKind::RBrack)
                    .is_some_and(|after_body| {
                        matches!(
                            self.tokens.get(after_body).map(|t| &t.kind),
                            Some(TokenKind::Instance)
                        )
                    }),
                _ => false,
            },
            Some(TokenKind::LBrack) => self
                .skip_balanced(after, &TokenKind::LBrack, &TokenKind::RBrack)
                .is_some_and(|after_body| {
                    matches!(
                        self.tokens.get(after_body).map(|t| &t.kind),
                        Some(TokenKind::Instance)
                    )
                }),
            _ => false,
        }
    }

    fn is_probe_ahead(&self) -> bool {
        if !matches!(self.cur().kind, TokenKind::String(_)) {
            return false;
        }
        let pic_pos = self.pos + 1;
        if !matches!(
            self.tokens.get(pic_pos).map(|t| &t.kind),
            Some(TokenKind::LAngle)
        ) {
            return false;
        }
        let Some(body_pos) = self.skip_balanced(pic_pos, &TokenKind::LAngle, &TokenKind::RAngle)
        else {
            return false;
        };
        if !matches!(
            self.tokens.get(body_pos).map(|t| &t.kind),
            Some(TokenKind::LBrack)
        ) {
            return false;
        }
        let Some(after_body) =
            self.skip_balanced(body_pos, &TokenKind::LBrack, &TokenKind::RBrack)
        else {
            return false;
        };
        matches!(
            self.tokens.get(after_body).map(|t| &t.kind),
            Some(TokenKind::Probe | TokenKind::ExampleProbe)
        )
    }

    /// `[ ... ] .name ( sig ) ::` at top level with no preceding stack terms.
    fn is_literal_quote_def_ahead(&self) -> bool {
        if !self.is(TokenKind::LBrack) {
            return false;
        }
        let Some(after_quote) =
            self.skip_balanced(self.pos, &TokenKind::LBrack, &TokenKind::RBrack)
        else {
            return false;
        };
        self.classify_sym_form(after_quote) == Some(SymForm::DefStack)
    }

    /// Classify a form beginning at `sym_pos` (`TokenKind::Sym(_)`).
    pub(in crate::parser) fn classify_sym_form(&self, sym_pos: usize) -> Option<SymForm> {
        if !matches!(
            self.tokens.get(sym_pos).map(|t| &t.kind),
            Some(TokenKind::Sym(_))
        ) {
            return None;
        }
        let next = sym_pos + 1;
        match self.tokens.get(next).map(|t| &t.kind) {
            Some(TokenKind::Colon) => Some(SymForm::VarDecl),
            Some(TokenKind::Eq) => Some(SymForm::VarSet),
            Some(TokenKind::LParen) => {
                let after = self.skip_balanced(next, &TokenKind::LParen, &TokenKind::RParen)?;
                match self.tokens.get(after).map(|t| &t.kind) {
                    Some(TokenKind::Data) => Some(SymForm::Data),
                    Some(TokenKind::EqEq) => Some(SymForm::Newtype),
                    Some(TokenKind::Star) => Some(SymForm::ForeignData),
                    Some(TokenKind::Type) => Some(SymForm::Synonym),
                    Some(TokenKind::Class) => Some(SymForm::Class),
                    Some(TokenKind::StarStar) => Some(SymForm::ForeignDef),
                    Some(TokenKind::ColonColon) => Some(SymForm::DefStack),
                    Some(TokenKind::Colon) => Some(SymForm::VarDecl),
                    Some(TokenKind::LBrack) => {
                        let after_brack =
                            self.skip_balanced(after, &TokenKind::LBrack, &TokenKind::RBrack)?;
                        if matches!(
                            self.tokens.get(after_brack).map(|t| &t.kind),
                            Some(TokenKind::ColonColon)
                        ) {
                            Some(SymForm::DefBody)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn take_doc(&mut self) -> String {
        let mut lines = Vec::new();
        while let TokenKind::Doc(text) = &self.cur().kind {
            lines.push(text.clone());
            self.bump();
        }
        if lines.iter().all(|line| line.is_empty()) {
            String::new()
        } else {
            lines.join("\n")
        }
    }

    /// `( a, b ) @` or `() @`.
    fn parse_exports(&mut self) -> Result<PublicList, Diagnostic> {
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let mut names = Vec::new();
        let mut seen = HashSet::new();
        while !self.is(TokenKind::RParen) && !self.is_eof() {
            let span = self.cur().span;
            let name = self.expect_ident(Error::ExpectedName)?;
            if !seen.insert(name.clone()) {
                return Err(self.error_at(span, Error::DuplicateDefinition(name)));
            }
            names.push(ExportedName { span, name });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        let at_span = self.cur().span;
        self.expect(&TokenKind::Export, Error::ExpectedDeclaration)?;
        Ok(PublicList {
            span: at_span,
            names,
        })
    }

    /// `"Data/Maybe" ( Maybe, fromMaybe .unwrap ) ~` · `"Data/Maybe" () ~` ·
    /// `"Data/Maybe" .M ~` · `"Data/Maybe" ~` ·
    /// `"Data/Maybe" @` · `"Data/Maybe" ( Maybe, fromMaybe .unwrap ) @`.
    fn parse_import(&mut self) -> Result<Import, Diagnostic> {
        let start = self.cur().span;
        let path = match self.cur().kind.clone() {
            TokenKind::String(path) => {
                self.bump();
                path
            }
            _ => return Err(self.error(Error::ExpectedImportPath)),
        };
        let (kind, allow_reexport) = if self.eat(&TokenKind::LParen) {
            let mut names = Vec::new();
            let mut seen = HashSet::new();
            while !self.is(TokenKind::RParen) && !self.is_eof() {
                let remote_span = self.cur().span;
                let remote = self.expect_ident(Error::ExpectedImportedName)?;
                let (local, span) = if matches!(self.cur().kind, TokenKind::Sym(_)) {
                    let (sym_span, local) = self.expect_sym(Error::ExpectedImportedName)?;
                    (local, sym_span)
                } else {
                    (remote.clone(), remote_span)
                };
                if !seen.insert(local.clone()) {
                    return Err(self.error_at(span, Error::DuplicateDefinition(local)));
                }
                names.push(ImportedName {
                    remote,
                    local,
                    span,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
            (ImportKind::List(names), true)
        } else if matches!(self.cur().kind, TokenKind::Sym(_)) {
            let (span, name) = self.expect_sym(Error::ExpectedTypeName)?;
            if !is_upper(&name) {
                return Err(self.error_at(span, Error::ModuleSegment(name)));
            }
            (ImportKind::Alias { name, span }, false)
        } else {
            (ImportKind::All, true)
        };
        let reexport = if allow_reexport && self.eat(&TokenKind::Export) {
            true
        } else {
            self.expect(&TokenKind::Import, Error::ExpectedDeclaration)?;
            false
        };
        Ok(Import {
            span: start.merge(self.last_span),
            path,
            kind,
            reexport,
        })
    }

    /// `.Name ( [a b.] Ctors ) ;`, `.Name ( [a b.] Ctor Field ) ==`, or `.Name ( [a b.] ) *`.
    pub(super) fn parse_data_decl(&mut self) -> Result<Data, Diagnostic> {
        let (name_span, name) = self.expect_upper_sym(Error::ExpectedTypeName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let params = self.parse_opt_binders()?;
        let mut seen_params = HashSet::new();
        for param in &params {
            if !seen_params.insert(param.clone()) {
                return Err(self.error_at(name_span, Error::DuplicateTypeVariable(param.clone())));
            }
        }
        // Foreign data `.Hub ( a. ) *` or `.Gate () *` has no constructors inside `( )`.
        if self.eat(&TokenKind::RParen) {
            if self.eat(&TokenKind::Star) {
                return Ok(Data {
                    name_span,
                    name,
                    params,
                    ctors: Vec::new(),
                    foreign: true,
                    newtype: false,
                    doc: String::new(),
                });
            }
            return Err(self.error(Error::ExpectedConstructor));
        }
        let mut ctors = Vec::new();
        self.eat(&TokenKind::Pipe);
        loop {
            ctors.push(self.parse_ctor()?);
            if !self.eat(&TokenKind::Pipe) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        if self.eat(&TokenKind::Star) {
            return Err(self.error(Error::ForeignType));
        }
        let newtype = if self.eat(&TokenKind::EqEq) {
            true
        } else {
            self.expect(&TokenKind::Data, Error::ExpectedDeclaration)?;
            false
        };
        if newtype {
            if ctors.len() != 1 {
                return Err(self.error_at(name_span, Error::NewtypeOneConstructor));
            }
            if ctors[0].fields.len() != 1 {
                return Err(self.error_at(ctors[0].span, Error::NewtypeOneField));
            }
        }
        Ok(Data {
            name_span,
            name,
            params,
            ctors,
            foreign: false,
            newtype,
            doc: String::new(),
        })
    }

    fn parse_ctor(&mut self) -> Result<Ctor, Diagnostic> {
        let start = self.cur().span;
        let name = self.expect_upper(Error::ExpectedConstructor)?;
        let mut fields = Vec::new();
        let mut seen_names = HashSet::new();
        while !self.is(TokenKind::Pipe) && !self.is(TokenKind::RParen) && !self.is_eof() {
            if matches!(self.cur().kind, TokenKind::Sym(_)) {
                let (field_span, field_name) = self.expect_sym(Error::ExpectedFieldName)?;
                if !is_lower(&field_name) {
                    return Err(self.error_at(field_span, Error::ExpectedFieldName));
                }
                if !seen_names.insert(field_name.clone()) {
                    return Err(self.error_at(field_span, Error::DuplicateFieldName));
                }
                let ty = self.parse_type_item()?;
                fields.push(CtorField {
                    name: Some(field_name),
                    ty,
                });
            } else if self.starts_type_item() {
                let ty = self.parse_type_item()?;
                fields.push(CtorField { name: None, ty });
            } else {
                return Err(self.error(Error::ExpectedType));
            }
        }
        if fields.len() == 1 && fields[0].name.is_some() {
            return Err(self.error_at(start, Error::SingleFieldUnnamed));
        }
        if fields.len() > 1 && fields.iter().any(|field| field.name.is_none()) {
            return Err(self.error_at(start, Error::SeveralFieldsNeedNames));
        }
        Ok(Ctor {
            span: start.merge(self.last_span),
            name,
            fields,
        })
    }

    /// `.Human ( Person ) -` or `.PairOf ( a. Pair a a ) -`.
    pub(super) fn parse_synonym_decl(&mut self) -> Result<Synonym, Diagnostic> {
        let (name_span, name) = self.expect_upper_sym(Error::ExpectedTypeName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let params = self.parse_opt_binders()?;
        let mut seen_params = HashSet::new();
        for param in &params {
            if !seen_params.insert(param.clone()) {
                return Err(self.error_at(name_span, Error::DuplicateTypeVariable(param.clone())));
            }
        }
        let rhs = self.parse_paren_type_body()?;
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        self.expect(&TokenKind::Type, Error::ExpectedDeclaration)?;
        Ok(Synonym {
            name_span,
            name,
            params,
            rhs,
            doc: String::new(),
        })
    }

    /// `.Ord ( a. Setoid a => .lte ( a a -- Bool ) ) &`.
    fn parse_class_decl(&mut self) -> Result<Class, Diagnostic> {
        let (name_span, name) = self.expect_upper_sym(Error::ExpectedClassName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let params = self.parse_opt_binders()?;
        if params.is_empty() {
            return Err(self.error(Error::ExpectedTypeVariable));
        }
        let mut seen_params = HashSet::new();
        for param in &params {
            if !seen_params.insert(param.clone()) {
                return Err(self.error_at(name_span, Error::DuplicateTypeVariable(param.clone())));
            }
        }
        let mut supers = Vec::new();
        if self.fat_arrow_ahead_in_paren() {
            loop {
                let class_name = self.expect_qualified(Error::ExpectedClassName)?;
                let mut args = Vec::new();
                while !self.is(TokenKind::Comma)
                    && !self.is(TokenKind::FatArrow)
                    && !self.is(TokenKind::RParen)
                    && !self.is_eof()
                {
                    args.push(self.parse_type_item()?);
                }
                if args.is_empty() {
                    return Err(self.error(Error::ExpectedClassArgument));
                }
                supers.push(Constraint { class_name, args });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::FatArrow, Error::ExpectedFatArrow)?;
        }
        let mut methods = Vec::new();
        while !self.is(TokenKind::RParen) && !self.is_eof() {
            let doc = self.take_doc();
            if self.is(TokenKind::RParen) {
                break;
            }
            let (method_span, method_name) = self.expect_sym(Error::ExpectedMethodName)?;
            self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
            let scheme = self.parse_scheme()?;
            self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
            methods.push(MethodSig {
                name: method_name,
                name_span: method_span,
                scheme,
                doc,
            });
        }
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        self.expect(&TokenKind::Class, Error::ExpectedDeclaration)?;
        Ok(Class {
            name_span,
            name,
            supers,
            params,
            methods,
            doc: String::new(),
        })
    }

    /// `( [Context =>] Class1, Class2 Args ) [ .m body ... ] #` or `( ... ) == #` or `( ... ) #`.
    fn parse_instance(&mut self) -> Result<Instance, Diagnostic> {
        let start = self.cur().span;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let mut constraints = Vec::new();
        if self.fat_arrow_ahead_in_paren() {
            loop {
                let class_name = self.expect_qualified(Error::ExpectedClassName)?;
                let mut args = Vec::new();
                while !self.is(TokenKind::Comma)
                    && !self.is(TokenKind::FatArrow)
                    && !self.is(TokenKind::RParen)
                    && !self.is_eof()
                {
                    args.push(self.parse_type_item()?);
                }
                if args.is_empty() {
                    return Err(self.error(Error::ExpectedClassArgument));
                }
                constraints.push(Constraint { class_name, args });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::FatArrow, Error::ExpectedFatArrow)?;
        }
        let mut class_names = vec![self.expect_qualified(Error::ExpectedClassName)?];
        while self.eat(&TokenKind::Comma) {
            class_names.push(self.expect_qualified(Error::ExpectedClassName)?);
        }
        let mut args = Vec::new();
        while !self.is(TokenKind::RParen) && !self.is_eof() {
            args.push(self.parse_type_item()?);
        }
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        let newtype = self.eat(&TokenKind::EqEq);
        let mut methods = Vec::new();
        if self.eat(&TokenKind::LBrack) {
            if newtype {
                return Err(self.error(Error::NewtypeInstanceHasMethods));
            }
            let brack_start = self.last_span;
            while !self.eat(&TokenKind::RBrack) {
                if self.is_eof() {
                    return Err(self.error_at(brack_start, Error::UnterminatedQuotation));
                }
                let _ = self.take_doc();
                if self.eat(&TokenKind::RBrack) {
                    break;
                }
                let (name_span, name) = self.expect_sym(Error::ExpectedMethodName)?;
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
                    name,
                    name_span,
                    body,
                });
            }
        }
        self.expect(&TokenKind::Instance, Error::ExpectedDeclaration)?;
        Ok(Instance {
            span: start.merge(self.last_span),
            constraints,
            class_names,
            args,
            newtype,
            methods,
        })
    }

    fn fat_arrow_ahead_in_paren(&self) -> bool {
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
                TokenKind::Sym(_) if depth == 0 => return false,
                TokenKind::Eof => return false,
                _ => {}
            }
            index += 1;
        }
        false
    }

    /// `.name ( scheme ) **`
    fn parse_foreign_def_decl(&mut self) -> Result<Def, Diagnostic> {
        let start = self.cur().span;
        let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let scheme = self.parse_scheme()?;
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        self.expect(&TokenKind::StarStar, Error::ExpectedDeclaration)?;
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

    /// `.name ( scheme ) [ body ] ::` (`has_body = true`) or `.name ( scheme ) ::` (`has_body = false`).
    pub(super) fn parse_def_decl(&mut self, has_body: bool) -> Result<Def, Diagnostic> {
        let start = self.cur().span;
        let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let (scheme, param_names) = if has_body {
            self.parse_scheme_with_params()?
        } else {
            (self.parse_scheme()?, Vec::new())
        };
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        let (body, clauses) = if has_body {
            let qstart = self.cur().span;
            self.expect(&TokenKind::LBrack, Error::ExpectedTerm)?;
            match self.parse_quote_or_match(qstart)?.node {
                TermNode::Match(clauses) => (Vec::new(), clauses),
                TermNode::Quote(terms) => (terms, Vec::new()),
                _ => unreachable!(),
            }
        } else {
            (Vec::new(), Vec::new())
        };
        self.expect(&TokenKind::ColonColon, Error::ExpectedDeclaration)?;
        Ok(Def {
            span: start.merge(self.last_span),
            name_span,
            vis: Vis::PUBLIC,
            name,
            scheme,
            param_names,
            body,
            clauses,
            from_stack: !has_body,
            has_body,
            doc: String::new(),
        })
    }

    /// `[ body ] .name ( scheme ) ::` at top level.
    fn parse_literal_quote_def(&mut self) -> Result<Def, Diagnostic> {
        let start = self.cur().span;
        self.expect(&TokenKind::LBrack, Error::ExpectedTerm)?;
        let (body, clauses) = match self.parse_quote_or_match(start)?.node {
            TermNode::Match(clauses) => (Vec::new(), clauses),
            TermNode::Quote(terms) => (terms, Vec::new()),
            _ => unreachable!(),
        };
        let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let (scheme, param_names) = self.parse_scheme_with_params()?;
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        self.expect(&TokenKind::ColonColon, Error::ExpectedDeclaration)?;
        Ok(Def {
            span: start.merge(self.last_span),
            name_span,
            vis: Vis::PUBLIC,
            name,
            scheme,
            param_names,
            body,
            clauses,
            from_stack: false,
            has_body: true,
            doc: String::new(),
        })
    }

    /// Interface-only `.name ( Type ) :`.
    fn parse_interface_var(&mut self) -> Result<Var, Diagnostic> {
        let start = self.cur().span;
        let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        let ty = self.parse_paren_type_body()?;
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        self.expect(&TokenKind::Colon, Error::ExpectedColon)?;
        Ok(Var {
            span: start.merge(self.last_span),
            name_span,
            name,
            ty,
            doc: String::new(),
        })
    }

    /// `"name" < picture > [ program ] ?`.
    fn parse_probe(&mut self) -> Result<Probe, Diagnostic> {
        let start = self.cur().span;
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
            picture.push(self.parse_term()?);
        }
        let picture_span = picture_start.merge(self.last_span);
        if !self.is(TokenKind::LBrack) {
            return Err(self.error(Error::ExpectedProbeProgram));
        }
        let body_start = self.cur().span;
        self.bump();
        let body_term = self.parse_quote_or_match(body_start)?;
        let body_span = body_term.span;
        let body = match body_term.node {
            TermNode::Quote(terms) => terms,
            other => vec![Term {
                span: body_span,
                node: other,
            }],
        };
        let example = if self.eat(&TokenKind::ExampleProbe) {
            true
        } else {
            self.expect(&TokenKind::Probe, Error::ExpectedDeclaration)?;
            false
        };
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

    fn expect_upper_sym(&mut self, error: Error) -> Result<(Span, String), Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::Sym(name) if is_upper(&name) && !name.contains(':') => {
                let span = self.cur().span;
                self.bump();
                Ok((span, name))
            }
            TokenKind::Sym(_) => Err(self.error(Error::TypeConstructorCase)),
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

    /// `Alias:name` when `name` is an uppercase alias followed by `:member`.
    fn qualify(&mut self, name: String) -> String {
        if !self.is(TokenKind::Colon) {
            return name;
        }
        let Some(TokenKind::Ident(member)) = self.tokens.get(self.pos + 1).map(|token| &token.kind)
        else {
            return name;
        };
        let member = member.clone();
        self.bump();
        self.bump();
        format!("{name}:{member}")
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
