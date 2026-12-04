mod patterns;
mod scheme;
mod terms;
#[cfg(test)]
mod tests;

use std::collections::HashSet;

use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::lexer::tokenize;
use crate::paths::ParseMode;
use crate::span::Span;
use crate::token::TokenKind;
use crate::LANGUAGE_VERSION;

pub fn parse(source: &str, mode: ParseMode) -> Result<Module, Diagnostic> {
    let tokens = tokenize(source)?;
    Parser {
        tokens,
        pos: 0,
        mode,
        group_depth: 0,
        last_span: Span::new(0, 0),
    }
    .parse_module()
}

struct Parser {
    tokens: Vec<crate::token::Token>,
    pos: usize,
    mode: ParseMode,
    group_depth: u32,
    last_span: Span,
}

impl Parser {
    fn parse_module(&mut self) -> Result<Module, Diagnostic> {
        self.skip_newlines();
        if self.is_eof() {
            if self.mode == ParseMode::Interface {
                return Err(self.error(Error::ExpectedLanguageDirective));
            }
            return Ok(Module {
                span: Span::new(0, 0),
                language: None,
                exports: Exports::Closed,
                imports: Vec::new(),
                items: Vec::new(),
            });
        }
        let start = self.cur().span;
        let language = if self.is(TokenKind::Language) {
            if self.mode != ParseMode::Interface {
                return Err(self.error(Error::LanguageDirectiveInSource));
            }
            let version = self.parse_language()?;
            self.skip_newlines();
            Some(version)
        } else if self.mode == ParseMode::Interface {
            return Err(self.error(Error::ExpectedLanguageDirective));
        } else {
            None
        };
        let (exports, imports, items) = self.parse_contents()?;
        let module = Module {
            span: start.merge(self.last_span),
            language,
            exports,
            imports,
            items,
        };
        check_duplicates(&module)?;
        Ok(module)
    }

    fn parse_language(&mut self) -> Result<u32, Diagnostic> {
        self.bump();
        // `language 1` is a bare number. `1n` is accepted too. A fraction is not.
        let lexeme = match &self.cur().kind {
            TokenKind::Int(lexeme) => lexeme.clone(),
            TokenKind::Number(lexeme) if lexeme.chars().all(|ch| ch.is_ascii_digit()) => {
                lexeme.clone()
            }
            _ => return Err(self.error(Error::ExpectedLanguageVersion)),
        };
        let version = lexeme
            .parse::<u32>()
            .map_err(|_| self.error(Error::ExpectedLanguageVersion))?;
        if version == 0 {
            return Err(self.error(Error::ExpectedLanguageVersion));
        }
        if version > LANGUAGE_VERSION {
            return Err(self.error(Error::LanguageTooNew {
                version,
                compiler: LANGUAGE_VERSION,
            }));
        }
        self.bump();
        Ok(version)
    }

    /// Imports, one `@` list, and declarations, in any order. The list may
    /// stand anywhere. A second `@` is a duplicate definition. Imports stay
    /// before the first `:`, `;`, `-`, `&`, `#`, `?`, or `=`. A bare `@` names
    /// nothing. Commas separate names. A newline does not, so the list ends
    /// at the next column-0 declaration.
    fn parse_contents(&mut self) -> Result<(Exports, Vec<Import>, Vec<Item>), Diagnostic> {
        let mut exports = Exports::Closed;
        let mut imports = Vec::new();
        let mut items = Vec::new();
        let mut saw_declaration = false;
        loop {
            let doc = self.take_doc();
            self.skip_newlines();
            if self.is_eof() {
                break;
            }
            if self.is(TokenKind::Export) {
                if !doc.is_empty() {
                    return Err(self.error(Error::DocNotOnDeclaration));
                }
                if matches!(exports, Exports::List(_)) {
                    return Err(self.error(Error::DuplicateDefinition("@".to_string())));
                }
                self.expect_at_column_0()?;
                exports = Exports::List(self.parse_public_list()?);
                continue;
            }
            if self.is(TokenKind::Import) {
                if !doc.is_empty() {
                    return Err(self.error(Error::DocNotOnDeclaration));
                }
                if saw_declaration {
                    return Err(self.error(Error::ImportAfterDeclaration));
                }
                self.expect_at_column_0()?;
                imports.push(self.parse_import()?);
                continue;
            }
            saw_declaration = true;
            let mut item = self.parse_item()?;
            match &mut item {
                Item::Data(data) => data.doc = doc,
                Item::Synonym(synonym) => synonym.doc = doc,
                Item::Def(def) => def.doc = doc,
                Item::Place(place) => place.doc = doc,
                Item::Class(class) => class.doc = doc,
                Item::Instance(_) => {}
                Item::Probe(probe) => probe.doc = doc,
            }
            items.push(item);
        }
        Ok((exports, imports, items))
    }

    fn parse_public_list(&mut self) -> Result<PublicList, Diagnostic> {
        let span = self.cur().span;
        self.bump();
        let mut names = Vec::new();
        loop {
            self.skip_newlines();
            if self.ends_name_list() {
                break;
            }
            if !matches!(self.cur().kind, TokenKind::Ident(_)) {
                return Err(self.error(Error::ExpectedName));
            }
            let span = self.cur().span;
            let name = self.expect_ident(Error::ExpectedName)?;
            names.push(ExportedName { span, name });
            self.skip_newlines();
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            if self.ends_name_list() {
                break;
            }
            return Err(self.error(Error::ExpectedName));
        }
        Ok(PublicList { span, names })
    }

    /// The name list is over when the next column-0 declaration, a doc, or
    /// the end of the file begins. A trailing comma is allowed.
    fn ends_name_list(&self) -> bool {
        self.is_eof()
            || self.is(TokenKind::Doc(String::new()))
            || self.is(TokenKind::Import)
            || self.is(TokenKind::Data)
            || self.is(TokenKind::Type)
            || self.is(TokenKind::Class)
            || self.is(TokenKind::Instance)
            || self.is(TokenKind::Colon)
            || self.is(TokenKind::Export)
            || self.is(TokenKind::Language)
            || self.is(TokenKind::Probe)
            || (self.is(TokenKind::Eq) && self.at_column_0())
    }

    fn parse_import(&mut self) -> Result<Import, Diagnostic> {
        let start = self.cur().span;
        self.bump();
        let TokenKind::String(path) = self.cur().kind.clone() else {
            return Err(self.error(Error::ExpectedImportPath));
        };
        let path = path.clone();
        self.bump();
        self.skip_newlines();
        if self.ends_import() {
            return Ok(Import {
                span: start.merge(self.last_span),
                path,
                names: Vec::new(),
                alias: None,
                alias_span: None,
            });
        }
        if self.is(TokenKind::Colon) && !self.at_column_0() {
            self.bump();
            let alias_span = self.cur().span;
            let alias = self.expect_ident(Error::ExpectedName)?;
            if !is_upper(&alias) {
                return Err(self.error_at(alias_span, Error::ModuleSegment(alias)));
            }
            self.skip_newlines();
            if !self.ends_import() {
                return Err(self.error(Error::ImportClosed));
            }
            return Ok(Import {
                span: start.merge(self.last_span),
                path,
                names: Vec::new(),
                alias: Some(alias),
                alias_span: Some(alias_span),
            });
        }
        let mut names = Vec::new();
        let mut seen = HashSet::new();
        loop {
            self.skip_newlines();
            if self.ends_import() {
                break;
            }
            if !matches!(self.cur().kind, TokenKind::Ident(_)) {
                return Err(self.error(Error::ExpectedImportedName));
            }
            let name_span = self.cur().span;
            let remote = self.expect_ident(Error::ExpectedImportedName)?;
            let mut local = remote.clone();
            let mut span = name_span;
            if self.is(TokenKind::Colon) && !self.at_column_0() {
                self.bump();
                let local_span = self.cur().span;
                local = self.expect_ident(Error::ExpectedName)?;
                span = local_span;
                if !seen.insert(local.clone()) {
                    return Err(self.error_at(local_span, Error::DuplicateDefinition(local)));
                }
            } else if !seen.insert(local.clone()) {
                return Err(self.error_at(name_span, Error::DuplicateDefinition(local)));
            }
            names.push(ImportedName {
                remote,
                local,
                span,
            });
            self.skip_newlines();
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            if self.ends_import() {
                break;
            }
            return Err(self.error(Error::ExpectedImportedName));
        }
        Ok(Import {
            span: start.merge(self.last_span),
            path,
            names,
            alias: None,
            alias_span: None,
        })
    }

    /// A column-0 declaration, a doc, or the end of the file. A colon ends the
    /// import only at column 0, where it starts a word. `name : local` and an
    /// indented `: Alias` stay in the import.
    fn ends_import(&self) -> bool {
        self.is_eof()
            || self.is(TokenKind::Doc(String::new()))
            || self.is(TokenKind::Import)
            || self.is(TokenKind::Data)
            || self.is(TokenKind::Type)
            || self.is(TokenKind::Class)
            || self.is(TokenKind::Instance)
            || self.is(TokenKind::Export)
            || self.is(TokenKind::Language)
            || self.is(TokenKind::Probe)
            || (self.is(TokenKind::Colon) && self.at_column_0())
            || (self.is(TokenKind::Eq) && self.at_column_0())
    }

    fn at_column_0(&self) -> bool {
        let token = self.cur();
        token.line_start && token.col == 0
    }

    /// `Bus:send` is the name `send` from the module imported as `Bus`.
    /// A colon at column 0 still starts a word.
    fn expect_qualified(&mut self, error: Error) -> Result<String, Diagnostic> {
        let name = self.expect_upper(error)?;
        Ok(self.qualify(name))
    }

    fn qualify(&mut self, name: String) -> String {
        if !is_upper(&name) || !self.is(TokenKind::Colon) || self.at_column_0() {
            return name;
        }
        let Some(next) = self.tokens.get(self.pos + 1) else {
            return name;
        };
        if !matches!(next.kind, TokenKind::Ident(_)) {
            return name;
        }
        self.bump();
        let rest = self
            .expect_ident(Error::ExpectedName)
            .expect("the next token is an identifier");
        format!("{name}:{rest}")
    }

    /// `..` lines with no blank line between them or before the next declaration.
    /// A blank line throws the block away. A normal `.` comment does not.
    fn take_doc(&mut self) -> String {
        while self.is(TokenKind::Newline) {
            self.bump();
        }
        let mut lines = Vec::new();
        while self.is(TokenKind::Doc(String::new())) {
            let TokenKind::Doc(text) = self.bump() else {
                break;
            };
            lines.push(text);
            let mut breaks = 0;
            while self.is(TokenKind::Newline) {
                breaks += 1;
                self.bump();
            }
            if self.is(TokenKind::Doc(String::new())) {
                if breaks >= 2 {
                    lines.clear();
                }
                continue;
            }
            if breaks >= 2 {
                return String::new();
            }
            break;
        }
        if lines.iter().all(|line| line.is_empty()) {
            String::new()
        } else {
            lines.join("\n")
        }
    }

    fn parse_item(&mut self) -> Result<Item, Diagnostic> {
        self.expect_at_column_0()?;
        if self.eat(&TokenKind::Data) {
            return self.parse_data().map(Item::Data);
        }
        if self.eat(&TokenKind::Type) {
            return self.parse_synonym().map(Item::Synonym);
        }
        if self.eat(&TokenKind::Class) {
            return self.parse_class().map(Item::Class);
        }
        if self.eat(&TokenKind::Instance) {
            return self.parse_instance().map(Item::Instance);
        }
        if self.is(TokenKind::Colon) {
            return self.parse_def().map(Item::Def);
        }
        if self.is(TokenKind::Eq) {
            return self.parse_place().map(Item::Place);
        }
        if self.is(TokenKind::Probe) {
            return self.parse_probe().map(Item::Probe);
        }
        Err(self.error(Error::ExpectedDeclaration))
    }

    /// `? "name" < picture > [ program ]` at column 0.
    /// The name is a string literal. Both programs start from an empty stack.
    fn parse_probe(&mut self) -> Result<Probe, Diagnostic> {
        let start = self.cur().span;
        self.bump();
        let name_span = self.cur().span;
        let TokenKind::String(name) = self.cur().kind.clone() else {
            return Err(self.error(Error::ExpectedProbeName));
        };
        self.bump();
        self.skip_newlines();
        if !self.eat(&TokenKind::LAngle) {
            return Err(self.error(Error::ExpectedProbePicture));
        }
        let picture_start = self.last_span;
        self.group_depth += 1;
        let mut picture = Vec::new();
        loop {
            self.skip_newlines();
            if self.eat(&TokenKind::RAngle) {
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::UnterminatedArray));
            }
            if !self.starts_term() {
                return Err(self.error(Error::ExpectedTerm));
            }
            picture.push(self.parse_term()?);
        }
        self.group_depth -= 1;
        let picture_span = picture_start.merge(self.last_span);
        self.skip_newlines();
        if !self.is(TokenKind::LBrack) {
            return Err(self.error(Error::ExpectedProbeProgram));
        }
        let term = self.parse_term()?;
        let body_span = term.span;
        let TermNode::Quote(body) = term.node else {
            return Err(self.error_at(term.span, Error::ExpectedProbeProgram));
        };
        Ok(Probe {
            span: start.merge(self.last_span),
            name_span,
            name,
            picture_span,
            picture,
            body_span,
            body,
            doc: String::new(),
        })
    }

    fn parse_data(&mut self) -> Result<Data, Diagnostic> {
        let start = self.last_span;
        // `; foreign Name params` has no constructors. The value comes from JS.
        let foreign = self.eat(&TokenKind::Foreign);
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedTypeName)?;
        let mut params = Vec::new();
        while self.is_lower_ident() && !self.cur().line_start {
            params.push(self.expect_lower(Error::ExpectedTypeVariable)?);
        }
        if foreign {
            self.skip_newlines();
            if self.is_eof() || self.is_item_start() || self.is(TokenKind::Doc(String::new())) {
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
            return Err(self.error(Error::ForeignType));
        }
        self.skip_newlines();
        let newtype = if self.eat(&TokenKind::EqEq) {
            true
        } else {
            self.expect(&TokenKind::Eq, Error::ExpectedEq)?;
            false
        };
        let mut ctors = Vec::new();
        loop {
            self.skip_newlines();
            // A leading `|` lines the constructors up. It is not a constructor.
            if ctors.is_empty() {
                let _ = self.eat(&TokenKind::Pipe);
                self.skip_newlines();
            }
            if self.is_eof() || self.is_item_start() {
                break;
            }
            ctors.push(self.parse_ctor()?);
            self.skip_newlines();
            if self.eat(&TokenKind::Pipe) {
                continue;
            }
            break;
        }
        if ctors.is_empty() {
            return Err(self.error(Error::ExpectedConstructor));
        }
        if newtype && ctors.len() != 1 {
            return Err(self.error_at(start, Error::NewtypeOneConstructor));
        }
        if newtype && ctors[0].fields.len() != 1 {
            return Err(self.error_at(ctors[0].span, Error::NewtypeOneField));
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

    fn parse_synonym(&mut self) -> Result<Synonym, Diagnostic> {
        let name_span = self.cur().span;
        let name = self.expect_upper(Error::ExpectedTypeName)?;
        let mut params = Vec::new();
        let mut seen = HashSet::new();
        while self.is_lower_ident() && !self.cur().line_start {
            let param = self.expect_lower(Error::ExpectedTypeVariable)?;
            if !seen.insert(param.clone()) {
                return Err(self.error_at(
                    self.last_span,
                    Error::DuplicateTypeVariable(param.to_string()),
                ));
            }
            params.push(param);
        }
        self.skip_newlines();
        let rhs = self.parse_type_item()?;
        Ok(Synonym {
            name_span,
            name,
            params,
            rhs,
            doc: String::new(),
        })
    }

    fn parse_ctor(&mut self) -> Result<Ctor, Diagnostic> {
        let start = self.cur().span;
        let name = self.expect_upper(Error::ExpectedConstructor)?;
        if self.named_fields_ahead() {
            let fields = self.parse_named_ctor_fields()?;
            if fields.len() < 2 {
                return Err(self.error_at(start, Error::SingleFieldUnnamed));
            }
            return Ok(Ctor {
                span: start.merge(self.last_span),
                name,
                fields,
            });
        }
        let mut fields = Vec::new();
        if !self.stops_ctor_field() && self.starts_type_item() {
            fields.push(CtorField {
                name: None,
                ty: self.parse_type_item()?,
            });
            if !self.stops_ctor_field() && self.starts_type_item() {
                return Err(self.error_at(start, Error::SeveralFieldsNeedNames));
            }
        }
        Ok(Ctor {
            span: start.merge(self.last_span),
            name,
            fields,
        })
    }

    /// `frs : a, snd : b`. A newline may sit before the first name and after a comma.
    fn parse_named_ctor_fields(&mut self) -> Result<Vec<CtorField>, Diagnostic> {
        let mut fields: Vec<CtorField> = Vec::new();
        loop {
            self.skip_newlines();
            if !self.named_field_here() {
                break;
            }
            let name_span = self.cur().span;
            let name = self.expect_lower(Error::ExpectedFieldName)?;
            if fields
                .iter()
                .any(|field| field.name.as_deref() == Some(name.as_str()))
            {
                return Err(self.error_at(name_span, Error::DuplicateFieldName));
            }
            self.expect(&TokenKind::Colon, Error::ExpectedColon)?;
            let ty = self.parse_type_item()?;
            fields.push(CtorField {
                name: Some(name),
                ty,
            });
            self.skip_newlines();
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            if self.named_field_here() {
                continue;
            }
            break;
        }
        Ok(fields)
    }

    fn named_field_here(&self) -> bool {
        self.is_lower_ident()
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|token| matches!(token.kind, TokenKind::Colon))
    }

    /// A named field may start on the next line. A positional field may not.
    fn named_fields_ahead(&self) -> bool {
        let mut index = self.pos;
        loop {
            let Some(token) = self.tokens.get(index) else {
                return false;
            };
            if matches!(token.kind, TokenKind::Newline) {
                index += 1;
                continue;
            }
            let TokenKind::Ident(name) = &token.kind else {
                return false;
            };
            if !is_lower(name) {
                return false;
            }
            return matches!(
                self.tokens.get(index + 1).map(|token| &token.kind),
                Some(TokenKind::Colon)
            );
        }
    }

    fn stops_ctor_field(&self) -> bool {
        if self.is_eof() || self.is(TokenKind::Pipe) || self.is_item_start() {
            return true;
        }
        if self.group_depth == 0 && (self.is(TokenKind::Newline) || self.cur().line_start) {
            return true;
        }
        false
    }

    fn parse_def(&mut self) -> Result<Def, Diagnostic> {
        self.skip_newlines();
        let start = self.cur().span;
        self.expect(&TokenKind::Colon, Error::ExpectedColon)?;
        // `foreign` sits after `:` and before the name. A repeat is not a name.
        let mut vis = Vis::PUBLIC;
        if self.eat(&TokenKind::Foreign) {
            vis.foreign = true;
        }
        let name_span = self.cur().span;
        let name = self.expect_ident(Error::ExpectedDefinitionName)?;
        self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
        self.group_depth += 1;
        let scheme = self.parse_scheme()?;
        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
        self.group_depth -= 1;
        // Words after `)` on this line are the body. Equations start on the next line.
        let same_line = self.parse_same_line_terms()?;
        let (body, clauses) = if vis.is_foreign() {
            if !same_line.is_empty() {
                return Err(self.error(Error::ForeignHasBody));
            }
            self.reject_following_body(Error::ForeignHasBody)?;
            (Vec::new(), Vec::new())
        } else if self.mode == ParseMode::Interface {
            if !same_line.is_empty() {
                return Err(self.error(Error::InterfaceHasBody));
            }
            self.reject_following_body(Error::InterfaceHasBody)?;
            (Vec::new(), Vec::new())
        } else if !same_line.is_empty() {
            let mut body = same_line;
            body.extend(self.parse_body()?);
            (body, Vec::new())
        // A first body line of patterns and `->` is equations, one bare name included.
        } else if self.clause_block_starts() {
            let clauses = self.parse_clauses()?;
            if clauses.is_empty() {
                return Err(self.error_at(name_span, Error::MissingBody));
            }
            (Vec::new(), clauses)
        } else {
            let body = self.parse_body()?;
            if body.is_empty() {
                return Err(self.error_at(name_span, Error::MissingBody));
            }
            (body, Vec::new())
        };
        Ok(Def {
            span: start.merge(self.last_span),
            name_span,
            vis,
            name,
            scheme,
            body,
            clauses,
            doc: String::new(),
        })
    }

    /// `= name Type` at column 0, then a program `( -- Type )`.
    /// A glued `=name` is a term, not this declaration.
    fn parse_place(&mut self) -> Result<crate::ast::Place, Diagnostic> {
        let start = self.cur().span;
        self.expect(&TokenKind::Eq, Error::ExpectedEq)?;
        let name_span = self.cur().span;
        let name = self.expect_ident(Error::ExpectedDefinitionName)?;
        if self.is_eof() || self.cur().line_start || self.is(TokenKind::Newline) {
            return Err(self.error(Error::ExpectedType));
        }
        let ty = self.parse_type_item()?;
        let same_line = self.parse_same_line_terms()?;
        let body = if self.mode == ParseMode::Interface {
            if !same_line.is_empty() {
                return Err(self.error(Error::InterfaceHasBody));
            }
            self.reject_following_body(Error::InterfaceHasBody)?;
            Vec::new()
        } else if !same_line.is_empty() {
            let mut body = same_line;
            body.extend(self.parse_body()?);
            body
        } else {
            let body = self.parse_body()?;
            if body.is_empty() {
                return Err(self.error_at(name_span, Error::MissingBody));
            }
            body
        };
        Ok(crate::ast::Place {
            span: start.merge(self.last_span),
            name_span,
            name,
            ty,
            body,
            doc: String::new(),
        })
    }

    /// Terms after the scheme on the declaration line. `->` here is not an equation.
    fn parse_same_line_terms(&mut self) -> Result<Vec<Term>, Diagnostic> {
        let mut terms = Vec::new();
        loop {
            if self.is_eof() || self.is(TokenKind::Newline) || self.cur().line_start {
                break;
            }
            if self.is(TokenKind::Arrow) {
                return Err(self.error(Error::ExpectedTerm));
            }
            if !self.starts_term() {
                break;
            }
            terms.push(self.parse_term()?);
        }
        Ok(terms)
    }

    fn parse_class(&mut self) -> Result<Class, Diagnostic> {
        // `& Comparable a, Show a => Sortable a`, or `& Sortable a` when there is no superclass.
        let first_span = self.cur().span;
        let first_name = self.expect_qualified(Error::ExpectedClassName)?;
        let first_args = self.parse_class_args()?;
        self.skip_newlines();
        let (name, name_span, params, supers) =
            if self.is(TokenKind::Comma) || self.is(TokenKind::FatArrow) {
                if first_args.is_empty() {
                    return Err(self.error(Error::ExpectedClassArgument));
                }
                let mut supers = vec![Constraint {
                    class_name: first_name,
                    args: first_args,
                }];
                while self.eat(&TokenKind::Comma) {
                    self.skip_newlines();
                    let class_name = self.expect_qualified(Error::ExpectedClassName)?;
                    let args = self.parse_class_args()?;
                    if args.is_empty() {
                        return Err(self.error(Error::ExpectedClassArgument));
                    }
                    supers.push(Constraint { class_name, args });
                    self.skip_newlines();
                }
                self.expect(&TokenKind::FatArrow, Error::ExpectedFatArrow)?;
                self.skip_newlines();
                let name_span = self.cur().span;
                let name = self.expect_upper(Error::ExpectedClassName)?;
                let params = self.parse_class_params()?;
                (name, name_span, params, supers)
            } else {
                (
                    first_name,
                    first_span,
                    self.params_from_args(first_args)?,
                    Vec::new(),
                )
            };
        let mut methods = Vec::new();
        loop {
            self.skip_newlines();
            if self.stops_method_list() {
                break;
            }
            let checkpoint = self.pos;
            let doc = self.take_indented_doc();
            self.skip_newlines();
            if !doc.is_empty() && !self.starts_method() {
                self.pos = checkpoint;
                break;
            }
            if self.stops_method_list() {
                break;
            }
            let name_span = self.cur().span;
            let method = self.expect_ident(Error::ExpectedMethodName)?;
            self.expect(&TokenKind::LParen, Error::ExpectedLParen)?;
            self.group_depth += 1;
            let scheme = self.parse_scheme()?;
            self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
            self.group_depth -= 1;
            methods.push(MethodSig {
                name: method,
                name_span,
                scheme,
                doc,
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

    /// A newline ends the header. The method on the next line is not another argument.
    /// A grouped type still wraps its own lines inside `parse_type_item`.
    fn parse_class_args(&mut self) -> Result<Vec<Type>, Diagnostic> {
        let mut args = Vec::new();
        loop {
            if self.stops_class_arg() {
                break;
            }
            args.push(self.parse_type_item()?);
        }
        Ok(args)
    }

    fn stops_class_arg(&self) -> bool {
        self.is(TokenKind::Comma)
            || self.is(TokenKind::FatArrow)
            || self.is(TokenKind::Newline)
            || self.is_eof()
            || !self.starts_type_item()
    }

    fn parse_class_params(&mut self) -> Result<Vec<String>, Diagnostic> {
        let mut params = Vec::new();
        while self.is_lower_ident() && !self.cur().line_start {
            params.push(self.expect_lower(Error::ExpectedTypeVariable)?);
        }
        Ok(params)
    }

    fn params_from_args(&self, args: Vec<Type>) -> Result<Vec<String>, Diagnostic> {
        let mut params = Vec::new();
        for arg in args {
            match arg {
                Type::Var(name) => params.push(name),
                _ => return Err(self.error_at(self.last_span, Error::ExpectedTypeVariable)),
            }
        }
        Ok(params)
    }

    fn instance_context_ahead(&self) -> bool {
        let mut index = self.pos;
        let mut depth = 0u32;
        let mut after_comma = false;
        while let Some(token) = self.tokens.get(index) {
            match token.kind {
                TokenKind::LParen => {
                    depth += 1;
                    after_comma = false;
                }
                TokenKind::RParen => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                    after_comma = false;
                }
                TokenKind::FatArrow if depth == 0 => return true,
                TokenKind::Comma if depth == 0 => after_comma = true,
                TokenKind::Newline if depth == 0 => {
                    if !after_comma {
                        return false;
                    }
                }
                TokenKind::Eof => return false,
                _ => after_comma = false,
            }
            index += 1;
        }
        false
    }

    fn parse_instance(&mut self) -> Result<Instance, Diagnostic> {
        let start = self.last_span;
        let mut constraints = Vec::new();
        if self.instance_context_ahead() {
            loop {
                let class_name = self.expect_qualified(Error::ExpectedClassName)?;
                let args = self.parse_class_args()?;
                if args.is_empty() {
                    return Err(self.error(Error::ExpectedClassArgument));
                }
                constraints.push(Constraint { class_name, args });
                self.skip_newlines();
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
                self.skip_newlines();
            }
            self.expect(&TokenKind::FatArrow, Error::ExpectedFatArrow)?;
            self.skip_newlines();
        }
        let mut class_names = vec![self.expect_qualified(Error::ExpectedClassName)?];
        while self.eat(&TokenKind::Comma) {
            self.skip_newlines();
            class_names.push(self.expect_qualified(Error::ExpectedClassName)?);
        }
        let mut args = Vec::new();
        while !self.is(TokenKind::Newline) && !self.is_eof() {
            if self.starts_type_item() {
                args.push(self.parse_type_item()?);
            } else {
                break;
            }
        }
        let newtype = self.eat(&TokenKind::EqEq);
        self.skip_newlines();
        let mut methods = Vec::new();
        if newtype {
            if !self.stops_method_list() {
                return Err(self.error(Error::NewtypeInstanceHasMethods));
            }
        } else {
            loop {
                self.skip_newlines();
                if self.stops_method_list() {
                    break;
                }
                let name_span = self.cur().span;
                let name = self.expect_ident(Error::ExpectedMethodName)?;
                self.expect(&TokenKind::Eq, Error::ExpectedEq)?;
                let word = self.expect_ident(Error::ExpectedWord)?;
                let word = if is_upper(&word) {
                    self.qualify(word)
                } else {
                    word
                };
                methods.push(MethodBind {
                    name,
                    name_span,
                    word,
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

    fn cur(&self) -> &crate::token::Token {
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

    fn eat_group(&mut self, kind: &TokenKind) -> bool {
        if self.eat(kind) {
            self.group_depth += 1;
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

    fn expect_at_column_0(&self) -> Result<(), Diagnostic> {
        let token = self.cur();
        if token.col == 0 && token.line_start {
            Ok(())
        } else {
            Err(self.error(Error::DeclarationColumn))
        }
    }

    fn is_item_start(&self) -> bool {
        self.item_start_at(self.pos)
    }

    /// A column-0 `..` documents the next declaration, so it ends the method list.
    /// An indented `..` is the next method's text.
    fn stops_method_list(&self) -> bool {
        self.is_eof() || self.is_item_start() || self.is_column_0_doc()
    }

    fn is_column_0_doc(&self) -> bool {
        self.is(TokenKind::Doc(String::new())) && self.at_column_0()
    }

    fn starts_method(&self) -> bool {
        matches!(self.cur().kind, TokenKind::Ident(_))
    }

    /// Indented `..` lines directly above a method. A column-0 `..` stays for
    /// the next declaration. A blank line throws the block away.
    fn take_indented_doc(&mut self) -> String {
        let mut lines = Vec::new();
        while self.is(TokenKind::Doc(String::new())) && !self.at_column_0() {
            let TokenKind::Doc(text) = self.bump() else {
                break;
            };
            lines.push(text);
            let mut breaks = 0;
            while self.is(TokenKind::Newline) {
                breaks += 1;
                self.bump();
            }
            let next_indented = self.is(TokenKind::Doc(String::new())) && !self.at_column_0();
            if next_indented {
                if breaks >= 2 {
                    lines.clear();
                }
                continue;
            }
            if breaks >= 2 {
                return String::new();
            }
            break;
        }
        if lines.iter().all(|line| line.is_empty()) {
            String::new()
        } else {
            lines.join("\n")
        }
    }

    fn skip_newlines(&mut self) {
        while self.is(TokenKind::Newline) {
            self.bump();
        }
    }

    fn skip_grouped_newlines(&mut self) {
        if self.group_depth > 0 {
            self.skip_newlines();
        }
    }

    fn error(&self, error: Error) -> Diagnostic {
        self.error_at(self.cur().span, error)
    }

    fn error_at(&self, span: Span, error: Error) -> Diagnostic {
        Diagnostic::new(span, error)
    }

    fn ident_text(&self) -> Option<&str> {
        match &self.cur().kind {
            TokenKind::Ident(name) => Some(name),
            _ => None,
        }
    }

    fn is_lower_ident(&self) -> bool {
        self.ident_text().is_some_and(|name| is_lower(name))
    }

    fn is_upper_ident(&self) -> bool {
        self.ident_text().is_some_and(|name| is_upper(name))
    }

    fn expect_ident(&mut self, error: Error) -> Result<String, Diagnostic> {
        let Some(name) = self.ident_text().map(str::to_string) else {
            return Err(self.error(error));
        };
        self.bump();
        Ok(name)
    }

    fn expect_upper(&mut self, error: Error) -> Result<String, Diagnostic> {
        if self.ident_text().is_some_and(|name| !is_upper(name)) {
            return Err(self.error(Error::TypeConstructorCase));
        }
        self.expect_ident(error)
    }

    fn expect_lower(&mut self, error: Error) -> Result<String, Diagnostic> {
        if self.ident_text().is_some_and(|name| !is_lower(name)) {
            return Err(self.error(Error::TypeVariableCase));
        }
        self.expect_ident(error)
    }

    fn is_tail_token(&self) -> bool {
        matches!(self.cur().kind, TokenKind::Dot | TokenKind::Tail(_))
    }

    fn starts_type_item(&self) -> bool {
        self.is_lower_ident() || self.is_upper_ident() || self.is(TokenKind::LParen)
    }

    fn starts_atom(&self) -> bool {
        self.starts_type_item()
    }

    fn starts_term(&self) -> bool {
        matches!(
            self.cur().kind,
            TokenKind::Ident(_)
                | TokenKind::Int(_)
                | TokenKind::Number(_)
                | TokenKind::String(_)
                | TokenKind::True
                | TokenKind::False
                | TokenKind::Unit
                | TokenKind::Field(_)
                | TokenKind::FieldSet(_)
                | TokenKind::PlaceSet(_)
                | TokenKind::PlaceBind(_)
                | TokenKind::LBrack
                | TokenKind::LAngle
        )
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

fn check_duplicates(module: &Module) -> Result<(), Diagnostic> {
    let mut types = HashSet::new();
    let mut words = HashSet::new();
    let mut classes = HashSet::new();
    for item in &module.items {
        match item {
            Item::Data(data) => {
                claim(&mut types, &data.name, data.name_span)?;
                for ctor in &data.ctors {
                    claim(&mut words, &ctor.name, ctor.span)?;
                }
            }
            Item::Synonym(synonym) => claim(&mut types, &synonym.name, synonym.name_span)?,
            Item::Def(def) => claim(&mut words, &def.name, def.name_span)?,
            Item::Place(place) => claim(&mut words, &place.name, place.name_span)?,
            Item::Class(class) => claim(&mut classes, &class.name, class.name_span)?,
            Item::Instance(_) | Item::Probe(_) => {}
        }
    }
    Ok(())
}

fn claim(seen: &mut HashSet<String>, name: &str, span: Span) -> Result<(), Diagnostic> {
    if !seen.insert(name.to_string()) {
        Err(Diagnostic::new(
            span,
            Error::DuplicateDefinition(name.to_string()),
        ))
    } else {
        Ok(())
    }
}
