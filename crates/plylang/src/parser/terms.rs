use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;
use crate::token::TokenKind;

use super::{is_upper, Parser};

impl Parser {
    pub(super) fn parse_term(&mut self) -> Result<Term, Diagnostic> {
        let doc = self.take_doc();
        let start = self.cur().span;
        let kind = self.cur().kind.clone();
        match kind {
            TokenKind::LBrack => {
                self.bump();
                self.parse_quote_or_match(start)
            }
            TokenKind::LAngle => {
                self.bump();
                self.parse_array(start)
            }
            TokenKind::LBrace => {
                self.bump();
                self.parse_record(start)
            }
            TokenKind::Field(name) => {
                self.bump();
                if is_upper(&name) {
                    Ok(self.term(start, TermNode::Unpack(name)))
                } else {
                    Ok(self.term(start, TermNode::Field(name)))
                }
            }
            TokenKind::FieldSet(name) => {
                self.bump();
                Ok(self.term(start, TermNode::FieldSet(name)))
            }
            TokenKind::Sym(_) => self.parse_sym_term(doc),
            TokenKind::True => {
                self.bump();
                Ok(self.term(start, TermNode::Lit(Lit::Bool(true))))
            }
            TokenKind::False => {
                self.bump();
                Ok(self.term(start, TermNode::Lit(Lit::Bool(false))))
            }
            TokenKind::Unit => {
                self.bump();
                Ok(self.term(start, TermNode::Lit(Lit::Unit)))
            }
            TokenKind::Int(lexeme) => {
                self.bump();
                Ok(self.term(start, TermNode::Lit(Lit::Int(lexeme))))
            }
            TokenKind::Number(lexeme) => {
                self.bump();
                Ok(self.term(start, TermNode::Lit(Lit::Number(lexeme))))
            }
            TokenKind::String(value) => {
                self.bump();
                Ok(self.term(start, TermNode::Lit(Lit::String(value))))
            }
            TokenKind::Ident(name) => {
                let upper = is_upper(&name);
                self.bump();
                if upper && self.is(TokenKind::Colon) {
                    if let Some(next) = self.tokens.get(self.pos + 1).cloned() {
                        if let TokenKind::Field(member) = next.kind {
                            if is_upper(&member) {
                                self.bump();
                                self.bump();
                                return Ok(self.term(
                                    start.merge(self.last_span),
                                    TermNode::Unpack(format!("{name}:{member}")),
                                ));
                            }
                        }
                    }
                }
                let name = if upper { self.qualify(name) } else { name };
                Ok(self.term(start.merge(self.last_span), TermNode::Word(name)))
            }
            _ => Err(self.error(Error::ExpectedTerm)),
        }
    }

    /// A `.name` symbol inside a term sequence:
    /// - `.name :` or `.name ( Type ) :` -> `VarDecl`
    /// - `.name =` or `.Alias:name =` -> `VarSet`
    /// - `.name ( sig ) [ body ] ::` or `.name ( sig ) ::` -> `LocalDef`
    /// - `.Name ( ... ) ;` / `.Name ( ... ) ==` -> `LocalData`
    /// - `.Name ( ... ) -` -> `LocalSynonym`
    fn parse_sym_term(&mut self, doc: String) -> Result<Term, Diagnostic> {
        let start = self.cur().span;
        match self.classify_sym_form(self.pos) {
            Some(SymForm::Data | SymForm::Newtype) => {
                let mut data = self.parse_data_decl()?;
                data.doc = doc;
                Ok(self.term(start.merge(self.last_span), TermNode::LocalData(Box::new(data))))
            }
            Some(SymForm::Synonym) => {
                let mut syn = self.parse_synonym_decl()?;
                syn.doc = doc;
                Ok(self.term(
                    start.merge(self.last_span),
                    TermNode::LocalSynonym(Box::new(syn)),
                ))
            }
            Some(SymForm::DefBody) => {
                let mut def = self.parse_def_decl(true)?;
                def.doc = doc;
                Ok(self.term(start.merge(self.last_span), TermNode::LocalDef(Box::new(def))))
            }
            Some(SymForm::DefStack) => {
                let mut def = self.parse_def_decl(false)?;
                def.doc = doc;
                Ok(self.term(start.merge(self.last_span), TermNode::LocalDef(Box::new(def))))
            }
            Some(SymForm::VarDecl) => {
                let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
                let ty = if self.eat(&TokenKind::LParen) {
                    let ty = self.parse_paren_type_body()?;
                    self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
                    Some(ty)
                } else {
                    None
                };
                self.expect(&TokenKind::Colon, Error::ExpectedColon)?;
                Ok(self.term(
                    start.merge(self.last_span),
                    TermNode::VarDecl {
                        name,
                        name_span,
                        ty,
                        doc,
                    },
                ))
            }
            Some(SymForm::VarSet) => {
                let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
                self.expect(&TokenKind::Eq, Error::ExpectedEq)?;
                Ok(self.term(
                    start.merge(self.last_span),
                    TermNode::VarSet { name, name_span },
                ))
            }
            _ => Err(self.error(Error::ExpectedTerm)),
        }
    }

    fn parse_array(&mut self, start: Span) -> Result<Term, Diagnostic> {
        let mut terms = Vec::new();
        loop {
            if self.eat(&TokenKind::RAngle) {
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::UnterminatedArray));
            }
            terms.push(self.parse_term()?);
        }
        Ok(self.term(start.merge(self.last_span), TermNode::Array(terms)))
    }

    fn parse_record(&mut self, start: Span) -> Result<Term, Diagnostic> {
        let mut fields: Vec<RecordField> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut current: Vec<Term> = Vec::new();
        loop {
            let checkpoint = self.pos;
            let doc = self.take_doc();
            if self.eat(&TokenKind::RBrace) {
                if !current.is_empty() || fields.is_empty() {
                    return Err(self.error_at(self.last_span, Error::ExpectedFieldName));
                }
                break;
            }
            if !doc.is_empty() {
                self.pos = checkpoint;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::UnterminatedRecord));
            }
            if matches!(self.cur().kind, TokenKind::Sym(_)) && self.classify_sym_form(self.pos).is_none() {
                let name_span = self.cur().span;
                let TokenKind::Sym(name) = self.cur().kind.clone() else {
                    unreachable!()
                };
                if name.contains(':') || is_upper(&name) {
                    return Err(self.error_at(name_span, Error::ExpectedFieldName));
                }
                self.bump();
                if !seen.insert(name.clone()) {
                    return Err(self.error_at(name_span, Error::DuplicateFieldName));
                }
                fields.push(RecordField {
                    terms: std::mem::take(&mut current),
                    name,
                    name_span,
                });
                continue;
            }
            current.push(self.parse_term()?);
        }
        if self.is(TokenKind::RAngle)
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|next| {
                    matches!(next.kind, TokenKind::RAngle) && self.cur().span.end == next.span.start
                })
        {
            self.bump();
            self.bump();
            return Ok(self.term(
                start.merge(self.last_span),
                TermNode::RecordUpdate { fields },
            ));
        }
        if let TokenKind::Ident(name) = self.cur().kind.clone() {
            if is_upper(&name) {
                let ctor_start = self.cur().span;
                self.bump();
                let ctor = self.qualify(name);
                let ctor_span = ctor_start.merge(self.last_span);
                return Ok(self.term(
                    start.merge(self.last_span),
                    TermNode::RecordConstruct {
                        ctor,
                        ctor_span,
                        fields,
                    },
                ));
            }
        }
        Err(self.error(Error::ExpectedRecordTarget))
    }

    pub(super) fn parse_quote_or_match(&mut self, start: Span) -> Result<Term, Diagnostic> {
        if self.match_block_starts() {
            let clauses = self.parse_match_clauses(start)?;
            return Ok(self.term(start.merge(self.last_span), TermNode::Match(clauses)));
        }
        let mut terms = Vec::new();
        loop {
            // Skip stray doc comments inside a quotation before `]`.
            let checkpoint = self.pos;
            let doc = self.take_doc();
            if self.eat(&TokenKind::RBrack) {
                break;
            }
            if !doc.is_empty() {
                self.pos = checkpoint;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::UnterminatedQuotation));
            }
            terms.push(self.parse_term()?);
        }
        Ok(self.term(start.merge(self.last_span), TermNode::Quote(terms)))
    }

    pub(super) fn term(&self, span: Span, node: TermNode) -> Term {
        Term { span, node }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SymForm {
    Data,
    Newtype,
    ForeignData,
    Synonym,
    Class,
    ForeignDef,
    DefBody,
    DefStack,
    VarDecl,
    VarSet,
}
