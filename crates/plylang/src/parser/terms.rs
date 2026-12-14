use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;
use crate::token::TokenKind;

use super::{is_upper, Parser};

impl Parser {
    pub(super) fn parse_term(&mut self) -> Result<Term, Diagnostic> {
        let mut out = Vec::new();
        self.parse_term_into(&mut out)?;
        if out.len() == 1 {
            Ok(out.pop().unwrap())
        } else {
            // Only happens for `.def name ( sig ) = expr ;` in single-term contexts;
            // callers using `parse_terms_into` flatten it directly.
            let span = out
                .first()
                .map(|f| f.span.merge(out.last().unwrap().span))
                .unwrap_or(self.last_span);
            Ok(self.term(span, TermNode::Quote(out)))
        }
    }

    pub(super) fn parse_term_into(&mut self, out: &mut Vec<Term>) -> Result<(), Diagnostic> {
        let doc = self.take_doc();
        let start = self.cur().span;
        let kind = self.cur().kind.clone();
        match kind {
            TokenKind::LBrack => {
                self.bump();
                out.push(self.parse_quote_or_match(start)?);
                Ok(())
            }
            TokenKind::LAngle => {
                self.bump();
                out.push(self.parse_array(start)?);
                Ok(())
            }
            TokenKind::LBrace => {
                self.bump();
                out.push(self.parse_record(start)?);
                Ok(())
            }
            TokenKind::Field(name) => {
                self.bump();
                if is_upper(&name) {
                    out.push(self.term(start, TermNode::Unpack(name)));
                } else {
                    out.push(self.term(start, TermNode::Field(name)));
                }
                Ok(())
            }
            TokenKind::FieldSet(name) => {
                self.bump();
                out.push(self.term(start, TermNode::FieldSet(name)));
                Ok(())
            }
            TokenKind::Sym(_) => self.parse_sym_term_into(doc, out),
            TokenKind::True => {
                self.bump();
                out.push(self.term(start, TermNode::Lit(Lit::Bool(true))));
                Ok(())
            }
            TokenKind::False => {
                self.bump();
                out.push(self.term(start, TermNode::Lit(Lit::Bool(false))));
                Ok(())
            }
            TokenKind::Unit => {
                self.bump();
                out.push(self.term(start, TermNode::Lit(Lit::Unit)));
                Ok(())
            }
            TokenKind::Int(lexeme) => {
                self.bump();
                out.push(self.term(start, TermNode::Lit(Lit::Int(lexeme))));
                Ok(())
            }
            TokenKind::Number(lexeme) => {
                self.bump();
                out.push(self.term(start, TermNode::Lit(Lit::Number(lexeme))));
                Ok(())
            }
            TokenKind::String(value) => {
                self.bump();
                out.push(self.term(start, TermNode::Lit(Lit::String(value))));
                Ok(())
            }
            TokenKind::Ident(name) => {
                let upper = is_upper(&name);
                self.bump();
                if upper && self.is(TokenKind::Slash) {
                    if let Some(next) = self.tokens.get(self.pos + 1).cloned() {
                        if let TokenKind::Field(member) = next.kind {
                            if is_upper(&member) {
                                self.bump();
                                self.bump();
                                out.push(self.term(
                                    start.merge(self.last_span),
                                    TermNode::Unpack(format!("{name}/{member}")),
                                ));
                                return Ok(());
                            }
                        }
                    }
                }
                let name = if upper { self.qualify(name) } else { name };
                out.push(self.term(start.merge(self.last_span), TermNode::Word(name)));
                Ok(())
            }
            _ => Err(self.error(Error::ExpectedTerm)),
        }
    }

    /// A `.name` symbol inside a term sequence:
    /// - `.name :` or `.name ( Type ) :` -> `VarDecl` (mutable local variable)
    /// - `.name =` or `.Alias/name =` -> `VarSet`
    /// - `.def name ( sig ) body ;` or `.def name ( sig ) = expr ;` -> `LocalDef`
    /// - `.data Name ... ;` / `.newtype Name ... ;` -> `LocalData`
    /// - `.alias Name ... = Type ;` -> `LocalSynonym`
    fn parse_sym_term_into(&mut self, doc: String, out: &mut Vec<Term>) -> Result<(), Diagnostic> {
        let start = self.cur().span;
        if let Some(form) = self.classify_var_sym(self.pos) {
            match form {
                VarSymForm::Decl => {
                    let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
                    let ty = if self.eat(&TokenKind::LParen) {
                        let ty = self.parse_paren_type_body()?;
                        self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
                        Some(ty)
                    } else {
                        None
                    };
                    self.expect(&TokenKind::Colon, Error::ExpectedColon)?;
                    out.push(self.term(
                        start.merge(self.last_span),
                        TermNode::VarDecl {
                            name,
                            name_span,
                            ty,
                            mutable: true,
                            doc,
                        },
                    ));
                    return Ok(());
                }
                VarSymForm::Set => {
                    let (name_span, name) = self.expect_sym(Error::ExpectedDefinitionName)?;
                    self.expect(&TokenKind::Eq, Error::ExpectedEq)?;
                    out.push(self.term(
                        start.merge(self.last_span),
                        TermNode::VarSet { name, name_span },
                    ));
                    return Ok(());
                }
            }
        }
        let TokenKind::Sym(dir) = self.cur().kind.clone() else {
            return Err(self.error(Error::ExpectedTerm));
        };
        match dir.as_str() {
            "def" => {
                self.bump();
                let (mut def, stack_expr) = self.parse_def_body(start, doc)?;
                if let Some(mut expr_terms) = stack_expr {
                    out.append(&mut expr_terms);
                    def.from_stack = true;
                    def.has_body = false;
                }
                out.push(self.term(
                    start.merge(self.last_span),
                    TermNode::LocalDef(Box::new(def)),
                ));
                Ok(())
            }
            "data" => {
                self.bump();
                let mut data = self.parse_data_decl(start, false)?;
                data.doc = doc;
                out.push(self.term(
                    start.merge(self.last_span),
                    TermNode::LocalData(Box::new(data)),
                ));
                Ok(())
            }
            "newtype" => {
                self.bump();
                let mut data = self.parse_newtype_decl(start, false)?;
                data.doc = doc;
                out.push(self.term(
                    start.merge(self.last_span),
                    TermNode::LocalData(Box::new(data)),
                ));
                Ok(())
            }
            "alias" => {
                self.bump();
                let mut syn = self.parse_alias_decl(start)?;
                syn.doc = doc;
                out.push(self.term(
                    start.merge(self.last_span),
                    TermNode::LocalSynonym(Box::new(syn)),
                ));
                Ok(())
            }
            _ => Err(self.error(Error::ExpectedTerm)),
        }
    }

    pub(super) fn classify_var_sym(&self, index: usize) -> Option<VarSymForm> {
        let next = self.tokens.get(index + 1)?;
        match next.kind {
            TokenKind::Colon => Some(VarSymForm::Decl),
            TokenKind::Eq => Some(VarSymForm::Set),
            TokenKind::LParen => {
                let after = self.skip_balanced(index + 1, &TokenKind::LParen, &TokenKind::RParen)?;
                matches!(self.tokens.get(after).map(|t| &t.kind), Some(TokenKind::Colon))
                    .then_some(VarSymForm::Decl)
            }
            _ => None,
        }
    }

    fn is_local_directive_ahead(&self, index: usize) -> bool {
        let Some(TokenKind::Sym(dir)) = self.tokens.get(index).map(|t| &t.kind) else {
            return false;
        };
        let next = self.tokens.get(index + 1).map(|t| &t.kind);
        match dir.as_str() {
            "def" => matches!(next, Some(TokenKind::Ident(_))),
            "data" | "newtype" | "alias" => {
                matches!(next, Some(TokenKind::Ident(n)) if is_upper(n))
            }
            _ => false,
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
            self.parse_term_into(&mut terms)?;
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
            if matches!(self.cur().kind, TokenKind::Sym(_))
                && self.classify_var_sym(self.pos).is_none()
                && !self.is_local_directive_ahead(self.pos)
            {
                let name_span = self.cur().span;
                let TokenKind::Sym(name) = self.cur().kind.clone() else {
                    unreachable!()
                };
                if name.contains('/') || is_upper(&name) {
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
            self.parse_term_into(&mut current)?;
        }
        if self.is(TokenKind::RAngle)
            && self.tokens.get(self.pos + 1).is_some_and(|next| {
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
            self.parse_term_into(&mut terms)?;
        }
        Ok(self.term(start.merge(self.last_span), TermNode::Quote(terms)))
    }

    pub(super) fn term(&self, span: Span, node: TermNode) -> Term {
        Term { span, node }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum VarSymForm {
    Decl,
    Set,
}
