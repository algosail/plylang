use std::collections::HashSet;

use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;
use crate::token::TokenKind;

use super::{is_lower, is_upper, Parser};

impl Parser {
    pub(super) fn parse_body(&mut self) -> Result<Vec<Term>, Diagnostic> {
        let mut terms = Vec::new();
        loop {
            self.skip_newlines();
            if self.is_eof() || self.is_item_start() || !self.starts_term() {
                break;
            }
            terms.push(self.parse_term()?);
        }
        if self.is(TokenKind::Arrow) {
            return Err(self.error(Error::ExpectedTerm));
        }
        Ok(terms)
    }

    pub(super) fn reject_following_body(&mut self, error: Error) -> Result<(), Diagnostic> {
        let checkpoint = self.pos;
        self.skip_newlines();
        if self.starts_term() && !self.is_item_start() {
            return Err(self.error(error));
        }
        self.pos = checkpoint;
        Ok(())
    }

    pub(super) fn parse_term(&mut self) -> Result<Term, Diagnostic> {
        let start = self.cur().span;
        let kind = self.cur().kind.clone();
        match kind {
            TokenKind::LBrack => {
                self.bump();
                self.parse_quote(start)
            }
            TokenKind::LAngle => {
                self.bump();
                self.group_depth += 1;
                self.parse_array(start)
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
            TokenKind::PlaceSet(name) => {
                self.bump();
                Ok(self.term(start, TermNode::PlaceSet(name)))
            }
            TokenKind::PlaceBind(name) => {
                self.bump();
                Ok(self.term(start, TermNode::PlaceBind(name)))
            }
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
                if upper && self.is(TokenKind::Colon) && !self.at_column_0() {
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

    /// `<` is already consumed and `group_depth` includes it.
    /// The body is a program. `<>` is empty. It starts from nothing when it runs.
    fn parse_array(&mut self, start: Span) -> Result<Term, Diagnostic> {
        let mut terms = Vec::new();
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
            terms.push(self.parse_term()?);
        }
        self.group_depth -= 1;
        Ok(self.term(start.merge(self.last_span), TermNode::Array(terms)))
    }

    fn parse_quote(&mut self, start: Span) -> Result<Term, Diagnostic> {
        let mut terms = Vec::new();
        // A quotation opens like one equation arm: `acc f ->`. One bare name counts.
        self.skip_newlines();
        if self.quote_bind_starts() {
            terms.push(self.parse_quote_bind()?);
        }
        loop {
            self.skip_newlines();
            if self.eat(&TokenKind::RBrack) {
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::UnterminatedQuotation));
            }
            if !self.starts_term() {
                return Err(self.error(Error::ExpectedTerm));
            }
            terms.push(self.parse_term()?);
        }
        Ok(self.term(start.merge(self.last_span), TermNode::Quote(terms)))
    }

    /// Names and `->` on the first line of a quotation, before any other term.
    fn quote_bind_starts(&self) -> bool {
        let mut index = self.pos;
        let mut count = 0;
        loop {
            let Some(token) = self.tokens.get(index) else {
                return false;
            };
            match &token.kind {
                TokenKind::Eof | TokenKind::Newline => return false,
                TokenKind::Arrow => return count > 0 && !token.line_start,
                TokenKind::Ident(name) if is_lower(name) => {
                    if count > 0 && token.line_start {
                        return false;
                    }
                    count += 1;
                    index += 1;
                }
                _ => return false,
            }
        }
    }

    /// `acc f ->` at the opening of a quotation. Left is deep, right is top.
    fn parse_quote_bind(&mut self) -> Result<Term, Diagnostic> {
        let start = self.cur().span;
        let mut names = Vec::new();
        let mut seen = HashSet::new();
        while self.is_lower_ident() && (names.is_empty() || !self.cur().line_start) {
            let name = self.expect_ident(Error::ExpectedName)?;
            if !seen.insert(name.clone()) {
                return Err(
                    self.error_at(self.last_span, Error::DuplicateDefinition(name.to_string()))
                );
            }
            names.push(name);
        }
        self.expect(&TokenKind::Arrow, Error::ExpectedArrow)?;
        Ok(self.term(start.merge(self.last_span), TermNode::Bind(names)))
    }

    pub(super) fn parse_arm_body(&mut self, arm_col: u32) -> Result<Vec<Term>, Diagnostic> {
        let mut terms = Vec::new();
        loop {
            if self.is(TokenKind::Newline) || self.is_eof() {
                let checkpoint = self.pos;
                self.skip_newlines();
                if self.is_eof() || self.is(TokenKind::RBrack) {
                    break;
                }
                let token = self.cur();
                if token.line_start && token.col <= arm_col {
                    break;
                }
                if !self.starts_term() {
                    if self.is(TokenKind::Arrow) {
                        return Err(self.error(Error::ExpectedTerm));
                    }
                    self.pos = checkpoint;
                    break;
                }
                continue;
            }
            if self.cur().line_start && self.cur().col <= arm_col {
                break;
            }
            if self.starts_term() {
                terms.push(self.parse_term()?);
            } else if self.is(TokenKind::Arrow) {
                return Err(self.error(Error::ExpectedTerm));
            } else {
                break;
            }
        }
        Ok(terms)
    }

    fn term(&self, span: Span, node: TermNode) -> Term {
        Term { span, node }
    }
}
