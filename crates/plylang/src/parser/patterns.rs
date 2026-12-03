use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::token::TokenKind;

use super::{is_lower, is_upper, Parser};

impl Parser {
    /// The first body line is an equation header: one or more patterns, then `->`.
    /// One bare lowercase name counts: `n -> n`.
    pub(super) fn clause_block_starts(&self) -> bool {
        let mut index = self.skip_newline_index(self.pos);
        if self
            .tokens
            .get(index)
            .is_none_or(|token| matches!(token.kind, TokenKind::Eof) || self.item_start_at(index))
        {
            return false;
        }
        let mut count = 0;
        loop {
            let Some(token) = self.tokens.get(index) else {
                return false;
            };
            if matches!(token.kind, TokenKind::Eof | TokenKind::Newline) {
                return false;
            }
            if matches!(token.kind, TokenKind::Arrow) {
                return count > 0 && !token.line_start;
            }
            let Some(next) = self.skip_one_pattern(index) else {
                // An unclosed `<` is still a pattern. The pattern parser
                // reports the missing closer; a term would blame the binder.
                return matches!(token.kind, TokenKind::LAngle);
            };
            count += 1;
            index = next;
        }
    }

    fn skip_newline_index(&self, mut index: usize) -> usize {
        while matches!(
            self.tokens.get(index).map(|token| &token.kind),
            Some(TokenKind::Newline)
        ) {
            index += 1;
        }
        index
    }

    pub(super) fn item_start_at(&self, index: usize) -> bool {
        let Some(token) = self.tokens.get(index) else {
            return false;
        };
        if token.col != 0 || !token.line_start {
            return false;
        }
        if matches!(
            token.kind,
            TokenKind::Data
                | TokenKind::Type
                | TokenKind::Class
                | TokenKind::Instance
                | TokenKind::Colon
                | TokenKind::Export
                | TokenKind::Eq
                | TokenKind::Probe
        ) {
            return true;
        }
        false
    }

    /// `Bus:Nothing` is one pattern. A colon in column 0 still starts a word.
    fn skip_qualifier(&self, index: usize) -> usize {
        let Some(colon) = self.tokens.get(index + 1) else {
            return index + 1;
        };
        if !matches!(colon.kind, TokenKind::Colon) || (colon.line_start && colon.col == 0) {
            return index + 1;
        }
        let Some(rest) = self.tokens.get(index + 2) else {
            return index + 1;
        };
        if matches!(rest.kind, TokenKind::Ident(_)) {
            index + 3
        } else {
            index + 1
        }
    }

    /// One pattern, without consuming.
    fn skip_one_pattern(&self, index: usize) -> Option<usize> {
        let token = self.tokens.get(index)?;
        match &token.kind {
            TokenKind::Ident(name) if name == "_" || is_lower(name) => Some(index + 1),
            TokenKind::Ident(name) if is_upper(name) => Some(self.skip_qualifier(index)),
            TokenKind::True
            | TokenKind::False
            | TokenKind::Unit
            | TokenKind::Int(_)
            | TokenKind::Number(_)
            | TokenKind::String(_) => Some(index + 1),
            TokenKind::LParen => self.skip_balanced(index, &TokenKind::LParen, &TokenKind::RParen),
            TokenKind::LAngle => self.skip_balanced(index, &TokenKind::LAngle, &TokenKind::RAngle),
            _ => None,
        }
    }

    /// From the opener at `index`, the token after the matching closer.
    fn skip_balanced(&self, index: usize, open: &TokenKind, close: &TokenKind) -> Option<usize> {
        let mut depth = 0u32;
        let mut cursor = index;
        while cursor < self.tokens.len() {
            let kind = &self.tokens[cursor].kind;
            if kind == open {
                depth += 1;
            } else if kind == close {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
                if depth == 0 {
                    return Some(cursor + 1);
                }
            } else if matches!(kind, TokenKind::Eof) {
                return None;
            }
            cursor += 1;
        }
        None
    }

    pub(super) fn parse_clauses(&mut self) -> Result<Vec<Clause>, Diagnostic> {
        self.skip_newlines();
        let column = self.cur().col;
        let mut clauses = Vec::new();
        loop {
            self.skip_newlines();
            if self.is_eof() || self.is_item_start() {
                break;
            }
            let token = self.cur();
            if !clauses.is_empty() && token.line_start && token.col != column {
                break;
            }
            clauses.push(self.parse_clause(column)?);
        }
        Ok(clauses)
    }

    fn parse_clause(&mut self, column: u32) -> Result<Clause, Diagnostic> {
        let start = self.cur().span;
        let mut patterns = Vec::new();
        loop {
            if self.is(TokenKind::Arrow) {
                break;
            }
            if self.is(TokenKind::Newline) || (!patterns.is_empty() && self.cur().line_start) {
                return Err(self.error(Error::ExpectedArrow));
            }
            if !self.starts_pattern() {
                return Err(self.error(Error::ExpectedPattern));
            }
            patterns.push(self.parse_slot_pattern()?);
        }
        if patterns.is_empty() {
            return Err(self.error(Error::ExpectedPattern));
        }
        self.expect(&TokenKind::Arrow, Error::ExpectedArrow)?;
        let body = self.parse_arm_body(column)?;
        let end = body.last().map(|term| term.span).unwrap_or(self.last_span);
        Ok(Clause {
            span: start.merge(end),
            patterns,
            body,
        })
    }

    fn parse_slot_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::Ident(name) if name == "_" => {
                self.bump();
                Ok(Pattern::Wild)
            }
            TokenKind::Ident(name) if is_lower(&name) => {
                let span = self.cur().span;
                self.bump();
                Ok(Pattern::Bind(span, name))
            }
            TokenKind::Ident(name) if is_upper(&name) => {
                self.bump();
                Ok(Pattern::Unpack(self.qualify(name)))
            }
            TokenKind::True => {
                self.bump();
                Ok(Pattern::Lit(Lit::Bool(true)))
            }
            TokenKind::False => {
                self.bump();
                Ok(Pattern::Lit(Lit::Bool(false)))
            }
            TokenKind::Unit => {
                self.bump();
                Ok(Pattern::Lit(Lit::Unit))
            }
            TokenKind::Int(lexeme) => {
                self.bump();
                Ok(Pattern::Lit(Lit::Int(lexeme)))
            }
            TokenKind::Number(lexeme) => {
                self.bump();
                Ok(Pattern::Lit(Lit::Number(lexeme)))
            }
            TokenKind::String(value) => {
                self.bump();
                Ok(Pattern::Lit(Lit::String(value)))
            }
            TokenKind::LParen => self.parse_paren_pattern(),
            TokenKind::LAngle => self.parse_array_pattern(),
            _ => Err(self.error(Error::ExpectedPattern)),
        }
    }

    /// `< 0n 1n a b _ >` is one slot of exactly that length. `<>` is empty.
    /// Index 0 is the left element. `|` is not a tail.
    fn parse_array_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        let start = self.cur().span;
        self.bump();
        self.group_depth += 1;
        let mut elements = Vec::new();
        loop {
            self.skip_newlines();
            if self.eat(&TokenKind::RAngle) {
                self.group_depth -= 1;
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(start, Error::UnterminatedArray));
            }
            if !self.starts_pattern() {
                return Err(self.error(Error::ExpectedPattern));
            }
            elements.push(self.parse_slot_pattern()?);
        }
        Ok(Pattern::Array(elements))
    }

    /// `(Just x)` is one slot. `(Just ..)` spills the fields.
    /// `(Some (Num) ..)` is a type test that spills the witnessed value.
    /// `..` after anything other than a parenthesized type is not a pattern.
    /// A bare name inside is a field pattern, so `(Just Just)` checks the inner
    /// constructor and `(Just)` has no fields.
    fn parse_paren_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        self.bump();
        self.group_depth += 1;
        self.skip_newlines();
        if !self.is_upper_ident() {
            self.group_depth -= 1;
            return Err(self.error(Error::ExpectedConstructor));
        }
        let name = self.expect_qualified(Error::ExpectedConstructor)?;
        self.skip_newlines();
        if self.eat(&TokenKind::All) {
            self.skip_newlines();
            if !self.eat(&TokenKind::RParen) {
                self.group_depth -= 1;
                return Err(self.error(Error::ExpectedRParen));
            }
            self.group_depth -= 1;
            return Ok(Pattern::Open(name));
        }
        let mut fields = Vec::new();
        loop {
            self.skip_newlines();
            if self.eat(&TokenKind::RParen) {
                self.group_depth -= 1;
                break;
            }
            if self.is_eof() {
                return Err(self.error(Error::ExpectedRParen));
            }
            // `..` spills only the type just written. `(Some ..)` was already
            // taken as `Open`. `(Pair x ..)` stays `expected pattern`.
            if self.is(TokenKind::All) {
                if !matches!(fields.last(), Some(Pattern::Ctor(_, _))) {
                    return Err(self.error(Error::ExpectedPattern));
                }
                self.bump();
                fields.push(Pattern::Spill);
                continue;
            }
            if !self.starts_pattern() {
                return Err(self.error(Error::ExpectedPattern));
            }
            fields.push(self.parse_slot_pattern()?);
        }
        Ok(Pattern::Ctor(name, fields))
    }

    fn starts_pattern(&self) -> bool {
        match &self.cur().kind {
            TokenKind::True
            | TokenKind::False
            | TokenKind::Unit
            | TokenKind::Int(_)
            | TokenKind::Number(_)
            | TokenKind::String(_)
            | TokenKind::LParen
            | TokenKind::LAngle => true,
            TokenKind::Ident(name) => name == "_" || is_lower(name) || is_upper(name),
            _ => false,
        }
    }
}
