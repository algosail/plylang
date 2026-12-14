use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;
use crate::token::TokenKind;

use super::{is_upper, Parser};

impl Parser {
    /// Inside `[ ... ]`, true when the first clause starts with one or more patterns followed by `->`
    /// at bracket depth 0 before `,` or `]`.
    pub(super) fn match_block_starts(&self) -> bool {
        self.match_block_starts_until(&TokenKind::RBrack)
    }

    pub(super) fn match_block_starts_until(&self, close: &TokenKind) -> bool {
        let mut index = self.pos;
        let mut count = 0;
        loop {
            let Some(token) = self.tokens.get(index) else {
                return false;
            };
            if std::mem::discriminant(&token.kind) == std::mem::discriminant(close) {
                return false;
            }
            match &token.kind {
                TokenKind::Eof | TokenKind::Comma => return false,
                TokenKind::Arrow => return count > 0,
                _ => {
                    let Some(next) = self.skip_one_pattern(index) else {
                        return false;
                    };
                    count += 1;
                    index = next;
                }
            }
        }
    }

    /// `Bus/Nothing` is one pattern.
    fn skip_qualifier(&self, index: usize) -> usize {
        let Some(slash) = self.tokens.get(index + 1) else {
            return index + 1;
        };
        if !matches!(slash.kind, TokenKind::Slash) {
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
            TokenKind::Ident(name) if name == "_" => Some(index + 1),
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
    pub(super) fn skip_balanced(
        &self,
        index: usize,
        open: &TokenKind,
        close: &TokenKind,
    ) -> Option<usize> {
        let mut depth = 0u32;
        let mut cursor = index;
        while cursor < self.tokens.len() {
            let kind = &self.tokens[cursor].kind;
            if kind == open {
                depth += 1;
            } else if kind == close {
                // Skip `{ ... } >>` when scanning balanced `< ... >`.
                if matches!(close, TokenKind::RAngle)
                    && cursor > 0
                    && matches!(self.tokens[cursor - 1].kind, TokenKind::RBrace)
                    && self.tokens.get(cursor + 1).is_some_and(|next| {
                        matches!(next.kind, TokenKind::RAngle)
                            && self.tokens[cursor].span.end == next.span.start
                    })
                {
                    cursor += 2;
                    continue;
                }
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

    /// Parse comma-separated clauses inside `[ ... ]` (`[` already consumed).
    /// Optional trailing comma before `]`.
    pub(super) fn parse_match_clauses(&mut self, start: Span) -> Result<Vec<Clause>, Diagnostic> {
        self.parse_match_clauses_until(start, &TokenKind::RBrack)
    }

    pub(super) fn parse_match_clauses_until(
        &mut self,
        start: Span,
        close: &TokenKind,
    ) -> Result<Vec<Clause>, Diagnostic> {
        let mut clauses = Vec::new();
        let eof_err = if matches!(close, TokenKind::Semi) {
            Error::ExpectedSemi
        } else {
            Error::UnterminatedQuotation
        };
        loop {
            if self.eat(close) {
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(start, eof_err));
            }
            clauses.push(self.parse_match_clause_until(close)?);
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            if self.eat(close) {
                break;
            }
            if self.is_eof() {
                return Err(self.error_at(start, eof_err));
            }
            return Err(self.error(Error::ExpectedTerm));
        }
        Ok(clauses)
    }

    fn parse_match_clause_until(&mut self, close: &TokenKind) -> Result<Clause, Diagnostic> {
        let start = self.cur().span;
        let mut patterns = Vec::new();
        loop {
            if self.is(TokenKind::Arrow) {
                break;
            }
            if !self.starts_pattern() {
                return Err(self.error(if patterns.is_empty() {
                    Error::ExpectedPattern
                } else {
                    Error::ExpectedArrow
                }));
            }
            patterns.push(self.parse_slot_pattern()?);
        }
        if patterns.is_empty() {
            return Err(self.error(Error::ExpectedPattern));
        }
        self.expect(&TokenKind::Arrow, Error::ExpectedArrow)?;
        let mut body = Vec::new();
        while !self.is(TokenKind::Comma) && !self.is(close.clone()) && !self.is_eof() {
            body.push(self.parse_term()?);
        }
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
    fn parse_array_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        let start = self.cur().span;
        self.bump();
        let mut elements = Vec::new();
        loop {
            if self.eat(&TokenKind::RAngle) {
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

    /// `( Just 0 )` or `( Array Num )` is one slot.
    fn parse_paren_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        self.bump();
        if !self.is_upper_ident() {
            return Err(self.error(Error::ExpectedConstructor));
        }
        let name = self.expect_qualified(Error::ExpectedConstructor)?;
        let mut fields = Vec::new();
        loop {
            if self.eat(&TokenKind::RParen) {
                break;
            }
            if self.is_eof() {
                return Err(self.error(Error::ExpectedRParen));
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
            TokenKind::Ident(name) => name == "_" || is_upper(name),
            _ => false,
        }
    }
}
