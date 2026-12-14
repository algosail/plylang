use std::collections::HashSet;

use crate::ast::*;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;
use crate::token::TokenKind;

use super::{is_lower, Parser};

impl Parser {
    pub(super) fn parse_scheme(&mut self) -> Result<Scheme, Diagnostic> {
        let (scheme, _) = self.parse_scheme_inner(false)?;
        Ok(scheme)
    }

    pub(super) fn parse_scheme_with_params(
        &mut self,
    ) -> Result<(Scheme, Vec<Option<(String, Span)>>), Diagnostic> {
        self.parse_scheme_inner(true)
    }

    fn parse_scheme_inner(
        &mut self,
        allow_param_names: bool,
    ) -> Result<(Scheme, Vec<Option<(String, Span)>>), Diagnostic> {
        let vars = self.parse_opt_binders()?;
        let mut constraints = Vec::new();
        loop {
            if !self.constraint_ahead() {
                break;
            }
            loop {
                let class_name = self.expect_qualified(Error::ExpectedClassName)?;
                let mut args = Vec::new();
                loop {
                    if self.is(TokenKind::FatArrow) || self.is(TokenKind::Comma) {
                        break;
                    }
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
        let (input, param_names) = self.parse_input_stack_inner(allow_param_names)?;
        self.expect(&TokenKind::StackArrow, Error::ExpectedStackArrow)?;
        let output = self.parse_output_stack()?;
        Ok((
            Scheme {
                vars,
                constraints,
                effect: StackEffect {
                    input,
                    output,
                    effects: None,
                },
            },
            param_names,
        ))
    }

    /// Optional `a b.` binders at the start of a scheme, data, synonym, or class header.
    pub(super) fn parse_opt_binders(&mut self) -> Result<Vec<String>, Diagnostic> {
        let mut vars = Vec::new();
        if self.binder_ahead() {
            loop {
                vars.push(self.expect_lower(Error::ExpectedTypeVariable)?);
                if self.eat(&TokenKind::Dot) {
                    break;
                }
                if !self.is_lower_ident() {
                    return Err(self.error(Error::ExpectedDot));
                }
            }
        }
        Ok(vars)
    }

    /// `a b.` at the start of a scheme or declaration paren. A bare `.` is the empty stack tail.
    pub(super) fn binder_ahead(&self) -> bool {
        let mut index = self.pos;
        let mut saw_var = false;
        while index < self.tokens.len() {
            match &self.tokens[index].kind {
                TokenKind::Ident(name) if is_lower(name) => {
                    saw_var = true;
                    index += 1;
                }
                TokenKind::Dot if saw_var => return true,
                _ => return false,
            }
        }
        false
    }

    fn constraint_ahead(&self) -> bool {
        let mut index = self.pos;
        let mut depth = 0u32;
        while index < self.tokens.len() {
            match &self.tokens[index].kind {
                TokenKind::Eof => return false,
                TokenKind::FatArrow if depth == 0 => return true,
                TokenKind::StackArrow if depth == 0 => return false,
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                _ => {}
            }
            index += 1;
        }
        false
    }

    fn parse_input_stack(&mut self) -> Result<Stack, Diagnostic> {
        let (stack, _) = self.parse_input_stack_inner(false)?;
        Ok(stack)
    }

    fn parse_input_stack_inner(
        &mut self,
        allow_param_names: bool,
    ) -> Result<(Stack, Vec<Option<(String, Span)>>), Diagnostic> {
        let tail = self.parse_tail()?;
        let mut items = Vec::new();
        let mut param_names: Vec<Option<(String, Span)>> = Vec::new();
        let mut seen = HashSet::new();
        loop {
            if self.is_tail_token() {
                return Err(self.error(Error::StackTailNotBottom));
            }
            if allow_param_names && matches!(self.cur().kind, TokenKind::Sym(_)) {
                let span = self.cur().span;
                let TokenKind::Sym(name) = self.cur().kind.clone() else {
                    unreachable!()
                };
                if name.contains('/') || !is_lower(&name) {
                    return Err(self.error_at(span, Error::ExpectedDefinitionName));
                }
                self.bump();
                if !seen.insert(name.clone()) {
                    return Err(self.error_at(span, Error::DuplicateDefinition(name)));
                }
                let ty = self.parse_type_item()?;
                items.push(ty);
                param_names.push(Some((name, span)));
                continue;
            }
            if !self.starts_type_item() {
                break;
            }
            items.push(self.parse_type_item()?);
            param_names.push(None);
        }
        if !param_names.iter().any(|p| p.is_some()) {
            param_names.clear();
        }
        Ok((Stack { tail, items }, param_names))
    }

    fn parse_output_stack(&mut self) -> Result<Stack, Diagnostic> {
        if self.is(TokenKind::RParen) || self.is_eof() {
            return Ok(Stack {
                tail: StackTail::Implicit,
                items: Vec::new(),
            });
        }
        let tail = self.parse_tail()?;
        let mut items = Vec::new();
        loop {
            if self.is(TokenKind::RParen) || self.is_eof() {
                break;
            }
            if self.is_tail_token() {
                return Err(self.error(Error::StackTailNotBottom));
            }
            if !self.starts_type_item() {
                break;
            }
            items.push(self.parse_type_item()?);
        }
        Ok(Stack { tail, items })
    }

    fn parse_tail(&mut self) -> Result<StackTail, Diagnostic> {
        if self.eat(&TokenKind::Dot) {
            return Ok(StackTail::Empty);
        }
        if let TokenKind::Tail(name) = &self.cur().kind {
            let name = name.clone();
            self.bump();
            return Ok(StackTail::Var(name));
        }
        Ok(StackTail::Implicit)
    }

    /// One stack slot. A name does not take arguments; application is `(Maybe a)`.
    pub(super) fn parse_type_item(&mut self) -> Result<Type, Diagnostic> {
        self.parse_atom()
    }

    /// Unparenthesized type expression until a stop token (`;`, `|`, `.field`, etc.).
    pub(super) fn parse_type_expr(&mut self, stops: &[TokenKind]) -> Result<Type, Diagnostic> {
        let head = self.parse_type_item()?;
        let mut args = Vec::new();
        while !self.is_eof()
            && !stops.iter().any(|s| self.is(s.clone()))
            && self.starts_atom()
        {
            args.push(self.parse_atom()?);
        }
        Ok(apply(head, args))
    }

    /// Unparenthesized type expression inside `( ... )`, e.g. `Person`, `Pair a a`, or `Num -- Num`.
    pub(super) fn parse_paren_type_body(&mut self) -> Result<Type, Diagnostic> {
        if self.stack_effect_ahead() {
            let input = self.parse_input_stack()?;
            self.expect(&TokenKind::StackArrow, Error::ExpectedStackArrow)?;
            let output = self.parse_output_stack()?;
            return Ok(Type::Fun(Box::new(StackEffect {
                input,
                output,
                effects: None,
            })));
        }
        if self.is(TokenKind::RParen) || self.is_tail_token() || !self.starts_type_item() {
            return Err(self.error(Error::ExpectedStackArrow));
        }
        let head = self.parse_type_item()?;
        let mut args = Vec::new();
        while !self.is(TokenKind::RParen) && !self.is_eof() {
            if self.is_tail_token() {
                return Err(self.error(Error::ExpectedStackArrow));
            }
            if !self.starts_atom() {
                break;
            }
            args.push(self.parse_atom()?);
        }
        Ok(apply(head, args))
    }

    fn parse_atom(&mut self) -> Result<Type, Diagnostic> {
        if self.is_lower_ident() {
            return Ok(Type::Var(self.expect_lower(Error::ExpectedType)?));
        }
        if self.is_upper_ident() {
            let name = self.expect_qualified(Error::ExpectedType)?;
            return Ok(Type::Ctor(name));
        }
        if self.eat(&TokenKind::LParen) {
            let ty = self.parse_paren_type_body()?;
            self.expect(&TokenKind::RParen, Error::ExpectedRParen)?;
            return Ok(ty);
        }
        Err(self.error(Error::ExpectedType))
    }

    /// True when `--` appears at depth 0 before the closing `)`.
    fn stack_effect_ahead(&self) -> bool {
        let mut index = self.pos;
        let mut depth = 0u32;
        while index < self.tokens.len() {
            match &self.tokens[index].kind {
                TokenKind::Eof => return false,
                TokenKind::StackArrow if depth == 0 => return true,
                TokenKind::RParen if depth == 0 => return false,
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            index += 1;
        }
        false
    }
}

fn apply(head: Type, args: Vec<Type>) -> Type {
    if args.is_empty() {
        head
    } else {
        Type::App(Box::new(head), args)
    }
}
