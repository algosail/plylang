use std::fmt;

use crate::span::Span;

#[derive(Debug, Clone, PartialEq)]
pub struct Module {
    pub span: Span,
    pub language: Option<u32>,
    /// What leaves this module. A source file with [`Exports::Closed`] and no re-exports publishes nothing.
    pub exports: Exports,
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
}

impl Module {
    /// `true` when this module declares at least one direct re-export (`"Mod" @` or `"Mod" ( ... ) @`).
    pub fn has_reexports(&self) -> bool {
        self.imports.iter().any(|import| import.reexport)
    }

    /// `true` when this module has an explicit `@` list or at least one direct re-export.
    pub fn has_exports(&self) -> bool {
        matches!(self.exports, Exports::List(_)) || self.has_reexports()
    }

    /// Lightweight copy of this module keeping only interface declarations
    /// (imports, exports, types, synonyms, classes, instance heads, and word/var
    /// headers) while stripping all function bodies, match clauses, tests, docs,
    /// and non-declaration top-level expressions.
    pub fn interface_only(&self) -> Module {
        let mut items = Vec::with_capacity(self.items.len());
        for item in &self.items {
            match item {
                Item::Data(data) => {
                    let mut copy = data.clone();
                    copy.doc.clear();
                    items.push(Item::Data(copy));
                }
                Item::Synonym(syn) => {
                    let mut copy = syn.clone();
                    copy.doc.clear();
                    items.push(Item::Synonym(copy));
                }
                Item::Var(var) => {
                    let mut copy = var.clone();
                    copy.doc.clear();
                    items.push(Item::Var(copy));
                }
                Item::Class(class) => {
                    let mut copy = class.clone();
                    copy.doc.clear();
                    for method in &mut copy.methods {
                        method.doc.clear();
                    }
                    items.push(Item::Class(copy));
                }
                Item::Def(def) => {
                    items.push(Item::Def(strip_def(def)));
                }
                Item::Instance(inst) => {
                    let methods = inst
                        .methods
                        .iter()
                        .map(|m| MethodBind {
                            name: m.name.clone(),
                            name_span: m.name_span,
                            body: match &m.body {
                                MethodImpl::Word(w) => MethodImpl::Word(w.clone()),
                                MethodImpl::Quote(t) => MethodImpl::Quote(Term {
                                    span: t.span,
                                    node: TermNode::Quote(Vec::new()),
                                }),
                            },
                        })
                        .collect();
                    items.push(Item::Instance(Instance {
                        span: inst.span,
                        constraints: inst.constraints.clone(),
                        class_names: inst.class_names.clone(),
                        args: inst.args.clone(),
                        newtype: inst.newtype,
                        methods,
                    }));
                }
                Item::Exec(terms) => {
                    let mut kept = Vec::new();
                    for term in terms {
                        match &term.node {
                            TermNode::LocalDef(def) => {
                                kept.push(Term {
                                    span: term.span,
                                    node: TermNode::LocalDef(Box::new(strip_def(def))),
                                });
                            }
                            TermNode::VarDecl {
                                name,
                                name_span,
                                ty: Some(ty),
                                mutable,
                                ..
                            } => {
                                kept.push(Term {
                                    span: term.span,
                                    node: TermNode::VarDecl {
                                        name: name.clone(),
                                        name_span: *name_span,
                                        ty: Some(ty.clone()),
                                        mutable: *mutable,
                                        doc: String::new(),
                                    },
                                });
                            }
                            _ => {}
                        }
                    }
                    if !kept.is_empty() {
                        items.push(Item::Exec(kept));
                    }
                }
                Item::Probe(_) => {}
            }
        }
        Module {
            span: self.span,
            language: self.language,
            exports: self.exports.clone(),
            imports: self.imports.clone(),
            items,
        }
    }
}

fn strip_def(def: &Def) -> Def {
    Def {
        span: def.span,
        name_span: def.name_span,
        vis: def.vis,
        name: def.name.clone(),
        scheme: def.scheme.clone(),
        param_names: Vec::new(),
        body: Vec::new(),
        clauses: Vec::new(),
        from_stack: def.from_stack,
        has_body: def.has_body,
        doc: String::new(),
    }
}

/// The names another module can import.
#[derive(Debug, Clone, PartialEq)]
pub enum Exports {
    /// Written `( a, b ) @`. `() @` names nothing.
    List(PublicList),
    /// No list. Nothing leaves the file.
    Closed,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PublicList {
    /// The `@` token. A jump from an importer lands here.
    pub span: Span,
    pub names: Vec<ExportedName>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ExportedName {
    pub span: Span,
    pub name: String,
}

impl PublicList {
    pub fn has(&self, name: &str) -> bool {
        self.names.iter().any(|item| item.name == name)
    }
}

impl Exports {
    pub fn list(&self) -> Option<&PublicList> {
        match self {
            Exports::List(list) => Some(list),
            Exports::Closed => None,
        }
    }
}

/// One name brought in from another module. `local` is the spelling in this file.
#[derive(Debug, Clone, PartialEq)]
pub struct ImportedName {
    pub remote: String,
    pub local: String,
    /// The local name as written. A rename `fromMaybe .unwrap` spans `.unwrap`.
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ImportKind {
    /// `"Mod" ~` or `"Mod" @`: every published name from the target module.
    All,
    /// `"Mod" ( a, b .c ) ~` / `"Mod" () ~` / `"Mod" ( a, b .c ) @` / `"Mod" () @`.
    List(Vec<ImportedName>),
    /// `"Mod" .Alias ~`: every published name qualified as `Alias:name`.
    Alias { name: String, span: Span },
}

#[derive(Debug, Clone, PartialEq)]
pub struct Import {
    pub span: Span,
    pub path: String,
    pub kind: ImportKind,
    /// `true` for `"Mod" @` and `"Mod" ( ... ) @`: publishes names directly without binding locally.
    pub reexport: bool,
}

impl Import {
    pub fn names(&self) -> &[ImportedName] {
        match &self.kind {
            ImportKind::List(names) => names,
            ImportKind::All | ImportKind::Alias { .. } => &[],
        }
    }

    pub fn alias(&self) -> Option<&str> {
        match &self.kind {
            ImportKind::Alias { name, .. } => Some(name.as_str()),
            ImportKind::All | ImportKind::List(_) => None,
        }
    }

    pub fn alias_span(&self) -> Option<Span> {
        match &self.kind {
            ImportKind::Alias { span, .. } => Some(*span),
            ImportKind::All | ImportKind::List(_) => None,
        }
    }

    pub fn is_all(&self) -> bool {
        matches!(self.kind, ImportKind::All)
    }

    /// The published name behind a spelling in this file (or on the re-export surface).
    /// An alias answers only `Alias:name`. Bare wildcard (`All`) answers any `local`.
    pub fn remote_of<'a>(&'a self, local: &'a str) -> Option<&'a str> {
        match &self.kind {
            ImportKind::All => Some(local),
            ImportKind::Alias { name, .. } => {
                let mut prefix = String::from(name);
                prefix.push('/');
                local.strip_prefix(&prefix).filter(|rest| !rest.is_empty())
            }
            ImportKind::List(names) => names
                .iter()
                .find(|imported| imported.local == local)
                .map(|imported| imported.remote.as_str()),
        }
    }

    /// `(remote, local)` pairs this import or re-export binds from `surface`.
    pub fn bindings(&self, surface: &[String]) -> Vec<(String, String)> {
        match &self.kind {
            ImportKind::All => surface
                .iter()
                .map(|remote| (remote.clone(), remote.clone()))
                .collect(),
            ImportKind::Alias { name, .. } => surface
                .iter()
                .map(|remote| (remote.clone(), format!("{name}/{remote}")))
                .collect(),
            ImportKind::List(names) => names
                .iter()
                .filter(|imported| surface.iter().any(|have| have == &imported.remote))
                .map(|imported| (imported.remote.clone(), imported.local.clone()))
                .collect(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Item {
    Data(Data),
    /// Transparent synonym. Saturated uses expand to the right-hand side.
    Synonym(Synonym),
    Def(Def),
    /// Interface-only module variable declaration `.name ( Type ) :`.
    Var(Var),
    Class(Class),
    Instance(Instance),
    /// A check. The picture and the program both start from an empty stack.
    /// `build` and `compile` leave it out of `.js` and `.d.ply`.
    Probe(Probe),
    /// Top-level executable code (including module variable declarations `:` and stack-computed `::`).
    Exec(Vec<Term>),
}

/// Module-level variable/constant signature (used in `.d.ply` interfaces).
#[derive(Debug, Clone, PartialEq)]
pub struct Var {
    pub span: Span,
    pub name_span: Span,
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub doc: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Data {
    pub name_span: Span,
    pub name: String,
    pub params: Vec<String>,
    pub ctors: Vec<Ctor>,
    /// No constructors and no JavaScript (`.foreign`). Values come from foreign words.
    pub foreign: bool,
    /// One constructor, one field, nominal, and free in JavaScript (`.newtype`).
    pub newtype: bool,
    /// Type name is public, constructors stay private (`.pub .opaque`).
    pub opaque: bool,
    /// Text of the `''` lines directly above this declaration. Empty if there are none.
    pub doc: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Synonym {
    pub name_span: Span,
    pub name: String,
    pub params: Vec<String>,
    pub rhs: Type,
    /// Text of the `//` lines directly above this declaration. Empty if there are none.
    pub doc: String,
}

/// One constructor field. `name` is set when the constructor has two or more fields.
#[derive(Debug, Clone, PartialEq)]
pub struct CtorField {
    pub name: Option<String>,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Ctor {
    pub span: Span,
    pub name: String,
    pub fields: Vec<CtorField>,
}

impl Ctor {
    pub fn field_tys(&self) -> Vec<Type> {
        self.fields.iter().map(|field| field.ty.clone()).collect()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Vis {
    pub foreign: bool,
}

impl Vis {
    pub const PUBLIC: Self = Self { foreign: false };

    pub fn is_foreign(self) -> bool {
        self.foreign
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Def {
    pub span: Span,
    pub name_span: Span,
    pub vis: Vis,
    pub name: String,
    pub scheme: Scheme,
    /// Optional parameter names parallel to `scheme.effect.input.items` (from `.name Type`).
    pub param_names: Vec<Option<(String, Span)>>,
    /// Quotation body. Empty for foreign words, interface signatures, clause words, or stack-computed words.
    pub body: Vec<Term>,
    /// Match equation body `[ pat -> body, ... ]`. Non-empty only when `body` is empty.
    pub clauses: Vec<Clause>,
    /// True when defined from a stack-computed quotation (`<expr> .name ( sig ) ::`).
    pub from_stack: bool,
    /// True when a source body `[ ... ]` was written (distinguishes `[] ::` from interface `::`).
    pub has_body: bool,
    /// Text of the `//` lines directly above this declaration. Empty if there are none.
    pub doc: String,
}

/// `"name" < picture > [ program ] ?` (or `??` for a doc example). Both programs start from an empty stack.
#[derive(Debug, Clone, PartialEq)]
pub struct Probe {
    pub span: Span,
    pub name_span: Span,
    pub name: String,
    /// `<` through `>`.
    pub picture_span: Span,
    /// Terms between `<` and `>`. They run on an empty stack.
    pub picture: Vec<Term>,
    /// `[` through `]` of the program.
    pub body_span: Span,
    /// Terms inside the quotation. They run on an empty stack.
    pub body: Vec<Term>,
    /// True when terminated by `??` (an executable documentation example).
    pub example: bool,
    /// Text of the `''` lines directly above this check. Empty if there are none.
    pub doc: String,
}

/// One equation arm. The first one wins.
#[derive(Debug, Clone, PartialEq)]
pub struct Clause {
    pub span: Span,
    pub patterns: Vec<Pattern>,
    pub body: Vec<Term>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Pattern {
    /// Any value. Patterns never mutate the stack; matched slots stay in place.
    Wild,
    /// Literal value test (`0`, `"hi"`, `true`, `unit`).
    Lit(Lit),
    /// Bare constructor or host type test (`Just`, `Nothing`, `Array`, `Num`).
    Unpack(String),
    /// Nested constructor or compound host type test (`( Just 0 )`, `( Array Num )`).
    Ctor(String, Vec<Pattern>),
    /// Fixed-length array test (`< 0 _ >`, `<>`).
    Array(Vec<Pattern>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Class {
    pub name_span: Span,
    pub name: String,
    /// Written before `=>`. Empty when the class has no superclass.
    pub supers: Vec<Constraint>,
    pub params: Vec<String>,
    pub methods: Vec<MethodSig>,
    /// Text of the `//` lines directly above this declaration. Empty if there are none.
    pub doc: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MethodSig {
    pub name: String,
    pub name_span: Span,
    pub scheme: Scheme,
    /// Text of the `//` lines directly above this method. Empty when the method has none.
    pub doc: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Instance {
    pub span: Span,
    /// Constraints on the instance head: `( Number a => Semigroup (Sum a) )`.
    pub constraints: Vec<Constraint>,
    /// One head, one or more classes: `Comparable, Sortable`.
    pub class_names: Vec<String>,
    pub args: Vec<Type>,
    /// Forwarded through a newtype (`==`): `( Eq a => Eq (Sum a) ) == #`.
    pub newtype: bool,
    pub methods: Vec<MethodBind>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MethodImpl {
    Word(String),
    /// Inline `[ ... ]` quotation or match block.
    Quote(Term),
}

#[derive(Debug, Clone, PartialEq)]
pub struct MethodBind {
    pub name: String,
    pub name_span: Span,
    pub body: MethodImpl,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Scheme {
    pub vars: Vec<String>,
    pub constraints: Vec<Constraint>,
    pub effect: StackEffect,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Constraint {
    pub class_name: String,
    pub args: Vec<Type>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct StackEffect {
    pub input: Stack,
    pub output: Stack,
    pub effects: Option<EffectRow>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Stack {
    pub tail: StackTail,
    pub items: Vec<Type>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum StackTail {
    Implicit,
    Empty,
    Var(String),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Type {
    Var(String),
    Ctor(String),
    /// Saturated application. The head is a variable, a constructor, or another type.
    App(Box<Type>, Vec<Type>),
    Fun(Box<StackEffect>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct EffectRow {
    pub labels: Vec<String>,
    pub tail: Option<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Term {
    pub span: Span,
    pub node: TermNode,
}

/// One field assignment inside `{ expr .field ... } Ctor` or `{ expr .field ... } >>`.
#[derive(Debug, Clone, PartialEq)]
pub struct RecordField {
    pub terms: Vec<Term>,
    pub name: String,
    pub name_span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TermNode {
    Word(String),
    Lit(Lit),
    Quote(Vec<Term>),
    /// First-class match quotation `[ pat -> body, pat -> body ]`.
    Match(Vec<Clause>),
    /// `name>>` reads one field.
    Field(String),
    /// `Ctor>>` unpacks a single-constructor data type or newtype onto the stack.
    Unpack(String),
    /// `>>name`. The new value is above the base. The result is a new value.
    FieldSet(String),
    /// `{ expr .field ... } Ctor` constructs a named-field constructor in one shot.
    RecordConstruct {
        ctor: String,
        ctor_span: Span,
        fields: Vec<RecordField>,
    },
    /// `{ expr .field ... } >>` updates one or more named fields of the record on top of stack.
    RecordUpdate {
        fields: Vec<RecordField>,
    },
    /// `< 1 2 3 >`. The terms are a program on an empty stack.
    Array(Vec<Term>),
    /// `.name [ ( Type ) ] :` (local) or `.val`/`.var` (module) pops top of stack and declares a variable.
    VarDecl {
        name: String,
        name_span: Span,
        ty: Option<Type>,
        mutable: bool,
        doc: String,
    },
    /// `.name =` or `.Alias:name =` pops top of stack and updates the nearest variable.
    VarSet {
        name: String,
        name_span: Span,
    },
    /// Local (or stack-computed top-level) word `.name ( sig ) [ body ] ::` or `.name ( sig ) ::`.
    LocalDef(Box<Def>),
    /// Local data or newtype declaration inside a quotation/word.
    LocalData(Box<Data>),
    /// Local type synonym inside a quotation/word.
    LocalSynonym(Box<Synonym>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Lit {
    Int(String),
    Number(String),
    String(String),
    Bool(bool),
    /// The literal `unit`. JavaScript emits `undefined`.
    Unit,
}

impl Module {
    /// All top-level variable declarations (both interface `Item::Var` and `TermNode::VarDecl` in `Item::Exec`).
    pub fn top_var_decls(&self) -> Vec<(&str, Span, Option<&Type>, &str)> {
        let mut out = Vec::new();
        for item in &self.items {
            match item {
                Item::Var(var) => out.push((
                    var.name.as_str(),
                    var.name_span,
                    Some(&var.ty),
                    var.doc.as_str(),
                )),
                Item::Exec(terms) => {
                    for term in terms {
                        if let TermNode::VarDecl {
                            name,
                            name_span,
                            ty,
                            doc,
                            ..
                        } = &term.node
                        {
                            out.push((name.as_str(), *name_span, ty.as_ref(), doc.as_str()));
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// All top-level `Def` declarations (including stack-computed `LocalDef` directly in `Item::Exec`).
    pub fn top_defs(&self) -> Vec<&Def> {
        let mut out = Vec::new();
        for item in &self.items {
            match item {
                Item::Def(def) => out.push(def),
                Item::Exec(terms) => {
                    for term in terms {
                        if let TermNode::LocalDef(def) = &term.node {
                            out.push(def);
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// True when the module contains any executable top-level code (including module variables).
    pub fn has_top_level_code(&self) -> bool {
        self.items
            .iter()
            .any(|item| matches!(item, Item::Exec(terms) if !terms.is_empty()))
    }
}

impl fmt::Display for Module {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(version) = self.language {
            writeln!(formatter, ".language {version} ;")?;
        }
        let mut need_break = self.language.is_some();
        for import in &self.imports {
            if need_break {
                writeln!(formatter)?;
            }
            write!(formatter, "{import}")?;
            need_break = true;
        }
        for item in &self.items {
            if need_break {
                writeln!(formatter)?;
            }
            write!(formatter, "{item}")?;
            need_break = true;
        }
        Ok(())
    }
}

impl fmt::Display for PublicList {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names = self
            .names
            .iter()
            .map(|item| item.name.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        write!(formatter, ".pub {names}")
    }
}

impl fmt::Display for Import {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let prefix = if self.reexport { "..use" } else { ".use" };
        write!(formatter, "{prefix} \"{}\"", escape_string(&self.path))?;
        match &self.kind {
            ImportKind::All => write!(formatter, " * ;"),
            ImportKind::Alias { name, .. } => write!(formatter, " .{name} ;"),
            ImportKind::List(names) if names.is_empty() => write!(formatter, " ;"),
            ImportKind::List(names) => {
                let parts = names
                    .iter()
                    .map(|imported| {
                        if imported.local == imported.remote {
                            imported.remote.clone()
                        } else {
                            format!("{} .{}", imported.remote, imported.local)
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                write!(formatter, " {parts} ;")
            }
        }
    }
}

impl fmt::Display for Item {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Data(data) => write!(formatter, "{data}"),
            Self::Synonym(synonym) => write!(formatter, "{synonym}"),
            Self::Def(def) => write!(formatter, "{def}"),
            Self::Var(var) => write!(formatter, "{var}"),
            Self::Class(class) => write!(formatter, "{class}"),
            Self::Instance(instance) => write!(formatter, "{instance}"),
            Self::Probe(probe) => write!(formatter, "{probe}"),
            Self::Exec(terms) => {
                for (index, term) in terms.iter().enumerate() {
                    if index > 0 {
                        write!(formatter, " ")?;
                    }
                    write!(formatter, "{}", term_string(term, 0))?;
                }
                Ok(())
            }
        }
    }
}

impl fmt::Display for Var {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_doc(formatter, &self.doc)?;
        let dir = if self.mutable { ".var" } else { ".val" };
        write!(formatter, "{dir} {} ( {} ) ;", self.name, type_string(&self.ty))
    }
}

impl fmt::Display for Probe {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_doc(formatter, &self.doc)?;
        let dir = if self.example { ".example" } else { ".test" };
        write!(formatter, "{dir} \"{}\" ", escape_string(&self.name))?;
        write!(formatter, "{}", picture_string(&self.picture))?;
        if !self.body.is_empty() {
            write!(formatter, " ")?;
            for (index, term) in self.body.iter().enumerate() {
                if index > 0 {
                    write!(formatter, " ")?;
                }
                write!(formatter, "{}", term_string(term, 0))?;
            }
        }
        write!(formatter, " ;")
    }
}

fn picture_string(terms: &[Term]) -> String {
    if terms.is_empty() {
        return "<>".to_string();
    }
    let inner = terms
        .iter()
        .map(|term| term_string(term, 0))
        .collect::<Vec<_>>()
        .join(" ");
    format!("< {inner} >")
}

impl fmt::Display for Data {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_doc(formatter, &self.doc)?;
        let params = if self.params.is_empty() {
            String::new()
        } else {
            format!(" {}", self.params.join(" "))
        };
        if self.foreign {
            return write!(formatter, ".foreign {}{params} ;", self.name);
        }
        if self.opaque {
            if self.newtype {
                if let Some(ctor) = self.ctors.first() {
                    let inner = type_string(&ctor.fields[0].ty);
                    return write!(formatter, "..opaque {}{params} = {inner} ;", self.name);
                }
                return write!(formatter, "..opaque {}{params} ;", self.name);
            }
            write!(formatter, "..opaque {}{params}", self.name)?;
            if self.ctors.len() == 1
                && self.ctors[0].name == self.name
                && !self.ctors[0].fields.is_empty()
                && self.ctors[0].fields.iter().all(|f| f.name.is_some())
            {
                write_ctor_fields(formatter, &self.ctors[0].fields)?;
            } else {
                for ctor in &self.ctors {
                    write!(formatter, " | {}", ctor.name)?;
                    write_ctor_fields(formatter, &ctor.fields)?;
                }
            }
            return write!(formatter, " ;");
        }
        if self.newtype {
            if let Some(ctor) = self.ctors.first() {
                let inner = type_string(&ctor.fields[0].ty);
                if ctor.name == self.name {
                    return write!(formatter, ".newtype {}{params} = {inner} ;", self.name);
                }
                return write!(
                    formatter,
                    ".newtype {}{params} | {} {inner} ;",
                    self.name, ctor.name
                );
            }
            return write!(formatter, ".newtype {}{params} ;", self.name);
        }
        write!(formatter, ".data {}{params}", self.name)?;
        if self.ctors.len() == 1
            && self.ctors[0].name == self.name
            && !self.ctors[0].fields.is_empty()
            && self.ctors[0].fields.iter().all(|f| f.name.is_some())
        {
            write_ctor_fields(formatter, &self.ctors[0].fields)?;
        } else {
            for ctor in &self.ctors {
                write!(formatter, " | {}", ctor.name)?;
                write_ctor_fields(formatter, &ctor.fields)?;
            }
        }
        write!(formatter, " ;")
    }
}

impl fmt::Display for Synonym {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_doc(formatter, &self.doc)?;
        let params = if self.params.is_empty() {
            String::new()
        } else {
            format!(" {}", self.params.join(" "))
        };
        write!(
            formatter,
            ".alias {}{params} = {} ;",
            self.name,
            type_string(&self.rhs)
        )
    }
}

impl fmt::Display for Def {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_doc(formatter, &self.doc)?;
        if self.vis.foreign {
            return write!(
                formatter,
                ".foreign {} ( {} ) ;",
                self.name,
                scheme_string(&self.scheme)
            );
        }
        write!(
            formatter,
            ".def {} ( {} )",
            self.name,
            scheme_string(&self.scheme)
        )?;
        if !self.clauses.is_empty() {
            for (index, clause) in self.clauses.iter().enumerate() {
                if index > 0 {
                    write!(formatter, ",")?;
                }
                write!(formatter, "{}", clause_string(clause))?;
            }
            write!(formatter, "\n;")
        } else if !self.body.is_empty() {
            write!(formatter, " {} ;", inline_terms(&self.body, 0))
        } else {
            write!(formatter, " ;")
        }
    }
}

impl fmt::Display for Class {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_doc(formatter, &self.doc)?;
        write!(formatter, ".class ")?;
        if !self.supers.is_empty() {
            for (index, constraint) in self.supers.iter().enumerate() {
                if index > 0 {
                    write!(formatter, ", ")?;
                }
                write!(formatter, "{}", constraint.class_name)?;
                write_slots(formatter, &constraint.args)?;
            }
            write!(formatter, " => ")?;
        }
        write!(formatter, "{}", self.name)?;
        if !self.params.is_empty() {
            write!(formatter, " {}", self.params.join(" "))?;
        }
        for method in &self.methods {
            write_indented_doc(formatter, &method.doc)?;
            write!(
                formatter,
                "\n  .{} ( {} )",
                method.name,
                scheme_string(&method.scheme)
            )?;
        }
        if !self.methods.is_empty() {
            write!(formatter, "\n;")
        } else {
            write!(formatter, " ;")
        }
    }
}

fn write_indented_doc(formatter: &mut fmt::Formatter<'_>, doc: &str) -> fmt::Result {
    if doc.is_empty() {
        return Ok(());
    }
    for line in doc.split('\n') {
        write!(formatter, "\n  ''")?;
        if !line.is_empty() {
            write!(formatter, " {line}")?;
        }
    }
    Ok(())
}

impl fmt::Display for Instance {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, ".impl ")?;
        if !self.constraints.is_empty() {
            for (index, constraint) in self.constraints.iter().enumerate() {
                if index > 0 {
                    write!(formatter, ", ")?;
                }
                write!(formatter, "{}", constraint.class_name)?;
                write_slots(formatter, &constraint.args)?;
            }
            write!(formatter, " => ")?;
        }
        write!(formatter, "{}", self.class_names.join(", "))?;
        write_slots(formatter, &self.args)?;
        if self.newtype {
            return write!(formatter, " == ;");
        }
        if self.methods.is_empty() {
            return write!(formatter, " ;");
        }
        for method in &self.methods {
            match &method.body {
                MethodImpl::Word(word) => write!(formatter, "\n  .{} {word}", method.name)?,
                MethodImpl::Quote(term) => {
                    write!(formatter, "\n  .{} {}", method.name, term_string(term, 2))?
                }
            }
        }
        write!(formatter, "\n;")
    }
}

/// `''` lines, one per source line. An empty line in `doc` is a bare `''`.
pub fn push_doc(out: &mut String, doc: &str) {
    if doc.is_empty() {
        return;
    }
    for line in doc.split('\n') {
        out.push_str("''");
        if !line.is_empty() {
            out.push(' ');
            out.push_str(line);
        }
        out.push('\n');
    }
}

fn write_doc(formatter: &mut fmt::Formatter<'_>, doc: &str) -> fmt::Result {
    let mut text = String::new();
    push_doc(&mut text, doc);
    write!(formatter, "{text}")
}

/// Method scheme with the class constraint in front.
pub fn method_line(class: &Class, method: &MethodSig) -> String {
    let mut scheme = method.scheme.clone();
    scheme.constraints.insert(
        0,
        Constraint {
            class_name: class.name.clone(),
            args: class
                .params
                .iter()
                .map(|param| Type::Var(param.clone()))
                .collect(),
        },
    );
    format!(".{} ( {} )", method.name, scheme_string(&scheme))
}

/// The method's own text, or the class text when the method has none.
pub fn method_doc<'a>(class: &'a Class, method: &'a MethodSig) -> &'a str {
    if method.doc.is_empty() {
        class.doc.as_str()
    } else {
        method.doc.as_str()
    }
}

pub fn scheme_string(scheme: &Scheme) -> String {
    let mut out = String::new();
    if !scheme.vars.is_empty() {
        out.push_str(&scheme.vars.join(" "));
        out.push_str(". ");
    }
    if !scheme.constraints.is_empty() {
        for (index, constraint) in scheme.constraints.iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            out.push_str(&constraint.class_name);
            out.push_str(&slots_string(&constraint.args));
        }
        out.push_str(" => ");
    }
    out.push_str(&effect_string(&scheme.effect));
    out
}

pub fn effect_string(effect: &StackEffect) -> String {
    let input = stack_string(&effect.input);
    let output = stack_string(&effect.output);
    let mut out = if input.is_empty() {
        format!("-- {output}")
    } else if output.is_empty() {
        format!("{input} --")
    } else {
        format!("{input} -- {output}")
    };
    if output.is_empty() && input.is_empty() {
        out = "--".to_string();
    }
    if let Some(effects) = &effect.effects {
        out.push_str(" ! ");
        out.push_str(&effect_row_string(effects));
    }
    out
}

fn stack_string(stack: &Stack) -> String {
    let mut parts = Vec::new();
    match &stack.tail {
        StackTail::Implicit => {}
        StackTail::Empty => parts.push(".".to_string()),
        StackTail::Var(name) => parts.push(format!("..{name}")),
    }
    for item in &stack.items {
        parts.push(type_string(item));
    }
    parts.join(" ")
}

fn slots_string(items: &[Type]) -> String {
    let mut out = String::new();
    for item in items {
        out.push(' ');
        out.push_str(&type_string(item));
    }
    out
}

fn write_slots(formatter: &mut fmt::Formatter<'_>, items: &[Type]) -> fmt::Result {
    write!(formatter, "{}", slots_string(items))
}

fn write_ctor_fields(formatter: &mut fmt::Formatter<'_>, fields: &[CtorField]) -> fmt::Result {
    if fields.iter().any(|field| field.name.is_some()) {
        for field in fields {
            write!(
                formatter,
                " .{} {}",
                field.name.as_deref().unwrap_or("_"),
                type_string(&field.ty)
            )?;
        }
        return Ok(());
    }
    write_slots(
        formatter,
        &fields
            .iter()
            .map(|field| field.ty.clone())
            .collect::<Vec<_>>(),
    )
}

pub fn type_string(ty: &Type) -> String {
    match ty {
        Type::Var(name) | Type::Ctor(name) => name.clone(),
        Type::App(head, args) => {
            let mut out = format!("({}", type_string(head));
            for arg in args {
                out.push(' ');
                out.push_str(&type_string(arg));
            }
            out.push(')');
            out
        }
        Type::Fun(effect) => format!("({})", effect_string(effect)),
    }
}

fn effect_row_string(row: &EffectRow) -> String {
    brace_string(&row.labels, &row.tail)
}

fn brace_string(items: &[String], tail: &Option<String>) -> String {
    if items.is_empty() && tail.is_none() {
        return "{}".to_string();
    }
    let mut out = String::from("{ ");
    out.push_str(&items.join(", "));
    if let Some(name) = tail {
        if !items.is_empty() {
            out.push(' ');
        }
        out.push_str("| ");
        out.push_str(name);
    }
    out.push_str(" }");
    out
}

fn clause_string(clause: &Clause) -> String {
    let mut out = String::from("\n  ");
    for (index, pattern) in clause.patterns.iter().enumerate() {
        if index > 0 {
            out.push(' ');
        }
        out.push_str(&pattern_string(pattern));
    }
    out.push_str(" ->");
    if !clause.body.is_empty() {
        out.push(' ');
        for (index, term) in clause.body.iter().enumerate() {
            if index > 0 {
                out.push(' ');
            }
            out.push_str(&term_string(term, 2));
        }
    }
    out
}

fn pattern_string(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Wild => "_".to_string(),
        Pattern::Unpack(name) => name.clone(),
        Pattern::Lit(lit) => lit_string(lit),
        Pattern::Ctor(name, fields) => {
            let mut out = format!("({name}");
            for field in fields {
                out.push(' ');
                out.push_str(&pattern_string(field));
            }
            out.push(')');
            out
        }
        Pattern::Array(elements) => {
            if elements.is_empty() {
                "<>".to_string()
            } else {
                let inner = elements
                    .iter()
                    .map(pattern_string)
                    .collect::<Vec<_>>()
                    .join(" ");
                format!("< {inner} >")
            }
        }
    }
}

fn lit_string(lit: &Lit) -> String {
    match lit {
        Lit::Int(lexeme) => format!("{lexeme}n"),
        Lit::Number(lexeme) => lexeme.clone(),
        Lit::Bool(value) => value.to_string(),
        Lit::Unit => "unit".to_string(),
        Lit::String(value) => format!("\"{}\"", escape_string(value)),
    }
}

fn inline_terms(terms: &[Term], indent: usize) -> String {
    terms
        .iter()
        .map(|term| term_string(term, indent))
        .collect::<Vec<_>>()
        .join(" ")
}

fn record_fields_string(fields: &[RecordField], indent: usize) -> String {
    let body = fields
        .iter()
        .map(|field| {
            if field.terms.is_empty() {
                format!(".{}", field.name)
            } else {
                format!("{} .{}", inline_terms(&field.terms, indent), field.name)
            }
        })
        .collect::<Vec<_>>()
        .join(" ");
    format!("{{ {body} }}")
}

pub fn term_string(term: &Term, indent: usize) -> String {
    match &term.node {
        TermNode::Word(name) => name.clone(),
        TermNode::Field(name) => format!("{name}>>"),
        TermNode::Unpack(name) => format!("{name}>>"),
        TermNode::FieldSet(name) => format!(">>{name}"),
        TermNode::RecordConstruct { ctor, fields, .. } => {
            format!("{} {ctor}", record_fields_string(fields, indent))
        }
        TermNode::RecordUpdate { fields } => {
            format!("{} >>", record_fields_string(fields, indent))
        }
        TermNode::Lit(lit) => lit_string(lit),
        TermNode::VarDecl { name, ty, .. } => match ty {
            Some(ty) => format!(".{name} ( {} ) :", type_string(ty)),
            None => format!(".{name} :"),
        },
        TermNode::VarSet { name, .. } => format!(".{name} ="),
        TermNode::LocalDef(def) => def.to_string(),
        TermNode::LocalData(data) => data.to_string(),
        TermNode::LocalSynonym(syn) => syn.to_string(),
        TermNode::Array(elements) => {
            if elements.is_empty() {
                "<>".to_string()
            } else {
                format!("< {} >", inline_terms(elements, indent))
            }
        }
        TermNode::Quote(terms) => {
            if terms.is_empty() {
                "[]".to_string()
            } else {
                format!("[ {} ]", inline_terms(terms, indent))
            }
        }
        TermNode::Match(clauses) => {
            let mut out = String::from("[");
            for (index, clause) in clauses.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push(' ');
                for (pi, pat) in clause.patterns.iter().enumerate() {
                    if pi > 0 {
                        out.push(' ');
                    }
                    out.push_str(&pattern_string(pat));
                }
                out.push_str(" ->");
                if !clause.body.is_empty() {
                    out.push(' ');
                    out.push_str(&inline_terms(&clause.body, indent));
                }
            }
            out.push_str(" ]");
            out
        }
    }
}

fn escape_string(value: &str) -> String {
    let mut out = String::new();
    for ch in value.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            other => out.push(other),
        }
    }
    out
}
