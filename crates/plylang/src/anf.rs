//! Direct-style ANF. One stack slot is one local. `dup` is two uses of that local.
//!
//! A word receives only its own prefix, bottom to top. The tail stays in the caller.
//! A visible quotation is inlined at `dip`, `keep`, `bi`, `call`, and `if`; a quotation value is a function.

use std::fmt;

use crate::ast::Lit;

pub type LocalId = u32;

#[derive(Clone, Debug, PartialEq)]
pub struct AnfModule {
    pub datas: Vec<AnfData>,
    /// Dictionaries that do not close over a parameter. Emitted once, before the functions.
    pub dicts: Vec<Let>,
    pub defs: Vec<AnfDef>,
    /// Module-level mutable variables and top-level stack-computed words.
    pub vars: Vec<AnfVar>,
    /// Top-level executable code (`Item::Exec`), run once at module load.
    pub init: Option<AnfDef>,
    /// Checks. `javascript` leaves them out. The test runner appends them.
    pub checks: Vec<AnfCheck>,
    /// Instance words this module calls, and the module that wrote the `#`.
    pub method_homes: Vec<MethodHome>,
}

/// One module-level variable (`.x :`) or stack-computed top-level word (`<expr> .f ( sig ) ::`).
#[derive(Clone, Debug, PartialEq)]
pub struct AnfVar {
    pub name: String,
    pub export: bool,
    /// True for a top-level stack-computed word (callable with `...args`, setter is private).
    pub is_fn: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AnfData {
    pub ctors: Vec<AnfCtor>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AnfCtor {
    pub name: String,
    pub fields: usize,
    /// Parallel to the field count. `None` is a positional field (`value` / `valueN`).
    pub names: Vec<Option<String>>,
    /// The constructor is the identity function. An equation reads the value itself.
    pub newtype: bool,
}

/// One `?` check, lowered as two functions the runner calls.
#[derive(Clone, Debug, PartialEq)]
pub struct AnfCheck {
    pub want: AnfDef,
    pub body: AnfDef,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AnfDef {
    pub name: String,
    pub export: bool,
    pub params: Vec<LocalId>,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub lets: Vec<Let>,
    pub result: Vec<LocalId>,
}

impl Expr {
    pub fn diverges(&self) -> bool {
        match self.lets.last().map(|let_| &let_.value) {
            Some(Value::Throw(_)) => true,
            Some(Value::If { yes, no, .. }) => yes.diverges() && no.diverges(),
            Some(Value::Choose { arms }) => {
                !arms.is_empty() && arms.iter().all(|arm| arm.body.diverges())
            }
            _ => false,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Let {
    pub binds: Vec<LocalId>,
    pub value: Value,
}

#[derive(Clone, Debug, PartialEq)]
pub struct QuoteForm {
    pub params: Vec<LocalId>,
    pub body: Expr,
}

/// One equation. `conds` are joined with `&&` and short-circuit left to right.
/// The last equation is emitted as `else` and its conditions are not tested again.
#[derive(Clone, Debug, PartialEq)]
pub struct Choice {
    pub conds: Vec<Cond>,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Cond {
    pub root: LocalId,
    pub steps: Vec<Access>,
    pub test: PatTest,
}

/// One step from `root` to the tested value.
#[derive(Clone, Debug, PartialEq)]
pub enum Access {
    /// Constructor field. `width == 1` is `.value`; otherwise `.value{index}`.
    Field { index: usize, width: usize },
    /// Array element. Index 0 is the left.
    Index(usize),
    /// Named product field. The string is the label, read as `obj.name`.
    Prop(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum PatTest {
    Bool(bool),
    Int(String),
    Number(String),
    String(String),
    Tag(String),
    /// `path.length === n`. The path is the array, not an element.
    Length(usize),
    /// The value has this runtime shape. A ground type emits no test.
    Shape(ShapeTest),
    /// The literal `unit`. The value is `undefined`. Reading the discriminant throws.
    Undefined,
}

/// One parameter the instance walks. Index 0 is `checkUnary_1` or `checkBinary_1`.
#[derive(Clone, Debug, PartialEq)]
pub struct ParamTest {
    pub index: usize,
    /// The instance word, such as `everyArray`.
    pub word: String,
    /// Module that wrote the `#`.
    pub origin: String,
    pub inner: Box<ShapeTest>,
}

/// A `Nullary`, `Unary`, or `Binary` instance JavaScript can call.
/// `params` holds only the parameters the pattern named.
#[derive(Clone, Debug, PartialEq)]
pub struct ShapeTest {
    /// The instance word, such as `isNum` or `isArray`.
    pub word: String,
    /// Head constructor. `Num`, `Array`, `Buffer`.
    pub ctor: String,
    /// Parameter count of the head. `Num` is 0. `(Array a)` is 1.
    pub arity: usize,
    /// Parameter tests. An open parameter is absent.
    pub params: Vec<ParamTest>,
    /// Module that wrote the `#`.
    pub origin: String,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Lit(Lit),
    Quote(QuoteForm),
    Ctor {
        name: String,
        fields: Vec<LocalId>,
    },
    Call {
        word: String,
        args: Vec<LocalId>,
    },
    Apply {
        fun: LocalId,
        args: Vec<LocalId>,
    },
    /// Equation chain. One arm writes its body directly.
    Choose {
        arms: Vec<Choice>,
    },
    If {
        cond: LocalId,
        yes: Expr,
        no: Expr,
    },
    /// Field `index` of a constructor, left to right. `width` is the field count.
    Field {
        base: LocalId,
        index: usize,
        width: usize,
    },
    /// Element `index` of an array. Index 0 is the left.
    Index {
        base: LocalId,
        index: usize,
    },
    /// Named product field. The name is the label.
    Prop {
        base: LocalId,
        name: String,
    },
    /// Update one named product field. The old object is not mutated.
    SetProp {
        base: LocalId,
        name: String,
        value: LocalId,
    },
    /// Update several named product fields in a single object spread.
    SetProps {
        base: LocalId,
        fields: Vec<(String, LocalId)>,
    },
    /// JavaScript array, index 0 at the left.
    Array(Vec<LocalId>),
    /// Class dictionary. A method is the implementing word, or a closure that
    /// closes over dictionaries fixed by the instance head. The closure's
    /// parameters are the method's own dictionaries and then the stack values.
    Dict {
        fields: Vec<DictField>,
    },
    /// Declare a mutable local variable initialized from `LocalId` (`let vN = vInit;`).
    Var(LocalId),
    /// Snapshot a mutable local variable (`const vSnap = vVar;`).
    Read(LocalId),
    /// Mutate a local variable (`vTarget = vValue;`).
    Assign {
        target: LocalId,
        value: LocalId,
    },
    /// Local (possibly recursive) word (`function vN(params...) { ... }`).
    LocalFn {
        params: Vec<LocalId>,
        body: Expr,
    },
    /// Inline construction of a local `data` / `newtype` value.
    LocalCtor {
        tag: String,
        fields: Vec<LocalId>,
        names: Vec<Option<String>>,
        newtype: bool,
    },
    /// Throw a JS `Error` with the given string message and abort execution.
    Throw(LocalId),
}

#[derive(Clone, Debug, PartialEq)]
pub struct DictField {
    pub name: String,
    pub value: DictValue,
}

#[derive(Clone, Debug, PartialEq)]
pub enum DictValue {
    Word(String),
    Closure {
        params: Vec<LocalId>,
        dicts: Vec<LocalId>,
        word: String,
    },
    /// An already-built dictionary, used for a superclass field.
    Local(LocalId),
}

pub fn local_name(id: LocalId) -> String {
    format!("v{id}")
}

/// Constructor discriminant. `$` cannot start a Ply name, so a field called
/// `tag` is stored as `tag` and does not share this key. Other systems rarely
/// use it either.
pub(crate) const TAG: &str = "$$tag";

/// The module that wrote the `#` whose word `local` calls.
/// `remote` is the word's name in that module. `origin` is its module key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MethodHome {
    pub local: String,
    pub remote: String,
    pub origin: String,
}

impl AnfModule {
    pub fn javascript(&self) -> String {
        let mut out = String::new();
        for data in &self.datas {
            for ctor in &data.ctors {
                if !out.is_empty() {
                    out.push('\n');
                }
                out.push_str(&ctor_export(ctor));
                out.push('\n');
            }
        }
        if !self.dicts.is_empty() {
            if !out.is_empty() {
                out.push('\n');
            }
            for let_ in &self.dicts {
                write_let(&mut out, let_, 0);
            }
        }
        if !self.defs.is_empty() && !out.is_empty() {
            out.push('\n');
        }
        for (index, def) in self.defs.iter().enumerate() {
            if index > 0 {
                out.push('\n');
            }
            out.push_str(&def_export(def));
            out.push('\n');
        }
        for var in &self.vars {
            if !out.is_empty() {
                out.push('\n');
            }
            out.push_str(&var_runtime(var));
        }
        if let Some(init) = &self.init {
            if !out.is_empty() {
                out.push('\n');
            }
            let mut init_def = init.clone();
            init_def.export = false;
            out.push_str(&def_export(&init_def));
            out.push('\n');
            out.push_str(&format!("{}();\n", js_ident(&init_def.name)));
        }
        out
    }

    /// The module plus one exported function for each picture and each program.
    /// Relative imports are still the caller's concern.
    pub fn with_checks(&self) -> AnfModule {
        let mut copy = self.clone();
        let checks = std::mem::take(&mut copy.checks);
        for check in checks {
            copy.defs.push(check.want);
            copy.defs.push(check.body);
        }
        copy
    }
}

/// One module-level variable slot (or top-level stack-computed word).
fn var_runtime(var: &AnfVar) -> String {
    let js_name = js_ident(&var.name);
    let slot = format!("ply$var${js_name}");
    let set = js_ident(&format!("ply_set_{}", var.name));
    let mut out = String::new();
    out.push_str(&format!("let {slot};\n"));
    if var.is_fn {
        out.push_str(&function_text(
            var.export,
            &js_name,
            &var.name,
            "...args",
            &format!("  return {slot}(...args);\n"),
        ));
        out.push('\n');
        out.push_str(&function_text(
            false,
            &set,
            &set,
            "value",
            &format!("  {slot} = value;\n"),
        ));
        out.push('\n');
    } else {
        out.push_str(&function_text(
            var.export,
            &js_name,
            &var.name,
            "",
            &format!("  return {slot};\n"),
        ));
        out.push('\n');
        out.push_str(&function_text(
            var.export,
            &set,
            &set,
            "value",
            &format!("  {slot} = value;\n"),
        ));
        out.push('\n');
    }
    out
}

fn function_text(
    export: bool,
    js_name: &str,
    export_name: &str,
    params: &str,
    body: &str,
) -> String {
    let keyword = if export && js_name == export_name {
        "export function"
    } else {
        "function"
    };
    let mut out = format!("{keyword} {js_name}({params}) {{\n{body}}}");
    if export && js_name != export_name {
        out.push_str(&format!("\nexport {{ {js_name} as {export_name} }};"));
    }
    out
}

fn ctor_export(ctor: &AnfCtor) -> String {
    let name = js_ident(&ctor.name);
    if ctor.newtype {
        return format!("export const {name} = (value) => value;");
    }
    if ctor.fields == 0 {
        return format!("export const {name} = {{ {TAG}: \"{}\" }};", ctor.name);
    }
    if ctor.fields == 1 {
        if let Some(Some(label)) = ctor.names.first() {
            return format!(
                "export const {name} = (value) => ({{ {TAG}: \"{}\", {label}: value }});",
                ctor.name
            );
        }
        return format!(
            "export const {name} = (value) => ({{ {TAG}: \"{}\", value }});",
            ctor.name
        );
    }
    let params: Vec<String> = (0..ctor.fields).map(|i| format!("v{i}")).collect();
    let list = params.join(", ");
    let named = ctor.names.len() == ctor.fields && ctor.names.iter().all(|name| name.is_some());
    let fields = if named {
        ctor.names
            .iter()
            .enumerate()
            .map(|(index, name)| format!("{}: v{index}", name.as_deref().unwrap()))
            .collect::<Vec<_>>()
            .join(", ")
    } else {
        (0..ctor.fields)
            .map(|index| format!("value{index}: v{index}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!(
        "export const {name} = ({list}) => ({{ {TAG}: \"{}\", {fields} }});",
        ctor.name
    )
}

fn def_export(def: &AnfDef) -> String {
    let name = js_ident(&def.name);
    let params = def
        .params
        .iter()
        .map(|id| local_name(*id))
        .collect::<Vec<_>>()
        .join(", ");
    // `export function new` is illegal. Define `ply_new` and export it as `new`.
    let keyword = if def.export && name == def.name {
        "export function"
    } else {
        "function"
    };
    let mut body = String::new();
    write_expr(&mut body, &def.body, 1, true);
    let mut out = format!("{keyword} {name}({params}) {{\n{body}}}");
    if def.export && name != def.name {
        out.push_str(&format!("\nexport {{ {name} as {} }};", def.name));
    }
    out
}

fn write_expr(out: &mut String, expr: &Expr, indent: usize, ret: bool) {
    for let_ in &expr.lets {
        write_let(out, let_, indent);
    }
    if !ret {
        return;
    }
    let pad = "  ".repeat(indent);
    match expr.result.as_slice() {
        [] => {}
        [one] => {
            out.push_str(&pad);
            out.push_str("return ");
            out.push_str(&local_name(*one));
            out.push_str(";\n");
        }
        many => {
            let names = many
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&pad);
            out.push_str("return [");
            out.push_str(&names);
            out.push_str("];\n");
        }
    }
}

fn write_let(out: &mut String, let_: &Let, indent: usize) {
    let pad = "  ".repeat(indent);
    match &let_.value {
        Value::If { cond, yes, no } => {
            for id in &let_.binds {
                out.push_str(&pad);
                out.push_str("let ");
                out.push_str(&local_name(*id));
                out.push_str(";\n");
            }
            out.push_str(&pad);
            out.push_str("if (");
            out.push_str(&local_name(*cond));
            out.push_str(") {\n");
            write_branch(out, yes, &let_.binds, indent + 1);
            out.push_str(&pad);
            out.push_str("} else {\n");
            write_branch(out, no, &let_.binds, indent + 1);
            out.push_str(&pad);
            out.push_str("}\n");
        }
        Value::Choose { arms } => {
            for id in &let_.binds {
                out.push_str(&pad);
                out.push_str("let ");
                out.push_str(&local_name(*id));
                out.push_str(";\n");
            }
            write_choice(out, arms, &let_.binds, indent);
        }
        Value::Quote(quote) => {
            out.push_str(&pad);
            out.push_str("const ");
            out.push_str(&local_name(let_.binds[0]));
            out.push_str(" = ");
            out.push_str(&quote_expr(quote, indent));
            out.push_str(";\n");
        }
        Value::Var(init) => {
            out.push_str(&pad);
            out.push_str("let ");
            out.push_str(&local_name(let_.binds[0]));
            out.push_str(" = ");
            out.push_str(&local_name(*init));
            out.push_str(";\n");
        }
        Value::Assign { target, value } => {
            out.push_str(&pad);
            out.push_str(&local_name(*target));
            out.push_str(" = ");
            out.push_str(&local_name(*value));
            out.push_str(";\n");
        }
        Value::Throw(message) => {
            out.push_str(&pad);
            out.push_str("throw new Error(");
            out.push_str(&local_name(*message));
            out.push_str(");\n");
        }
        Value::LocalFn { params, body } => {
            let param_list = params
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&pad);
            out.push_str("function ");
            out.push_str(&local_name(let_.binds[0]));
            out.push('(');
            out.push_str(&param_list);
            out.push_str(") {\n");
            write_expr(out, body, indent + 1, true);
            out.push_str(&pad);
            out.push_str("}\n");
        }
        other => {
            let rendered = render_value(other);
            out.push_str(&pad);
            match let_.binds.as_slice() {
                [] => {
                    out.push_str(&rendered);
                    out.push_str(";\n");
                }
                [one] => {
                    out.push_str("const ");
                    out.push_str(&local_name(*one));
                    out.push_str(" = ");
                    out.push_str(&rendered);
                    out.push_str(";\n");
                }
                many => {
                    let names = many
                        .iter()
                        .map(|id| local_name(*id))
                        .collect::<Vec<_>>()
                        .join(", ");
                    out.push_str("const [");
                    out.push_str(&names);
                    out.push_str("] = ");
                    out.push_str(&rendered);
                    out.push_str(";\n");
                }
            }
        }
    }
}

fn write_branch(out: &mut String, expr: &Expr, binds: &[LocalId], indent: usize) {
    for let_ in &expr.lets {
        write_let(out, let_, indent);
    }
    let pad = "  ".repeat(indent);
    for (bind, result) in binds.iter().zip(&expr.result) {
        out.push_str(&pad);
        out.push_str(&local_name(*bind));
        out.push_str(" = ");
        out.push_str(&local_name(*result));
        out.push_str(";\n");
    }
}

fn write_choice(out: &mut String, arms: &[Choice], binds: &[LocalId], indent: usize) {
    let pad = "  ".repeat(indent);
    if arms.len() == 1 {
        write_branch(out, &arms[0].body, binds, indent);
        return;
    }
    for (index, arm) in arms.iter().enumerate() {
        let last = index + 1 == arms.len();
        out.push_str(&pad);
        if last {
            out.push_str("} else {\n");
            write_branch(out, &arm.body, binds, indent + 1);
            out.push_str(&pad);
            out.push_str("}\n");
            break;
        }
        if index == 0 {
            out.push_str("if (");
        } else {
            out.push_str("} else if (");
        }
        out.push_str(&render_conds(&arm.conds));
        out.push_str(") {\n");
        write_branch(out, &arm.body, binds, indent + 1);
    }
}

fn render_conds(conds: &[Cond]) -> String {
    if conds.is_empty() {
        return "true".to_string();
    }
    conds
        .iter()
        .map(render_cond)
        .collect::<Vec<_>>()
        .join(" && ")
}

fn render_cond(cond: &Cond) -> String {
    let mut path = local_name(cond.root);
    for step in &cond.steps {
        match step {
            Access::Field { width: 1, .. } => path.push_str(".value"),
            Access::Field { index, .. } => path.push_str(&format!(".value{index}")),
            Access::Index(index) => path.push_str(&format!("[{index}]")),
            Access::Prop(name) => path.push_str(&format!(".{name}")),
        }
    }
    match &cond.test {
        PatTest::Bool(value) => format!("{path} === {value}"),
        PatTest::Int(lexeme) => format!("{path} === {lexeme}n"),
        PatTest::Number(lexeme) => format!("{path} === {lexeme}"),
        PatTest::String(value) => format!("{path} === {}", js_string(value)),
        PatTest::Tag(tag) => format!("{path}.{TAG} === \"{tag}\""),
        PatTest::Length(len) => format!("{path}.length === {len}"),
        PatTest::Shape(shape) => render_shape(&path, shape, 0),
        PatTest::Undefined => format!("{path} === undefined"),
    }
}

/// `e0`, `e1`, … name a parameter whose own test still has parameters.
fn render_shape(path: &str, shape: &ShapeTest, depth: usize) -> String {
    let call = format!("{}({path})", js_ident(&shape.word));
    if shape.params.is_empty() {
        return call;
    }
    let mut parts = vec![call];
    for param in &shape.params {
        parts.push(format!(
            "{}({path}, {})",
            js_ident(&param.word),
            render_pred(&param.inner, depth)
        ));
    }
    format!("({})", parts.join(" && "))
}

/// A parameter word takes a predicate. A shape with no further parameters is that word.
fn render_pred(shape: &ShapeTest, depth: usize) -> String {
    if shape.params.is_empty() {
        return js_ident(&shape.word);
    }
    let name = format!("e{depth}");
    format!("({name}) => {}", render_shape(&name, shape, depth + 1))
}

fn quote_expr(quote: &QuoteForm, indent: usize) -> String {
    let params = quote
        .params
        .iter()
        .map(|id| local_name(*id))
        .collect::<Vec<_>>()
        .join(", ");
    if quote.body.lets.is_empty() {
        return match quote.body.result.as_slice() {
            [] => format!("({params}) => {{}}"),
            [one] => format!("({params}) => {}", local_name(*one)),
            many => {
                let names = many
                    .iter()
                    .map(|id| local_name(*id))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("({params}) => [{names}]")
            }
        };
    }
    let mut body = String::new();
    write_expr(&mut body, &quote.body, indent + 1, true);
    let pad = "  ".repeat(indent);
    format!("({params}) => {{\n{body}{pad}}}")
}

fn render_value(value: &Value) -> String {
    match value {
        Value::Lit(lit) => js_lit(lit),
        Value::Ctor { name, fields } if fields.is_empty() => js_ident(name),
        Value::Ctor { name, fields } => {
            let args = fields
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({args})", js_ident(name))
        }
        Value::Call { word, args } => {
            let list = args
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({list})", js_ident(word))
        }
        Value::Apply { fun, args } => {
            let list = args
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({list})", local_name(*fun))
        }
        Value::Field { base, index, width } => {
            let base = local_name(*base);
            if *width == 1 {
                format!("{base}.value")
            } else {
                format!("{base}.value{index}")
            }
        }
        Value::Index { base, index } => format!("{}[{index}]", local_name(*base)),
        Value::Prop { base, name } => format!("{}.{}", local_name(*base), name),
        Value::SetProp { base, name, value } => format!(
            "({{ ...{}, {name}: {} }})",
            local_name(*base),
            local_name(*value)
        ),
        Value::SetProps { base, fields } => {
            let mut parts = vec![format!("...{}", local_name(*base))];
            for (name, id) in fields {
                parts.push(format!("{name}: {}", local_name(*id)));
            }
            format!("({{ {} }})", parts.join(", "))
        }
        Value::Array(items) => {
            let list = items
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            format!("[{list}]")
        }
        Value::Dict { fields } => render_dict(fields),
        Value::Read(src) => local_name(*src),
        Value::LocalCtor {
            tag,
            fields,
            names,
            newtype,
        } => {
            if *newtype {
                local_name(fields[0])
            } else if fields.is_empty() {
                format!("({{ {TAG}: \"{tag}\" }})")
            } else if fields.len() == 1 {
                let val = local_name(fields[0]);
                if let Some(Some(label)) = names.first() {
                    format!("({{ {TAG}: \"{tag}\", {label}: {val} }})")
                } else {
                    format!("({{ {TAG}: \"{tag}\", value: {val} }})")
                }
            } else {
                let named = names.len() == fields.len() && names.iter().all(|n| n.is_some());
                let body = if named {
                    names
                        .iter()
                        .zip(fields)
                        .map(|(n, id)| format!("{}: {}", n.as_deref().unwrap(), local_name(*id)))
                        .collect::<Vec<_>>()
                        .join(", ")
                } else {
                    fields
                        .iter()
                        .enumerate()
                        .map(|(i, id)| format!("value{i}: {}", local_name(*id)))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                format!("({{ {TAG}: \"{tag}\", {body} }})")
            }
        }
        Value::Quote(_)
        | Value::If { .. }
        | Value::Choose { .. }
        | Value::Var(_)
        | Value::Assign { .. }
        | Value::LocalFn { .. }
        | Value::Throw(_) => {
            unreachable!("compound value")
        }
    }
}

/// Words a generated call or dictionary mentions. Method names on a dictionary
/// are properties, not imports.
pub(crate) fn referenced_words(module: &AnfModule) -> Vec<String> {
    let mut names = Vec::new();
    for let_ in &module.dicts {
        collect_value(&let_.value, &mut names);
    }
    for def in &module.defs {
        collect_words(&def.body, &mut names);
    }
    if let Some(init) = &module.init {
        collect_words(&init.body, &mut names);
    }
    names
}

fn collect_shape(shape: &ShapeTest, names: &mut Vec<String>) {
    if !shape.word.is_empty() {
        names.push(shape.word.clone());
    }
    for param in &shape.params {
        if !param.word.is_empty() {
            names.push(param.word.clone());
        }
        collect_shape(&param.inner, names);
    }
}

fn collect_words(expr: &Expr, names: &mut Vec<String>) {
    for let_ in &expr.lets {
        collect_value(&let_.value, names);
    }
}

fn collect_value(value: &Value, names: &mut Vec<String>) {
    match value {
        Value::Call { word, .. } if word.starts_with('#') => {}
        Value::Call { word, .. } => names.push(word.clone()),
        // A constructor is a JavaScript binding (`Leaf` or `Leaf(...)`).
        // A facade that re-exports it still needs that binding when a private
        // word builds the value.
        Value::Ctor { name, .. } => names.push(name.clone()),
        Value::Dict { fields } => {
            for field in fields {
                match &field.value {
                    DictValue::Word(word) => names.push(word.clone()),
                    DictValue::Closure { word, .. } => names.push(word.clone()),
                    DictValue::Local(_) => {}
                }
            }
        }
        Value::Quote(quote) => collect_words(&quote.body, names),
        Value::LocalFn { body, .. } => collect_words(body, names),
        Value::If { yes, no, .. } => {
            collect_words(yes, names);
            collect_words(no, names);
        }
        Value::Choose { arms } => {
            for arm in arms {
                for cond in &arm.conds {
                    if let PatTest::Shape(shape) = &cond.test {
                        collect_shape(shape, names);
                    }
                }
                collect_words(&arm.body, names);
            }
        }
        Value::Lit(_)
        | Value::Apply { .. }
        | Value::Field { .. }
        | Value::Index { .. }
        | Value::Prop { .. }
        | Value::SetProp { .. }
        | Value::SetProps { .. }
        | Value::Array(_)
        | Value::Var(_)
        | Value::Read(_)
        | Value::Assign { .. }
        | Value::LocalCtor { .. }
        | Value::Throw(_) => {}
    }
}

fn render_dict(fields: &[DictField]) -> String {
    let parts = fields
        .iter()
        .map(|field| match &field.value {
            DictValue::Word(word) => format!("{}: {}", field.name, js_ident(word)),
            DictValue::Local(id) => format!("{}: {}", field.name, local_name(*id)),
            DictValue::Closure {
                params,
                dicts,
                word,
            } => {
                let names = params.iter().map(|id| local_name(*id)).collect::<Vec<_>>();
                let mut call = dicts.iter().map(|id| local_name(*id)).collect::<Vec<_>>();
                call.extend(names.iter().cloned());
                format!(
                    "{}: ({}) => {}({})",
                    field.name,
                    names.join(", "),
                    js_ident(word),
                    call.join(", ")
                )
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("({{ {parts} }})")
}

fn js_lit(lit: &Lit) -> String {
    match lit {
        Lit::Int(lexeme) => format!("{lexeme}n"),
        Lit::Number(lexeme) => lexeme.clone(),
        Lit::String(value) => js_string(value),
        Lit::Bool(true) => "true".to_string(),
        Lit::Bool(false) => "false".to_string(),
        Lit::Unit => "undefined".to_string(),
    }
}

fn js_string(value: &str) -> String {
    let mut out = String::from("\"");
    for ch in value.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other if other.is_control() => out.push_str(&format!("\\u{{{:x}}}", other as u32)),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

pub(crate) fn js_ident(name: &str) -> String {
    let mangled = name.replace('/', "$");
    if JS_RESERVED.contains(&mangled.as_str()) {
        format!("ply_{mangled}")
    } else {
        mangled
    }
}

const JS_RESERVED: &[&str] = &[
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "implements",
    "import",
    "in",
    "instanceof",
    "interface",
    "let",
    "new",
    "null",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "static",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "undefined",
    "var",
    "void",
    "while",
    "with",
    "yield",
    "NaN",
    "Infinity",
    "arguments",
    "eval",
];

impl fmt::Display for AnfModule {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for data in &self.datas {
            for ctor in &data.ctors {
                if !first {
                    writeln!(formatter)?;
                }
                first = false;
                write!(formatter, "ctor {}", ctor.name)?;
                if ctor.fields == 1 {
                    write!(formatter, " value")?;
                } else if ctor.fields > 1 {
                    for index in 0..ctor.fields {
                        write!(formatter, " v{index}")?;
                    }
                }
            }
        }
        for let_ in &self.dicts {
            if !first {
                writeln!(formatter)?;
            }
            first = false;
            if let [one] = let_.binds.as_slice() {
                write!(formatter, "{} = ", local_name(*one))?;
            }
            write_anf_value(formatter, &let_.value, 0)?;
        }
        for def in &self.defs {
            if !first {
                writeln!(formatter)?;
            }
            first = false;
            let params = def
                .params
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(formatter, "def {}({params}) {{", def.name)?;
            write_anf_expr(formatter, &def.body, 1)?;
            write!(formatter, "}}")?;
        }
        if let Some(init) = &self.init {
            if !first {
                writeln!(formatter)?;
            }
            writeln!(formatter, "init {{")?;
            write_anf_expr(formatter, &init.body, 1)?;
            write!(formatter, "}}")?;
        }
        Ok(())
    }
}

fn write_anf_expr(formatter: &mut fmt::Formatter<'_>, expr: &Expr, indent: usize) -> fmt::Result {
    let pad = "  ".repeat(indent);
    for let_ in &expr.lets {
        write!(formatter, "{pad}")?;
        match let_.binds.as_slice() {
            [] => {}
            [one] => write!(formatter, "{} = ", local_name(*one))?,
            many => {
                let names = many
                    .iter()
                    .map(|id| local_name(*id))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(formatter, "{names} = ")?;
            }
        }
        write_anf_value(formatter, &let_.value, indent)?;
        writeln!(formatter)?;
    }
    write!(formatter, "{pad}return")?;
    for id in &expr.result {
        write!(formatter, " {}", local_name(*id))?;
    }
    writeln!(formatter)
}

fn write_anf_value(
    formatter: &mut fmt::Formatter<'_>,
    value: &Value,
    indent: usize,
) -> fmt::Result {
    match value {
        Value::Lit(lit) => match lit {
            Lit::Int(lexeme) => write!(formatter, "{lexeme}n"),
            Lit::Number(lexeme) => write!(formatter, "{lexeme}"),
            Lit::String(text) => write!(formatter, "{:?}", text),
            Lit::Bool(flag) => write!(formatter, "{flag}"),
            Lit::Unit => write!(formatter, "unit"),
        },
        Value::Quote(quote) => {
            let params = quote
                .params
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(formatter, "[{params}] {{")?;
            write_anf_expr(formatter, &quote.body, indent + 1)?;
            write!(formatter, "{}}}", "  ".repeat(indent))
        }
        Value::Ctor { name, fields } => {
            write!(formatter, "{name}")?;
            for id in fields {
                write!(formatter, " {}", local_name(*id))?;
            }
            Ok(())
        }
        Value::Call { word, args } => {
            write!(formatter, "{word}")?;
            for id in args {
                write!(formatter, " {}", local_name(*id))?;
            }
            Ok(())
        }
        Value::Apply { fun, args } => {
            write!(formatter, "{}(", local_name(*fun))?;
            for (index, id) in args.iter().enumerate() {
                if index > 0 {
                    write!(formatter, ", ")?;
                }
                write!(formatter, "{}", local_name(*id))?;
            }
            write!(formatter, ")")
        }
        Value::Field { base, index, width } => {
            if *width == 1 {
                write!(formatter, "{}.value", local_name(*base))
            } else {
                write!(formatter, "{}.value{index}", local_name(*base))
            }
        }
        Value::Index { base, index } => {
            write!(formatter, "{}[{index}]", local_name(*base))
        }
        Value::Prop { base, name } => write!(formatter, "{}.{}", local_name(*base), name),
        Value::SetProp { base, name, value } => write!(
            formatter,
            "({{ ...{}, {name}: {} }})",
            local_name(*base),
            local_name(*value)
        ),
        Value::SetProps { base, fields } => {
            write!(formatter, "({{ ...{}", local_name(*base))?;
            for (name, id) in fields {
                write!(formatter, ", {name}: {}", local_name(*id))?;
            }
            write!(formatter, " }})")
        }
        Value::Array(items) => {
            write!(formatter, "[")?;
            for (index, id) in items.iter().enumerate() {
                if index > 0 {
                    write!(formatter, ", ")?;
                }
                write!(formatter, "{}", local_name(*id))?;
            }
            write!(formatter, "]")
        }
        Value::Dict { fields } => {
            write!(formatter, "{{")?;
            for (index, field) in fields.iter().enumerate() {
                if index > 0 {
                    write!(formatter, ", ")?;
                }
                match &field.value {
                    DictValue::Word(word) => write!(formatter, "{}: {word}", field.name)?,
                    DictValue::Local(id) => {
                        write!(formatter, "{}: {}", field.name, local_name(*id))?
                    }
                    DictValue::Closure {
                        params,
                        dicts,
                        word,
                    } => {
                        let names = params
                            .iter()
                            .map(|id| local_name(*id))
                            .collect::<Vec<_>>()
                            .join(", ");
                        write!(formatter, "{}: [{names}] => {word}", field.name)?;
                        for id in dicts {
                            write!(formatter, " {}", local_name(*id))?;
                        }
                        for id in params {
                            write!(formatter, " {}", local_name(*id))?;
                        }
                    }
                }
            }
            write!(formatter, "}}")
        }
        Value::If { cond, yes, no } => {
            writeln!(formatter, "if {} {{", local_name(*cond))?;
            write_anf_expr(formatter, yes, indent + 1)?;
            writeln!(formatter, "{}}} else {{", "  ".repeat(indent))?;
            write_anf_expr(formatter, no, indent + 1)?;
            write!(formatter, "{}}}", "  ".repeat(indent))
        }
        Value::Choose { arms } => {
            writeln!(formatter, "choose {{")?;
            for arm in arms {
                writeln!(
                    formatter,
                    "{}when {} =>",
                    "  ".repeat(indent + 1),
                    render_conds(&arm.conds)
                )?;
                write_anf_expr(formatter, &arm.body, indent + 2)?;
            }
            write!(formatter, "{}}}", "  ".repeat(indent))
        }
        Value::Var(init) => write!(formatter, "var {}", local_name(*init)),
        Value::Read(src) => write!(formatter, "read {}", local_name(*src)),
        Value::Assign { target, value } => {
            write!(formatter, "{} := {}", local_name(*target), local_name(*value))
        }
        Value::LocalFn { params, body } => {
            let names = params
                .iter()
                .map(|id| local_name(*id))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(formatter, "fn({names}) {{")?;
            write_anf_expr(formatter, body, indent + 1)?;
            write!(formatter, "{}}}", "  ".repeat(indent))
        }
        Value::LocalCtor { tag, fields, .. } => {
            write!(formatter, "local:{tag}")?;
            for id in fields {
                write!(formatter, " {}", local_name(*id))?;
            }
            Ok(())
        }
        Value::Throw(message) => write!(formatter, "throw {}", local_name(*message)),
    }
}
