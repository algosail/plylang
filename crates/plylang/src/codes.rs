//! Each diagnostic names an [`Error`]. The English sentence is formatted from that value.
//! `docs/Errors.md` has one section per code, and the printed message links to it.
//! `PL0000` is reserved for a message this compiler does not construct.

const ERROR_BASE: &str = "https://github.com/algosail/plylang/blob/main/docs/Errors.md#";

pub fn error_url(code: &str) -> String {
    format!("{ERROR_BASE}{}", code.to_ascii_lowercase())
}

/// A compiler diagnostic. The code is the identity. [`Self::message`] is the sentence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    UnexpectedCharacter,
    UnterminatedString,
    UnknownStringEscape,
    StrayDash,
    ExpectedExponentDigits,
    TypeVariableCase,
    ExpectedLanguageDirective,
    LanguageDirectiveInSource,
    ExpectedLanguageVersion,
    LanguageTooNew {
        version: u32,
        compiler: u32,
    },
    DocNotOnDeclaration,
    ImportAfterDeclaration,
    DeclarationColumn,
    ExpectedDeclaration,
    ExpectedImportPath,
    ExpectedImportedName,
    ExpectedLParen,
    ExpectedRParen,
    ExpectedTypeName,
    ExpectedTypeVariable,
    ExpectedEq,
    ExpectedConstructor,
    NewtypeOneConstructor,
    NewtypeOneField,
    DuplicateTypeVariable(String),
    ExpectedDefinitionName,
    ExpectedColon,
    ForeignHasBody,
    InterfaceHasBody,
    MissingBody,
    ExpectedTerm,
    ExpectedArrow,
    ExpectedPattern,
    ExpectedPatternCount(usize),
    ExpectedFieldName,
    DuplicateFieldName,
    ExpectedClassArgument,
    ExpectedClassName,
    ExpectedMethodName,
    ExpectedWord,
    ExpectedFatArrow,
    ExpectedDot,
    ExpectedStackArrow,
    StackTailNotBottom,
    ExpectedType,
    ExpectedName,
    UnterminatedArray,
    UnterminatedQuotation,
    TypeConstructorCase,
    DuplicateDefinition(String),
    UndefinedWord(String),
    UndefinedType(String),
    CannotRedefineBuiltin(String),
    CyclicType(String),
    TypeVariableNotQuantified(String),
    TypeConstructorArity {
        name: String,
        count: usize,
    },
    TypeMismatch {
        expected: String,
        found: String,
    },
    ExpectedDataType(String),
    StackUnderflow,
    OccursCheck,
    KindMismatch {
        expected: String,
        found: String,
    },
    DuplicateEffect(String),
    EffectMismatch {
        expected: String,
        found: String,
    },
    EffectNotOpen {
        found: String,
    },
    QuotationArityUnknown,
    RedundantPattern,
    NonExhaustive,
    NonExhaustiveExamples(String),
    PatternArity {
        name: String,
        count: usize,
    },
    ConstructorNotOf {
        name: String,
        type_name: String,
    },
    UndefinedClass(String),
    ClassNeedsParameter(String),
    ClassArity {
        name: String,
        count: usize,
    },
    CyclicSuperclass(String),
    MethodNotOf {
        name: String,
        classes: String,
    },
    MethodOfSeveral {
        name: String,
        owners: String,
    },
    OrphanInstance,
    /// Methods the instance head does not bind. `head` is the class and the
    /// types written on the instance.
    MissingMethod {
        head: String,
        names: Vec<String>,
    },
    InstanceWordPrivate(String),
    IncoherentInstance,
    /// `needed_by` is empty at a use. On an instance it is the head whose
    /// superclass has no instance.
    NoInstance {
        constraint: String,
        needed_by: String,
    },
    AmbiguousConstraint(String),
    CyclicInstance(String),
    ImportNotExported {
        path: String,
        name: String,
    },
    CannotResolveImport(String),
    ImportCycle(String),
    ModuleNotExported(String),
    ModuleSegment(String),
    EmptyModulePath,
    EmptyPathSegment,
    ExpectedPlyPath,
    PackageJsonInvalid,
    PackageJsonNoPly,
    PackageJsonSource,
    PackageJsonOut,
    PackageJsonLanguage,
    OutSameAsSource,
    PackageJsonForeign,
    ForeignSameDirectory,
    PackageJsonNoForeign,
    ForeignNotExported(String),
    ForeignArity {
        name: String,
        expected: usize,
        found: usize,
    },
    PackageJsonNotObject,
    SourceDirectoryNotFound,
    /// The operating-system text. The path is added by the caller.
    Os(String),
    Frozen,
    Arity,
    EntryWord,
    ForeignType,
    /// Two or more constructor fields were written as bare types.
    SeveralFieldsNeedNames,
    /// `name : Type` on a constructor that has only one field.
    SingleFieldUnnamed,
    /// `name>>` or `>>name` when the field is not the same on every constructor.
    FieldOfSeveralConstructors(String),
    /// The single constructor does not have this field.
    NoSuchField {
        type_name: String,
        name: String,
    },
    /// A source module imported a package listed only in `devDependencies`.
    DevDependency(String),
    /// Not produced. Checks live in source files as `?` forms.
    TestModuleShadow(String),
    PackageJsonEntry,
    /// `ply.entry` names a module that is not in the source directory.
    EntryModule(String),
    /// A package module has no `@` list.
    MissingPublicList,
    /// A name in the `@` list is neither declared here nor imported.
    PublicName(String),
    /// `package.json` contains `ply.target`.
    PackageJsonTarget,
    /// Not produced. The `@` list may stand anywhere. A second `@` is a duplicate definition.
    PublicNotHere,
    /// `plylang compile` has no `ply.entry`, or the entry module has neither `main` nor a place.
    BrowserEntry,
    /// `--out` or `--foreign` is absolute, empty, or contains `..`.
    PathLeavesPackage(String),
    /// The page script cannot inline this import or this JavaScript form.
    BrowserLoad(String),
    /// A public scheme, constructor field, synonym, or class method names a type this module did not list.
    PrivateInScheme(String),
    /// `name>>` or `>>name` on a type whose constructor was not imported.
    FieldsPrivate(String),
    /// `: Alias` already closed this import.
    ImportClosed,
    /// The initial program of a place reads or writes that place, or a place declared later, directly or through a word it calls.
    PlaceNotReady(String),
    /// `=name` or `=>name` and `name` is not a place in scope.
    UndefinedPlace(String),
    /// `(Page)` names no field, or a short pattern is not a list of field names.
    PatternForm(String),
    /// The pattern names a type the runtime cannot distinguish, and the field is not already that type.
    PatternCannotTest(String),
    /// The name of a `?` check is not a string literal.
    ExpectedProbeName,
    /// A `?` check has no `<` picture.
    ExpectedProbePicture,
    /// A `?` check has no quotation.
    ExpectedProbeProgram,
    /// A pattern names a parameter of a type whose arity is above two.
    NoElementTest(String),
    /// `0b`, `0o`, or `0x` has no digit of that base, or a digit outside it.
    ExpectedRadixDigits(&'static str),
    /// `_` in a numeric literal is not between two digits.
    ExpectedSeparatorDigit,
    /// `Ctor>>` on a multi-constructor data type whose slot is not narrowed to `Ctor`.
    UnpackOfSeveralConstructors(String),
    /// `# ... ==` has method bindings underneath it.
    NewtypeInstanceHasMethods,
    /// `# ... ==` does not target a newtype whose inner type has the same kind.
    NotNewtypeInstance(String),
    /// `# ... ==` forwards through a newtype whose constructor is not visible or exported.
    NewtypeInstancePrivateCtor { head: String, ctor: String },
    /// A locally declared type appears in the output or outer scope.
    LocalTypeEscapes(String),
    /// A polymorphic/constrained word requires a literal quotation `[ ... ]`.
    PolyWordNeedsQuote(String),
    /// The same npm package name resolved to two distinct copies in `node_modules`.
    DuplicatePackage {
        name: String,
        first: String,
        second: String,
    },
    /// `{ ...` without a matching `}`.
    UnterminatedRecord,
    /// `{ ... }` not followed by a constructor name or `>>`.
    ExpectedRecordTarget,
    /// `{ ... } Ctor` omitted one or more fields declared on `Ctor`.
    MissingRecordFields {
        ctor: String,
        fields: Vec<String>,
    },
    /// `.name =` attempted to mutate an immutable `.val` binding.
    ImmutableVar(String),
    /// A declaration is missing its terminating `;`.
    ExpectedSemi,
}

impl Error {
    pub fn code(&self) -> &'static str {
        self.describe().0
    }

    pub fn message(&self) -> String {
        self.describe().1
    }

    fn describe(&self) -> (&'static str, String) {
        use Error::*;
        match self {
            UnexpectedCharacter => static_text("PL0001", "unexpected character"),
            UnterminatedString => static_text("PL0002", "unterminated string"),
            UnknownStringEscape => static_text("PL0003", "unknown string escape"),
            StrayDash => static_text("PL0004", "stray '-'"),
            ExpectedExponentDigits => static_text("PL0005", "expected exponent digits"),
            TypeVariableCase => {
                static_text("PL0006", "type variable must start with a lowercase letter")
            }
            ExpectedLanguageDirective => static_text("PL0007", "expected language directive"),
            LanguageDirectiveInSource => {
                static_text("PL0008", "language directive is only valid in an interface")
            }
            ExpectedLanguageVersion => static_text("PL0009", "expected language version"),
            LanguageTooNew { version, compiler } => (
                "PL0010",
                format!("language version {version} is newer than this compiler ({compiler})"),
            ),
            DocNotOnDeclaration => {
                static_text("PL0011", "doc comment must sit above a declaration")
            }
            ImportAfterDeclaration => static_text("PL0012", "import must come before declarations"),
            DeclarationColumn => static_text("PL0013", "declaration must start at column 0"),
            ExpectedDeclaration => static_text("PL0014", "expected declaration"),
            ExpectedImportPath => static_text("PL0015", "expected import path"),
            ExpectedImportedName => static_text("PL0016", "expected imported name"),
            ExpectedLParen => static_text("PL0017", "expected '('"),
            ExpectedRParen => static_text("PL0018", "expected ')'"),
            ExpectedTypeName => static_text("PL0019", "expected type name"),
            ExpectedTypeVariable => static_text("PL0020", "expected type variable"),
            ExpectedEq => static_text("PL0021", "expected '='"),
            ExpectedConstructor => static_text("PL0022", "expected constructor"),
            NewtypeOneConstructor => static_text("PL0023", "newtype expects one constructor"),
            NewtypeOneField => static_text("PL0024", "newtype expects one field"),
            DuplicateTypeVariable(name) => ("PL0025", format!("duplicate type variable {name}")),
            ExpectedDefinitionName => static_text("PL0026", "expected definition name"),
            ExpectedColon => static_text("PL0027", "expected ':'"),
            ForeignHasBody => static_text("PL0028", "foreign declaration has a body"),
            InterfaceHasBody => static_text("PL0029", "interface declaration has a body"),
            MissingBody => static_text("PL0030", "missing body"),
            ExpectedTerm => static_text("PL0031", "expected term"),
            ExpectedArrow => static_text("PL0032", "expected '->'"),
            ExpectedPattern => static_text("PL0033", "expected pattern"),
            ExpectedPatternCount(count) => (
                "PL0034",
                format!("expected {count} {}", noun(*count, "pattern", "patterns")),
            ),
            ExpectedFieldName => static_text("PL0035", "expected field name"),
            DuplicateFieldName => static_text("PL0037", "duplicate field name"),
            ExpectedClassArgument => static_text("PL0038", "expected class argument"),
            ExpectedClassName => static_text("PL0039", "expected class name"),
            ExpectedMethodName => static_text("PL0040", "expected method name"),
            ExpectedWord => static_text("PL0041", "expected word"),
            ExpectedFatArrow => static_text("PL0042", "expected '=>'"),
            ExpectedDot => static_text("PL0043", "expected '.'"),
            ExpectedStackArrow => static_text("PL0044", "expected '--'"),
            StackTailNotBottom => static_text("PL0045", "stack tail must be the bottom"),
            ExpectedType => static_text("PL0046", "expected type"),
            ExpectedName => static_text("PL0049", "expected name"),
            UnterminatedArray => static_text("PL0050", "unterminated array"),
            UnterminatedQuotation => static_text("PL0051", "unterminated quotation"),
            TypeConstructorCase => static_text(
                "PL0052",
                "type constructor must start with an uppercase letter",
            ),
            DuplicateDefinition(name) => ("PL0053", format!("duplicate definition {name}")),
            UndefinedWord(name) => ("PL0054", format!("undefined word {name}")),
            UndefinedType(name) => ("PL0055", format!("undefined type {name}")),
            CannotRedefineBuiltin(name) => ("PL0056", format!("cannot redefine builtin {name}")),
            CyclicType(name) => ("PL0057", format!("cyclic type {name}")),
            TypeVariableNotQuantified(name) => {
                ("PL0058", format!("type variable {name} is not quantified"))
            }
            TypeConstructorArity { name, count } => (
                "PL0059",
                format!(
                    "type constructor {name} expects {count} {}",
                    noun(*count, "argument", "arguments")
                ),
            ),
            TypeMismatch { expected, found } => (
                "PL0061",
                format!("type mismatch: expected {expected}, found {found}"),
            ),
            ExpectedDataType(found) => (
                "PL0063",
                format!("type mismatch: expected a data type, found {found}"),
            ),
            StackUnderflow => static_text("PL0064", "stack underflow"),
            OccursCheck => static_text("PL0065", "occurs check failed"),
            KindMismatch { expected, found } => (
                "PL0066",
                format!("kind mismatch: expected {expected}, found {found}"),
            ),
            DuplicateEffect(label) => ("PL0067", format!("duplicate effect {label}")),
            EffectMismatch { expected, found } => (
                "PL0068",
                format!("effect mismatch: expected {expected}, found {found}"),
            ),
            EffectNotOpen { found } => (
                "PL0069",
                format!("effect mismatch: expected {{ | _ }}, found {found}"),
            ),
            QuotationArityUnknown => static_text("PL0072", "quotation arity is not known"),
            RedundantPattern => static_text("PL0073", "redundant pattern"),
            NonExhaustive => static_text("PL0074", "non-exhaustive match"),
            NonExhaustiveExamples(examples) => {
                ("PL0075", format!("non-exhaustive match: {examples}"))
            }
            PatternArity { name, count } => (
                "PL0076",
                format!(
                    "pattern {name} expects {count} {}",
                    noun(*count, "field", "fields")
                ),
            ),
            ConstructorNotOf { name, type_name } => (
                "PL0077",
                format!("constructor {name} is not a constructor of {type_name}"),
            ),
            UndefinedClass(name) => ("PL0078", format!("undefined class {name}")),
            ClassNeedsParameter(name) => ("PL0079", format!("class {name} expects a parameter")),
            ClassArity { name, count } => (
                "PL0080",
                format!(
                    "class {name} expects {count} {}",
                    noun(*count, "argument", "arguments")
                ),
            ),
            CyclicSuperclass(name) => ("PL0081", format!("cyclic superclass: {name}")),
            MethodNotOf { name, classes } => (
                "PL0082",
                format!("method {name} is not a method of {classes}"),
            ),
            MethodOfSeveral { name, owners } => {
                ("PL0083", format!("method {name} is a method of {owners}"))
            }
            OrphanInstance => static_text("PL0084", "orphan instance"),
            MissingMethod { head, names } => (
                "PL0085",
                format!(
                    "{head} is missing {} {}",
                    noun(names.len(), "method", "methods"),
                    names.join(", ")
                ),
            ),
            InstanceWordPrivate(name) => ("PL0086", format!("instance word {name} is private")),
            IncoherentInstance => static_text("PL0087", "incoherent instance"),
            NoInstance {
                constraint,
                needed_by,
            } => {
                if needed_by.is_empty() {
                    ("PL0088", format!("no instance for {constraint}"))
                } else {
                    (
                        "PL0088",
                        format!("{needed_by} has no instance for {constraint}"),
                    )
                }
            }
            AmbiguousConstraint(constraint) => {
                ("PL0089", format!("ambiguous constraint {constraint}"))
            }
            CyclicInstance(key) => ("PL0090", format!("cyclic instance: {key}")),
            ImportNotExported { path, name } => {
                ("PL0091", format!(".use \"{path}\" does not export {name}"))
            }
            CannotResolveImport(path) => ("PL0092", format!("cannot resolve .use \"{path}\"")),
            ImportCycle(names) => ("PL0093", format!("import cycle: {names}")),
            ModuleNotExported(name) => ("PL0094", format!("module {name} is not exported")),
            ModuleSegment(segment) => (
                "PL0095",
                format!("module segment '{segment}' must start with an uppercase letter"),
            ),
            EmptyModulePath => static_text("PL0096", "empty module path"),
            EmptyPathSegment => static_text("PL0097", "empty path segment"),
            ExpectedPlyPath => static_text("PL0098", "expected a .ply or .d.ply path"),
            PackageJsonInvalid => static_text("PL0099", "package.json is not valid JSON"),
            PackageJsonNoPly => static_text("PL0100", "package.json has no \"ply\" field"),
            PackageJsonSource => static_text("PL0101", "package.json ply.source must be a string"),
            PackageJsonOut => static_text("PL0102", "package.json ply.out must be a string"),
            PackageJsonLanguage => {
                static_text("PL0103", "package.json ply.language must be a number")
            }
            OutSameAsSource => static_text(
                "PL0104",
                "ply.out must be a different directory from ply.source",
            ),
            PackageJsonForeign => {
                static_text("PL0105", "package.json ply.foreign must be a string")
            }
            ForeignSameDirectory => static_text(
                "PL0106",
                "ply.foreign must be a different directory from ply.source and ply.out",
            ),
            PackageJsonNoForeign => {
                static_text("PL0107", "package.json has no \"ply.foreign\" field")
            }
            ForeignNotExported(name) => ("PL0108", format!("foreign word {name} is not exported")),
            ForeignArity {
                name,
                expected,
                found,
            } => (
                "PL0109",
                format!("foreign word {name} expects {expected} parameters, found {found}"),
            ),
            PackageJsonNotObject => static_text("PL0110", "package.json must be an object"),
            SourceDirectoryNotFound => static_text("PL0111", "source directory not found"),
            Os(detail) => ("PL0112", detail.clone()),
            Frozen => static_text("PL0113", "frozen"),
            Arity => static_text("PL0114", "arity"),
            EntryWord => static_text("PL0115", "word main must have scheme ( -- Unit )"),
            ForeignType => static_text("PL0116", "foreign type has no constructors"),
            SeveralFieldsNeedNames => {
                static_text("PL0117", "a constructor with several fields names each one")
            }
            SingleFieldUnnamed => static_text("PL0118", "a single field has no name"),
            FieldOfSeveralConstructors(name) => (
                "PL0119",
                format!("field {name} is not the same on every constructor"),
            ),
            NoSuchField { type_name, name } => {
                ("PL0120", format!("{type_name} has no field {name}"))
            }
            DevDependency(path) => ("PL0121", format!("~ \"{path}\" is a devDependency")),
            TestModuleShadow(path) => (
                "PL0122",
                format!("test module {path} is already a source module"),
            ),
            PackageJsonEntry => static_text("PL0123", "package.json ply.entry must be a string"),
            EntryModule(name) => (
                "PL0124",
                format!("ply.entry module {name} is not in the source"),
            ),
            MissingPublicList => static_text("PL0125", "module has no name list"),
            PublicName(name) => ("PL0126", format!("listed name {name} is not defined")),
            PackageJsonTarget => static_text("PL0127", "package.json ply.target is not a field"),
            PublicNotHere => static_text("PL0128", "@ is the module's name list"),
            BrowserEntry => static_text(
                "PL0129",
                "plylang compile needs ply.entry with top-level code",
            ),
            PathLeavesPackage(path) => (
                "PL0138",
                format!("path \"{path}\" must stay inside the package"),
            ),
            BrowserLoad(spec) => ("PL0130", format!("compile cannot load \"{spec}\"")),
            PrivateInScheme(name) => ("PL0131", format!("public scheme mentions private {name}")),
            FieldsPrivate(name) => ("PL0132", format!("fields of {name} are private")),
            ImportClosed => static_text("PL0133", "import is already complete"),
            PlaceNotReady(name) => ("PL0134", format!("variable {name} is not ready")),
            UndefinedPlace(name) => ("PL0135", format!("no variable {name}")),
            PatternForm(name) => ("PL0136", format!("pattern {name} needs a field name or ..")),
            PatternCannotTest(ty) => ("PL0137", format!("pattern cannot test {ty}")),
            ExpectedProbeName => static_text("PL0139", "check name must be a string"),
            ExpectedProbePicture => static_text("PL0140", "expected a stack picture"),
            ExpectedProbeProgram => static_text("PL0141", "expected a quotation"),
            NoElementTest(name) => ("PL0142", format!("{name} has no element test")),
            ExpectedRadixDigits(base) => ("PL0143", format!("expected {base} digits")),
            ExpectedSeparatorDigit => static_text("PL0144", "numeric separator needs a digit"),
            UnpackOfSeveralConstructors(name) => {
                ("PL0145", format!("{name} is one of several constructors"))
            }
            NewtypeInstanceHasMethods => static_text("PL0146", "newtype instance takes no methods"),
            NotNewtypeInstance(head) => (
                "PL0147",
                format!("cannot forward {head} through a newtype"),
            ),
            NewtypeInstancePrivateCtor { head, ctor } => (
                "PL0148",
                format!("newtype instance {head} needs constructor {ctor}"),
            ),
            LocalTypeEscapes(name) => ("PL0149", format!("local type {name} escapes its scope")),
            PolyWordNeedsQuote(name) => (
                "PL0150",
                format!("polymorphic word {name} needs a literal quotation"),
            ),
            DuplicatePackage {
                name,
                first,
                second,
            } => (
                "PL0151",
                format!("duplicate package {name}: loaded from {first} and {second}"),
            ),
            UnterminatedRecord => static_text("PL0152", "unterminated record"),
            ExpectedRecordTarget => {
                static_text("PL0153", "expected constructor or '>>' after '}'")
            }
            MissingRecordFields { ctor, fields } => (
                "PL0154",
                format!(
                    "{ctor} is missing {}: {}",
                    noun(fields.len(), "field", "fields"),
                    fields.join(", ")
                ),
            ),
            ImmutableVar(name) => (
                "PL0155",
                format!("cannot assign to immutable .val {name}"),
            ),
            ExpectedSemi => static_text("PL0156", "expected ';'"),
        }
    }
}

fn static_text(code: &'static str, message: &'static str) -> (&'static str, String) {
    (code, message.to_string())
}

fn noun(count: usize, one: &'static str, many: &'static str) -> &'static str {
    if count == 1 {
        one
    } else {
        many
    }
}

#[cfg(test)]
mod tests {
    use super::{error_url, Error};

    #[test]
    fn every_code_formats_its_sentence_and_has_a_section() {
        let page = include_str!("../../../docs/Errors.md");
        let samples = [
            (Error::UnexpectedCharacter, "unexpected character", "PL0001"),
            (Error::UnterminatedString, "unterminated string", "PL0002"),
            (
                Error::UnknownStringEscape,
                "unknown string escape",
                "PL0003",
            ),
            (Error::StrayDash, "stray '-'", "PL0004"),
            (
                Error::ExpectedExponentDigits,
                "expected exponent digits",
                "PL0005",
            ),
            (
                Error::TypeVariableCase,
                "type variable must start with a lowercase letter",
                "PL0006",
            ),
            (
                Error::ExpectedLanguageDirective,
                "expected language directive",
                "PL0007",
            ),
            (
                Error::LanguageDirectiveInSource,
                "language directive is only valid in an interface",
                "PL0008",
            ),
            (
                Error::ExpectedLanguageVersion,
                "expected language version",
                "PL0009",
            ),
            (
                Error::LanguageTooNew {
                    version: 2,
                    compiler: 1,
                },
                "language version 2 is newer than this compiler (1)",
                "PL0010",
            ),
            (
                Error::DocNotOnDeclaration,
                "doc comment must sit above a declaration",
                "PL0011",
            ),
            (
                Error::ImportAfterDeclaration,
                "import must come before declarations",
                "PL0012",
            ),
            (
                Error::DeclarationColumn,
                "declaration must start at column 0",
                "PL0013",
            ),
            (Error::ExpectedDeclaration, "expected declaration", "PL0014"),
            (Error::ExpectedImportPath, "expected import path", "PL0015"),
            (
                Error::ExpectedImportedName,
                "expected imported name",
                "PL0016",
            ),
            (Error::ExpectedLParen, "expected '('", "PL0017"),
            (Error::ExpectedRParen, "expected ')'", "PL0018"),
            (Error::ExpectedTypeName, "expected type name", "PL0019"),
            (
                Error::ExpectedTypeVariable,
                "expected type variable",
                "PL0020",
            ),
            (Error::ExpectedEq, "expected '='", "PL0021"),
            (Error::ExpectedConstructor, "expected constructor", "PL0022"),
            (
                Error::NewtypeOneConstructor,
                "newtype expects one constructor",
                "PL0023",
            ),
            (
                Error::NewtypeOneField,
                "newtype expects one field",
                "PL0024",
            ),
            (
                Error::DuplicateTypeVariable("a".into()),
                "duplicate type variable a",
                "PL0025",
            ),
            (
                Error::ExpectedDefinitionName,
                "expected definition name",
                "PL0026",
            ),
            (Error::ExpectedColon, "expected ':'", "PL0027"),
            (
                Error::ForeignHasBody,
                "foreign declaration has a body",
                "PL0028",
            ),
            (
                Error::InterfaceHasBody,
                "interface declaration has a body",
                "PL0029",
            ),
            (Error::MissingBody, "missing body", "PL0030"),
            (Error::ExpectedTerm, "expected term", "PL0031"),
            (Error::ExpectedArrow, "expected '->'", "PL0032"),
            (Error::ExpectedPattern, "expected pattern", "PL0033"),
            (
                Error::ExpectedPatternCount(2),
                "expected 2 patterns",
                "PL0034",
            ),
            (Error::ExpectedFieldName, "expected field name", "PL0035"),
            (Error::DuplicateFieldName, "duplicate field name", "PL0037"),
            (
                Error::ExpectedClassArgument,
                "expected class argument",
                "PL0038",
            ),
            (Error::ExpectedClassName, "expected class name", "PL0039"),
            (Error::ExpectedMethodName, "expected method name", "PL0040"),
            (Error::ExpectedWord, "expected word", "PL0041"),
            (Error::ExpectedFatArrow, "expected '=>'", "PL0042"),
            (Error::ExpectedDot, "expected '.'", "PL0043"),
            (Error::ExpectedStackArrow, "expected '--'", "PL0044"),
            (
                Error::StackTailNotBottom,
                "stack tail must be the bottom",
                "PL0045",
            ),
            (Error::ExpectedType, "expected type", "PL0046"),
            (Error::ExpectedName, "expected name", "PL0049"),
            (Error::UnterminatedArray, "unterminated array", "PL0050"),
            (
                Error::UnterminatedQuotation,
                "unterminated quotation",
                "PL0051",
            ),
            (
                Error::TypeConstructorCase,
                "type constructor must start with an uppercase letter",
                "PL0052",
            ),
            (
                Error::DuplicateDefinition("f".into()),
                "duplicate definition f",
                "PL0053",
            ),
            (
                Error::UndefinedWord("nope".into()),
                "undefined word nope",
                "PL0054",
            ),
            (
                Error::UndefinedType("Maybe".into()),
                "undefined type Maybe",
                "PL0055",
            ),
            (
                Error::CannotRedefineBuiltin("dup".into()),
                "cannot redefine builtin dup",
                "PL0056",
            ),
            (Error::CyclicType("A".into()), "cyclic type A", "PL0057"),
            (
                Error::TypeVariableNotQuantified("a".into()),
                "type variable a is not quantified",
                "PL0058",
            ),
            (
                Error::TypeConstructorArity {
                    name: "Maybe".into(),
                    count: 1,
                },
                "type constructor Maybe expects 1 argument",
                "PL0059",
            ),
            (
                Error::TypeMismatch {
                    expected: "Int".into(),
                    found: "Str".into(),
                },
                "type mismatch: expected Int, found Str",
                "PL0061",
            ),
            (
                Error::ExpectedDataType("Int".into()),
                "type mismatch: expected a data type, found Int",
                "PL0063",
            ),
            (Error::StackUnderflow, "stack underflow", "PL0064"),
            (Error::OccursCheck, "occurs check failed", "PL0065"),
            (
                Error::KindMismatch {
                    expected: "Type".into(),
                    found: "Type -> Type".into(),
                },
                "kind mismatch: expected Type, found Type -> Type",
                "PL0066",
            ),
            (
                Error::DuplicateEffect("io".into()),
                "duplicate effect io",
                "PL0067",
            ),
            (
                Error::EffectMismatch {
                    expected: "{ io }".into(),
                    found: "{ console }".into(),
                },
                "effect mismatch: expected { io }, found { console }",
                "PL0068",
            ),
            (
                Error::EffectNotOpen {
                    found: "{ console }".into(),
                },
                "effect mismatch: expected { | _ }, found { console }",
                "PL0069",
            ),
            (
                Error::QuotationArityUnknown,
                "quotation arity is not known",
                "PL0072",
            ),
            (Error::RedundantPattern, "redundant pattern", "PL0073"),
            (Error::NonExhaustive, "non-exhaustive match", "PL0074"),
            (
                Error::NonExhaustiveExamples("Just".into()),
                "non-exhaustive match: Just",
                "PL0075",
            ),
            (
                Error::PatternArity {
                    name: "Just".into(),
                    count: 1,
                },
                "pattern Just expects 1 field",
                "PL0076",
            ),
            (
                Error::ConstructorNotOf {
                    name: "Left".into(),
                    type_name: "Maybe".into(),
                },
                "constructor Left is not a constructor of Maybe",
                "PL0077",
            ),
            (
                Error::UndefinedClass("Show".into()),
                "undefined class Show",
                "PL0078",
            ),
            (
                Error::ClassNeedsParameter("Eq".into()),
                "class Eq expects a parameter",
                "PL0079",
            ),
            (
                Error::ClassArity {
                    name: "Eq".into(),
                    count: 1,
                },
                "class Eq expects 1 argument",
                "PL0080",
            ),
            (
                Error::CyclicSuperclass("Eq".into()),
                "cyclic superclass: Eq",
                "PL0081",
            ),
            (
                Error::MethodNotOf {
                    name: "eq".into(),
                    classes: "Ord".into(),
                },
                "method eq is not a method of Ord",
                "PL0082",
            ),
            (
                Error::MethodOfSeveral {
                    name: "eq".into(),
                    owners: "Eq and Also".into(),
                },
                "method eq is a method of Eq and Also",
                "PL0083",
            ),
            (Error::OrphanInstance, "orphan instance", "PL0084"),
            (
                Error::MissingMethod {
                    head: "Eq Int".into(),
                    names: vec!["eq".into()],
                },
                "Eq Int is missing method eq",
                "PL0085",
            ),
            (
                Error::InstanceWordPrivate("eqInt".into()),
                "instance word eqInt is private",
                "PL0086",
            ),
            (Error::IncoherentInstance, "incoherent instance", "PL0087"),
            (
                Error::NoInstance {
                    constraint: "Eq Int".into(),
                    needed_by: String::new(),
                },
                "no instance for Eq Int",
                "PL0088",
            ),
            (
                Error::NoInstance {
                    constraint: "Eq Int".into(),
                    needed_by: "Ord Int".into(),
                },
                "Ord Int has no instance for Eq Int",
                "PL0088",
            ),
            (
                Error::AmbiguousConstraint("Eq _".into()),
                "ambiguous constraint Eq _",
                "PL0089",
            ),
            (
                Error::CyclicInstance("Eq (Maybe Int)".into()),
                "cyclic instance: Eq (Maybe Int)",
                "PL0090",
            ),
            (
                Error::ImportNotExported {
                    path: "Data/Maybe".into(),
                    name: "hidden".into(),
                },
                ".use \"Data/Maybe\" does not export hidden",
                "PL0091",
            ),
            (
                Error::CannotResolveImport("Data/Num".into()),
                "cannot resolve .use \"Data/Num\"",
                "PL0092",
            ),
            (
                Error::ImportCycle("Data.A, Data.B, Data.A".into()),
                "import cycle: Data.A, Data.B, Data.A",
                "PL0093",
            ),
            (
                Error::ModuleNotExported("Data.Num".into()),
                "module Data.Num is not exported",
                "PL0094",
            ),
            (
                Error::ModuleSegment("data".into()),
                "module segment 'data' must start with an uppercase letter",
                "PL0095",
            ),
            (Error::EmptyModulePath, "empty module path", "PL0096"),
            (Error::EmptyPathSegment, "empty path segment", "PL0097"),
            (
                Error::ExpectedPlyPath,
                "expected a .ply or .d.ply path",
                "PL0098",
            ),
            (
                Error::PackageJsonInvalid,
                "package.json is not valid JSON",
                "PL0099",
            ),
            (
                Error::PackageJsonNoPly,
                "package.json has no \"ply\" field",
                "PL0100",
            ),
            (
                Error::PackageJsonSource,
                "package.json ply.source must be a string",
                "PL0101",
            ),
            (
                Error::PackageJsonOut,
                "package.json ply.out must be a string",
                "PL0102",
            ),
            (
                Error::PackageJsonLanguage,
                "package.json ply.language must be a number",
                "PL0103",
            ),
            (
                Error::OutSameAsSource,
                "ply.out must be a different directory from ply.source",
                "PL0104",
            ),
            (
                Error::PackageJsonForeign,
                "package.json ply.foreign must be a string",
                "PL0105",
            ),
            (
                Error::ForeignSameDirectory,
                "ply.foreign must be a different directory from ply.source and ply.out",
                "PL0106",
            ),
            (
                Error::PackageJsonNoForeign,
                "package.json has no \"ply.foreign\" field",
                "PL0107",
            ),
            (
                Error::ForeignNotExported("add".into()),
                "foreign word add is not exported",
                "PL0108",
            ),
            (
                Error::ForeignArity {
                    name: "add".into(),
                    expected: 2,
                    found: 1,
                },
                "foreign word add expects 2 parameters, found 1",
                "PL0109",
            ),
            (
                Error::PackageJsonNotObject,
                "package.json must be an object",
                "PL0110",
            ),
            (
                Error::SourceDirectoryNotFound,
                "source directory not found",
                "PL0111",
            ),
            (Error::Os("disk full".into()), "disk full", "PL0112"),
            (Error::Frozen, "frozen", "PL0113"),
            (Error::Arity, "arity", "PL0114"),
            (
                Error::EntryWord,
                "word main must have scheme ( -- Unit )",
                "PL0115",
            ),
            (
                Error::ForeignType,
                "foreign type has no constructors",
                "PL0116",
            ),
            (
                Error::SeveralFieldsNeedNames,
                "a constructor with several fields names each one",
                "PL0117",
            ),
            (
                Error::SingleFieldUnnamed,
                "a single field has no name",
                "PL0118",
            ),
            (
                Error::FieldOfSeveralConstructors("at".into()),
                "field at is not the same on every constructor",
                "PL0119",
            ),
            (
                Error::NoSuchField {
                    type_name: "Entry".into(),
                    name: "city".into(),
                },
                "Entry has no field city",
                "PL0120",
            ),
            (
                Error::DevDependency("@plylang/test/Test".into()),
                "~ \"@plylang/test/Test\" is a devDependency",
                "PL0121",
            ),
            (
                Error::TestModuleShadow("Support/Session".into()),
                "test module Support/Session is already a source module",
                "PL0122",
            ),
            (
                Error::PackageJsonEntry,
                "package.json ply.entry must be a string",
                "PL0123",
            ),
            (
                Error::EntryModule("Stream".into()),
                "ply.entry module Stream is not in the source",
                "PL0124",
            ),
            (
                Error::MissingPublicList,
                "module has no name list",
                "PL0125",
            ),
            (
                Error::PublicName("scan".into()),
                "listed name scan is not defined",
                "PL0126",
            ),
            (
                Error::PublicNotHere,
                "@ is the module's name list",
                "PL0128",
            ),
            (
                Error::PackageJsonTarget,
                "package.json ply.target is not a field",
                "PL0127",
            ),
            (
                Error::BrowserEntry,
                "plylang compile needs ply.entry with top-level code",
                "PL0129",
            ),
            (
                Error::PathLeavesPackage("../x".into()),
                "path \"../x\" must stay inside the package",
                "PL0138",
            ),
            (
                Error::BrowserLoad("node:fs".into()),
                "compile cannot load \"node:fs\"",
                "PL0130",
            ),
            (
                Error::PrivateInScheme("Listing".into()),
                "public scheme mentions private Listing",
                "PL0131",
            ),
            (
                Error::FieldsPrivate("Box".into()),
                "fields of Box are private",
                "PL0132",
            ),
            (Error::ImportClosed, "import is already complete", "PL0133"),
            (
                Error::PlaceNotReady("base".into()),
                "variable base is not ready",
                "PL0134",
            ),
            (
                Error::UndefinedPlace("base".into()),
                "no variable base",
                "PL0135",
            ),
            (
                Error::PatternForm("Page".into()),
                "pattern Page needs a field name or ..",
                "PL0136",
            ),
            (
                Error::PatternCannotTest("(Option Num)".into()),
                "pattern cannot test (Option Num)",
                "PL0137",
            ),
            (
                Error::ExpectedProbeName,
                "check name must be a string",
                "PL0139",
            ),
            (
                Error::ExpectedProbePicture,
                "expected a stack picture",
                "PL0140",
            ),
            (
                Error::ExpectedProbeProgram,
                "expected a quotation",
                "PL0141",
            ),
            (
                Error::NoElementTest("Triple".into()),
                "Triple has no element test",
                "PL0142",
            ),
            (
                Error::ExpectedRadixDigits("binary"),
                "expected binary digits",
                "PL0143",
            ),
            (
                Error::ExpectedSeparatorDigit,
                "numeric separator needs a digit",
                "PL0144",
            ),
            (
                Error::UnpackOfSeveralConstructors("Just".into()),
                "Just is one of several constructors",
                "PL0145",
            ),
            (
                Error::NewtypeInstanceHasMethods,
                "newtype instance takes no methods",
                "PL0146",
            ),
            (
                Error::NotNewtypeInstance("Eq Int".into()),
                "cannot forward Eq Int through a newtype",
                "PL0147",
            ),
            (
                Error::NewtypeInstancePrivateCtor {
                    head: "Eq UserId".into(),
                    ctor: "MkUserId".into(),
                },
                "newtype instance Eq UserId needs constructor MkUserId",
                "PL0148",
            ),
            (
                Error::LocalTypeEscapes("Store".into()),
                "local type Store escapes its scope",
                "PL0149",
            ),
            (
                Error::PolyWordNeedsQuote("addOne".into()),
                "polymorphic word addOne needs a literal quotation",
                "PL0150",
            ),
            (
                Error::DuplicatePackage {
                    name: "@plylang/effect".into(),
                    first: "/a/node_modules/@plylang/effect".into(),
                    second: "/b/node_modules/@plylang/effect".into(),
                },
                "duplicate package @plylang/effect: loaded from /a/node_modules/@plylang/effect and /b/node_modules/@plylang/effect",
                "PL0151",
            ),
            (Error::UnterminatedRecord, "unterminated record", "PL0152"),
            (
                Error::ExpectedRecordTarget,
                "expected constructor or '>>' after '}'",
                "PL0153",
            ),
            (
                Error::MissingRecordFields {
                    ctor: "User".into(),
                    fields: vec!["email".into(), "role".into()],
                },
                "User is missing fields: email, role",
                "PL0154",
            ),
            (
                Error::ImmutableVar("theme".into()),
                "cannot assign to immutable .val theme",
                "PL0155",
            ),
            (Error::ExpectedSemi, "expected ';'", "PL0156"),
        ];
        assert_eq!(samples.len(), 150);
        for (error, message, code) in samples {
            assert_eq!(error.code(), code, "{message}");
            assert_eq!(error.message(), message);
            assert!(
                page.contains(&format!("## {code}\n")),
                "docs/Errors.md has no section {code}"
            );
            assert_eq!(
                error_url(code),
                format!(
                    "https://github.com/algosail/plylang/blob/main/docs/Errors.md#{}",
                    code.to_ascii_lowercase()
                )
            );
        }
        assert_eq!(
            Error::ExpectedPatternCount(1).message(),
            "expected 1 pattern"
        );
        assert_eq!(
            Error::TypeConstructorArity {
                name: "Pair".into(),
                count: 2
            }
            .message(),
            "type constructor Pair expects 2 arguments"
        );
    }
}
