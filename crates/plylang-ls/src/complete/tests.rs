use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use super::{complete, CompletionKind};

struct Cleanup(PathBuf);

impl Drop for Cleanup {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn at(source: &str, needle: &str) -> (u32, u32) {
    let offset = source.rfind(needle).unwrap() + needle.len();
    let line = source[..offset]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count() as u32;
    let line_start = source[..offset]
        .rfind('\n')
        .map(|index| index + 1)
        .unwrap_or(0);
    let character = source[line_start..offset].encode_utf16().count() as u32;
    (line, character)
}

fn labels(source: &str, needle: &str) -> Vec<String> {
    let (line, character) = at(source, needle);
    complete(source, Path::new("M.ply"), line, character)
        .into_iter()
        .map(|item| item.label)
        .collect()
}

#[test]
fn completes_words_after_a_foreign_type() {
    let source = ".Promise ( a. ) *\n\n.fork ( a. (Promise a) -- a ) [\n  aw";
    let items = labels(source, "aw");
    assert!(items.iter().any(|label| label == "fork"), "{items:?}");
    assert!(items.iter().any(|label| label == "dup"), "{items:?}");
    assert!(!items.iter().any(|label| label == "Promise"), "{items:?}");
}

#[test]
fn completes_words_in_a_check() {
    let picture = "\
.Box ( Box Int ) ;

\"made\" <
  < 1n >
  Bo
> [
  dup
] ?
";
    let found = labels(picture, "Bo");
    assert!(found.iter().any(|label| label == "Box"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
    assert!(!found.iter().any(|label| label == "Int"), "{found:?}");

    let after_quote = "\
.Box ( Box Int ) ;

\"made\" <
  [ 1n ]
  Bo
> [
  dup
] ?
";
    let found = labels(after_quote, "Bo");
    assert!(found.iter().any(|label| label == "Box"), "{found:?}");

    let program = "\
.Box ( Box Int ) ;

\"made\" < 1n > [
  < 1n >
  Bo
] ?
";
    let found = labels(program, "Bo");
    assert!(found.iter().any(|label| label == "Box"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");

    let after = "\
\"made\" < 1n > [
  dup
] ?

.next ( Int -- Int ) [
  du
] ::
";
    let found = labels(after, "du");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
    assert!(found.iter().any(|label| label == "next"), "{found:?}");

    let kept = "\
.hold ( Int -- Int ) [
  dup drop
] ::

\"kept\" <
  ho
> [
  dup
] ?
";
    let found = labels(kept, "ho");
    assert!(found.iter().any(|label| label == "hold"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
}

#[test]
fn completes_words_in_the_body() {
    let source = "'' Copy.\n.double ( Int -- Int ) [\n  du";
    let (line, character) = at(source, "du");
    let items = complete(source, Path::new("M.ply"), line, character);
    let dup = items.iter().find(|item| item.label == "dup").unwrap();
    assert_eq!(dup.detail, "..s a -- ..s a a");
    assert_eq!(dup.kind, CompletionKind::Word);
    assert_eq!(dup.insert, "dup");
    assert_eq!(
        dup.documentation,
        "Copies the top value. On `x y` the result is `x y y`."
    );
    let double = items.iter().find(|item| item.label == "double").unwrap();
    assert_eq!(double.documentation, "Copy.");
    assert!(!items.iter().any(|item| item.label == "iadd"));
    assert!(items.iter().any(|item| item.label == "true"));
    assert!(!items.iter().any(|item| item.label == "match"));
    assert!(!items.iter().any(|item| item.label == "Int"));
}

#[test]
fn completes_types_in_the_signature_and_constructor_fields() {
    let source = ".Maybe ( a. Nothing | Just a ) ;\n\n.use ( a. (M\n  drop\n";
    let types = labels(source, "(M");
    assert!(types.iter().any(|label| label == "Maybe"), "{types:?}");
    assert!(types.iter().any(|label| label == "a"), "{types:?}");
    assert!(types.iter().any(|label| label == "Int"), "{types:?}");
    assert!(!types.iter().any(|label| label == "dup"), "{types:?}");
    let fields = labels(".Maybe ( a. Just ", "Just ");
    assert!(fields.iter().any(|label| label == "a"), "{fields:?}");
    assert!(fields.iter().any(|label| label == "Int"), "{fields:?}");
    assert!(!fields.iter().any(|label| label == "Nothing"), "{fields:?}");
}

#[test]
fn completes_a_class_and_its_method() {
    let source =
        "'' Equality.\n.Eq ( a. .eq ( a a -- Bool ) ) &\n\n.use ( E Int -- Bool ) [\n  e\n] ::";
    let (line, character) = at(source, "( E");
    let types = complete(source, Path::new("M.ply"), line, character);
    let eq_class = types
        .iter()
        .find(|item| item.label == "Eq")
        .expect("class Eq");
    assert_eq!(eq_class.documentation, "Equality.");
    let (line, character) = at(source, "\n  e");
    let items = complete(source, Path::new("M.ply"), line, character);
    let eq = items
        .iter()
        .find(|item| item.label == "eq")
        .expect("method eq");
    assert_eq!(eq.detail, "Eq a => a a -- Bool");
    assert_eq!(eq.kind, CompletionKind::Word);
    assert_eq!(eq.documentation, "Equality.");
    let own = "\
'' Equality.
.Eq (
  a.
  '' Two values are the same.
  ''
  '' The top two.
  .eq ( a a -- Bool )
  .differ ( a a -- Bool )
) &

.use ( Int Int -- Bool ) [
  e
] ::";
    let (line, character) = at(own, "\n  e");
    let items = complete(own, Path::new("M.ply"), line, character);
    let eq = items.iter().find(|item| item.label == "eq").expect("eq");
    assert_eq!(eq.documentation, "Two values are the same.\n\nThe top two.");
    let differ = items
        .iter()
        .find(|item| item.label == "differ")
        .expect("differ");
    assert_eq!(differ.documentation, "Equality.");
}

#[test]
fn completes_names_on_an_export_line() {
    let source = "\
(  ) @

\"Data/Missing\" ( Nothing, just ) ~

.Box ( a. Box a ) ;

.Age ( Num ) -

.Show ( a. .show ( a -- Str ) ) &

0 .base ( Num ) :

.keep ( Int -- Int ) [
  dup drop
] ::

.hide ( Int -- Int ) [
  dup drop
] ::
";
    let open = labels(source, "(  ");
    for name in [
        "Box", "Age", "Show", "base", "keep", "hide", "Nothing", "just",
    ] {
        assert!(open.iter().any(|label| label == name), "{name} in {open:?}");
    }
    assert!(!open.iter().any(|label| label == "dup"), "{open:?}");
    assert!(!open.iter().any(|label| label == "show"), "{open:?}");
    assert!(!open.iter().any(|label| label == "true"), "{open:?}");

    let typed = source.replacen("(  ) @\n", "( ke ) @\n", 1);
    let (line, character) = at(&typed, "( ke");
    let items = complete(&typed, Path::new("M.ply"), line, character);
    let keep = items
        .iter()
        .find(|item| item.label == "keep")
        .expect("keep");
    assert_eq!(keep.insert, "keep");
    let ke = typed.find("ke").unwrap();
    assert_eq!(keep.replace.start, ke as u32);
    assert_eq!(keep.replace.end, (ke + 2) as u32);
    assert!(items.iter().any(|item| item.label == "hide"));

    let listed = source.replacen("(  ) @\n", "( keep,\n  ) @\n", 1);
    let after = labels(&listed, "( keep,\n  ");
    assert!(after.iter().any(|label| label == "hide"), "{after:?}");
    assert!(!after.iter().any(|label| label == "keep"), "{after:?}");
    assert!(!after.iter().any(|label| label == "dup"), "{after:?}");

    let next = labels(source, "(  ) @\n");
    assert!(next.iter().any(|label| label == "dup"), "{next:?}");
    assert!(next.iter().any(|label| label == "keep"), "{next:?}");
    assert!(!next.iter().any(|label| label == "Age"), "{next:?}");

    let body = labels(&typed, "  du");
    assert!(body.iter().any(|label| label == "dup"), "{body:?}");
}

#[test]
fn completes_top_level_and_skips_comments() {
    let top = labels("du", "du");
    assert!(top.iter().any(|label| label == "dup"), "{top:?}");
    assert!(top.iter().any(|label| label == "true"), "{top:?}");
    assert!(top.iter().any(|label| label == "unit"), "{top:?}");
    for removed in [
        "def", "foreign", "private", "class", "instance", "import", "public", "~", ";", "-", "&",
        "#", ":", "@",
    ] {
        assert!(!top.iter().any(|label| label == removed), "{removed} in {top:?}");
    }
    assert!(labels(".Maybe ( a. ", "a. ").is_empty());
    assert!(labels(".f ( Int -- Int ) [\n  dup ' dr\n] ::", "' dr").is_empty());
    assert!(labels("'' doc comment dr", "dr").is_empty());
}

#[test]
fn completes_an_import_from_the_package() {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("plylang-complete-import-{nanos}"));
    let _cleanup = Cleanup(root.clone());
    fs::create_dir_all(root.join("src/Data")).unwrap();
    fs::write(
        root.join("package.json"),
        r#"{
  "name": "@algosail/c",
  "ply": { "source": "src", "out": "dist", "language": 2 },
  "exports": {
    "./Data/Maybe": { "ply": "./dist/Data/Maybe.d.ply" },
    "./Try": { "ply": "./dist/Try.d.ply" },
    "./Ghost": { "ply": "./dist/Ghost.d.ply" }
  }
}"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Maybe.ply"),
        "( Maybe, Nothing, Just, fromMaybe, mapMaybe ) @\n\n.Maybe ( a. Nothing | Just a ) ;\n\n.fromMaybe ( a (Maybe a) -- a ) [\n  Nothing -> drop,\n  Just -> Just>> swap drop\n] ::\n\n.mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) ) [\n  Nothing _ -> drop drop Nothing,\n  Just _ -> .q : Just>> q call Just\n] ::\n",
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Extra.ply"),
        ".pass ( Int -- Int ) [\n  dup drop\n] ::\n",
    )
    .unwrap();
    let path = root.join("src/Try.ply");
    fs::write(&path, "").unwrap();
    let paths = complete("\"\" ~\n", &path, 0, 1);
    assert!(
        paths.iter().any(|item| item.label == "Data/Maybe"),
        "{paths:?}"
    );
    assert!(
        paths.iter().any(|item| item.label == "Data/Extra"),
        "{paths:?}"
    );
    assert!(paths.iter().all(|item| item.label != "Try"), "{paths:?}");
    assert!(paths.iter().all(|item| item.label != "Ghost"), "{paths:?}");
    assert_eq!(
        paths
            .iter()
            .find(|item| item.label == "Data/Maybe")
            .unwrap()
            .insert,
        "Data/Maybe"
    );

    let unclosed = complete("\"Data", &path, 0, 5);
    assert!(
        unclosed.iter().any(|item| item.label == "Data/Maybe"),
        "{unclosed:?}"
    );

    // Left-to-right typing with auto-closed quotes (no `~` written yet!).
    let empty_auto = complete("\"\"\n", &path, 0, 1);
    assert!(
        empty_auto.iter().any(|item| item.label == "Data/Maybe"),
        "{empty_auto:?}"
    );
    let above_decl = complete("\"Data\"\n\n.use ( Int -- Int ) [ dup ] ::\n", &path, 0, 5);
    assert!(
        above_decl.iter().any(|item| item.label == "Data/Maybe"),
        "{above_decl:?}"
    );
    let before_tilde_list = complete("\"Data/Maybe\" ( J )\n", &path, 0, 16);
    assert!(
        before_tilde_list.iter().any(|item| item.label == "Just"),
        "{before_tilde_list:?}"
    );
    // Probe names and strings inside bodies do NOT offer module paths.
    let probe_name = complete("\"Data\" < 1 > [ 1 ] ?\n", &path, 0, 5);
    assert!(
        probe_name.iter().all(|item| item.label != "Data/Maybe"),
        "{probe_name:?}"
    );
    let in_body = complete(".f ( -- Str ) [ \"Data\" ] ::\n", &path, 0, 21);
    assert!(
        in_body.iter().all(|item| item.label != "Data/Maybe"),
        "{in_body:?}"
    );
    assert!(in_body.is_empty(), "non-import string should not suggest words: {in_body:?}");

    let source = "\"Data/Maybe\" ( J ) ~\n";
    let (line, character) = at(source, "J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(
        names.iter().any(|item| item.label == "fromMaybe"),
        "{names:?}"
    );
    assert!(names.iter().any(|item| item.label == "Maybe"), "{names:?}");
    assert!(!names.iter().any(|item| item.label == "*"), "{names:?}");

    let source = "\"Data/Maybe\" ( Just ) ~\n\n.use ( Int -- Int ) [\n  J\n] ::\n";
    let (line, character) = at(source, "\n  J");
    let words = complete(source, &path, line, character);
    assert!(words.iter().any(|item| item.label == "Just"), "{words:?}");
    assert!(
        !words.iter().any(|item| item.label == "Nothing"),
        "{words:?}"
    );
    assert!(words.iter().any(|item| item.label == "dup"), "{words:?}");

    let source = "\"Data/Maybe\" ( Maybe ) ~\n\n.use ( M\n  drop\n";
    let (line, character) = at(source, "( M");
    let types = complete(source, &path, line, character);
    assert!(types.iter().any(|item| item.label == "Maybe"), "{types:?}");

    let source = "\"Data/Maybe\" ( Just,  ) ~";
    let (line, character) = at(source, "Just, ");
    let names = complete(source, &path, line, character);
    assert!(
        names.iter().any(|item| item.label == "Nothing"),
        "{names:?}"
    );
    assert!(!names.iter().any(|item| item.label == "Just"), "{names:?}");

    let source = "\"Data/Maybe\" (\n  J\n) ~";
    let (line, character) = at(source, "\n  J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");

    fs::write(
        root.join("src/Data/Num.ply"),
        "( add ) @\n\n.add ( Int Int -- Int ) [\n  drop\n] ::\n",
    )
    .unwrap();
    let source = "\"Data/Maybe\" ( Just ) ~\n\n\"Data/Maybe\" ( J ) ~";
    let (line, character) = at(source, "Maybe\" ( J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    let source = "\"Data/Maybe\" .M ~\n\n\"Data/Num\" ( a ) ~";
    let (line, character) = at(source, "Num\" ( a");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");
    assert!(!names.iter().any(|item| item.label == "Just"), "{names:?}");

    // Bare wildcard import completes all published words and types.
    let source = "\"Data/Maybe\" ~\n\n.use ( Int -- Int ) [\n  J\n] ::\n";
    let (line, character) = at(source, "  J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(names.iter().any(|item| item.label == "Nothing"), "{names:?}");

    // Barrel re-export `"Data/Maybe" @` propagates to import/re-export/alias completion.
    fs::write(root.join("src/Barrel.ply"), "\"Data/Maybe\" @\n\"Data/Num\" @\n").unwrap();
    let source = "\"Barrel\" ( J ) @";
    let (line, character) = at(source, "Barrel\" ( J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");

    let source = "\"Barrel\" .B ~\n\n.use ( Int -- Int ) [\n  B:a\n] ::\n";
    let (line, character) = at(source, "B:a");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
}

#[test]
fn completes_members_of_an_import_alias() {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("plylang-complete-alias-{nanos}"));
    let _cleanup = Cleanup(root.clone());
    fs::create_dir_all(root.join("src/Data")).unwrap();
    fs::write(
        root.join("package.json"),
        r#"{
  "name": "@algosail/c",
  "ply": { "source": "src", "out": "dist", "language": 2 }
}"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Maybe.ply"),
        "( Maybe, Nothing, Just, fromMaybe, Box, wrap ) @\n\n'' A choice.\n.Maybe ( a. Nothing | Just a ) ;\n\n'' The other value.\n.fromMaybe ( a (Maybe a) -- a ) [\n  Nothing -> drop,\n  Just -> Just>> swap drop\n] ::\n\n'' A box.\n.Box ( a. .wrap ( a -- a ) ) &\n",
    )
    .unwrap();
    let path = root.join("src/Use.ply");
    fs::write(&path, "").unwrap();

    let kinds = ".Maybe ( a. Nothing | Just a ) ;\n\n.use ( Maybe:";
    let open = labels(kinds, "Maybe:");
    assert!(open.iter().any(|label| label == "Maybe"), "{open:?}");
    assert!(open.iter().any(|label| label == "Int"), "{open:?}");

    let signature = "\"Data/Maybe\" .M ~\n\n.use ( M:";
    let (line, character) = at(signature, "M:");
    let types = complete(signature, &path, line, character);
    let maybe = types
        .iter()
        .find(|item| item.label == "Maybe")
        .expect("type Maybe");
    assert_eq!(maybe.kind, CompletionKind::Type);
    assert_eq!(maybe.insert, "Maybe");
    assert_eq!(maybe.detail, "Maybe a");
    assert_eq!(maybe.documentation, "A choice.");
    assert_eq!(
        &signature[maybe.replace.start as usize..maybe.replace.end as usize],
        ""
    );
    let class = types
        .iter()
        .find(|item| item.label == "Box")
        .expect("class Box");
    assert_eq!(class.kind, CompletionKind::Class);
    assert_eq!(class.detail, "& Box a");
    assert_eq!(class.documentation, "A box.");
    assert!(!types.iter().any(|item| item.label == "Just"), "{types:?}");
    assert!(
        !types.iter().any(|item| item.label == "fromMaybe"),
        "{types:?}"
    );
    assert!(!types.iter().any(|item| item.label == "dup"), "{types:?}");
    assert!(
        !types.iter().any(|item| item.label == "M:Maybe"),
        "{types:?}"
    );

    let body = "\"Data/Maybe\" .M ~\n\n.use ( Int -- Int ) [\n  M:\n] ::";
    let (line, character) = at(body, "M:");
    let words = complete(body, &path, line, character);
    let just = words
        .iter()
        .find(|item| item.label == "Just")
        .expect("Just");
    assert_eq!(just.kind, CompletionKind::Constructor);
    assert_eq!(just.insert, "Just");
    assert_eq!(just.detail, "a. a -- (Maybe a)");
    assert!(
        words.iter().any(|item| item.label == "Nothing"),
        "{words:?}"
    );
    let from = words
        .iter()
        .find(|item| item.label == "fromMaybe")
        .expect("fromMaybe");
    assert_eq!(from.kind, CompletionKind::Word);
    assert_eq!(from.detail, "a (Maybe a) -- a");
    assert_eq!(from.documentation, "The other value.");
    let wrap = words
        .iter()
        .find(|item| item.label == "wrap")
        .expect("wrap");
    assert_eq!(wrap.kind, CompletionKind::Word);
    assert!(!words.iter().any(|item| item.label == "Maybe"), "{words:?}");
    assert!(!words.iter().any(|item| item.label == "Box"), "{words:?}");
    assert!(!words.iter().any(|item| item.label == "dup"), "{words:?}");

    let partial = "\"Data/Maybe\" .M ~\n\n.use ( Int -- Int ) [\n  M:fr\n] ::";
    let (line, character) = at(partial, "M:fr");
    let words = complete(partial, &path, line, character);
    let from = words
        .iter()
        .find(|item| item.label == "fromMaybe")
        .expect("fromMaybe");
    assert_eq!(from.insert, "fromMaybe");
    assert_eq!(
        &partial[from.replace.start as usize..from.replace.end as usize],
        "fr"
    );

    let header = "\"Data/Maybe\" .M ~\n\n(  ) [] #";
    let (line, character) = at(header, "( ");
    let classes = complete(header, &path, line, character);
    assert!(
        classes.iter().any(|item| item.label == "M:Box"),
        "{classes:?}"
    );
    assert!(
        !classes.iter().any(|item| item.label == "Maybe"),
        "{classes:?}"
    );
    let qualified = "\"Data/Maybe\" .M ~\n\n( M: ) [] #";
    let (line, character) = at(qualified, "( M:");
    let classes = complete(qualified, &path, line, character);
    let box_class = classes
        .iter()
        .find(|item| item.label == "Box")
        .expect("class Box");
    assert_eq!(box_class.kind, CompletionKind::Class);
    assert!(
        !classes.iter().any(|item| item.label == "Maybe"),
        "{classes:?}"
    );
    assert!(
        !classes.iter().any(|item| item.label == "Just"),
        "{classes:?}"
    );

    let method = "\"Data/Maybe\" .M ~\n\n( M:Box a ) [\n  .w\n] #";
    let (line, character) = at(method, "\n  .w");
    let methods = complete(method, &path, line, character);
    let wrap = methods
        .iter()
        .find(|item| item.label == "wrap")
        .expect("wrap");
    assert_eq!(wrap.kind, CompletionKind::Word);
    assert_eq!(wrap.insert, ".wrap");
    assert!(
        !methods.iter().any(|item| item.label == "dup"),
        "{methods:?}"
    );
}

#[test]
fn completes_an_instance() {
    let prelude = "\
.Eq (
  a.
  '' Equal.
  .eq ( a a -- Bool )
  .differ ( a a -- Bool )
) &

.Show ( a. .show ( a -- Str ) ) &

.Maybe ( a. Nothing | Just a ) ;

.eqInt ( Int Int -- Bool ) [
  drop drop true
] ::

.differInt ( Int Int -- Bool ) [
  drop drop false
] ::
";
    let classes = labels(&format!("{prelude}\n(  ) [] #"), "\n( ");
    assert!(classes.iter().any(|label| label == "Eq"), "{classes:?}");
    assert!(classes.iter().any(|label| label == "Show"), "{classes:?}");
    assert!(!classes.iter().any(|label| label == "Maybe"), "{classes:?}");
    assert!(!classes.iter().any(|label| label == "dup"), "{classes:?}");

    let source = format!("{prelude}\n( Eq  ) [] #");
    let (line, character) = at(&source, "( Eq ");
    let types = complete(&source, Path::new("M.ply"), line, character);
    assert!(types.iter().any(|item| item.label == "Maybe"), "{types:?}");
    assert!(types.iter().any(|item| item.label == "Int"), "{types:?}");
    assert!(!types.iter().any(|item| item.label == "Eq"), "{types:?}");
    assert!(!types.iter().any(|item| item.label == "eq"), "{types:?}");

    let source = format!("{prelude}\n( Eq a  ) [] #");
    let (line, character) = at(&source, "( Eq a ");
    let types = complete(&source, Path::new("M.ply"), line, character);
    assert!(types.iter().any(|item| item.label == "a"), "{types:?}");

    let source = format!("{prelude}\n( Eq,  ) [] #");
    let (line, character) = at(&source, "( Eq, ");
    let classes = complete(&source, Path::new("M.ply"), line, character);
    assert!(
        classes.iter().any(|item| item.label == "Show"),
        "{classes:?}"
    );
    assert!(
        !classes.iter().any(|item| item.label == "Eq"),
        "{classes:?}"
    );

    let source = format!("{prelude}\n( Eq Int ) [\n  \n] #");
    let (line, character) = at(&source, "[\n  ");
    let methods = complete(&source, Path::new("M.ply"), line, character);
    let eq = methods.iter().find(|item| item.label == "eq").expect("eq");
    assert!(eq.detail.contains("a a -- Bool"), "{eq:?}");
    assert_eq!(eq.documentation, "Equal.");
    assert_eq!(eq.insert, ".eq");
    assert!(
        methods.iter().any(|item| item.label == "differ"),
        "{methods:?}"
    );
    assert!(
        !methods.iter().any(|item| item.label == "dup"),
        "{methods:?}"
    );
    assert!(
        !methods.iter().any(|item| item.label == "show"),
        "{methods:?}"
    );

    let source = format!("{prelude}\n( Eq Int ) [\n  .eq \n] #");
    let (line, character) = at(&source, ".eq ");
    let words = complete(&source, Path::new("M.ply"), line, character);
    assert!(words.iter().any(|item| item.label == "eqInt"), "{words:?}");
    assert!(words.iter().any(|item| item.label == "dup"), "{words:?}");

    let source = format!("{prelude}\n( Eq Int ) [\n  .eq eqInt\n  \n] #");
    let (line, character) = at(&source, "eqInt\n  ");
    let methods = complete(&source, Path::new("M.ply"), line, character);
    assert!(
        methods.iter().any(|item| item.label == "differ"),
        "{methods:?}"
    );
    assert!(
        !methods.iter().any(|item| item.label == "eq"),
        "{methods:?}"
    );

    let source = format!("{prelude}\n( Eq, Show Int ) [\n  \n] #");
    let (line, character) = at(&source, "[\n  ");
    let methods = complete(&source, Path::new("M.ply"), line, character);
    assert!(methods.iter().any(|item| item.label == "eq"), "{methods:?}");
    assert!(
        methods.iter().any(|item| item.label == "show"),
        "{methods:?}"
    );

    let source = format!("{prelude}\n( Eq a =>  ) [] #");
    let (line, character) = at(&source, "( Eq a => ");
    let classes = complete(&source, Path::new("M.ply"), line, character);
    assert!(
        classes.iter().any(|item| item.label == "Show"),
        "{classes:?}"
    );
    assert!(
        !classes.iter().any(|item| item.label == "Maybe"),
        "{classes:?}"
    );

    let source = format!("{prelude}\n( Eq a => Show (Maybe a) ) [\n  \n] #");
    let (line, character) = at(&source, "[\n  ");
    let methods = complete(&source, Path::new("M.ply"), line, character);
    assert!(
        methods.iter().any(|item| item.label == "show"),
        "{methods:?}"
    );
    assert!(
        !methods.iter().any(|item| item.label == "eq"),
        "{methods:?}"
    );

    let source = format!("{prelude}\n.Age ( Age Int ) ==\n( Eq Age ) == #\n");
    let (line, character) = at(&source, "== #\n");
    let after = complete(&source, Path::new("M.ply"), line, character);
    assert!(after.iter().any(|item| item.label == "dup"), "{after:?}");
    assert!(
        !after.iter().any(|item| item.insert == ".eq"),
        "{after:?}"
    );

    let source = format!(
        "{prelude}\n( Eq Int ) [\n  .eq eqInt\n] #\n\n.use ( Int -- Int ) [\n  du\n] ::"
    );
    let (line, character) = at(&source, "\n  du");
    let words = complete(&source, Path::new("M.ply"), line, character);
    assert!(words.iter().any(|item| item.label == "dup"), "{words:?}");
    assert!(words.iter().any(|item| item.label == "use"), "{words:?}");
}

#[test]
fn hides_an_unlisted_word_and_keeps_its_doc() {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("plylang-complete-{nanos}"));
    let _cleanup = Cleanup(root.clone());
    fs::create_dir_all(root.join("src/Data")).unwrap();
    fs::write(
        root.join("package.json"),
        r#"{
  "name": "@algosail/c",
  "ply": { "source": "src", "out": "dist", "language": 2 },
  "exports": { "./Data/Num": { "ply": "./dist/Data/Num.d.ply" } }
}"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Num.ply"),
        "( add ) @\n\n'' Add two integers.\n.add ( Int Int -- Int ) [\n  drop\n] ::\n\n.hidden ( Int -- Int ) [\n  dup drop\n] ::\n",
    )
    .unwrap();
    let app = root.join("src/App.ply");
    fs::write(&app, "").unwrap();
    let source = "\"Data/Num\" (  ) ~\n";
    let (line, character) = at(source, "Num\" ( ");
    let names = complete(source, &app, line, character);
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");
    let add = names.iter().find(|item| item.label == "add").unwrap();
    assert_eq!(add.documentation, "Add two integers.");
    assert_eq!(add.detail, "Int Int -- Int");
    assert!(
        !names.iter().any(|item| item.label == "hidden"),
        "{names:?}"
    );
}

#[test]
fn completes_fields_of_a_type() {
    let source = "\
.Person ( Person .name Str .age Num ) ;

.get ( Person -- Person ) [
  1 >>
] ::";
    let (line, character) = at(source, "1 >>");
    let items = complete(source, Path::new("M.ply"), line, character);
    assert_eq!(
        items
            .iter()
            .map(|item| item.label.clone())
            .collect::<Vec<_>>(),
        vec!["age".to_string(), "name".to_string()]
    );
    let name = items.iter().find(|item| item.label == "name").unwrap();
    assert_eq!(name.insert, "name");
    assert_eq!(name.detail, "Str");
    assert_eq!(name.kind, CompletionKind::Field);
    assert_eq!(
        &source[name.replace.start as usize..name.replace.end as usize],
        ""
    );

    let source = "\
.Person ( Person .name Str .age Num ) ;

.get ( Person -- Person ) [
  1 >>na
] ::";
    let (line, character) = at(source, ">>na");
    let items = complete(source, Path::new("M.ply"), line, character);
    let name = items.iter().find(|item| item.label == "name").unwrap();
    assert_eq!(
        &source[name.replace.start as usize..name.replace.end as usize],
        "na"
    );
    assert_eq!(name.insert, "name");

    let pair = "\
.Pair ( a b. Pair .frs a .snd b ) ;

.get ( (Pair Int Str) -- (Pair Int Str) ) [
  1 >>
] ::";
    let frs = complete(
        pair,
        Path::new("M.ply"),
        at(pair, "1 >>").0,
        at(pair, "1 >>").1,
    )
    .into_iter()
    .find(|item| item.label == "frs")
    .unwrap();
    assert_eq!(frs.detail, "Int");
    let snd = complete(
        pair,
        Path::new("M.ply"),
        at(pair, "1 >>").0,
        at(pair, "1 >>").1,
    )
    .into_iter()
    .find(|item| item.label == "snd")
    .unwrap();
    assert_eq!(snd.detail, "Str");

    let human = "\
.Person ( Person .name Str .age Num ) ;
.Human ( Person ) -

.get ( Human -- Human ) [
  1 >>
] ::";
    let name = complete(
        human,
        Path::new("M.ply"),
        at(human, "1 >>").0,
        at(human, "1 >>").1,
    )
    .into_iter()
    .find(|item| item.label == "name")
    .unwrap();
    assert_eq!(name.detail, "Str");

    let reading = "\
.Person ( Person .name Str .age Num ) ;

.get ( Person -- Str ) [
  na
] ::";
    let reader = complete(
        reading,
        Path::new("M.ply"),
        at(reading, "na").0,
        at(reading, "na").1,
    )
    .into_iter()
    .find(|item| item.label == "name>>")
    .unwrap();
    assert_eq!(reader.insert, "name>>");
    assert_eq!(reader.detail, "Str");
    assert_eq!(reader.kind, CompletionKind::Field);

    let slash = "\
.Person ( Person .name Str .age Num ) ;

.get ( Person -- Str ) [
  na>>
] ::";
    let reader = complete(
        slash,
        Path::new("M.ply"),
        at(slash, "na>>").0,
        at(slash, "na>>").1,
    )
    .into_iter()
    .find(|item| item.label == "name>>")
    .unwrap();
    assert_eq!(reader.insert, "name>>");
    assert_eq!(
        &slash[reader.replace.start as usize..reader.replace.end as usize],
        "na>>"
    );

    assert!(labels(".bad ( Int -- Int ) [\n  1 >>\n] ::", "1 >>").is_empty());
    assert!(labels(
        ".Person ( Person .name Str .age Num ) ;\n\n.get ( Person -- Str ) [\n  name>> >>\n] ::",
        "name>> >>"
    )
    .is_empty());
    assert_eq!(
        labels(
            ".Person ( Person .name Str .age Num ) ;\n\n.get ( Person -- Str ) [\n  [ >> ] call\n] ::",
            "[ >>"
        ),
        vec!["age".to_string(), "name".to_string()]
    );
    assert!(labels(
        ".Shape ( Circle | Rect .w Num .h Num ) ;\n\n.get ( Shape -- Num ) [\n  1 >>\n] ::",
        "1 >>"
    )
    .is_empty());
    assert!(labels(
        ".Box ( a. Box a ) ;\n\n.get ( a. (Box a) -- a ) [\n  1 >>\n] ::",
        "1 >>"
    )
    .is_empty());
    assert!(labels(
        ".Person ( Person .name Str .age Num ) ;\n\n.get ( Person -- Str ) [\n  >> ! age\n] ::",
        ">> !"
    )
    .is_empty());

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("plylang-complete-fields-{nanos}"));
    let _cleanup = Cleanup(root.clone());
    fs::create_dir_all(root.join("src/Data")).unwrap();
    fs::write(
        root.join("package.json"),
        r#"{ "name": "@algosail/c", "ply": { "source": "src", "out": "dist", "language": 2 } }"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Entry.ply"),
        "( Entry, Clock ) @\n.Entry ( Entry .id Num .at Num ) ;\n.Clock ( Entry ) -\n",
    )
    .unwrap();
    let app = root.join("src/App.ply");
    fs::write(&app, "").unwrap();
    let imported = "\"Data/Entry\" ( Clock ) ~\n\n.get ( Clock -- Clock ) [\n  1 >>\n] ::";
    let items = complete(
        imported,
        &app,
        at(imported, "1 >>").0,
        at(imported, "1 >>").1,
    );
    assert_eq!(
        items
            .iter()
            .map(|item| item.label.clone())
            .collect::<Vec<_>>(),
        vec!["at".to_string(), "id".to_string()]
    );
    assert_eq!(
        items.iter().find(|item| item.label == "at").unwrap().detail,
        "Num"
    );

    // Narrowed multi-constructor fields inside a quotation under `call` (tests `stack_ctors` following `hover_tail_inst`).
    let narrowed_in_quote = concat!(
        ".Shape ( Circle | Rect .w Num .h Num ) ;\n",
        ".area ( Shape -- Num ) [\n",
        "  Rect -> [ 1 >> ] call w>>,\n",
        "  Circle -> drop 0\n",
        "] ::\n",
    );
    assert_eq!(
        labels(narrowed_in_quote, "[ 1 >>"),
        vec!["h".to_string(), "w".to_string()]
    );
}

#[test]
fn suppresses_spurious_popups_and_completes_records_and_left_to_right_contexts() {
    let defs = "\
.Person ( Person .name Str .age Num .city Str ) ;
.Eq ( a. .eq ( a a -- Bool ) ) &
.eqNum ( Num Num -- Bool ) [ drop drop true ] ::
";
    // 1. Silent after postfix declaration runes on the same line.
    assert!(labels("( ) @", "@").is_empty());
    assert!(labels("( ) @ ", "@ ").is_empty());
    assert!(labels(&format!("{defs}( Eq Num ) [ .eq eqNum ] #"), "#").is_empty());
    assert!(labels(".f ( Num -- Num ) [ dup ] ::", "::").is_empty());
    assert!(labels(".f ( Num -- Num ) [ .x : ] ::", ":").is_empty());
    assert!(labels(".f ( Num -- Num ) [ 1, ] ::", ",").is_empty());

    // 2. Silent when typing `.` or `.name` in declaration/binding positions.
    assert!(labels(".", ".").is_empty());
    assert!(labels(".myWord", ".myWord").is_empty());
    assert!(labels(".f ( . )", ".").is_empty());
    assert!(labels(".f ( a. )", ".").is_empty());
    assert!(labels(".Person ( Person . ) ;", "Person .").is_empty());
    assert!(labels("\"Mod\" ( foo . ) ~", "foo .").is_empty());
    assert!(labels(".f ( Num -- Num ) [ .myVar ] ::", ".myVar").is_empty());

    // 3. Record literal `{ expr .| } Person` suggests remaining fields with `.field` insert.
    let rec_ctor = format!("{defs}\n.mk ( -- Person ) [\n  {{ \"Ada\" .name 42 . }} Person\n] ::\n");
    let (line, col) = at(&rec_ctor, "42 .");
    let items = complete(&rec_ctor, Path::new("M.ply"), line, col);
    assert!(items.iter().any(|i| i.label == "age" && i.insert == ".age"), "{items:?}");
    assert!(items.iter().any(|i| i.label == "city" && i.insert == ".city"), "{items:?}");
    assert!(items.iter().all(|i| i.label != "name"), "already assigned: {items:?}");

    // 4. Left-to-right `{ "Ada" .|` before `} Person` is typed falls back to signature type `Person`.
    let rec_ltr = format!("{defs}\n.mk ( -- Person ) [\n  {{ \"Ada\" .name 42 .\n] ::\n");
    let (line, col) = at(&rec_ltr, "42 .");
    let ltr_items = complete(&rec_ltr, Path::new("M.ply"), line, col);
    assert!(ltr_items.iter().any(|i| i.label == "age" && i.insert == ".age"), "{ltr_items:?}");
    assert!(ltr_items.iter().all(|i| i.label != "name"), "{ltr_items:?}");

    // 5. Record update `person { 42 .| } >>` suggests fields from top of stack; `} >>|` is silent.
    let rec_upd = format!("{defs}\n.upd ( Person -- Person ) [\n  {{ \"Ada\" .name 42 . }} >>\n] ::\n");
    let (line, col) = at(&rec_upd, "42 .");
    let upd_items = complete(&rec_upd, Path::new("M.ply"), line, col);
    assert!(upd_items.iter().any(|i| i.label == "age" && i.insert == ".age"), "{upd_items:?}");
    assert!(upd_items.iter().all(|i| i.label != "name"), "{upd_items:?}");

    let rec_gt = format!("{defs}\n.upd ( Person -- Person ) [\n  {{ 42 .age }} >>\n] ::\n");
    assert!(
        labels(&rec_gt, "} >>").is_empty(),
        "multi-field record update `}} >>` must not trigger single-field setter completion"
    );

    // 6. Right after `}` with space (`{ "Ada" .name } |`) suggests matching constructor + `>>`.
    let rec_target = format!("{defs}\n.mk ( -- Person ) [\n  {{ \"Ada\" .name }} \n] ::\n");
    let (line, col) = at(&rec_target, "} ");
    let targets = complete(&rec_target, Path::new("M.ply"), line, col);
    assert!(targets.iter().any(|i| i.label == "Person"), "{targets:?}");
    assert!(targets.iter().any(|i| i.label == ">>"), "{targets:?}");

    // 7. Left-to-right instance head `( Eq | )` before `[ ... ] #` suggests types, not exports.
    let inst_ltr = format!("{defs}\n( Eq  )\n");
    let inst_types = labels(&inst_ltr, "( Eq ");
    assert!(inst_types.iter().any(|l| l == "Person"), "{inst_types:?}");
    assert!(inst_types.iter().any(|l| l == "Num"), "{inst_types:?}");
    assert!(inst_types.iter().all(|l| l != "eqNum"), "{inst_types:?}");

    // 8. Export list deduplicates items AFTER cursor too (`( |, eqNum ) @`).
    let mid_export = format!("( , eqNum ) @\n{defs}");
    let exp_items = labels(&mid_export, "( ");
    assert!(exp_items.iter().any(|l| l == "Person"), "{exp_items:?}");
    assert!(exp_items.iter().all(|l| l != "eqNum"), "{exp_items:?}");
}
