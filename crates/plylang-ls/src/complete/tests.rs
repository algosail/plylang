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
fn completes_top_level_directives() {
    let expected_top = [
        ".use", ".def", ".val", ".var", ".run", ".data", ".newtype", ".alias", ".class", ".impl",
        ".foreign", ".test", ".example",
    ];
    let expected_pub = [
        "..use", "..def", "..val", "..var", "..data", "..newtype", "..opaque", "..alias",
        "..class", "..foreign",
    ];

    let dot_items = complete(".", Path::new("M.ply"), 0, 1);
    let dot_labels: Vec<String> = dot_items.iter().map(|i| i.label.clone()).collect();
    for dir in expected_top {
        assert!(dot_labels.iter().any(|l| l == dir), "{dir} in {dot_labels:?}");
    }
    assert_eq!(dot_labels.len(), expected_top.len(), "{dot_labels:?}");
    assert!(!dot_labels.iter().any(|l| l == ".pub"), "{dot_labels:?}");
    assert!(!dot_labels.iter().any(|l| l == ".opaque"), "{dot_labels:?}");
    let def_item = dot_items.iter().find(|i| i.label == ".def").unwrap();
    assert_eq!(def_item.insert, ".def");
    assert_eq!(def_item.kind, CompletionKind::Keyword);
    assert_eq!(def_item.replace.start, 0);
    assert_eq!(def_item.replace.end, 1);

    let prefix_items = complete(".de", Path::new("M.ply"), 0, 3);
    let def_pref = prefix_items.iter().find(|i| i.label == ".def").unwrap();
    assert_eq!(def_pref.replace.start, 0);
    assert_eq!(def_pref.replace.end, 3);

    // Typing `..` or `..de` at top-level suggests the 10 public directives.
    let ddot_items = complete("..", Path::new("M.ply"), 0, 2);
    let ddot_labels: Vec<String> = ddot_items.iter().map(|i| i.label.clone()).collect();
    for dir in expected_pub {
        assert!(
            ddot_labels.iter().any(|l| l == dir),
            "{dir} in {ddot_labels:?}"
        );
    }
    assert_eq!(ddot_labels.len(), expected_pub.len(), "{ddot_labels:?}");
    let pub_def_item = ddot_items.iter().find(|i| i.label == "..def").unwrap();
    assert_eq!(pub_def_item.insert, "..def");
    assert_eq!(pub_def_item.kind, CompletionKind::Keyword);
    assert_eq!(pub_def_item.replace.start, 0);
    assert_eq!(pub_def_item.replace.end, 2);

    let pub_prefix_items = complete("..de", Path::new("M.ply"), 0, 4);
    let pub_def_pref = pub_prefix_items
        .iter()
        .find(|i| i.label == "..def")
        .unwrap();
    assert_eq!(pub_def_pref.replace.start, 0);
    assert_eq!(pub_def_pref.replace.end, 4);

    // After a completed declaration `;`, typing `.` completes private directives
    // and typing `..` completes public directives.
    let after_semi = "..def f ( Int -- Int ) dup ;\n.";
    let after_labels = labels(after_semi, "\n.");
    for dir in expected_top {
        assert!(
            after_labels.iter().any(|l| l == dir),
            "{dir} in {after_labels:?}"
        );
    }
    assert!(!after_labels.iter().any(|l| l == ".pub"), "{after_labels:?}");
    assert!(!after_labels.iter().any(|l| l == "dup"), "{after_labels:?}");

    let after_semi_pub = "..def f ( Int -- Int ) dup ;\n..";
    let after_pub_labels = labels(after_semi_pub, "\n..");
    for dir in expected_pub {
        assert!(
            after_pub_labels.iter().any(|l| l == dir),
            "{dir} in {after_pub_labels:?}"
        );
    }
    assert_eq!(
        after_pub_labels.len(),
        expected_pub.len(),
        "{after_pub_labels:?}"
    );

    // There is no `.pub` / `.opaque` second-position modifier: dots after a directive stay empty.
    for src in [
        ".use .",
        ".def .",
        ".val .",
        ".var .",
        ".alias .",
        ".class .",
        ".foreign .",
        ".data .",
        ".newtype .",
        ".impl .",
        ".test .",
        ".example .",
        ".run .",
        "..use .",
        "..def .",
        "..val .",
        "..var .",
        "..alias .",
        "..class .",
        "..foreign .",
        "..data .",
        "..newtype .",
        "..opaque .",
    ] {
        let items = complete(src, Path::new("M.ply"), 0, src.len() as u32);
        assert!(items.is_empty(), "{src:?} should be empty, got {items:?}");
    }

    // Stack tails `..` and `..s` inside signatures do NOT offer public directives.
    assert!(labels(".def id ( .. )", "..").is_empty());
    assert!(labels(".def id ( ..s )", "..s").is_empty());
}

#[test]
fn completes_words_after_a_foreign_type() {
    let source = ".foreign Promise a ;\n\n.def fork ( a. (Promise a) -- a )\n  aw";
    let items = labels(source, "aw");
    assert!(items.iter().any(|label| label == "fork"), "{items:?}");
    assert!(items.iter().any(|label| label == "dup"), "{items:?}");
    assert!(!items.iter().any(|label| label == "Promise"), "{items:?}");
}

#[test]
fn completes_words_in_a_check() {
    let picture = "\
.data Box | Box Int ;

.test \"made\" <
  < 1n >
  Bo
>
  dup
;
";
    let found = labels(picture, "Bo");
    assert!(found.iter().any(|label| label == "Box"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
    assert!(!found.iter().any(|label| label == "Int"), "{found:?}");

    let after_quote = "\
.data Box | Box Int ;

.test \"made\" <
  [ 1n ]
  Bo
>
  dup
;
";
    let found = labels(after_quote, "Bo");
    assert!(found.iter().any(|label| label == "Box"), "{found:?}");

    let program = "\
.data Box | Box Int ;

.test \"made\" < 1n >
  < 1n >
  Bo
;
";
    let found = labels(program, "Bo");
    assert!(found.iter().any(|label| label == "Box"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");

    let after = "\
.test \"made\" < 1n >
  dup
;

.def next ( Int -- Int )
  du
;
";
    let found = labels(after, "du");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
    assert!(found.iter().any(|label| label == "next"), "{found:?}");

    let kept = "\
.def hold ( Int -- Int )
  dup drop
;

.example \"kept\" <
  ho
>
  dup
;
";
    let found = labels(kept, "ho");
    assert!(found.iter().any(|label| label == "hold"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
}

#[test]
fn completes_words_in_the_body_without_brackets() {
    let source = "'' Copy.\n.def double ( Int -- Int )\n  du";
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

    // Named parameters and local variables complete inside `.def` bodies without `[ ]`.
    let locals = "\
.def add_two ( .first Int -- Int )
  1n .step :
  fi
";
    let found = labels(locals, "fi");
    assert!(found.iter().any(|label| label == "first"), "{found:?}");
    assert!(found.iter().any(|label| label == "step"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");

    // Also works inside `..def`, `..val`, `..var`, and `.run` bodies.
    let in_pub_def = "..def double ( Int -- Int )\n  du";
    let found = labels(in_pub_def, "du");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
    assert!(found.iter().any(|label| label == "double"), "{found:?}");

    let in_val = "..val base ( Num ) 1 ;\n..val next ( Num ) b";
    let found = labels(in_val, "( Num ) b");
    assert!(found.iter().any(|label| label == "base"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");

    let in_var = "..val base ( Num ) 1 ;\n..var count ( Num ) b";
    let found = labels(in_var, "( Num ) b");
    assert!(found.iter().any(|label| label == "base"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");

    let in_run = ".def greet ( -- Int ) 1n ;\n.run gr";
    let found = labels(in_run, "gr");
    assert!(found.iter().any(|label| label == "greet"), "{found:?}");
    assert!(found.iter().any(|label| label == "dup"), "{found:?}");
}

#[test]
fn completes_types_in_signatures_aliases_newtypes_and_data() {
    let source = ".data Maybe a | Nothing | Just a ;\n\n.def f ( a. (M\n  drop\n";
    let types = labels(source, "(M");
    assert!(types.iter().any(|label| label == "Maybe"), "{types:?}");
    assert!(types.iter().any(|label| label == "a"), "{types:?}");
    assert!(types.iter().any(|label| label == "Int"), "{types:?}");
    assert!(!types.iter().any(|label| label == "dup"), "{types:?}");

    let fields = labels("..data Maybe a | Just ", "Just ");
    assert!(fields.iter().any(|label| label == "a"), "{fields:?}");
    assert!(fields.iter().any(|label| label == "Int"), "{fields:?}");
    assert!(!fields.iter().any(|label| label == "Nothing"), "{fields:?}");

    let opaque_fields = labels("..opaque Secret a | Secret ", "Secret ");
    assert!(
        opaque_fields.iter().any(|label| label == "a"),
        "{opaque_fields:?}"
    );
    assert!(
        opaque_fields.iter().any(|label| label == "Int"),
        "{opaque_fields:?}"
    );

    let opaque_record = labels("..opaque User .name ", ".name ");
    assert!(
        opaque_record.iter().any(|label| label == "Str"),
        "{opaque_record:?}"
    );
    assert!(
        !opaque_record.iter().any(|label| label == "dup"),
        "{opaque_record:?}"
    );

    let record_field_ty = labels(".data Person .name ", ".name ");
    assert!(
        record_field_ty.iter().any(|label| label == "Str"),
        "{record_field_ty:?}"
    );
    assert!(
        !record_field_ty.iter().any(|label| label == "dup"),
        "{record_field_ty:?}"
    );

    let alias_rhs = labels(
        ".data Maybe a | Nothing | Just a ;\n..alias Opt x = ",
        "= ",
    );
    assert!(alias_rhs.iter().any(|label| label == "Maybe"), "{alias_rhs:?}");
    assert!(alias_rhs.iter().any(|label| label == "x"), "{alias_rhs:?}");
    assert!(alias_rhs.iter().any(|label| label == "Int"), "{alias_rhs:?}");
    assert!(!alias_rhs.iter().any(|label| label == "dup"), "{alias_rhs:?}");

    let newtype_rhs = labels(
        ".data Maybe a | Nothing | Just a ;\n..opaque Wrap x = ",
        "= ",
    );
    assert!(
        newtype_rhs.iter().any(|label| label == "Maybe"),
        "{newtype_rhs:?}"
    );
    assert!(
        newtype_rhs.iter().any(|label| label == "x"),
        "{newtype_rhs:?}"
    );
    assert!(
        newtype_rhs.iter().any(|label| label == "Int"),
        "{newtype_rhs:?}"
    );

    // `..class` with and without superclass walks cleanly into method signature types.
    let pub_class_sig = labels("..class Eq a\n  .eq ( ", ".eq ( ");
    assert!(
        pub_class_sig.iter().any(|label| label == "a"),
        "{pub_class_sig:?}"
    );
    assert!(
        pub_class_sig.iter().any(|label| label == "Bool"),
        "{pub_class_sig:?}"
    );
    let pub_super_class = labels(
        ".class Eq a .eq ( a a -- Bool ) ;\n..class Eq a => Ord b\n  .cmp ( ",
        ".cmp ( ",
    );
    assert!(
        pub_super_class.iter().any(|label| label == "b"),
        "{pub_super_class:?}"
    );
    assert!(
        !pub_super_class.iter().any(|label| label == "a"),
        "{pub_super_class:?}"
    );
}

#[test]
fn completes_a_class_and_its_method() {
    let source =
        "'' Equality.\n.class Eq a\n  .eq ( a a -- Bool )\n;\n\n.def f ( E Int -- Bool )\n  e\n;";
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
.class Eq a
  '' Two values are the same.
  ''
  '' The top two.
  .eq ( a a -- Bool )
  .differ ( a a -- Bool )
;

.def f ( Int Int -- Bool )
  e
;";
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
fn skips_comments_and_decl_names() {
    assert!(labels(".data Maybe a | ", "| ").is_empty());
    assert!(labels(".def f ( Int -- Int )\n  dup ' dr\n;", "' dr").is_empty());
    assert!(labels("'' doc comment dr", "dr").is_empty());
    for site in [
        ".def ",
        ".def myWord",
        ".val ",
        ".var ",
        ".data ",
        ".newtype ",
        ".alias ",
        ".class ",
        ".foreign ",
        "..def ",
        "..val ",
        "..var ",
        "..data ",
        "..newtype ",
        "..opaque ",
        "..alias ",
        "..class ",
        "..foreign ",
    ] {
        assert!(
            complete(site, Path::new("M.ply"), 0, site.len() as u32).is_empty(),
            "declaration name site {site:?} should suppress completions"
        );
    }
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
  "ply": { "source": "src", "out": "dist", "language": 3 },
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
        "\
..data Maybe a | Nothing | Just a ;

..def fromMaybe ( a (Maybe a) -- a )
  Nothing -> drop,
  Just -> Just>> swap drop
;

..def mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )
  Nothing _ -> drop drop Nothing,
  Just _ -> .q : Just>> q call Just
;
",
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Extra.ply"),
        ".def pass ( Int -- Int )\n  dup drop\n;\n",
    )
    .unwrap();
    let path = root.join("src/Try.ply");
    fs::write(&path, "").unwrap();

    // `.use ""` (auto-closed quotes) completes import paths.
    let paths = complete(".use \"\" ;\n", &path, 0, 6);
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

    // Unclosed `.use "Data` and `..use "Data` (left-to-right!).
    let unclosed = complete(".use \"Data", &path, 0, 10);
    assert!(
        unclosed.iter().any(|item| item.label == "Data/Maybe"),
        "{unclosed:?}"
    );
    let pub_unclosed = complete("..use \"Data", &path, 0, 11);
    assert!(
        pub_unclosed.iter().any(|item| item.label == "Data/Maybe"),
        "{pub_unclosed:?}"
    );
    let pub_auto = complete("..use \"\"\n", &path, 0, 7);
    assert!(
        pub_auto.iter().any(|item| item.label == "Data/Maybe"),
        "{pub_auto:?}"
    );

    // Left-to-right typing with auto-closed quotes above another decl.
    let above_decl = complete(
        ".use \"Data\"\n\n.def f ( Int -- Int ) dup ;\n",
        &path,
        0,
        10,
    );
    assert!(
        above_decl.iter().any(|item| item.label == "Data/Maybe"),
        "{above_decl:?}"
    );

    // Test names and strings inside bodies do NOT offer module paths or words.
    let probe_name = complete(".test \"Data\" < 1 > 1 ;\n", &path, 0, 11);
    assert!(
        probe_name.is_empty(),
        "test name string should not suggest paths or words: {probe_name:?}"
    );
    let in_body = complete(".def f ( -- Str ) \"Data\" ;\n", &path, 0, 23);
    assert!(
        in_body.is_empty(),
        "non-import string should not suggest paths or words: {in_body:?}"
    );

    // After `.use "Data/Maybe" ` (no parens, before `;`), complete exported names!
    let source = ".use \"Data/Maybe\" ";
    let (line, character) = at(source, "Maybe\" ");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(
        names.iter().any(|item| item.label == "fromMaybe"),
        "{names:?}"
    );
    assert!(names.iter().any(|item| item.label == "Maybe"), "{names:?}");
    assert!(!names.iter().any(|item| item.label == "*"), "{names:?}");

    let source = ".use \"Data/Maybe\" J ;\n";
    let (line, character) = at(source, "J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(names.iter().any(|item| item.label == "Maybe"), "{names:?}");

    // Typing `.` or `.Alias` or rename `.j` after `"Mod" ` is silent!
    assert!(
        complete(".use \"Data/Maybe\" .", &path, 0, 19).is_empty(),
        "alias dot should be silent"
    );
    assert!(
        complete(".use \"Data/Maybe\" .M", &path, 0, 20).is_empty(),
        "alias name should be silent"
    );
    assert!(
        complete(".use \"Data/Maybe\" Just .", &path, 0, 24).is_empty(),
        "rename dot should be silent"
    );

    // Already-imported names are deduplicated, including after a rename.
    let source = ".use \"Data/Maybe\" Just  ;";
    let (line, character) = at(source, "Just ");
    let names = complete(source, &path, line, character);
    assert!(
        names.iter().any(|item| item.label == "Nothing"),
        "{names:?}"
    );
    assert!(!names.iter().any(|item| item.label == "Just"), "{names:?}");

    let source = ".use \"Data/Maybe\" Just .mk  ;";
    let (line, character) = at(source, ".mk ");
    let names = complete(source, &path, line, character);
    assert!(
        names.iter().any(|item| item.label == "Nothing"),
        "{names:?}"
    );
    assert!(!names.iter().any(|item| item.label == "Just"), "{names:?}");

    // After `* ` or `.M `, import list is closed.
    assert!(complete(".use \"Data/Maybe\" * ", &path, 0, 20).is_empty());
    assert!(complete(".use \"Data/Maybe\" .M ", &path, 0, 21).is_empty());

    // Imported names appear in body and signature completions.
    let source = ".use \"Data/Maybe\" Just ;\n\n.def f ( Int -- Int )\n  J\n;\n";
    let (line, character) = at(source, "\n  J");
    let words = complete(source, &path, line, character);
    assert!(words.iter().any(|item| item.label == "Just"), "{words:?}");
    assert!(
        !words.iter().any(|item| item.label == "Nothing"),
        "{words:?}"
    );
    assert!(words.iter().any(|item| item.label == "dup"), "{words:?}");

    let source = ".use \"Data/Maybe\" Maybe ;\n\n.def f ( M\n  drop\n";
    let (line, character) = at(source, "( M");
    let types = complete(source, &path, line, character);
    assert!(types.iter().any(|item| item.label == "Maybe"), "{types:?}");

    fs::write(
        root.join("src/Data/Num.ply"),
        "..def add ( Int Int -- Int )\n  drop\n;\n",
    )
    .unwrap();
    let source = ".use \"Data/Maybe\" .M ;\n\n.use \"Data/Num\" a ;";
    let (line, character) = at(source, "Num\" a");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");
    assert!(!names.iter().any(|item| item.label == "Just"), "{names:?}");

    // Wildcard import `*` completes all published words and types.
    let source = ".use \"Data/Maybe\" * ;\n\n.def f ( Int -- Int )\n  J\n;\n";
    let (line, character) = at(source, "  J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(
        names.iter().any(|item| item.label == "Nothing"),
        "{names:?}"
    );

    // Barrel re-export `..use "Data/Maybe" * ;` propagates to import/alias completion.
    fs::write(
        root.join("src/Barrel.ply"),
        "..use \"Data/Maybe\" * ;\n..use \"Data/Num\" * ;\n",
    )
    .unwrap();
    let source = "..use \"Barrel\" J ;";
    let (line, character) = at(source, "Barrel\" J");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");

    let source = "..use \"Barrel\" ";
    let (line, character) = at(source, "Barrel\" ");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");

    let source = "..use \"Barrel\" .B ;\n\n.def f ( Int -- Int )\n  B/a\n;\n";
    let (line, character) = at(source, "B/a");
    let names = complete(source, &path, line, character);
    assert!(names.iter().any(|item| item.label == "add"), "{names:?}");
    assert!(names.iter().any(|item| item.label == "Just"), "{names:?}");
}

#[test]
fn completes_members_of_an_import_alias_with_slash() {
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
  "ply": { "source": "src", "out": "dist", "language": 3 }
}"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Maybe.ply"),
        "\
'' A choice.
..data Maybe a | Nothing | Just a ;

'' The other value.
..def fromMaybe ( a (Maybe a) -- a )
  Nothing -> drop,
  Just -> Just>> swap drop
;

'' A box.
..class Box a
  .wrap ( a -- a )
;
",
    )
    .unwrap();
    let path = root.join("src/Use.ply");
    fs::write(&path, "").unwrap();

    // Non-alias `Maybe/` falls back to normal type completions.
    let kinds = ".data Maybe a | Nothing | Just a ;\n\n.def f ( Maybe/";
    let open = labels(kinds, "Maybe/");
    assert!(open.iter().any(|label| label == "Maybe"), "{open:?}");
    assert!(open.iter().any(|label| label == "Int"), "{open:?}");

    // `M/` inside signature completes types and classes from `M`.
    let signature = ".use \"Data/Maybe\" .M ;\n\n.def f ( M/";
    let (line, character) = at(signature, "M/");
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
    assert_eq!(class.detail, ".class Box a");
    assert_eq!(class.documentation, "A box.");
    assert!(!types.iter().any(|item| item.label == "Just"), "{types:?}");
    assert!(
        !types.iter().any(|item| item.label == "fromMaybe"),
        "{types:?}"
    );
    assert!(!types.iter().any(|item| item.label == "dup"), "{types:?}");
    assert!(
        !types.iter().any(|item| item.label == "M/Maybe"),
        "{types:?}"
    );

    // `M/` inside `.alias` RHS completes types from `M`.
    let alias_ty = ".use \"Data/Maybe\" .M ;\n\n.alias Opt a = M/";
    let (line, character) = at(alias_ty, "M/");
    let types = complete(alias_ty, &path, line, character);
    assert!(types.iter().any(|item| item.label == "Maybe"), "{types:?}");
    assert!(!types.iter().any(|item| item.label == "Just"), "{types:?}");

    // `M/` inside body completes constructors, words, and methods from `M`.
    let body = ".use \"Data/Maybe\" .M ;\n\n.def f ( Int -- Int )\n  M/\n;";
    let (line, character) = at(body, "M/");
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

    // Partial `M/fr` replaces `fr` with `fromMaybe`.
    let partial = ".use \"Data/Maybe\" .M ;\n\n.def f ( Int -- Int )\n  M/fr\n;";
    let (line, character) = at(partial, "M/fr");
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

    // Qualified class in `.impl`: `.impl ` offers `M/Box`, `.impl M/` offers `Box`.
    let header = ".use \"Data/Maybe\" .M ;\n\n.impl ";
    let (line, character) = at(header, ".impl ");
    let classes = complete(header, &path, line, character);
    assert!(
        classes.iter().any(|item| item.label == "M/Box"),
        "{classes:?}"
    );
    assert!(
        !classes.iter().any(|item| item.label == "Maybe"),
        "{classes:?}"
    );
    let qualified = ".use \"Data/Maybe\" .M ;\n\n.impl M/";
    let (line, character) = at(qualified, ".impl M/");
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

    // Qualified `.impl M/Box a` method completion on `.w`.
    let method = ".use \"Data/Maybe\" .M ;\n\n.impl M/Box a\n  .w\n;";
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
.class Eq a
  '' Equal.
  .eq ( a a -- Bool )
  .differ ( a a -- Bool )
;

.class Show a
  .show ( a -- Str )
;

.data Maybe a | Nothing | Just a ;

.def eqInt ( Int Int -- Bool )
  drop drop true
;

.def differInt ( Int Int -- Bool )
  drop drop false
;
";
    let classes = labels(&format!("{prelude}\n.impl "), "\n.impl ");
    assert!(classes.iter().any(|label| label == "Eq"), "{classes:?}");
    assert!(classes.iter().any(|label| label == "Show"), "{classes:?}");
    assert!(!classes.iter().any(|label| label == "Maybe"), "{classes:?}");
    assert!(!classes.iter().any(|label| label == "dup"), "{classes:?}");

    let source = format!("{prelude}\n.impl Eq ");
    let (line, character) = at(&source, ".impl Eq ");
    let types = complete(&source, Path::new("M.ply"), line, character);
    assert!(types.iter().any(|item| item.label == "Maybe"), "{types:?}");
    assert!(types.iter().any(|item| item.label == "Int"), "{types:?}");
    assert!(!types.iter().any(|item| item.label == "Eq"), "{types:?}");
    assert!(!types.iter().any(|item| item.label == "eq"), "{types:?}");

    let source = format!("{prelude}\n.impl Eq a ");
    let (line, character) = at(&source, ".impl Eq a ");
    let types = complete(&source, Path::new("M.ply"), line, character);
    assert!(types.iter().any(|item| item.label == "a"), "{types:?}");

    let source = format!("{prelude}\n.impl Eq, ");
    let (line, character) = at(&source, ".impl Eq, ");
    let classes = complete(&source, Path::new("M.ply"), line, character);
    assert!(
        classes.iter().any(|item| item.label == "Show"),
        "{classes:?}"
    );
    assert!(
        !classes.iter().any(|item| item.label == "Eq"),
        "{classes:?}"
    );

    // On a new line after `.impl Eq Int` (with or without `.`), complete methods.
    let source = format!("{prelude}\n.impl Eq Int\n  \n;");
    let (line, character) = at(&source, "Int\n  ");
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

    // Same-line `.` after `.impl Eq Int .` also completes methods.
    let source = format!("{prelude}\n.impl Eq Int .");
    let (line, character) = at(&source, "Int .");
    let methods = complete(&source, Path::new("M.ply"), line, character);
    assert!(methods.iter().any(|item| item.label == "eq" && item.insert == ".eq"), "{methods:?}");
    assert!(methods.iter().any(|item| item.label == "differ"), "{methods:?}");

    let source = format!("{prelude}\n.impl Eq Int\n  .eq \n;");
    let (line, character) = at(&source, ".eq ");
    let words = complete(&source, Path::new("M.ply"), line, character);
    assert!(words.iter().any(|item| item.label == "eqInt"), "{words:?}");
    assert!(words.iter().any(|item| item.label == "dup"), "{words:?}");

    let source = format!("{prelude}\n.impl Eq Int\n  .eq eqInt\n  \n;");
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

    let source = format!("{prelude}\n.impl Eq, Show Int\n  .\n;");
    let (line, character) = at(&source, "Int\n  .");
    let methods = complete(&source, Path::new("M.ply"), line, character);
    assert!(methods.iter().any(|item| item.label == "eq"), "{methods:?}");
    assert!(
        methods.iter().any(|item| item.label == "show"),
        "{methods:?}"
    );

    let source = format!("{prelude}\n.impl Eq a => ");
    let (line, character) = at(&source, ".impl Eq a => ");
    let classes = complete(&source, Path::new("M.ply"), line, character);
    assert!(
        classes.iter().any(|item| item.label == "Show"),
        "{classes:?}"
    );
    assert!(
        !classes.iter().any(|item| item.label == "Maybe"),
        "{classes:?}"
    );

    let source = format!("{prelude}\n.impl Eq a => Show (Maybe a)\n  .\n;");
    let (line, character) = at(&source, "(Maybe a)\n  .");
    let methods = complete(&source, Path::new("M.ply"), line, character);
    assert!(
        methods.iter().any(|item| item.label == "show"),
        "{methods:?}"
    );
    assert!(
        !methods.iter().any(|item| item.label == "eq"),
        "{methods:?}"
    );

    // After `.impl Eq Age == ;\n`, we're back at top-level (directives, not `.eq`).
    let source = format!("{prelude}\n.newtype Age = Int ;\n.impl Eq Age == ;\n.");
    let (line, character) = at(&source, "== ;\n.");
    let after = complete(&source, Path::new("M.ply"), line, character);
    assert!(after.iter().any(|item| item.label == ".def"), "{after:?}");
    assert!(
        !after.iter().any(|item| item.insert == ".eq"),
        "{after:?}"
    );

    let source = format!(
        "{prelude}\n.impl Eq Int\n  .eq eqInt\n;\n\n.def f ( Int -- Int )\n  du\n;"
    );
    let (line, character) = at(&source, "\n  du");
    let words = complete(&source, Path::new("M.ply"), line, character);
    assert!(words.iter().any(|item| item.label == "dup"), "{words:?}");
    assert!(words.iter().any(|item| item.label == "f"), "{words:?}");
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
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "exports": { "./Data/Num": { "ply": "./dist/Data/Num.d.ply" } }
}"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Num.ply"),
        "'' Add two integers.\n..def add ( Int Int -- Int )\n  drop\n;\n\n.def hidden ( Int -- Int )\n  dup drop\n;\n",
    )
    .unwrap();
    let app = root.join("src/App.ply");
    fs::write(&app, "").unwrap();
    let source = ".use \"Data/Num\"  ;\n";
    let (line, character) = at(source, "Num\" ");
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
.data Person .name Str .age Num ;

.def get ( Person -- Person )
  1 >>
;";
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
.data Person .name Str .age Num ;

.def get ( Person -- Person )
  1 >>na
;";
    let (line, character) = at(source, ">>na");
    let items = complete(source, Path::new("M.ply"), line, character);
    let name = items.iter().find(|item| item.label == "name").unwrap();
    assert_eq!(
        &source[name.replace.start as usize..name.replace.end as usize],
        "na"
    );
    assert_eq!(name.insert, "name");

    let pair = "\
.data Pair a b .frs a .snd b ;

.def get ( (Pair Int Str) -- (Pair Int Str) )
  1 >>
;";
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
.data Person .name Str .age Num ;
.alias Human = Person ;

.def get ( Human -- Human )
  1 >>
;";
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
.data Person .name Str .age Num ;

.def get ( Person -- Str )
  na
;";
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
.data Person .name Str .age Num ;

.def get ( Person -- Str )
  na>>
;";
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

    assert!(labels(".def bad ( Int -- Int )\n  1 >>\n;", "1 >>").is_empty());
    assert!(labels(
        ".data Person .name Str .age Num ;\n\n.def get ( Person -- Str )\n  name>> >>\n;",
        "name>> >>"
    )
    .is_empty());
    assert_eq!(
        labels(
            ".data Person .name Str .age Num ;\n\n.def get ( Person -- Str )\n  [ >> ] call\n;",
            "[ >>"
        ),
        vec!["age".to_string(), "name".to_string()]
    );
    assert!(labels(
        ".data Shape | Circle | Rect .w Num .h Num ;\n\n.def get ( Shape -- Num )\n  1 >>\n;",
        "1 >>"
    )
    .is_empty());
    assert!(labels(
        ".data Box a | Box a ;\n\n.def get ( a. (Box a) -- a )\n  1 >>\n;",
        "1 >>"
    )
    .is_empty());
    assert!(labels(
        ".data Person .name Str .age Num ;\n\n.def get ( Person -- Str )\n  >> ! age\n;",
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
        r#"{ "name": "@algosail/c", "ply": { "source": "src", "out": "dist", "language": 3 } }"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Data/Entry.ply"),
        "..data Entry .id Num .at Num ;\n..alias Clock = Entry ;\n",
    )
    .unwrap();
    let app = root.join("src/App.ply");
    fs::write(&app, "").unwrap();
    let imported = ".use \"Data/Entry\" Clock ;\n\n.def get ( Clock -- Clock )\n  1 >>\n;";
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

    // Narrowed multi-constructor fields inside a quotation under `call`.
    let narrowed_in_quote = concat!(
        ".data Shape | Circle | Rect .w Num .h Num ;\n",
        ".def area ( Shape -- Num )\n",
        "  Rect -> [ 1 >> ] call w>>,\n",
        "  Circle -> drop 0\n",
        ";\n",
    );
    assert_eq!(
        labels(narrowed_in_quote, "[ 1 >>"),
        vec!["h".to_string(), "w".to_string()]
    );
}

#[test]
fn suppresses_spurious_popups_and_completes_records_and_left_to_right_contexts() {
    let defs = "\
.data Person .name Str .age Num .city Str ;
.class Eq a .eq ( a a -- Bool ) ;
.def eqNum ( Num Num -- Bool ) drop drop true ;
";
    // 1. Silent after postfix punctuation.
    assert!(labels(".def f ( Num -- Num ) dup ;", ";").is_empty());
    assert!(labels(".def f ( Num -- Num ) dup ; ", "; ").is_empty());
    assert!(labels(".def f ( Num -- Num )", ")").is_empty());
    assert!(labels(".alias Age =", "=").is_empty());
    assert!(labels(".newtype Age =", "=").is_empty());
    assert!(labels(".def f ( Num -- Num ) .x : ;", ":").is_empty());
    assert!(labels(".def f ( Num -- Num ) 1, ;", ",").is_empty());

    // 2. Silent when typing `.` or `.name` in non-directive, non-record, non-impl positions.
    assert!(labels(".def f ( . )", ".").is_empty());
    assert!(labels(".def f ( a. )", ".").is_empty());
    assert!(labels(".data Person . ;", "Person .").is_empty());
    assert!(labels(".use \"Mod\" foo . ;", "foo .").is_empty());
    assert!(labels(".def f ( Num -- Num ) .myVar ;", ".myVar").is_empty());

    // 3. Record literal `{ expr .| } Person` suggests remaining fields with `.field` insert.
    let rec_ctor = format!("{defs}\n.def mk ( -- Person )\n  {{ \"Ada\" .name 42 . }} Person\n;\n");
    let (line, col) = at(&rec_ctor, "42 .");
    let items = complete(&rec_ctor, Path::new("M.ply"), line, col);
    assert!(
        items.iter().any(|i| i.label == "age" && i.insert == ".age"),
        "{items:?}"
    );
    assert!(
        items
            .iter()
            .any(|i| i.label == "city" && i.insert == ".city"),
        "{items:?}"
    );
    assert!(
        items.iter().all(|i| i.label != "name"),
        "already assigned: {items:?}"
    );

    // 4. Left-to-right `{ "Ada" .|` before `} Person` is typed falls back to signature type `Person`.
    let rec_ltr = format!("{defs}\n.def mk ( -- Person )\n  {{ \"Ada\" .name 42 .\n;\n");
    let (line, col) = at(&rec_ltr, "42 .");
    let ltr_items = complete(&rec_ltr, Path::new("M.ply"), line, col);
    assert!(
        ltr_items
            .iter()
            .any(|i| i.label == "age" && i.insert == ".age"),
        "{ltr_items:?}"
    );
    assert!(
        ltr_items.iter().all(|i| i.label != "name"),
        "{ltr_items:?}"
    );

    // 5. Record update `person { 42 .| } >>` suggests fields from top of stack; `} >>|` is silent.
    let rec_upd =
        format!("{defs}\n.def upd ( Person -- Person )\n  {{ \"Ada\" .name 42 . }} >>\n;\n");
    let (line, col) = at(&rec_upd, "42 .");
    let upd_items = complete(&rec_upd, Path::new("M.ply"), line, col);
    assert!(
        upd_items
            .iter()
            .any(|i| i.label == "age" && i.insert == ".age"),
        "{upd_items:?}"
    );
    assert!(
        upd_items.iter().all(|i| i.label != "name"),
        "{upd_items:?}"
    );

    let rec_gt = format!("{defs}\n.def upd ( Person -- Person )\n  {{ 42 .age }} >>\n;\n");
    assert!(
        labels(&rec_gt, "} >>").is_empty(),
        "multi-field record update `}} >>` must not trigger single-field setter completion"
    );

    // 6. Right after `}` with space (`{ "Ada" .name } |`) suggests matching constructor + `>>`.
    let rec_target = format!("{defs}\n.def mk ( -- Person )\n  {{ \"Ada\" .name }} \n;\n");
    let (line, col) = at(&rec_target, "} ");
    let targets = complete(&rec_target, Path::new("M.ply"), line, col);
    assert!(
        targets.iter().any(|i| i.label == "Person"),
        "{targets:?}"
    );
    assert!(targets.iter().any(|i| i.label == ">>"), "{targets:?}");

    // 7. Left-to-right `.impl Eq |` suggests types, not words.
    let inst_ltr = format!("{defs}\n.impl Eq ");
    let inst_types = labels(&inst_ltr, ".impl Eq ");
    assert!(
        inst_types.iter().any(|l| l == "Person"),
        "{inst_types:?}"
    );
    assert!(inst_types.iter().any(|l| l == "Num"), "{inst_types:?}");
    assert!(
        inst_types.iter().all(|l| l != "eqNum"),
        "{inst_types:?}"
    );
}

#[test]
fn narrows_import_paths_after_slash_without_resetting_filter() {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("plylang-import-slash-{nanos}"));
    let _cleanup = Cleanup(root.clone());
    fs::create_dir_all(root.join("src/Pages/Catalog")).unwrap();
    fs::create_dir_all(root.join("src/Pages/Card")).unwrap();
    fs::create_dir_all(root.join("src/Ui")).unwrap();
    fs::write(
        root.join("package.json"),
        r#"{ "ply": { "source": "src", "out": "dist", "language": 3 } }"#,
    )
    .unwrap();
    fs::write(root.join("src/Pages/Catalog/View.ply"), "").unwrap();
    fs::write(root.join("src/Pages/Catalog/Page.ply"), "").unwrap();
    fs::write(root.join("src/Pages/Card/View.ply"), "").unwrap();
    fs::write(root.join("src/Ui/Theme.ply"), "").unwrap();
    let from = root.join("src/App.ply");
    fs::write(&from, "").unwrap();

    // Auto-closed `.use "Pages/|"` narrows to `Pages/*`, strips `Pages/`, and anchors after `/`.
    let closed_src = ".use \"Pages/\" ;\n";
    let closed = complete(closed_src, &from, 0, 12);
    let closed_labels: Vec<&str> = closed.iter().map(|i| i.label.as_str()).collect();
    assert_eq!(closed_labels, vec!["Card/View", "Catalog/Page", "Catalog/View"]);
    for item in &closed {
        assert_eq!(item.insert, item.label);
        assert_eq!(item.replace.start, 12);
        assert_eq!(item.replace.end, 12);
    }

    // Unclosed `.use "Pages/Ca|` replaces only the tail after `/`.
    let unclosed_src = ".use \"Pages/Ca";
    let unclosed = complete(unclosed_src, &from, 0, 14);
    let view = unclosed
        .iter()
        .find(|i| i.label == "Catalog/View")
        .expect("Catalog/View");
    assert_eq!(view.insert, "Catalog/View");
    assert_eq!(view.replace.start, 12);
    assert_eq!(view.replace.end, 14);
    assert!(unclosed.iter().all(|i| i.label != "Ui/Theme"));

    // Second slash `.use "Pages/Catalog/|"` narrows to only `Pages/Catalog/*`.
    let nested_src = ".use \"Pages/Catalog/\" ;\n";
    let nested = complete(nested_src, &from, 0, 20);
    let nested_labels: Vec<&str> = nested.iter().map(|i| i.label.as_str()).collect();
    assert_eq!(nested_labels, vec!["Page", "View"]);
    assert_eq!(nested[0].replace.start, 20);
    assert_eq!(nested[0].replace.end, 20);

    // Case-insensitive prefix `.use "pages/|"` still matches and fixes casing on accept.
    let lower_src = ".use \"pages/\" ;\n";
    let lower = complete(lower_src, &from, 0, 12);
    let lower_view = lower
        .iter()
        .find(|i| i.label == "Catalog/View")
        .expect("case-insensitive Catalog/View");
    assert_eq!(lower_view.insert, "Pages/Catalog/View");
    assert_eq!(lower_view.replace.start, 6);
    assert_eq!(lower_view.replace.end, 12);
}

#[test]
fn completes_fields_through_transitive_alias_and_hides_opaque() {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("plylang-transitive-alias-fields-{nanos}"));
    let _cleanup = Cleanup(root.clone());
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("package.json"),
        r#"{ "ply": { "source": "src", "out": "dist", "language": 3 } }"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Context.ply"),
        "..data Context a .env Str .state a ;\n..opaque Secret .token Str ;\n",
    )
    .unwrap();
    fs::write(
        root.join("src/Session.ply"),
        ".use \"Context\" Context Secret ;\n..alias AppCtx = (Context Num) ;\n..alias AppSecret = Secret ;\n",
    )
    .unwrap();
    let page = root.join("src/Page.ply");
    let src = "\
.use \"Session\" AppCtx AppSecret ;

.def readCtx ( AppCtx -- AppCtx )
  \"prod\" >>
;

.def readSecret ( AppSecret -- AppSecret )
  \"x\" >>
;
";
    fs::write(&page, src).unwrap();

    // Public Context fields complete through AppCtx without importing Context.
    let (line, character) = at(src, "\"prod\" >>");
    let ctx_items = complete(src, &page, line, character);
    let ctx_labels: Vec<&str> = ctx_items.iter().map(|i| i.label.as_str()).collect();
    assert_eq!(ctx_labels, vec!["env", "state"]);
    let state = ctx_items.iter().find(|i| i.label == "state").unwrap();
    assert_eq!(state.detail, "Num");

    // Opaque Secret fields are NOT offered outside Context.ply.
    let (sline, schar) = at(src, "\"x\" >>");
    let secret_items = complete(src, &page, sline, schar);
    assert!(
        secret_items.is_empty(),
        "opaque fields must not complete outside declaring module: {:?}",
        secret_items.iter().map(|i| &i.label).collect::<Vec<_>>()
    );
}
