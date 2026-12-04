use super::parse;
use crate::diagnostic::Diagnostic;
use crate::paths::ParseMode;

fn ok(source: &str) -> String {
    parse(source, ParseMode::Source)
        .unwrap_or_else(|error| panic!("{}", render(source, &error)))
        .to_string()
}

fn err(source: &str, mode: ParseMode) -> String {
    parse(source, mode)
        .expect_err("expected a diagnostic")
        .message
}

fn render(source: &str, error: &Diagnostic) -> String {
    error.render("test.ply", source)
}

#[test]
fn parses_the_maybe_example() {
    let source = "\
; Maybe a = Nothing | Just a

: fromMaybe ( a (Maybe a) -- a )
  Nothing ->
  Just -> nip

: mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )
  Nothing q -> q drop Nothing
  (Just x) q -> x q call Just
";
    let module = parse(source, ParseMode::Source)
        .unwrap_or_else(|error| panic!("{}", error.render("Maybe.ply", source)));
    let text = module.to_string();
    assert!(text.contains(": fromMaybe ( a (Maybe a) -- a )"), "{text}");
    assert!(text.contains("Nothing ->\n  Just -> nip"), "{text}");
    assert!(
        text.contains(": mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )"),
        "{text}"
    );
    assert!(text.contains("Nothing q -> q drop Nothing"), "{text}");
    assert!(text.contains("(Just x) q -> x q call Just"), "{text}");
}

#[test]
fn parses_named_constructor_fields() {
    let text = ok("; Pair a b = Pair frs : a, snd : b\n");
    assert!(text.contains("Pair frs : a, snd : b"), "{text}");
    let wrapped = ok("; Entry = Entry\n  id : Num,\n  at : Num\n");
    assert!(wrapped.contains("Entry id : Num, at : Num"), "{wrapped}");
    assert_eq!(
        err("; Pair a b = Pair a b\n", ParseMode::Source),
        "a constructor with several fields names each one"
    );
    assert_eq!(
        err("; Box a = Box value : a\n", ParseMode::Source),
        "a single field has no name"
    );
    assert_eq!(
        err("; Option a = None | Some value : a\n", ParseMode::Source),
        "a single field has no name"
    );
}

#[test]
fn a_leading_bar_lines_up_constructors() {
    let flat = ok("; Response = Sent status : Num, headers : (StrMap Str), cookies : (Array Cookie), type : Str, body : Str | Redirect status : Num, location : Str, headers : (StrMap Str), cookies : (Array Cookie) | Failure status : Num, message : Str, headers : (StrMap Str), cookies : (Array Cookie)\n");
    let lined = ok("\
; Response =
  | Sent
      status : Num,
      headers : (StrMap Str),
      cookies : (Array Cookie),
      type : Str,
      body : Str
  | Redirect
      status : Num,
      location : Str,
      headers : (StrMap Str),
      cookies : (Array Cookie)
  | Failure
      status : Num,
      message : Str,
      headers : (StrMap Str),
      cookies : (Array Cookie)
");
    assert_eq!(lined, flat);
    assert_eq!(
        ok("; Maybe a = | Nothing | Just a\n"),
        ok("; Maybe a = Nothing | Just a\n")
    );
    assert_eq!(
        err("; Response = |\n", ParseMode::Source),
        "expected constructor"
    );
}

#[test]
fn brackets_are_arrays() {
    let array = ok(": arr ( -- (Array Num) )\n  < 1 2 3 >\n");
    assert!(array.contains("< 1 2 3 >"), "{array}");
    assert_eq!(ok(&array), array);
    let empty = ok(": none ( -- (Array Int) )\n  <>\n");
    assert!(empty.contains("<>"), "{empty}");
    assert_eq!(ok(&empty), empty);
    let program = ok(": one ( -- Num )\n  1\n\n: nums ( -- (Array Num) )\n  < 1 one dup >\n");
    assert!(program.contains("< 1 one dup >"), "{program}");
    assert_eq!(ok(&program), program);
    let read =
        ok("; Person = Person name : Str, age : Num\n: get ( Person -- Str )\n  name>>\n");
    assert!(read.contains("name>>"), "{read}");
    assert_eq!(
        err(": bad ( -- (Array Num) )\n  < 1 | 2 >\n", ParseMode::Source),
        "expected term"
    );
    assert_eq!(
        err(": bad ( -- Str )\n  { name: \"Ada\" }\n", ParseMode::Source),
        "unexpected character"
    );
    assert_eq!(
        err(
            "; Person = Person name : Str, name : Int\n",
            ParseMode::Source
        ),
        "duplicate field name"
    );
}

#[test]
fn the_declaration_dot_is_not_the_empty_tail() {
    let both = ok(": just ( a. . a -- . a )\n  drop\n");
    assert!(both.contains(": just ( a. . a -- . a )"), "{both}");
    let mono = ok(": only ( . Int -- . Int )\n  drop\n");
    assert!(mono.contains(": only ( . Int -- . Int )"), "{mono}");
}

#[test]
fn spaces_separate_slots_and_parentheses_apply() {
    let text = ok(": add ( Int Int -- Int )\n  iadd\n");
    assert!(text.contains(": add ( Int Int -- Int )"), "{text}");
    assert_eq!(ok(&text), text);
    let wrapped = ok(": add ( (Int) (Int) -- Int )\n  iadd\n");
    assert!(wrapped.contains(": add ( Int Int -- Int )"), "{wrapped}");
    let data = ok("; Pair = Mk frs : Int, snd : Int\n");
    assert!(data.contains("; Pair = Mk frs : Int, snd : Int"), "{data}");
    assert_eq!(ok(&data), data);
    let applied = ok(": just ( a. (Maybe a) Int -- a )\n  drop\n");
    assert!(applied.contains("(Maybe a) Int -- a"), "{applied}");
}

#[test]
fn two_stack_variables_stay_two_items() {
    let text = ok(": swap2 ( a b. ..s a b -- ..s b a )\n  swap\n");
    assert!(text.contains("a b. ..s a b -- ..s b a"), "{text}");
}

#[test]
fn a_name_inside_the_scheme_is_a_type() {
    let text = ok(": f ( Int -- Int dup )\n  iadd\n");
    assert!(text.contains(": f ( Int -- Int dup )\n"), "{text}");
    assert!(text.contains("iadd"), "{text}");
    let applied = ok(": f ( Int -- (Int dup) )\n  drop\n");
    assert!(applied.contains(": f ( Int -- (Int dup) )\n"), "{applied}");
}

#[test]
fn a_word_after_the_scheme_is_the_body() {
    let source = ": double ( Int -- Int ) dup iadd\n";
    let module =
        parse(source, ParseMode::Source).unwrap_or_else(|error| panic!("{}", error.message));
    let crate::ast::Item::Def(def) = &module.items[0] else {
        panic!("def");
    };
    assert!(def.clauses.is_empty());
    assert!(matches!(def.body[0].node, crate::ast::TermNode::Word(ref name) if name == "dup"));
    assert!(matches!(def.body[1].node, crate::ast::TermNode::Word(ref name) if name == "iadd"));
    let text = ok(source);
    assert!(
        text.contains(": double ( Int -- Int )\n  dup iadd"),
        "{text}"
    );
    assert_eq!(
        err(": fact ( Int -- Int ) 0n -> 1n\n", ParseMode::Source),
        "expected term"
    );
    assert_eq!(
        err("double : Int -- Int\n  dup iadd\n", ParseMode::Source),
        "expected declaration"
    );
    assert_eq!(
        err("def : double ( Int -- Int ) dup iadd\n", ParseMode::Source),
        "expected declaration"
    );
}

#[test]
fn comments_do_not_eat_the_stack_arrow() {
    let text = ok(". keep the signature\n: double ( Int -- Int )\n  dup\n");
    assert!(text.contains(": double ( Int -- Int )\n  dup"), "{text}");
    assert!(!text.contains("keep"), "{text}");
}

#[test]
fn a_doc_comment_sticks_to_the_next_declaration() {
    let text =
        ok(".. Copy the top.\n..\n.. Again.\n: double ( Int -- Int )\n  . note\n  dup\n");
    assert!(
        text.starts_with(".. Copy the top.\n..\n.. Again.\n: double"),
        "{text}"
    );
    assert!(!text.contains("note"), "{text}");
    let detached = ok(".. gone\n\n: double ( Int -- Int )\n  dup\n");
    assert!(!detached.contains("gone"), "{detached}");
    let before_import = ok(".. gone\n\n~ \"Data/Maybe\" Just\n\n: id ( Int -- Int )\n  dup\n");
    assert!(
        before_import.contains("~ \"Data/Maybe\" Just"),
        "{before_import}"
    );
    assert!(!before_import.contains("gone"), "{before_import}");
    assert_eq!(
        err(
            ".. before the import\n~ \"Data/Maybe\" Just\n",
            ParseMode::Source
        ),
        "doc comment must sit above a declaration"
    );
}

#[test]
fn a_doc_comment_after_an_instance_documents_the_next_word() {
    let text = ok("# Eq Int\n  eq = eqInt\n.. Next.\n: id ( Int -- Int )\n  dup\n");
    assert!(
        text.contains("# Eq Int\n  eq = eqInt\n.. Next.\n: id"),
        "{text}"
    );
    let spaced = ok("# Eq Int\n  eq = eqInt\n\n.. Next.\n: id ( Int -- Int )\n  dup\n");
    assert!(spaced.contains(".. Next.\n: id"), "{spaced}");
    let class = ok("& Eq a\n  eq ( a a -- Bool )\n.. Next.\n: id ( Int -- Int )\n  dup\n");
    assert!(
        class.contains("& Eq a\n  eq ( a a -- Bool )\n.. Next.\n: id"),
        "{class}"
    );
    let above = ok(".. Equality.\n& Eq a\n  eq ( a a -- Bool )\n");
    assert!(above.starts_with(".. Equality.\n& Eq a"), "{above}");
    let lost = ok(".. lost\n# Eq Int\n  eq = eqInt\n");
    assert!(!lost.contains("lost"), "{lost}");
    assert!(lost.starts_with("# Eq Int"), "{lost}");
}

#[test]
fn an_indented_doc_belongs_to_the_method() {
    let source = ".. Equality.\n& Eq a\n  .. Two values are the same.\n  ..\n  .. The top two.\n  eq ( a a -- Bool )\n  differ ( a a -- Bool )\n.. Next.\n: id ( Int -- Int )\n  dup\n";
    let module = parse(source, ParseMode::Source)
        .unwrap_or_else(|error| panic!("{}", render(source, &error)));
    let class = module
        .items
        .iter()
        .find_map(|item| match item {
            crate::ast::Item::Class(class) => Some(class),
            _ => None,
        })
        .expect("class");
    assert_eq!(class.doc, "Equality.");
    assert_eq!(
        class.methods[0].doc,
        "Two values are the same.\n\nThe top two."
    );
    assert_eq!(class.methods[1].doc, "");
    let word = module
        .items
        .iter()
        .find_map(|item| match item {
            crate::ast::Item::Def(def) => Some(def),
            _ => None,
        })
        .expect("word");
    assert_eq!(word.doc, "Next.");
    let printed = module.to_string();
    assert!(
        printed.contains(
            "  .. Two values are the same.\n  ..\n  .. The top two.\n  eq ( a a -- Bool )"
        ),
        "{printed}"
    );
    let again = parse(&printed, ParseMode::Source)
        .unwrap_or_else(|error| panic!("{}", render(&printed, &error)));
    let again_class = again
        .items
        .iter()
        .find_map(|item| match item {
            crate::ast::Item::Class(class) => Some(class),
            _ => None,
        })
        .expect("class");
    assert_eq!(again_class.methods[0].doc, class.methods[0].doc);
    assert_eq!(again_class.methods[1].doc, "");
    let iface = format!("language 1\n{class}");
    let interface = parse(&iface, ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Eq.d.ply", &iface)));
    let iface_class = interface
        .items
        .iter()
        .find_map(|item| match item {
            crate::ast::Item::Class(class) => Some(class),
            _ => None,
        })
        .expect("class");
    assert_eq!(iface_class.doc, "Equality.");
    assert_eq!(iface_class.methods[0].doc, class.methods[0].doc);
    assert_eq!(iface_class.methods[1].doc, "");
    let moved = ok("& Eq a\n  .. For the word.\n: id ( Int -- Int )\n  dup\n");
    assert!(moved.contains(".. For the word.\n: id"), "{moved}");
    assert!(!moved.contains("& Eq a\n  .. For the word."), "{moved}");
}

#[test]
fn interface_has_no_body() {
    let source =
        "language 1\n; Maybe a = Nothing | Just a\n\n: fromMaybe ( a. a (Maybe a) -- a )\n";
    let module = parse(source, ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Maybe.d.ply", source)));
    assert_eq!(module.language, Some(1));
    assert!(module.to_string().starts_with("language 1\n; Maybe a"));
    assert_eq!(
        err(source, ParseMode::Source),
        "language directive is only valid in an interface"
    );
}

#[test]
fn a_foreign_type_has_no_constructors() {
    let text = ok(".. A cell.\n; foreign Ref a\n");
    assert!(text.starts_with(".. A cell.\n; foreign Ref a"), "{text}");
    assert!(!text.contains('='), "{text}");
    assert_eq!(ok(&text), text);
    let bare = ok("; foreign Gate\n");
    assert_eq!(bare, "; foreign Gate");
    let next = ok("; foreign Hub a\n.. Next.\n: id ( (Hub a) -- (Hub a) )\n  dup\n");
    assert!(
        next.contains("; foreign Hub a\n.. Next.\n: id ( (Hub a) -- (Hub a) )"),
        "{next}"
    );
    let source = "language 1\n; foreign Hub a\n";
    let module = parse(source, ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Hub.d.ply", source)));
    assert!(
        module.to_string().contains("language 1\n; foreign Hub a"),
        "{}",
        module
    );
    assert_eq!(
        err("; foreign Hub a = Listeners\n", ParseMode::Source),
        "foreign type has no constructors"
    );
    assert_eq!(
        err("; foreign Age == Years Num\n", ParseMode::Source),
        "foreign type has no constructors"
    );
    assert_eq!(
        err("; foreign Hub a\n  Listeners\n", ParseMode::Source),
        "foreign type has no constructors"
    );
    assert_eq!(
        err("; Hub a =\n", ParseMode::Source),
        "expected constructor"
    );
}

#[test]
fn diagnostics_match_the_spec() {
    assert_eq!(
        err(": f ( Int -- Int )\n", ParseMode::Source),
        "missing body"
    );
    assert_eq!(
        err(
            "language 1\n: f ( Int -- Int )\n  dup\n",
            ParseMode::Interface
        ),
        "interface declaration has a body"
    );
    assert_eq!(
        err(
            ": f ( Int -- Int )\n  dup\n: f ( Int -- Int )\n  drop\n",
            ParseMode::Source
        ),
        "duplicate definition f"
    );
    assert_eq!(
        err("language 2\n", ParseMode::Interface),
        "language version 2 is newer than this compiler (1)"
    );
    assert!(parse("", ParseMode::Source).is_ok());
    assert_eq!(err("", ParseMode::Interface), "expected language directive");
}

#[test]
fn dip_keeps_the_tail_inside_parentheses() {
    let text = ok(": dip ( a. ..s (..s -- ..t) a -- ..t a )\n  dip\n");
    assert!(text.contains("a. ..s (..s -- ..t) a -- ..t a"), "{text}");
}

#[test]
fn parentheses_apply_type_variables() {
    let text = ok("& Functor f\n  map ( a b. (a -- b) (f a) -- (f b) )\n");
    assert!(
        text.contains("map ( a b. (a -- b) (f a) -- (f b) )"),
        "{text}"
    );
    assert!(!text.contains("map :"), "{text}");
    let bare = ok(": map ( a b. (a -- b) (f a) -- f b )\n  call\n");
    assert!(bare.contains("-- f b )"), "{bare}");
    assert!(!bare.contains("-- (f b)"), "{bare}");
}

#[test]
fn application_of_a_quotation_is_parenthesized() {
    let bare = ok(": f ( Maybe (a -- b) -- Int )\n  drop\n");
    assert!(bare.contains(": f ( Maybe (a -- b) -- Int )"), "{bare}");
    assert!(!bare.contains("(Maybe (a -- b))"), "{bare}");
    let one = ok(": f ( (Maybe (a -- b)) -- Int )\n  drop\n");
    assert!(one.contains(": f ( (Maybe (a -- b)) -- Int )"), "{one}");
}

#[test]
fn empty_parentheses_need_a_stack_arrow() {
    assert_eq!(
        err(": f ( () -- Int )\n  drop\n", ParseMode::Source),
        "expected '--'"
    );
    assert_eq!(
        err(": f ( (..s a) -- Int )\n  drop\n", ParseMode::Source),
        "expected '--'"
    );
}

#[test]
fn import_all_prints() {
    assert_eq!(
        err("~ \"Data/Either\" *\n", ParseMode::Source),
        "unexpected character"
    );
    assert_eq!(
        err("~ public \"Data/Scan\" (scan)\n", ParseMode::Source),
        "expected import path"
    );
    assert_eq!(
        err(
            "language 1\n~ public \"Data/Scan\" (scan)\n",
            ParseMode::Interface
        ),
        "expected import path"
    );
    let listed = ok("@ Maybe, Nothing, Just\n\n; Maybe a = Nothing | Just a\n");
    assert!(listed.contains("@ Maybe, Nothing, Just\n"), "{listed}");
    let after_import =
        ok("~ \"Data/Clock\" Time\n\n@ Time, soon\n\n: soon ( -- Unit )\n  unit\n");
    assert!(after_import.starts_with("@ Time, soon\n"), "{after_import}");
    assert!(
        after_import.contains("~ \"Data/Clock\" Time"),
        "{after_import}"
    );
    let after_word = ok(": soon ( -- Unit )\n  unit\n\n@ soon\n");
    assert!(after_word.starts_with("@ soon\n"), "{after_word}");
    assert!(after_word.contains(": soon ( -- Unit )"), "{after_word}");
    let between = ok("~ \"Data/Clock\" Time\n\n@ Time\n\n~ \"Data/Sink\" Sink\n");
    assert!(between.starts_with("@ Time\n"), "{between}");
    assert!(between.contains("~ \"Data/Clock\" Time"), "{between}");
    assert!(between.contains("~ \"Data/Sink\" Sink"), "{between}");
    let wrapped = ok("@\n  Stream, Behavior,\n  listen\n\n~ \"Data/Stream\" Stream\n");
    assert!(
        wrapped.contains("@ Stream, Behavior, listen\n"),
        "{wrapped}"
    );
    let empty = ok("@\n\n: main ( -- Unit )\n  unit\n");
    assert!(empty.contains("@\n"), "{empty}");
    assert!(!empty.contains("@ main"), "{empty}");
    assert_eq!(
        err("@ A\n@ B\n", ParseMode::Source),
        "duplicate definition @"
    );
    assert_eq!(
        err(
            ": soon ( -- Unit )\n  unit\n@ soon\n@ again\n",
            ParseMode::Source
        ),
        "duplicate definition @"
    );
    assert_eq!(
        err(".. The list.\n@ soon\n", ParseMode::Source),
        "doc comment must sit above a declaration"
    );
    assert_eq!(
        err("public (A)\n", ParseMode::Source),
        "expected declaration"
    );
    assert_eq!(
        err("language 1\npublic (A)\n", ParseMode::Interface),
        "expected declaration"
    );
    assert_eq!(
        err(
            ": print ( Str -- ! { console } )\n  drop\n",
            ParseMode::Source
        ),
        "unexpected character"
    );
}

#[test]
fn a_class_method_has_no_colon() {
    let text = ok("& Eq a\n  eq ( a a -- Bool )\n");
    assert!(text.contains("& Eq a\n  eq ( a a -- Bool )"), "{text}");
    assert!(!text.contains("eq :"), "{text}");
    assert_eq!(
        err("& Eq a\n  eq : a a -- Bool\n", ParseMode::Source),
        "expected '('"
    );
    let neutral = ok("& Neutral a\n  empty ( -- a )\n");
    assert!(neutral.contains("empty ( -- a )"), "{neutral}");
}

#[test]
fn a_colon_then_a_name_then_a_scheme_is_a_definition() {
    let text = ok(": id ( a -- a )\n  dup\n\n: foreign nzero ( Num -- Bool )\n");
    assert!(text.contains(": id ( a -- a )\n  dup"), "{text}");
    assert!(!text.contains("a."), "{text}");
    assert!(text.contains(": foreign nzero ( Num -- Bool )"), "{text}");
    assert_eq!(
        err("foreign : nzero ( Num -- Bool )\n", ParseMode::Source),
        "expected declaration"
    );
    assert_eq!(
        err(
            ": foreign private nzero ( Num -- Bool )\n",
            ParseMode::Source
        ),
        "expected '('"
    );
    assert_eq!(
        err(
            "language 1\n: private hidden ( Int -- Int )\n",
            ParseMode::Interface
        ),
        "expected '('"
    );
    assert_eq!(
        err(
            ": foreign foreign nzero ( Num -- Bool )\n",
            ParseMode::Source
        ),
        "expected definition name"
    );
    assert_eq!(
        err("def : foreign nzero ( Num -- Bool )\n", ParseMode::Source),
        "expected declaration"
    );
    let source = ": fact ( Int -- Int )\n  0n -> 1n\n  n -> n dup 1n isub fact imul\n: double ( Int -- Int ) dup iadd\n";
    let module =
        parse(source, ParseMode::Source).unwrap_or_else(|error| panic!("{}", error.message));
    assert_eq!(module.items.len(), 2, "{module}");
    let crate::ast::Item::Def(fact) = &module.items[0] else {
        panic!("fact");
    };
    assert!(fact.body.is_empty());
    assert_eq!(fact.clauses.len(), 2);
    let crate::ast::Item::Def(double) = &module.items[1] else {
        panic!("double");
    };
    assert!(double.clauses.is_empty());
    assert_eq!(double.body.len(), 2);
    let printed = ok(source);
    assert!(
        printed.contains(": fact ( Int -- Int )\n  0n -> 1n"),
        "{printed}"
    );
    assert!(
        printed.contains(": double ( Int -- Int )\n  dup iadd"),
        "{printed}"
    );
}

#[test]
fn equations_include_one_name() {
    let text = ok(": toString ( Bool -- Str )\n  true -> \"true\"\n  false -> \"false\"\n");
    assert!(text.contains("true -> \"true\""), "{text}");
    assert!(text.contains("false -> \"false\""), "{text}");
    let nested = ok(
        ": flatten ( a. (Maybe (Maybe a)) -- (Maybe a) )\n  Nothing -> Nothing\n  (Just Nothing) -> Nothing\n  (Just (Just x)) -> x Just\n",
    );
    assert!(nested.contains("(Just Nothing) -> Nothing"), "{nested}");
    assert!(nested.contains("(Just (Just x)) -> x Just"), "{nested}");
    let split = ok(": f ( (Maybe Int) -- Int )\n  (Just\n    x) -> x\n  Nothing -> 0n\n");
    assert!(split.contains("(Just x) -> x"), "{split}");
    let two = ok(
        ": a ( Bool -- Str )\n  true -> \"true\"\n  false -> \"false\"\n: b ( Int -- Int )\n  0n\n",
    );
    assert!(two.contains(": b ( Int -- Int )\n  0n"), "{two}");

    let source = ": id ( a. a -- a )\n  n -> n\n";
    let module =
        parse(source, ParseMode::Source).unwrap_or_else(|error| panic!("{}", error.message));
    let crate::ast::Item::Def(def) = &module.items[0] else {
        panic!("def");
    };
    assert!(def.body.is_empty());
    assert!(matches!(
        def.clauses[0].patterns.as_slice(),
        [crate::ast::Pattern::Bind(_, name)] if name == "n"
    ));
    assert!(
        matches!(def.clauses[0].body[0].node, crate::ast::TermNode::Word(ref name) if name == "n")
    );
    assert_eq!(
        err(": bad ( Int -- Int )\n  -> n\n", ParseMode::Source),
        "expected term"
    );
    assert_eq!(
        err(": bad ( Int -- Int )\n  [ -> n ]\n", ParseMode::Source),
        "expected term"
    );

    let quoted = ": rev ( a b. a b -- b a )\n  [ x y -> y x ] call\n";
    let module =
        parse(quoted, ParseMode::Source).unwrap_or_else(|error| panic!("{}", error.message));
    let crate::ast::Item::Def(def) = &module.items[0] else {
        panic!("def");
    };
    let crate::ast::TermNode::Quote(terms) = &def.body[0].node else {
        panic!("quote");
    };
    assert!(
        matches!(&terms[0].node, crate::ast::TermNode::Bind(names) if names == &["x".to_string(), "y".to_string()])
    );
    assert!(matches!(&terms[1].node, crate::ast::TermNode::Word(name) if name == "y"));
    assert!(matches!(&terms[2].node, crate::ast::TermNode::Word(name) if name == "x"));
    let printed = ok(": rev ( a b. a b -- b a )\n  [ x y -> y x ] call\n");
    assert!(printed.contains("[ x y -> y x ]"), "{printed}");
    assert_eq!(
        err(": bad ( Int -- Int )\n  [ x x -> x ]\n", ParseMode::Source),
        "duplicate definition x"
    );

    assert_eq!(
        err(
            ": bad ( Bool -- Str )\n  true -> \"true\"\n  drop\n",
            ParseMode::Source
        ),
        "expected '->'"
    );
    assert_eq!(
        err(
            ": bad ( Bool -- Str )\n  true -> \"true\"\n  >>age\n",
            ParseMode::Source
        ),
        "expected pattern"
    );
}

#[test]
fn an_array_pattern_has_a_fixed_length() {
    let text = ok(": isEmpty ( (Array a) -- Bool )\n  <> -> true\n  _ -> false\n");
    assert!(text.contains("<> -> true"), "{text}");
    let split = ok(": pick ( (Array Int) -- Int )\n  < 0n\n    a > -> a\n  _ -> 0n\n");
    assert!(split.contains("< 0n a > -> a"), "{split}");
    let nested = ok(
        ": inner ( (Array (Maybe Int)) -- Int )\n  < (Just x) > -> x\n  < < > > -> 0n\n  _ -> 0n\n",
    );
    assert!(nested.contains("< (Just x) > -> x"), "{nested}");
    assert!(nested.contains("< <> > -> 0n"), "{nested}");
    assert_eq!(
        err(
            ": bad ( (Array Int) -- Int )\n  < 0n | r > -> 0n\n",
            ParseMode::Source
        ),
        "expected pattern"
    );
    assert_eq!(
        err(": bad ( (Array Int) -- Int )\n  < 0n\n", ParseMode::Source),
        "unterminated array"
    );
}

#[test]
fn an_instance_prints_every_class_on_one_head() {
    let text = ok("# Comparable, Sortable (Box a)\n  eq = eqBox\n  compare = cmpBox\n");
    assert!(
        text.contains("# Comparable, Sortable (Box a)\n  eq = eqBox\n  compare = cmpBox"),
        "{text}"
    );
}

#[test]
fn a_superclass_and_a_constraint_comma_print() {
    let class = ok("& Comparable a => Sortable a\n  compare ( a a -- Ordering )\n");
    assert!(
        class.contains("& Comparable a => Sortable a\n  compare ( a a -- Ordering )"),
        "{class}"
    );
    let several = ok("& Comparable a, Show a => Sortable a\n  compare ( a a -- Bool )\n");
    assert!(
        several.contains("& Comparable a, Show a => Sortable a"),
        "{several}"
    );
    let comma = ok(": f ( Liftable m, Chainable m => a -- a )\n  dup\n");
    assert!(comma.contains("Liftable m => Chainable m =>"), "{comma}");
    let arrows = ok(": f ( Liftable m => Chainable m => a -- a )\n  dup\n");
    assert!(arrows.contains("Liftable m => Chainable m =>"), "{arrows}");
    let product = ok(": f ( Eq Person => Person -- Bool )\n  drop\n");
    assert!(product.contains("Eq Person => Person -- Bool"), "{product}");
    let both = ok(": f ( Eq Person, Ord a => a -- a )\n  dup\n");
    assert!(both.contains("Eq Person => Ord a =>"), "{both}");
    assert_eq!(
        err(
            "& Comparable => Sortable a\n  compare ( a a -- Bool )\n",
            ParseMode::Source
        ),
        "expected class argument"
    );
    assert_eq!(
        err(
            "& Sortable a <= Comparable a\n  compare ( a a -- Ordering )\n",
            ParseMode::Source
        ),
        "expected method name"
    );
    assert_eq!(
        err(": f ( Eq a, => a -- a )\n  dup\n", ParseMode::Source),
        "expected class name"
    );
}

#[test]
fn import_forms_print() {
    let selective = ok("~ \"Data/Bus\" Bus, bus, send : busSend, stream\n");
    assert!(
        selective.contains("~ \"Data/Bus\" Bus, bus, send : busSend, stream"),
        "{selective}"
    );
    let alias = ok("~ \"Data/Bus\" : Bus\n");
    assert!(alias.contains("~ \"Data/Bus\" : Bus"), "{alias}");
    let bare = ok("~ \"Data/Bus\"\n");
    assert_eq!(bare, "~ \"Data/Bus\"");
    let same = ok("~ \"Data/Bus\" send : send, send : other\n");
    assert!(same.contains("~ \"Data/Bus\" send, send : other"), "{same}");
    let wrapped = ok("~ \"Data/Bus\"\n  Bus,\n  send : busSend\n");
    assert!(
        wrapped.contains("~ \"Data/Bus\" Bus, send : busSend"),
        "{wrapped}"
    );
    let indented = ok("~ \"Data/Bus\"\n  : Bus\n");
    assert!(indented.contains("~ \"Data/Bus\" : Bus"), "{indented}");
    let qualified = ok(
        "~ \"Data/Bus\" : Bus\n\n: use ( (Bus:Maybe Int) -- Int )\n  (Bus:Just x) -> x\n  Bus:Nothing -> 0n\n",
    );
    assert!(qualified.contains("Bus:Maybe"), "{qualified}");
    assert!(qualified.contains("(Bus:Just x)"), "{qualified}");
    assert!(qualified.contains("Bus:Nothing"), "{qualified}");
    let word = ok("~ \"Data/Bus\"\n: idle ( -- Unit )\n  unit\n");
    assert!(word.contains("~ \"Data/Bus\"\n"), "{word}");
    assert!(word.contains(": idle ( -- Unit )"), "{word}");
    assert_eq!(
        err("~ \"Data/Bus\" (send)\n", ParseMode::Source),
        "expected imported name"
    );
    assert_eq!(
        err("~ \"Data/Bus\" : bus\n", ParseMode::Source),
        "module segment 'bus' must start with an uppercase letter"
    );
    assert_eq!(
        err("~ \"Data/Bus\" *\n", ParseMode::Source),
        "unexpected character"
    );
    assert_eq!(
        err("~ \"Data/Bus\" : Bus send\n", ParseMode::Source),
        "import is already complete"
    );
    assert_eq!(
        err("~ \"Data/Bus\" send, |\n", ParseMode::Source),
        "expected imported name"
    );
    assert_eq!(
        err("~ \"Data/Bus\" send, send\n", ParseMode::Source),
        "duplicate definition send"
    );
    assert_eq!(
        err("~ \"Data/Bus\" send : a, send : a\n", ParseMode::Source),
        "duplicate definition a"
    );
}

#[test]
fn parses_a_place() {
    let text = ok(".. The base.\n= base Num\n  10\n");
    assert!(text.contains(".. The base."), "{text}");
    assert!(text.contains("= base Num"), "{text}");
    assert!(text.contains("10"), "{text}");
    let same = ok("= nums (Array Num) < 1 2 >\n");
    assert!(same.contains("= nums (Array Num)"), "{same}");
    assert!(same.contains("< 1 2 >"), "{same}");
    let word = ok(": use ( Num -- Num )\n  =base [ base ] =>base\n");
    assert!(word.contains("=base"), "{word}");
    assert!(word.contains("=>base"), "{word}");
    let qualified = ok(": use ( Num -- )\n  =Alias:base =>Alias:base\n");
    assert!(qualified.contains("=Alias:base"), "{qualified}");
    assert!(qualified.contains("=>Alias:base"), "{qualified}");
    let class = ok("& Eq a => Ord a\n  compare ( a a -- Bool )\n");
    assert!(class.contains("Eq a => Ord a"), "{class}");
    let binding = ok("# Eq Int\n  eq = eqInt\n");
    assert!(binding.contains("eq = eqInt"), "{binding}");
    assert_eq!(err("= base Num\n", ParseMode::Source), "missing body");
    assert_eq!(err("=base\n", ParseMode::Source), "expected declaration");
    let interface = parse("language 1\n@ base\n\n= base Num\n", ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.message));
    let printed = interface.to_string();
    assert!(printed.contains("= base Num"), "{printed}");
    assert!(!printed.contains("10"), "{printed}");
    assert_eq!(
        err("language 1\n= base Num\n  10\n", ParseMode::Interface),
        "interface declaration has a body"
    );
    assert_eq!(
        err("language 1\n= base Num 10\n", ParseMode::Interface),
        "interface declaration has a body"
    );
}

#[test]
fn instance_context_and_constructor_unpack_parse_and_print() {
    let text = ok("# Number a => Semigroup, Monoid (Sum a)\n  concat = concatSum\n  empty = emptySum\n");
    assert!(
        text.contains("# Number a => Semigroup, Monoid (Sum a)\n  concat = concatSum\n  empty = emptySum"),
        "{text}"
    );
    let multi = ok("# Eq a, Show a => Printable (Pair a a)\n  print = printPair\n");
    assert!(
        multi.contains("# Eq a, Show a => Printable (Pair a a)\n  print = printPair"),
        "{multi}"
    );
    let iface = parse(
        "language 1\n# Number a => Semigroup, Monoid (Sum a)\n",
        ParseMode::Interface,
    )
    .unwrap_or_else(|error| panic!("{}", error.message));
    assert!(
        iface
            .to_string()
            .contains("# Number a => Semigroup, Monoid (Sum a)"),
        "{iface}"
    );

    let source = ": use ( a -- a )\n  Sum>> Pair>> Mod:Sum>> name>>\n";
    let module = parse(source, ParseMode::Source)
        .unwrap_or_else(|error| panic!("{}", error.message));
    let crate::ast::Item::Def(def) = &module.items[0] else {
        panic!("def");
    };
    assert!(matches!(&def.body[0].node, crate::ast::TermNode::Unpack(n) if n == "Sum"));
    assert!(matches!(&def.body[1].node, crate::ast::TermNode::Unpack(n) if n == "Pair"));
    assert!(matches!(&def.body[2].node, crate::ast::TermNode::Unpack(n) if n == "Mod:Sum"));
    assert!(matches!(&def.body[3].node, crate::ast::TermNode::Field(n) if n == "name"));
    let printed = ok(source);
    assert!(
        printed.contains("Sum>> Pair>> Mod:Sum>> name>>"),
        "{printed}"
    );
}

#[test]
fn newtype_instance_forwarding_parses_and_prints() {
    let text = ok("# Eq a => Eq (Sum a) ==\n# Eq, Ord Age ==\n.. Next.\n: id ( Int -- Int )\n  dup drop\n");
    assert!(text.contains("# Eq a => Eq (Sum a) ==\n"), "{text}");
    assert!(text.contains("# Eq, Ord Age ==\n"), "{text}");
    assert!(text.contains(".. Next.\n: id"), "{text}");

    let iface = parse(
        "language 1\n# Eq a => Eq (Sum a) ==\n",
        ParseMode::Interface,
    )
    .unwrap_or_else(|error| panic!("{}", error.message));
    assert!(iface.to_string().contains("# Eq a => Eq (Sum a) =="), "{iface}");

    assert_eq!(
        err("# Eq Age ==\n  eq = eqNum\n", ParseMode::Source),
        "newtype instance takes no methods"
    );
}
