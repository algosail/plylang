use crate::ast::{Item, MethodImpl, TermNode};
use crate::diagnostic::Diagnostic;
use crate::paths::ParseMode;

use super::parse;

fn render(source: &str, error: &Diagnostic) -> String {
    error.render("test.ply", source)
}

fn ok(source: &str) -> String {
    let module =
        parse(source, ParseMode::Source).unwrap_or_else(|error| panic!("{}", render(source, &error)));
    module.to_string()
}

fn err(source: &str, mode: ParseMode) -> String {
    parse(source, mode).unwrap_err().message
}

#[test]
fn parses_whitespace_independent_module_on_one_line() {
    let source = "( Maybe, Just, Nothing, fromMaybe ) @ \"Data/Ord\" ( Ord, lte .lessEq ) ~ .Maybe ( a. Just a | Nothing ) ; .Sum ( a. Sum a ) == .Human ( Person ) - .Hub ( a. ) * .Gate () * .fromMaybe ( (Maybe a) a -- a ) [ Just _ -> drop Just>>, _ _ -> swap drop ] :: \"fromMaybe\" < 5 > [ 5 Just 0 fromMaybe ] ?";
    let printed = ok(source);
    assert!(printed.contains("( Maybe, Just, Nothing, fromMaybe ) @"), "{printed}");
    assert!(printed.contains("\"Data/Ord\" ( Ord, lte .lessEq ) ~"), "{printed}");
    assert!(printed.contains(".Maybe ( a. Just a | Nothing ) ;"), "{printed}");
    assert!(printed.contains(".Sum ( a. Sum a ) =="), "{printed}");
    assert!(printed.contains(".Human ( Person ) -"), "{printed}");
    assert!(printed.contains(".Hub ( a. ) *"), "{printed}");
    assert!(printed.contains(".Gate () *"), "{printed}");
    assert!(printed.contains(".fromMaybe ( (Maybe a) a -- a ) ["), "{printed}");
    assert!(printed.contains("\"fromMaybe\" < 5 > [ 5 Just 0 fromMaybe ] ?"), "{printed}");
    // Round-trip
    assert_eq!(ok(&printed), printed);
}

#[test]
fn parses_named_constructor_fields_and_errors() {
    let text = ok(".Person ( Person .name Str .age Num ) ;\n.Pair ( a b. Pair .fst a .snd b ) ;\n");
    assert!(text.contains(".Person ( Person .name Str .age Num ) ;"), "{text}");
    assert!(text.contains(".Pair ( a b. Pair .fst a .snd b ) ;"), "{text}");
    assert_eq!(
        err(".Pair ( a b. Pair a b ) ;", ParseMode::Source),
        "a constructor with several fields names each one"
    );
    assert_eq!(
        err(".Box ( a. Box .value a ) ;", ParseMode::Source),
        "a single field has no name"
    );
    assert_eq!(
        err(".Bad ( Bad .x Num .x Num ) ;", ParseMode::Source),
        "duplicate field name"
    );
    assert_eq!(
        err(".Bad ( a. A a | B a ) ==", ParseMode::Source),
        "newtype expects one constructor"
    );
    assert_eq!(
        err(".Bad ( Bad ) ==", ParseMode::Source),
        "newtype expects one field"
    );
    assert_eq!(
        err(".Bad ( a. Mk a ) *", ParseMode::Source),
        "foreign type has no constructors"
    );
}

#[test]
fn parses_classes_and_instances_with_inline_quotes_and_newtype_forward() {
    let source = "\
'' Equality.
.Eq ( a.
  '' Two values match.
  .eq ( a a -- Bool )
) &

.Ord ( a. Eq a =>
  .lte ( a a -- Bool )
) &

.lte_num ( Num Num -- Bool ) **

( Ord Num ) [ .lte lte_num ] #

( Eq a => Eq (Maybe a) ) [
  .eq [
    Just    Just    -> [ Just>> ] bia eq,
    Nothing Nothing -> drop2 true,
    _       _       -> drop2 false
  ]
] #

( Ord a => Ord (Sum a) ) == #
( Monad Maybe ) [] #
( Alternative Maybe ) #
";
    let module = parse(source, ParseMode::Source).unwrap_or_else(|e| panic!("{}", render(source, &e)));
    let Item::Class(eq) = &module.items[0] else {
        panic!("Eq class");
    };
    assert_eq!(eq.doc, "Equality.");
    assert_eq!(eq.methods[0].doc, "Two values match.");

    let Item::Instance(inline_inst) = &module.items[4] else {
        panic!("inline instance");
    };
    assert!(matches!(inline_inst.methods[0].body, MethodImpl::Quote(_)));

    let Item::Instance(nt_inst) = &module.items[5] else {
        panic!("newtype instance");
    };
    assert!(nt_inst.newtype);
    assert!(nt_inst.methods.is_empty());

    assert_eq!(
        err("( Eq Age ) == [ .eq eqNum ] #", ParseMode::Source),
        "newtype instance takes no methods"
    );
}

#[test]
fn parses_words_local_defs_local_types_vars_and_first_class_match() {
    let source = "\
0 .counter :
Nothing .opt ( Maybe Num ) :
1 Just .opt =
10 .Mod:counter =
[ 1 add ] .incA ( Num -- Num ) ::
.incB ( Num -- Num ) [ 1 add ] ::
1 [ add ] cons .incC ( Num -- Num ) ::
.nop ( -- ) [] ::
.intercalate ( (Array Num) Num -- Num ) [
  .sep :
  .Store ( Store .empty Bool .value Num ) ;
  .step ( Store Num -- Store ) [ .item : dup drop ] ::
  xs [ Just -> Just>>, Nothing -> drop 0 ] map
] ::
";
    let module = parse(source, ParseMode::Source).unwrap_or_else(|e| panic!("{}", render(source, &e)));
    assert!(module.has_top_level_code());
    assert!(module.items.iter().any(|i| matches!(i, Item::Def(d) if d.name == "incA" && !d.from_stack)));
    assert!(module.items.iter().any(|i| matches!(i, Item::Def(d) if d.name == "incB" && !d.from_stack)));
    assert!(module.items.iter().any(|i| matches!(i, Item::Def(d) if d.name == "nop" && d.has_body && d.body.is_empty())));
    // Stack-computed `incC` sits inside `Item::Exec` as `TermNode::LocalDef`.
    assert!(module.top_defs().iter().any(|d| d.name == "incC" && d.from_stack));
    assert_eq!(module.top_var_decls().len(), 2);

    // Check local declarations inside `intercalate`.
    let intercalate = module
        .items
        .iter()
        .find_map(|i| match i {
            Item::Def(d) if d.name == "intercalate" => Some(d),
            _ => None,
        })
        .unwrap();
    assert!(matches!(intercalate.body[0].node, TermNode::VarDecl { ref name, .. } if name == "sep"));
    assert!(matches!(intercalate.body[1].node, TermNode::LocalData(_)));
    assert!(matches!(intercalate.body[2].node, TermNode::LocalDef(_)));
    assert!(matches!(intercalate.body[4].node, TermNode::Match(_)));
}

#[test]
fn parses_interfaces_and_rejects_bodies_or_new_versions() {
    let iface = "\
language 2

( Maybe, Just, Nothing, fromMaybe, counter ) @

.Maybe ( a. Just a | Nothing ) ;
.Hub ( a. ) *
.fromMaybe ( (Maybe a) a -- a ) ::
.lte_num ( Num Num -- Bool ) **
.counter ( Num ) :
( Eq a => Eq (Sum a) ) == #
";
    let module = parse(iface, ParseMode::Interface)
        .unwrap_or_else(|e| panic!("{}", e.render("Maybe.d.ply", iface)));
    assert_eq!(module.language, Some(2));
    assert_eq!(
        err("language 3\n", ParseMode::Interface),
        "language version 3 is newer than this compiler (2)"
    );
    assert_eq!(
        err("language 2\n.f ( Int -- Int ) [ dup ] ::", ParseMode::Interface),
        "interface declaration has a body"
    );
    assert_eq!(
        err("language 2\n.f ( Int -- Int ) ::", ParseMode::Source),
        "language directive is only valid in an interface"
    );
    assert_eq!(err("", ParseMode::Interface), "expected language directive");
}

#[test]
fn parses_imports_exports_and_unpack() {
    let text = ok("\
() @
\"Data/Bus\" ( Bus, send .busSend ) ~
\"Data/Bus\" () ~
\"Data/Bus\" .Bus ~
\"Data/Bus\" ~
\"Data/Bus\" @
\"Data/Bus\" ( Bus, send .busSend ) @
\"Data/Bus\" () @
.use ( (Sum Num) -- Num ) [ Sum>> Mod:Sum>> name>> >>age ] ::
");
    assert!(text.contains("() @"), "{text}");
    assert!(text.contains("\"Data/Bus\" ( Bus, send .busSend ) ~"), "{text}");
    assert!(text.contains("\"Data/Bus\" () ~"), "{text}");
    assert!(text.contains("\"Data/Bus\" .Bus ~"), "{text}");
    assert!(text.contains("\"Data/Bus\" ~"), "{text}");
    assert!(text.contains("\"Data/Bus\" @"), "{text}");
    assert!(text.contains("\"Data/Bus\" ( Bus, send .busSend ) @"), "{text}");
    assert!(text.contains("\"Data/Bus\" () @"), "{text}");
    assert!(text.contains("Sum>> Mod:Sum>> name>> >>age"), "{text}");
    assert_eq!(
        err("() @ () @", ParseMode::Source),
        "duplicate definition @"
    );
    assert_eq!(
        err("'' bad\n() @", ParseMode::Source),
        "doc comment must sit above a declaration"
    );
    assert_eq!(
        err("\"Data/Bus\" .bus ~", ParseMode::Source),
        "module segment 'bus' must start with an uppercase letter"
    );
}

#[test]
fn parses_pure_patterns_and_rejects_binders_or_spill() {
    let text = ok("\
.f ( (Maybe (Maybe Num)) -- Num ) [
  ( Just ( Just 0 ) ) -> drop 1,
  ( Just ( Just _ ) ) -> Just>> Just>>,
  ( Just Nothing ) -> drop 2,
  Nothing -> drop 3
] ::
.g ( (Array Num) -- Num ) [
  <> -> drop 0,
  < 0 _ > -> drop 1,
  ( Array Num ) -> drop 2
] ::
");
    assert!(text.contains("(Just (Just 0)) -> drop 1"), "{text}");
    assert!(text.contains("(Just (Just _)) -> Just>> Just>>"), "{text}");
    assert!(text.contains("<> -> drop 0"), "{text}");
    assert!(text.contains("< 0 _ > -> drop 1"), "{text}");
    assert!(text.contains("(Array Num) -> drop 2"), "{text}");
    assert_eq!(ok(&text), text);

    // Pattern binders and spill `..` are removed.
    assert_eq!(
        err(".bad ( (Maybe Num) -- Num ) [ (Just x) -> x, Nothing -> drop 0 ] ::", ParseMode::Source),
        "expected pattern"
    );
    assert_eq!(
        err(".bad ( (Maybe Num) -- Num ) [ (Just ..) ->, Nothing -> drop 0 ] ::", ParseMode::Source),
        "expected pattern"
    );
    assert_eq!(
        err(".bad ( Num -- Num ) [ x -> x ] ::", ParseMode::Source),
        "expected term"
    );
}
