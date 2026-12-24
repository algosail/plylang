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
    let source = ".use \"Data/Ord\" Ord lte .lessEq ; ..data Maybe a | Just a | Nothing ; .newtype Sum a = a ; .alias Human = Person ; .foreign Hub a ; .foreign Gate ; ..def fromMaybe ( (Maybe a) a -- a ) Just _ -> drop Just>>, _ _ -> swap drop ; .test \"fromMaybe\" < 5 > 5 Just 0 fromMaybe ;";
    let module = parse(source, ParseMode::Source).unwrap_or_else(|e| panic!("{}", render(source, &e)));
    let exports = module.exports.list().expect("public list");
    assert!(exports.has("Maybe"));
    assert!(exports.has("Just"));
    assert!(exports.has("Nothing"));
    assert!(exports.has("fromMaybe"));
    let printed = module.to_string();
    assert!(printed.contains(".use \"Data/Ord\" Ord lte .lessEq ;"), "{printed}");
    assert!(printed.contains(".data Maybe a | Just a | Nothing ;"), "{printed}");
    assert!(printed.contains(".newtype Sum a = a ;"), "{printed}");
    assert!(printed.contains(".alias Human = Person ;"), "{printed}");
    assert!(printed.contains(".foreign Hub a ;"), "{printed}");
    assert!(printed.contains(".foreign Gate ;"), "{printed}");
    assert!(printed.contains(".def fromMaybe ( (Maybe a) a -- a )"), "{printed}");
    assert!(printed.contains(".test \"fromMaybe\" < 5 > 5 Just 0 fromMaybe ;"), "{printed}");
    // Round-trip
    assert_eq!(ok(&printed), printed);
}

#[test]
fn parses_named_constructor_fields_and_errors() {
    let text = ok("\
.data Person .name Str .age Num ;
.data Pair a b .fst a .snd b ;
.data Box a .value a ;
.data Tuple a b | Tuple a b ;
.newtype Meters | MkMeters Num ;
");
    assert!(text.contains(".data Person .name Str .age Num ;"), "{text}");
    assert!(text.contains(".data Pair a b .fst a .snd b ;"), "{text}");
    assert!(text.contains(".data Box a .value a ;"), "{text}");
    assert!(text.contains(".data Tuple a b | Tuple a b ;"), "{text}");
    assert!(text.contains(".newtype Meters | MkMeters Num ;"), "{text}");
    assert_eq!(
        err(".data Bad .x Num .x Num ;", ParseMode::Source),
        "duplicate field name"
    );
    assert_eq!(
        err(".newtype Bad a | A a | B a ;", ParseMode::Source),
        "expected ';'"
    );
    assert_eq!(
        err(".newtype Bad ;", ParseMode::Source),
        "expected '='"
    );
    assert_eq!(
        err(".foreign Bad a | Mk a ;", ParseMode::Source),
        "expected ';'"
    );
}

#[test]
fn parses_classes_and_instances_with_inline_quotes_and_newtype_forward() {
    let source = "\
'' Equality.
.class Eq a
  '' Two values match.
  .eq ( a a -- Bool )
;

.class Eq a => Ord a
  .lte ( a a -- Bool )
;

.foreign lte_num ( Num Num -- Bool ) ;

.impl Ord Num
  .lte lte_num
;

.impl Eq a => Eq (Maybe a)
  .eq [
    Just    Just    -> [ Just>> ] bia eq,
    Nothing Nothing -> drop2 true,
    _       _       -> drop2 false
  ]
;

.impl Ord a => Ord (Sum a) == ;
.impl Monad Maybe ;
.impl Alternative Maybe ;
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
        err(".impl Eq Age == .eq eqNum ;", ParseMode::Source),
        "newtype instance takes no methods"
    );
}

#[test]
fn parses_words_local_defs_local_types_vars_and_first_class_match() {
    let source = "\
.var counter ( Num ) 0 ;
.var opt ( Maybe Num ) Nothing ;
.val answer ( Num ) 42 ;
.run 1 Just .opt = ;
.run 10 .Mod/counter = ;
.def incA ( Num -- Num ) 1 add ;
.def incB ( Num -- Num ) 1 add ;
.def incC ( Num -- Num ) = 1 [ add ] cons ;
.def nop ( -- ) ;
.def intercalate ( (Array Num) Num -- Num )
  .sep :
  .data Store .empty Bool .value Num ;
  .def step ( Store Num -- Store ) .item : dup drop ;
  xs [ Just -> Just>>, Nothing -> drop 0 ] map
;
";
    let module = parse(source, ParseMode::Source).unwrap_or_else(|e| panic!("{}", render(source, &e)));
    assert!(module.has_top_level_code());
    assert!(module.items.iter().any(|i| matches!(i, Item::Def(d) if d.name == "incA" && !d.from_stack)));
    assert!(module.items.iter().any(|i| matches!(i, Item::Def(d) if d.name == "incB" && !d.from_stack)));
    assert!(module.items.iter().any(|i| matches!(i, Item::Def(d) if d.name == "nop" && d.has_body && d.body.is_empty())));
    // Stack-computed `incC` sits inside `Item::Exec` as `TermNode::LocalDef`.
    assert!(module.top_defs().iter().any(|d| d.name == "incC" && d.from_stack));
    assert_eq!(err(".val answer 42 ;", ParseMode::Source), "expected '('");
    assert_eq!(err(".var counter 0 ;", ParseMode::Source), "expected '('");
    assert_eq!(err("..val answer 42 ;", ParseMode::Source), "expected '('");
    assert_eq!(module.top_var_decls().len(), 3);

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
.language 3 ;

..data Maybe a | Just a | Nothing ;
.foreign Hub a ;
..def fromMaybe ( (Maybe a) a -- a ) ;
.foreign lte_num ( Num Num -- Bool ) ;
..var counter ( Num ) ;
..val pi ( Num ) ;
.impl Eq a => Eq (Sum a) == ;
";
    let module = parse(iface, ParseMode::Interface)
        .unwrap_or_else(|e| panic!("{}", e.render("Maybe.d.ply", iface)));
    assert_eq!(module.language, Some(3));
    assert_eq!(
        err(".language 4 ;\n", ParseMode::Interface),
        "language version 4 is newer than this compiler (3)"
    );
    assert_eq!(
        err(".language 3 ;\n.def f ( Int -- Int ) dup ;", ParseMode::Interface),
        "expected ';'"
    );
    assert_eq!(
        err(".language 3 ;\n.def f ( Int -- Int ) ;", ParseMode::Source),
        "language directive is only valid in an interface"
    );
    assert_eq!(err("", ParseMode::Interface), "expected language directive");
}

#[test]
fn parses_imports_exports_and_unpack() {
    let text = ok("\
.use \"Data/Bus\" Bus send .busSend ;
.use \"Data/Bus\" ;
.use \"Data/Bus\" .Bus ;
.use \"Data/Bus\" * ;
..use \"Data/Bus\" * ;
..use \"Data/Bus\" Bus send .busSend ;
..use \"Data/Bus\" ;
.def useUnpack ( (Sum Num) -- Num ) Sum>> Mod/Sum>> name>> >>age ;
");
    assert!(text.contains(".use \"Data/Bus\" Bus send .busSend ;"), "{text}");
    assert!(text.contains(".use \"Data/Bus\" ;"), "{text}");
    assert!(text.contains(".use \"Data/Bus\" .Bus ;"), "{text}");
    assert!(text.contains(".use \"Data/Bus\" * ;"), "{text}");
    assert!(text.contains("..use \"Data/Bus\" * ;"), "{text}");
    assert!(text.contains("..use \"Data/Bus\" Bus send .busSend ;"), "{text}");
    assert!(text.contains("..use \"Data/Bus\" ;"), "{text}");
    assert!(text.contains("Sum>> Mod/Sum>> name>> >>age"), "{text}");
    assert_eq!(
        err(".def f ( -- ) ; .def f ( -- ) ;", ParseMode::Source),
        "duplicate definition f"
    );
    assert_eq!(
        err("'' bad\n.use \"Data/Bus\" ;", ParseMode::Source),
        "doc comment must sit above a declaration"
    );
    assert_eq!(
        err(".use \"Data/Bus\" .bus ;", ParseMode::Source),
        "type constructor must start with an uppercase letter"
    );
}

#[test]
fn parses_pure_patterns_and_rejects_binders_or_spill() {
    let text = ok("\
.def f ( (Maybe (Maybe Num)) -- Num )
  ( Just ( Just 0 ) ) -> drop 1,
  ( Just ( Just _ ) ) -> Just>> Just>>,
  ( Just Nothing ) -> drop 2,
  Nothing -> drop 3
;
.def g ( (Array Num) -- Num )
  <> -> drop 0,
  < 0 _ > -> drop 1,
  ( Array Num ) -> drop 2
;
");
    assert!(text.contains("(Just (Just 0)) -> drop 1"), "{text}");
    assert!(text.contains("(Just (Just _)) -> Just>> Just>>"), "{text}");
    assert!(text.contains("<> -> drop 0"), "{text}");
    assert!(text.contains("< 0 _ > -> drop 1"), "{text}");
    assert!(text.contains("(Array Num) -> drop 2"), "{text}");
    assert_eq!(ok(&text), text);

    // Pattern binders and spill `..` are removed.
    assert_eq!(
        err(".def bad ( (Maybe Num) -- Num ) (Just x) -> x, Nothing -> drop 0 ;", ParseMode::Source),
        "expected pattern"
    );
    assert_eq!(
        err(".def bad ( (Maybe Num) -- Num ) (Just ..) ->, Nothing -> drop 0 ;", ParseMode::Source),
        "expected pattern"
    );
    assert_eq!(
        err(".def bad ( Num -- Num ) x -> x ;", ParseMode::Source),
        "expected term"
    );
}
