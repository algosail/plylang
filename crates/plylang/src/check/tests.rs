use super::check;
use crate::parser::parse;
use crate::paths::ParseMode;

fn check_source(source: &str, mode: ParseMode) -> Result<(), String> {
    let module = parse(source, mode).map_err(|error| error.message)?;
    check(&module).map_err(|error| error.message)
}

fn ok(body: &str) {
    check_source(body, ParseMode::Source).unwrap_or_else(|error| panic!("{error}\n{body}"));
}

fn err(body: &str, message: &str) {
    let got = check_source(body, ParseMode::Source).expect_err(body);
    assert_eq!(got, message, "{body}");
}

fn err_code(body: &str, code: &str, message: &str) {
    let diag = parse(body, ParseMode::Source)
        .and_then(|module| check(&module))
        .expect_err(body);
    assert_eq!(diag.code, code, "{body}");
    assert_eq!(diag.message, message, "{body}");
}

const SERVICE_CHECKS: &str = "\
.foreign isNum ( b. b -- Bool ) ;
.foreign isInt ( b. b -- Bool ) ;
.foreign isStr ( b. b -- Bool ) ;
.foreign isBool ( b. b -- Bool ) ;
.foreign isUnit ( b. b -- Bool ) ;
.foreign isArray ( b. b -- Bool ) ;
.foreign everyArray ( a. (Array a) (a -- Bool) -- Bool ) ;
.impl Nullary Num .checkNullary isNum ;
.impl Nullary Int .checkNullary isInt ;
.impl Nullary Str .checkNullary isStr ;
.impl Nullary Bool .checkNullary isBool ;
.impl Nullary Unit .checkNullary isUnit ;
.impl Unary Array .checkUnary isArray .checkUnary_1 everyArray ;
";

fn checks(body: &str) -> String {
    format!("{SERVICE_CHECKS}{body}")
}

#[test]
fn checks_the_maybe_example() {
    let source = ".data Maybe a | Nothing | Just a ;\n\n.def fromMaybe ( a (Maybe a) -- a )\n  Nothing -> drop,\n  Just -> Just>> nip ;\n\n.def mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )\n  Nothing _ -> drop2 Nothing,\n  Just _ -> [ Just>> ] dip call Just ;\n";
    check_source(source, ParseMode::Source).unwrap_or_else(|error| panic!("{error}\n{source}"));
}

#[test]
fn named_fields_of_one_constructor() {
    ok(".data Pair a b .frs a .snd b ;\n\n.def frs ( a b. (Pair a b) -- a ) frs>> ;\n");
    ok(".data Entry .id Num .at Num ;\n\n.def get ( Entry -- Num ) at>> ;\n");
    ok(".data Entry .id Num .at Num ;\n\n.def set ( Entry Num -- Entry ) >>at ;\n");
    ok(".data Entry .id Num .at Num ;\n\n.def shift ( Entry -- Entry ) dup at>> over id>> drop >>at ;\n");
    ok(".data Entry .id Num .at Num ;\n\n.def taken ( Entry Bool -- Num ) [ at>> ] [ id>> ] if ;\n");
    err(
        ".data Shape | Circle Num | Rect .w Num .h Num ;\n\n.def width ( Shape -- Num ) w>> ;\n",
        "field w is not the same on every constructor",
    );
    err(
        ".data Effect a | Effect ( -- a ) ;\n\n.def act ( a. (Effect a) -- ( -- a ) ) act>> ;\n",
        "Effect has no field act",
    );
    err(
        ".data Entry .id Num .at Num ;\n\n.def city ( Entry -- Str ) city>> ;\n",
        "Entry has no field city",
    );
}

#[test]
fn builtins_match_dip_and_if() {
    ok(".def double ( Int -- Int ) dup drop ;");
    ok(".def swapped ( a b. a b -- b a ) swap ;");
    ok(".def nipped ( a b. a b -- b ) nip ;");
    ok(".def overed ( a b. a b -- a b a ) over ;");
    ok(".def wrap ( a. a -- (-- a) ) quote ;");
    ok(".def held ( a. a -- a ) [ ] dip ;");
    ok(".def held2 ( a b. a b -- a b ) [ ] dip ;");
    ok(".def chosen ( a. a a Bool -- a ) [ nip ] [ nip ] if ;");
    ok(".def either ( a. a a Bool -- a ) [ drop ] [ nip ] if ;");
    ok(".def from_just ( a. a (Maybe a) -- a )\n  Nothing -> drop,\n  Just -> Just>> nip ;\n\n.data Maybe a | Nothing | Just a ;");
    ok(".def fact ( Int -- Int ) fact ;");
    ok(".def even ( Int -- Bool ) odd ;\n\n.def odd ( Int -- Bool ) even ;");
    ok(".def flag ( -- Bool ) true ;");
    ok(".def label ( -- Str ) \"hi\" ;");
    ok(".def half ( (Num) (Num) -- Num ) drop ;");
    ok(".def unit_value ( -- Unit ) unit ;");
    ok(".def match_unit ( Unit -- Int ) unit -> drop 1n ;");
    ok(".def maybe_int ( (Maybe Int) -- Int )\n  Nothing -> drop 0n,\n  Just -> Just>> ;\n\n.data Maybe a | Nothing | Just a ;");
    ok(".foreign add ( (Int) (Int) -- Int ) ;\n\n.def use ( (Int) (Int) -- Int ) add ;");
    ok(".def ignore_quote ( a. a -- a ) [ drop ] drop ;");
    ok(".def run_dup ( a. a -- a a ) [ dup ] call ;");
    ok(".def run_drop ( a. a -- ) [ drop ] call ;");
}

#[test]
fn stack_words_follow_factor() {
    ok(".def r ( a b c. a b c -- b c a ) rot ;");
    ok(".def r ( a b c. a b c -- c a b ) unrot ;");
    ok(".def r ( a b. a b -- a a b ) dupd ;");
    ok(".def r ( a b c. a b c -- b a c ) swapd ;");
    ok(".def r ( a b c. a b c -- a b c a ) pick ;");
    ok(".def r ( a b. a b -- b a b ) tuck ;");
    ok(".def r ( a b. a b -- a b a b ) dup2 ;");
    ok(".def r ( a b. a b -- ) drop2 ;");
    ok(".def r ( a b c. a b c -- c ) nip2 ;");
    ok(".def r ( a b c d. a b c d -- c d a b ) swap2 ;");
    ok(".def r ( a b c d. a b c d -- a b c d a b ) over2 ;");
    ok(".def r ( a b. a b -- a b ) [ ] dip2 ;");
    ok(".def r ( a b c. a b c -- a b c ) [ ] dip3 ;");
    ok(".def r ( a. a (a -- b) -- b a ) keep ;");
    ok(".def r ( a b. a b (a b -- c) -- c a b ) keep2 ;");
    ok(".def r ( a. a (a -- b) (a -- c) -- b c ) bi ;");
    ok(".def r ( a. a (a -- b) (a -- c) (a -- d) -- b c d ) tri ;");
    ok(".def r ( a b. a b (a -- c) (b -- d) -- c d ) bis ;");
    ok(".def r ( a. a a (a -- b) -- b b ) bia ;");
    ok(".def r ( a. a (a -- b) -- ( -- b) ) cons ;");
    ok(".def test ( a (a -- Bool) -- a (a -- Bool) Bool ) dup2 call ;");
    ok(".def testLiteral ( a -- a (a -- Bool) Bool ) [ drop true ] dup2 call ;");

    ok(".def testCons ( a (a -- Bool) -- Bool ) cons call ;");
    ok(".def testConsCopy ( a (a -- Bool) -- ( -- Bool ) Bool ) cons dup call ;");
    ok(".def testConsTwice ( a (a -- Bool) -- Bool Bool ) cons dup call swap call ;");

    ok(".def r ( a b. b (a b -- c) -- (a -- c) ) cons ;");
    ok(".def r ( a. a -- ( -- a) ) [ ] cons ;");
    ok(".def r ( a. a -- ( -- a Num) ) [ 1 ] cons ;");
    err(
        ".def bad ( a. (a -- b) -- ( -- b) ) cons ;",
        "stack underflow",
    );
    ok(
        ".foreign nmul ( Num Num -- Num ) ;\n.foreign nadd ( Num Num -- Num ) ;\n\n.def both ( Num -- Num Num ) [ 2 nmul ] [ 3 nadd ] bi ;",
    );
    err(".def bad ( a. a -- a ) rot ;", "stack underflow");
    err(
        ".def bad ( Num -- Num ) [ dup ] [ drop ] bi ;",
        "occurs check failed",
    );
}

#[test]
fn a_second_check_repeats_the_first() {
    let bad = ".def bad ( Str -- Int ) dup drop ;";
    err(bad, "type mismatch: expected Int, found Str");
    err(bad, "type mismatch: expected Int, found Str");
    ok(".def double ( Int -- Int ) dup drop ;");
    ok(".def double ( Int -- Int ) dup drop ;");
}

#[test]
fn rejects_the_spec_errors() {
    err(".def bad ( ..s -- ..s ) drop ;", "stack underflow");
    err(".def bad ( ..s -- ..s ) [ dup ] call ;", "stack underflow");
    err(
        ".def bad ( Str -- Int ) dup drop ;",
        "type mismatch: expected Int, found Str",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( a. a (Maybe a) -- a ) Nothing -> drop ;",
        "non-exhaustive match: Just",
    );
    err(
        ".def bad ( ..s -- ..s ) [ [ dup ] call ] drop ;",
        "quotation arity is not known",
    );
    ok(".def run ( a b. a (a -- b) -- b ) [ call ] call ;");
    err(
        ".data Person .name Str .name Int ;\n",
        "duplicate field name",
    );
    err(
        ".def bad ( Int -- Int ) name>> ;",
        "type mismatch: expected a data type, found Int",
    );
    err(".def bad ( Int -- Int ) nope ;", "undefined word nope");
    err(
        ".def dup ( Int -- Int ) dup drop ;",
        "cannot redefine builtin dup",
    );
    err(".data Int | Int ;", "cannot redefine builtin Int");
    err(
        ".def bad ( Int -- Num ) dup drop ;",
        "type mismatch: expected Num, found Int",
    );
    err(
        ".def bad ( Num -- Int ) dup drop ;",
        "type mismatch: expected Int, found Num",
    );
    err(
        ".def bad ( Int -- Int ! {} ) dup drop ;",
        "unexpected character",
    );
    err(
        ".def bad ( a b. a -- b ) dup drop ;",
        "type mismatch: expected b, found a",
    );
    err(
        ".def bad ( (Int Int) -- Int ) drop ;",
        "type constructor Int expects 0 arguments",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( Maybe -- Maybe ) drop ;",
        "type constructor Maybe expects 1 argument",
    );
    err(
        ".def bad ( a b f. (a -- b) (f a) -- (f b) ) drop ;",
        "type mismatch: expected (f b), found (.._ a -- .._ b)",
    );
    err(".def bad ( Foo -- Foo ) drop ;", "undefined type Foo");
    ok(".def id ( a -- a ) dup drop ;");
    err(".data Box | Mk a ;", "type variable a is not quantified");
    err(".def bad ( a. a -- a a ) [ dup ] dip ;", "stack underflow");
    err(
        ".def bad ( Int -- Int ) Nothing -> ;",
        "type mismatch: expected a data type, found Int",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.data Either a b | Left a | Right b ;\n\n.def bad ( a. (Maybe a) -- a )\n  Left -> ,\n  Nothing -> ,\n  Just -> Just>> ;",
        "constructor Left is not a constructor of Maybe",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( a. (Maybe a) -- a )\n  Nothing -> ,\n  Nothing -> ,\n  Just -> Just>> ;",
        "redundant pattern",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( a. (Maybe a) -- a )\n  (Nothing _) -> ,\n  Just -> Just>> ;",
        "pattern Nothing expects 0 fields",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( a. (Maybe a) -- a )\n  Nothing -> ,\n  (Just _ _) -> Just>> ;",
        "pattern Just expects 1 field",
    );
}

#[test]
fn a_constructor_check_keeps_the_value() {
    ok("\
.data Response | Sent .status Num .headers Str .body Str | Redirect .status Num .headers Str .location Str | Failure .status Num .headers Str .message Str ;
.data Option a | None | Some a ;
.data Entry .id Num .at Num ;
.data Effect a | Effect ( -- a ) ;
.newtype Cancel = (Effect Unit) ;
.data Side | Left Str | Right Str ;

.def emptied ( Response -- Response )
  Sent -> \"\" >>body,
  Redirect -> ,
  Failure -> ;

.def bodyOf ( Response -- Str )
  Sent -> body>>,
  Redirect -> location>>,
  Failure -> message>> ;

.def headersOf ( Response -- Str )
  headers>> ;

.def setStatus ( Response Num -- Response )
  >>status ;

.def atOf ( (Option Entry) -- (Option Num) )
  None -> drop None,
  Some -> Some>> at>> Some ;

.def stop ( Cancel -- (Effect Unit) )
  Cancel -> Cancel>> ;

.def again ( Response -- Response )
  Sent -> Sent>> Sent,
  Redirect -> Redirect>> Redirect,
  Failure -> Failure>> Failure ;

.def named ( Response -- Str )
  Sent -> headers>>,
  Redirect -> location>>,
  Failure -> message>> ;

.def one ( a. a (Option a) -- a )
  _ Some -> Some>> nip,
  _ None -> drop ;

.def nested ( (Option Side) -- Str )
  (Some (Right _)) -> Some>> Right>>,
  (Some (Left _)) -> Some>> Left>>,
  None -> drop \"\" ;

.def kept ( Str Response -- Response )
  _ _ -> nip ;

.def copied ( Response -- Str Str )
  Sent -> dup body>> swap body>>,
  Redirect -> location>> dup,
  Failure -> message>> dup ;
");
    ok("\
.data Person .name Str .age Num ;

.def swapped ( Person -- Num Str )
  Person -> Person>> swap ;
");
    ok("\
.newtype Age = Num ;

.def kept ( Age -- Age )
  Age -> ;

.def years ( Age -- Num )
  Age -> Age>> ;
");
    err(
        ".data Page .id Num .paths Str ;\n\n.def bad ( Page -- Num ) (Page a) -> a ;\n",
        "expected pattern",
    );
    err(
        ".data Page .id Num .paths Str ;\n\n.def bad ( Page -- Page ) (Page) -> ;\n",
        "pattern Page needs a field name or ..",
    );
    err(
        ".data Option a | None | Some a ;\n\n.def bad ( a. (Option a) -- a ) (None _) -> None>> ;\n",
        "pattern None expects 0 fields",
    );
    err(
        &checks(".data Option a | None | Some a ;\n\n.def bad ( a. (Option a) -- a ) (Some (Array Num)) -> ;\n"),
        "non-exhaustive match: None, Some",
    );
    err(
        &checks(
            ".data Option a | None | Some a ;\n\n.def bad ( a. (Option a) -- a ) (Some Array) -> ;\n",
        ),
        "non-exhaustive match: None, Some",
    );
    err(
        ".data Response | Sent .status Num .body Str | Failure .code Num .message Str ;\n\n.def bad ( Response -- Str ) [ body>> ] call ;\n",
        "field body is not the same on every constructor",
    );
    err(
        ".data Response | Sent .status Num .body Str | Failure .code Num .message Str ;\n\n.def bad ( Response -- Str )\n  Sent -> [ body>> ] call,\n  Failure -> drop \"\" ;\n",
        "field body is not the same on every constructor",
    );
    err(
        ".data Response | Sent .status Num .body Str | Failure .code Num .body Num ;\n\n.def bad ( Response -- Str ) body>> ;\n",
        "field body is not the same on every constructor",
    );
}

#[test]
fn a_type_test_names_the_array() {
    ok(&checks(
        "\
.data Option a | None | Some a ;

.def normalizedItems ( (Option a) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  (Some (Array Str)) -> drop < 0 >,
  _ -> drop < > ;

.def strings ( (Option a) -- (Array Str) )
  (Some (Array Str)) -> Some>>,
  _ -> drop < > ;

.def amount ( (Option a) -- Num )
  (Some (Num)) -> Some>>,
  _ -> drop 0 ;

.def code ( (Option a) -- Int )
  (Some (Int)) -> Some>>,
  _ -> drop 0n ;

.def anyArray ( (Option a) -- Bool )
  (Some (Array _)) -> drop true,
  _ -> drop false ;

.def take ( (Option (Array Num)) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  None -> drop < > ;

.def both ( (Option a) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  (Some (Array _)) -> drop < >,
  _ -> drop < > ;
",
    ));
    ok(&checks(
        "\
.data Option a | None | Some a ;
.data Pair a b .frs a .snd b ;
.alias Time = Num ;

.def saved ( (Option (Pair Num Str)) -- (Option (Pair Num Str)) )
  (Some (Pair Num Str)) -> ,
  None -> drop None ;

.def time ( (Option a) -- Num )
  (Some (Time)) -> Some>>,
  _ -> drop 0 ;
",
    ));
    ok(&checks(
        "\
.data Option a | None | Some a ;
.data Person .who (Option Str) .age Num ;

.def years ( Person -- Num )
  (Person (Some _) (Num)) -> age>>,
  (Person None _) -> drop 0 ;

.def nested ( Person -- Str )
  (Person (Some _) _) -> Person>> drop Some>>,
  (Person None _) -> drop \"\" ;
",
    ));
    err(
        &checks(".data Option a | None | Some a ;\n\n.def bad ( (Option a) -- (Array Num) ) (Some (Array Num)) -> Some>> ;\n"),
        "non-exhaustive match: None, Some",
    );
    err(
        &checks(".data Option a | None | Some a ;\n\n.def bad ( (Option (Array Str)) -- (Array Num) )\n  (Some (Array Num)) -> Some>>,\n  None -> drop < > ;\n"),
        "type mismatch: expected Str, found Num",
    );
    err(
        ".data Option a | None | Some a ;\n\n.def bad ( (Option a) -- (Option Num) )\n  (Some (Option Num)) -> Some>>,\n  _ -> drop None ;\n",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".foreign StrMap a ;\n.data Option a | None | Some a ;\n\n.def bad ( (Option a) -- Num )\n  (Some (StrMap Num)) -> drop 0,\n  _ -> drop 0 ;\n",
        "no instance for Unary StrMap",
    );
    ok(&checks(
        ".data Option a | None | Some a ;\n\n.def seen ( (Option a) -- Num )\n  (Some (Unit)) -> drop 0,\n  _ -> drop 1 ;\n",
    ));
    err(
        ".data Option a | None | Some a ;\n\n.def bad ( (Option a) -- Num )\n  (Some (Array)) -> drop 0,\n  _ -> drop 0 ;\n",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".data Option a | None | Some a ;\n.data Side | Left Str | Right Str ;\n\n.def bad ( (Option Side) -- Str )\n  (Some (Right _) _) -> Some>> Right>> ;\n",
        "pattern Some expects 1 field",
    );
    err(
        &checks(".data Option a | None | Some a ;\n\n.def bad ( (Option (Array Num)) -- (Array Num) )\n  (Some (Array Num)) -> Some>>,\n  (Some (Array Num)) -> Some>>,\n  None -> drop < > ;\n"),
        "redundant pattern",
    );
}

#[test]
fn a_type_test_spills_the_value() {
    ok(&checks(
        "\
.data Option a | None | Some a ;
.data Pair a b .frs a .snd b ;
.newtype Age = Num ;

.def amount ( (Option a) -- Num )
  (Some (Num)) -> Some>>,
  _ -> drop 0 ;

.def items ( (Option a) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  _ -> drop < > ;

.def halves ( a b. (Pair a b) -- Num Str )
  (Pair (Num) (Str)) -> Pair>>,
  _ -> drop 0 \"\" ;

.def take ( (Option Num) -- Num )
  (Some (Num)) -> Some>>,
  None -> drop 0 ;

.def years ( Age -- Num )
  (Age (Num)) -> Age>> ;

.def checked ( (Option a) -- Num )
  (Some (Num)) -> drop 1,
  _ -> drop 0 ;

.def plain ( a. a (Option a) -- a )
  _ Some -> Some>> nip,
  _ None -> drop ;
",
    ));
    err(
        &checks(
            ".data Option a | None | Some a ;\n\n.def bad ( (Option a) -- Num ) (Some (Num)) -> Some>> ;\n",
        ),
        "non-exhaustive match: None, Some",
    );
    err(
        ".data Pair a b .frs a .snd b ;\n\n.def bad ( a b. (Pair a b) -- Num ) (Pair (Num) ..) -> drop 0 ;\n",
        "expected pattern",
    );
    err(
        ".data Option a | None | Some a ;\n.data Side | Left Str | Right Str ;\n\n.def bad ( (Option Side) -- Str ) (Some (Right _) ..) -> Some>> Right>> ;\n",
        "expected pattern",
    );
    err(
        ".data Pair a b .frs a .snd b ;\n\n.def bad ( a b. (Pair a b) -- a ) (Pair x ..) -> x ;\n",
        "expected pattern",
    );
    err(
        ".data Option a | None | Some a ;\n\n.def bad ( (Option a) -- Num )\n  (Some (Num) n ..) -> n,\n  _ -> drop 0 ;\n",
        "expected pattern",
    );
    err(
        ".data Option a | None | Some a ;\n\n.def bad ( (Option a) -- Num )\n  (Some (Num) .. ..) -> ,\n  _ -> drop 0 ;\n",
        "expected pattern",
    );
}

#[test]
fn a_shape_specializes_only_its_arm() {
    ok(&checks(
        "\
.def held ( a. a -- a )
  Num -> ,
  _ -> ;

.def fromNum ( -- Num )
  1 held ;

.def fromStr ( -- Str )
  \"hi\" held ;

.foreign nadd ( Num Num -- Num ) ;

.def sum ( a. a a -- a )
  _ Num -> nadd,
  _ _ -> drop ;

.def two ( -- Num )
  1 2 sum ;

.def text ( -- Str )
  \"a\" \"b\" sum ;
",
    ));
    ok(&checks(
        "\
.data Option a | None | Some a ;

.def chosen ( a. a (Option a) -- a )
  _ (Some (Num)) -> Some>> nip,
  _ Some -> Some>> nip,
  _ None -> drop ;

.def fromNum ( -- Num )
  0 1 Some chosen ;

.def fromStr ( -- Str )
  \"z\" \"hi\" Some chosen ;
",
    ));
    err(
        &checks(".data Option a | None | Some a ;\n\n.def bad ( a. a (Option a) -- a )\n  _ (Some (Num)) -> Some>> nip,\n  _ Some -> Some>> nip,\n  _ None -> drop drop 0 ;\n"),
        "type mismatch: expected a, found Num",
    );
    ok(&checks(
        "\
.class Foldable f .fold ( (f a) b (b a -- b) -- b ) ;

.foreign foldArray ( (Array a) b (b a -- b) -- b ) ;
.foreign size_array ( (Array a) -- Num ) ;

.impl Foldable Array .fold foldArray ;

.def size ( Foldable f => (f a) -- Num )
  Array -> size_array,
  _ -> 0 [ drop ] fold ;

.def counted ( (Array Num) -- Num )
  size ;

.def take ( f a. (f a) -- (Array Num) )
  (Array Num) -> ,
  _ -> drop < > ;
",
    ));
    err(
        &checks(".class Foldable f .fold ( (f a) b (b a -- b) -- b ) ;\n\n.foreign foldArray ( (Array a) b (b a -- b) -- b ) ;\n\n.impl Foldable Array .fold foldArray ;\n\n.def bad ( Foldable f => (f a) -- Num )\n  Array -> drop 0,\n  _ -> fold ;\n"),
        "type mismatch: expected (.._ _ _ -- .._ _), found (f a)",
    );
    err(
        &checks(".data Option a | None | Some a ;\n\n.def bad ( a. (Option a) -- a )\n  Array -> ,\n  _ -> ;\n"),
        "type mismatch: expected (Option a), found (Array _)",
    );
    err(
        ".foreign StrMap a ;\n\n.def bad ( a. (StrMap a) -- a )\n  StrMap -> ,\n  _ -> ;\n",
        "no instance for Unary StrMap",
    );
    ok(&checks(
        "\
.def id ( Num -- Num )
  1 -> drop 1,
  Num -> ;

.def flag ( Bool -- Bool )
  Bool -> ;

.def nothing ( Unit -- Unit )
  Unit -> ;

.def same ( (Array a) -- (Array a) )
  Array -> ;
",
    ));
    err(
        &checks(".def bad ( a. a -- a ) Num -> ;\n"),
        "non-exhaustive match: _",
    );
    err(
        &checks(".def bad ( Num -- Num ) Num -> , _ -> drop 0 ;\n"),
        "redundant pattern",
    );
    err(
        &checks(".foreign size_array ( (Array a) -- Num ) ;\n\n.def bad ( a. a -- Num )\n  (Array x) -> x,\n  _ -> drop 0 ;\n"),
        "expected pattern",
    );
    ok(&checks(
        "\
.foreign size_array ( (Array a) -- Num ) ;

.def size ( a. a -- Num )
  (Array _) -> size_array,
  _ -> drop 0 ;
",
    ));
    err(
        &checks(".def bad ( a. a -- a ) Num -> , Num -> , _ -> ;\n"),
        "redundant pattern",
    );
    ok(&checks(
        "\
.def kind ( a. a -- Num )
  Num -> drop 1,
  Str -> drop 2,
  _ -> drop 0 ;
",
    ));
    err(
        ".def bad ( a. a -- Bool ) checkNullary ;\n",
        "ambiguous constraint Nullary _",
    );
    err(
        ".foreign Buffer ;\n\n.def bad ( a. a -- a ) Buffer -> , _ -> ;\n",
        "no instance for Nullary Buffer",
    );
    err(
        ".foreign Hub a ;\n.data Option a | None | Some a ;\n\n.def bad ( a. (Option a) -- Num )\n  (Some (Hub Num)) -> drop 0,\n  _ -> drop 0 ;\n",
        "no instance for Unary Hub",
    );
    err(
        ".foreign Map k a ;\n.data Option a | None | Some a ;\n\n.def bad ( a. (Option a) -- Num )\n  (Some (Map Str)) -> drop 0,\n  _ -> drop 0 ;\n",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".foreign Map k a ;\n.data Option a | None | Some a ;\n\n.def bad ( a. (Option a) -- Num )\n  (Some (Map Str Num)) -> drop 0,\n  _ -> drop 0 ;\n",
        "no instance for Binary Map",
    );
    ok(&checks(
        "\
.foreign Buffer ;
.foreign isBuffer ( b. b -- Bool ) ;
.foreign sizeBuffer ( Buffer -- Num ) ;
.impl Nullary Buffer .checkNullary isBuffer ;

.def bytes ( b. b -- Num )
  Buffer -> sizeBuffer,
  Array -> drop 0,
  Num -> ,
  _ -> drop 0 ;

.def held ( a. a -- a )
  Num -> ,
  _ -> ;

.foreign Map k a ;
.foreign isMap ( b. b -- Bool ) ;
.foreign keyMap ( k a. (Map k a) (k -- Bool) -- Bool ) ;
.foreign valMap ( k a. (Map k a) (a -- Bool) -- Bool ) ;
.impl Binary Map .checkBinary isMap .checkBinary_1 keyMap .checkBinary_2 valMap ;

.def picked ( f a. (f a) -- Num )
  (Map Str Num) -> drop 1,
  Map -> drop 2,
  _ -> drop 0 ;

.def values ( a. (Map Str a) -- Num )
  (Map _ Num) -> drop 1,
  _ -> drop 0 ;
",
    ));
}

#[test]
fn fields_read_a_product() {
    ok(".data Person .name Str .age Num ;\n.alias Human = Person ;\n\n.def older ( Human -- Human ) 37 >>age ;\n");
    ok(".data Pair a b .frs a .snd b ;\n\n.def frs ( (Pair Int Str) -- Int ) frs>> ;\n");
    err(
        ".def bad ( a. a -- Str ) name>> ;",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".alias Time = Num ;\n\n.def bad ( Time -- Str ) name>> ;",
        "type mismatch: expected a data type, found Num",
    );
    err(
        ".def bad ( Int -- Int ) 1 >>age ;",
        "type mismatch: expected a data type, found Int",
    );
    err(
        ".def bad ( -- Str ) { name: \"Ada\" } ;",
        "expected term",
    );
    err(".def bad ( Int -- Int ) +city ;", "unexpected character");
    err(
        ".data Person .name Str .age Num ;\n\n.def bad ( Person -- Str ) age>> ;",
        "type mismatch: expected Str, found Num",
    );
}

#[test]
fn checks_classes() {
    ok(".class Show a .show ( a -- Str ) ;\n");
    ok(".class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n\n.def use ( Int Int -- Bool ) eq ;\n\n.def same ( a. Eq a => a a -- Bool ) eq ;\n\n.def useSame ( Int Int -- Bool ) same ;\n\n.def eqBool ( Bool Bool -- Bool ) drop drop true ;\n\n.impl Eq Bool .eq eqBool ;\n");
    ok(".data Maybe a | Nothing | Just a ;\n\n.class Functor f .map ( a b. (f a) (a -- b) -- (f b) ) ;\n\n.def mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )\n  Nothing _ -> drop2 Nothing,\n  Just _ -> [ Just>> ] dip call Just ;\n\n.impl Functor Maybe .map mapMaybe ;\n\n.def use ( (Maybe Int) -- (Maybe Int) ) [ dup drop ] map ;\n");
    ok(".def idf ( f a. (f a) -- (f a) ) dup drop ;");
    err(".impl Show Int .show showInt ;", "undefined class Show");
    err(
        ".def bad ( a. Show a => a -- a ) dup drop ;",
        "undefined class Show",
    );
    err(
        ".class Eq .eq ( Int -- Int ) ;\n",
        "class Eq expects a parameter",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) .differ ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n",
        "Eq Int is missing method differ",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) .differ ( a a -- Bool ) ;\n\n.impl Eq Int ;\n",
        "Eq Int is missing methods eq, differ",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.class Show a .show ( a -- Str ) ;\n\n.impl Eq, Show Int ;\n",
        "Eq Int is missing method eq",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.def bad ( Int -- Int ) dup drop ;\n\n.impl Eq Int .eq bad ;\n",
        "Eq Int method eq: type mismatch: expected Bool, found Int",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.impl Eq Int .eq missing ;\n",
        "Eq Int method eq: undefined word missing",
    );
    ok(".class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n");
    ok(".class Eq a .eq ( a a -- Bool ) ;\n\n.foreign eqInt ( Int Int -- Bool ) ;\n\n.impl Eq Int .eq eqInt ;\n");
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.def use ( Str Str -- Bool ) eq ;\n",
        "no instance for Eq Str",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n\n.impl Eq Int .eq eqInt ;\n",
        "incoherent instance Eq Int",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.data Maybe a | Nothing | Just a ;\n\n.def eqMaybe ( a. (Maybe a) (Maybe a) -- Bool ) drop drop true ;\n\n.impl Eq (Maybe a) .eq eqMaybe ;\n\n.impl Eq (Maybe Int) .eq eqMaybe ;\n",
        "incoherent instance Eq (Maybe Int)",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.data Maybe a | Nothing | Just a ;\n\n.def eqMaybe ( a. Eq (Maybe a) => (Maybe a) (Maybe a) -- Bool ) drop drop true ;\n\n.impl Eq (Maybe a) .eq eqMaybe ;\n\n.def use ( (Maybe Int) (Maybe Int) -- Bool ) eq ;\n",
        "cyclic instance: Eq (Maybe Int)",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.def eqWeird ( b. Eq b => Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqWeird ;\n",
        "Eq Int method eq: ambiguous constraint Eq _",
    );
    err(
        ".class Neutral a .empty ( -- a ) ;\n\n.def emptyString ( -- Str ) \"\" ;\n\n.impl Neutral Str .empty emptyString ;\n\n.def bad ( -- Int ) empty drop 1n ;\n",
        "ambiguous constraint Neutral _",
    );
}

#[test]
fn bang_is_not_syntax() {
    err(
        ".def bad ( Int -- Int ! {} ) dup drop ;",
        "unexpected character",
    );
    err(
        ".foreign print ( Str -- ! { console } ) ;\n",
        "unexpected character",
    );
}

#[test]
fn different_branch_effects_fail_the_occurs_check() {
    err(
        ".def bad ( a. a Bool -- a ) [ drop ] [ dup ] if ;",
        "occurs check failed",
    );
}

#[test]
fn interface_checks_signatures_only() {
    check_source(".language 3 ;\n.def id ( a. a -- a ) ;\n", ParseMode::Interface).unwrap();
    check_source(
        ".language 3 ;\n.foreign read ( -- Str ) ;\n",
        ParseMode::Interface,
    )
    .unwrap();
    check_source(".language 3 ;\n.var x ( Num ) ;\n", ParseMode::Interface).unwrap();
    check_source(".language 3 ;\n.val y ( Num ) ;\n", ParseMode::Interface).unwrap();
    check_source(
        ".language 3 ;\n.def hidden ( Int -- Int ) dup drop ;\n",
        ParseMode::Interface,
    )
    .unwrap_err();
}

#[test]
fn occurs_check_rejects_a_tail_inside_itself() {
    let mut checker = super::Checker::new();
    let tail = checker.stack_var();
    let ty = checker.ty_var();
    let bigger = checker.stack_cons(tail, ty);
    let message = checker.unify_stack(tail, bigger).unwrap_err();
    assert_eq!(message.message(), "occurs check failed");
}

#[test]
fn a_wild_slot_leaves_the_value() {
    ok(&checks(".def kept ( a. a -- a ) Num -> , _ -> ;\n.def fromNum ( -- Num ) 1 kept ;\n.def fromStr ( -- Str ) \"hi\" kept ;\n"));
    ok(".data Option a | None | Some a ;\n.def peek ( a. (Option a) -- Num ) (Some _) -> drop 0, None -> drop 1 ;\n");
    err(
        ".def bad ( a. a -- Num ) _ -> 0 ;\n",
        "type mismatch: expected .._, found a",
    );
}

#[test]
fn a_deep_acyclic_type_is_not_an_occurs_check() {
    let mut ty = "Int".to_string();
    for _ in 0..65 {
        ty = format!("(Maybe {ty})");
    }
    ok(&format!(
        ".data Maybe a | Nothing | Just a ;\n\n.def gone ( {ty} -- ) drop ;\n"
    ));
}

#[test]
fn find_ty_follows_a_long_link_chain() {
    let mut checker = super::Checker::new();
    let end = checker.ty_ctor("Int", Vec::new());
    let mut id = end;
    for _ in 0..70 {
        id = checker.push_ty(super::TyNode::Link(id));
    }
    assert_eq!(checker.find_ty(id), end);
}

#[test]
fn flexible_walks_a_deep_type() {
    let mut checker = super::Checker::new();
    let mut ty = checker.ty_ctor("Int", Vec::new());
    for _ in 0..70 {
        ty = checker.ty_ctor("Maybe", vec![ty]);
    }
    assert!(!checker.flexible(ty, &mut super::Seen::default()));
    let mut wrapped = checker.ty_var();
    for _ in 0..70 {
        wrapped = checker.ty_ctor("Maybe", vec![wrapped]);
    }
    assert!(checker.flexible(wrapped, &mut super::Seen::default()));
}

#[test]
fn a_subclass_instance_follows_its_imported_superclass() {
    let comparable = parse(
        "..class Comparable a .eq ( a a -- Bool ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let ints = parse(
        ".use \"Ply/Comparable\" Comparable ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Comparable Int .eq eqInt ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let hashable = parse(
        ".use \"Ply/Comparable\" Comparable ;\n.use \"Ply/Int\" ;\n\n..class Comparable a => Hashable a .hash ( a -- Int ) ;\n\n.def hashInt ( Int -- Int ) dup drop ;\n\n.impl Hashable Int .hash hashInt ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(
        ".use \"Ply/Hashable\" hash ;\n\n.def use ( Int -- Int ) hash ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let comparable_known =
        super::KnownModule::new("Ply/Comparable.ply".to_string(), comparable);
    let mut ints_known = super::KnownModule::new("Ply/Int.ply".to_string(), ints);
    ints_known.deps = vec!["Ply/Comparable.ply".to_string()];
    let mut hashable_known =
        super::KnownModule::new("Ply/Hashable.ply".to_string(), hashable.clone());
    hashable_known.deps = vec!["Ply/Comparable.ply".to_string(), "Ply/Int.ply".to_string()];
    let known = vec![hashable_known, comparable_known, ints_known];
    super::check_with_imports(
        &consumer,
        &[super::ResolvedImport {
            provider: &hashable,
            import: &consumer.imports[0],
            known: &known,
        }],
    )
    .unwrap();
}

#[test]
fn a_superclass_module_is_installed_before_the_subclass() {
    let mappable = parse(
        "..class Mappable f .map ( a b. (f a) (a -- b) -- (f b) ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let applicable = parse(
        ".use \"Ply/Mappable\" Mappable ;\n\n..class Mappable f => Applicable f .apply ( a b. (f a) (f (a -- b)) -- (f b) ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let flat = parse(
        ".use \"Ply/Applicable\" Applicable ;\n\n..class Applicable f => Flatmappable f .flatmap ( a b. (f a) (a -- (f b)) -- (f b) ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(".use \"Ply/Flatmappable\" Flatmappable ;\n", ParseMode::Source).unwrap();
    let known = vec![
        super::KnownModule::new("Ply/Flatmappable.ply".to_string(), flat.clone()),
        super::KnownModule::new("Ply/Mappable.ply".to_string(), mappable),
        super::KnownModule::new("Ply/Applicable.ply".to_string(), applicable),
    ];
    super::check_with_imports(
        &consumer,
        &[super::ResolvedImport {
            provider: &flat,
            import: &consumer.imports[0],
            known: &known,
        }],
    )
    .unwrap();
}

#[test]
fn an_interface_file_installs_the_superclass_first() {
    let mappable = parse(
        "..class Mappable f .map ( a b. (f a) (a -- b) -- (f b) ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let applicable = parse(
        ".use \"Ply/Mappable\" Mappable ;\n\n..class Mappable f => Applicable f .apply ( a b. (f a) (f (a -- b)) -- (f b) ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let flat = parse(
        ".use \"Ply/Applicable\" Applicable ;\n\n..class Applicable f => Flatmappable f .flatmap ( a b. (f a) (a -- (f b)) -- (f b) ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(".use \"Ply/Flatmappable\" Flatmappable ;\n", ParseMode::Source).unwrap();
    let known = vec![
        super::KnownModule::new(
            "/deps/dist/Ply/Flatmappable.d.ply".to_string(),
            flat.clone(),
        ),
        super::KnownModule::new("/deps/dist/Ply/Mappable.d.ply".to_string(), mappable),
        super::KnownModule::new("/deps/dist/Ply/Applicable.d.ply".to_string(), applicable),
    ];
    super::check_with_imports(
        &consumer,
        &[super::ResolvedImport {
            provider: &flat,
            import: &consumer.imports[0],
            known: &known,
        }],
    )
    .unwrap();
}

#[test]
fn an_instance_word_is_not_the_imported_method() {
    let comparable = parse(
        "..class Comparable a .eq ( a a -- Bool ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let number = parse(
        ".use \"Ply/Comparable\" Comparable ;\n\n.def eq ( Num Num -- Bool ) drop drop true ;\n\n.impl Comparable Num .eq eq ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(
        ".use \"Ply/Comparable\" Comparable eq ;\n.use \"Ply/Number\" ;\n\n.def use ( Num Num -- Bool ) eq ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_number = vec![
        super::KnownModule::new("Ply/Number.ply".to_string(), number.clone()),
        super::KnownModule::new("Ply/Comparable.ply".to_string(), comparable.clone()),
    ];
    let known_comparable = vec![super::KnownModule::new(
        "Ply/Comparable.ply".to_string(),
        comparable.clone(),
    )];
    super::check_with_imports(
        &consumer,
        &[
            super::ResolvedImport {
                provider: &comparable,
                import: &consumer.imports[0],
                known: &known_comparable,
            },
            super::ResolvedImport {
                provider: &number,
                import: &consumer.imports[1],
                known: &known_number,
            },
        ],
    )
    .unwrap();
}

#[test]
fn imports_are_selective() {
    let provider = parse(
        "..data Maybe a | Nothing | Just a ;\n\n..def fromMaybe ( a. a (Maybe a) -- a )\n  Nothing -> drop,\n  Just -> Just>> nip ;\n\n.def hidden ( Int -- Int ) dup drop ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known = vec![super::KnownModule::new(
        "Data/Maybe".to_string(),
        provider.clone(),
    )];
    let check_import = |source: &str| {
        let module = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &module,
            &[super::ResolvedImport {
                provider: &provider,
                import: &module.imports[0],
                known: &known,
            }],
        )
    };
    check_import(
        ".use \"Data/Maybe\" fromMaybe Nothing ;\n\n.def use ( Int -- Int ) Nothing fromMaybe ;\n",
    )
    .unwrap();
    let missing_word =
        check_import(".use \"Data/Maybe\" Maybe ;\n\n.def use ( a. -- (Maybe a) ) Nothing ;\n")
            .unwrap_err();
    assert_eq!(missing_word.message, "undefined word Nothing");
    let missing_type =
        check_import(".use \"Data/Maybe\" Nothing ;\n\n.def use ( a. -- (Maybe a) ) Nothing ;\n")
            .unwrap_err();
    assert_eq!(missing_type.message, "undefined type Maybe");
    let hidden = check_import(".use \"Data/Maybe\" hidden ;\n\n.def use ( Int -- Int ) hidden ;\n")
        .unwrap_err();
    assert_eq!(hidden.message, ".use \"Data/Maybe\" does not export hidden");
}

#[test]
fn a_renamed_import_keeps_the_canonical_name() {
    let provider = parse(
        "..data Maybe a | Nothing | Just a ;\n\n..def fromMaybe ( a. a (Maybe a) -- a )\n  Nothing -> drop,\n  Just -> Just>> nip ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known = vec![super::KnownModule::new(
        "Data/Maybe".to_string(),
        provider.clone(),
    )];
    let check_import = |source: &str| {
        let module = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &module,
            &[super::ResolvedImport {
                provider: &provider,
                import: &module.imports[0],
                known: &known,
            }],
        )
    };
    let alias = check_import(
        ".use \"Data/Maybe\" .Bus ;\n\n.def open ( (Bus/Maybe Int) -- Int )\n  Bus/Just -> Bus/Just>>,\n  Bus/Nothing -> drop 0n ;\n\n.def use ( Int -- Int ) Bus/Nothing Bus/fromMaybe ;\n",
    )
    .unwrap();
    let js = alias.anf.javascript();
    assert!(js.contains(".$$tag === \"Just\""), "{js}");
    assert!(js.contains("Bus$Nothing"), "{js}");
    assert!(js.contains("Bus$fromMaybe"), "{js}");
    assert!(!js.contains(".$$tag === \"Bus"), "{js}");
    let partial = check_import(
        ".use \"Data/Maybe\" .Bus ;\n\n.def open ( (Bus/Maybe Int) -- Int ) Bus/Just -> Bus/Just>> ;\n",
    )
    .unwrap_err();
    assert_eq!(partial.message, "non-exhaustive match: Nothing");
    let hidden_type =
        check_import(".use \"Data/Maybe\" .Bus ;\n\n.def use ( a. -- (Maybe a) ) Nothing ;\n")
            .unwrap_err();
    assert_eq!(hidden_type.message, "undefined type Maybe");
    let hidden_word = check_import(
        ".use \"Data/Maybe\" .Bus ;\n\n.def use ( a. a (Bus/Maybe a) -- a ) Nothing Bus/fromMaybe ;\n",
    )
    .unwrap_err();
    assert_eq!(hidden_word.message, "undefined word Nothing");
    let renamed = check_import(
        ".use \"Data/Maybe\" Maybe .Option Just .Yes Nothing .No fromMaybe ;\n\n.def open ( (Option Int) -- Int )\n  No -> drop 0n,\n  Yes -> Yes>> ;\n\n.def make ( Int -- (Option Int) ) Yes ;\n",
    )
    .unwrap();
    let renamed_js = renamed.anf.javascript();
    assert!(
        renamed_js.contains(".$$tag === \"Nothing\""),
        "{renamed_js}"
    );
    assert!(renamed_js.contains("Yes("), "{renamed_js}");
    assert!(!renamed_js.contains(".$$tag === \"Yes\""), "{renamed_js}");
    assert!(!renamed_js.contains(".$$tag === \"No\""), "{renamed_js}");
    check_import(
        ".use \"Data/Maybe\" Maybe Nothing .a Nothing .b ;\n\n.def use ( -- (Maybe Int) (Maybe Int) ) a b ;\n",
    )
    .unwrap();
    let module = parse(
        ".use \"Data/Maybe\" .Bus ;\n.use \"Data/Maybe\" .Bus ;\n\n.def open ( (Bus/Maybe Int) -- Int )\n  Bus/Nothing -> drop 0n,\n  Bus/Just -> Bus/Just>> ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let duplicate = super::check_with_imports(
        &module,
        &[
            super::ResolvedImport {
                provider: &provider,
                import: &module.imports[0],
                known: &known,
            },
            super::ResolvedImport {
                provider: &provider,
                import: &module.imports[1],
                known: &known,
            },
        ],
    )
    .unwrap_err();
    assert_eq!(duplicate.message, "duplicate definition Bus/Maybe");

    let equal = parse(
        "..class Equal a .eq ( a a -- Bool ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_equal = vec![super::KnownModule::new("Equal".to_string(), equal.clone())];
    let caller = parse(
        ".use \"Equal\" Equal .Eq eq .same ;\n\n.def use ( Eq a => a a -- Bool ) same ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let called = super::check_with_imports(
        &caller,
        &[super::ResolvedImport {
            provider: &equal,
            import: &caller.imports[0],
            known: &known_equal,
        }],
    )
    .unwrap();
    let method_js = called.anf.javascript();
    assert!(method_js.contains(".eq"), "{method_js}");
    assert!(!method_js.contains(".same"), "{method_js}");
}

#[test]
fn a_data_type_keeps_the_file_that_declared_it() {
    let num = parse(
        "..data Box a | Mk .one a .two a ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let other = parse(
        "..data Box a | Box a ;\n\n..def wrap ( a. a -- (Box a) ) Box ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_num = vec![super::KnownModule::new("Num.ply".to_string(), num.clone())];
    let known_other = vec![super::KnownModule::new(
        "Other.ply".to_string(),
        other.clone(),
    )];
    let module = parse(
        ".use \"Num\" Mk ;\n.use \"Other\" wrap ;\n\n.def id ( Int -- Int ) dup drop ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let error = super::check_with_imports(
        &module,
        &[
            super::ResolvedImport {
                provider: &num,
                import: &module.imports[0],
                known: &known_num,
            },
            super::ResolvedImport {
                provider: &other,
                import: &module.imports[1],
                known: &known_other,
            },
        ],
    )
    .unwrap_err();
    assert_eq!(error.message, "duplicate definition Box");

    let twin = parse(
        "..data Box a | Mk .one a .two a ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_twin = vec![super::KnownModule::new(
        "Twin.ply".to_string(),
        twin.clone(),
    )];
    let again = parse(
        ".use \"Num\" Box ;\n.use \"Twin\" Box ;\n\n.def id ( Int -- Int ) dup drop ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let error = super::check_with_imports(
        &again,
        &[
            super::ResolvedImport {
                provider: &num,
                import: &again.imports[0],
                known: &known_num,
            },
            super::ResolvedImport {
                provider: &twin,
                import: &again.imports[1],
                known: &known_twin,
            },
        ],
    )
    .unwrap_err();
    assert_eq!(error.message, "duplicate definition Box");

    let module = parse(
        ".use \"Num\" Box ;\n.use \"Num\" Mk ;\n\n.def pair ( a. a a -- (Box a) ) Mk ;\n",
        ParseMode::Source,
    )
    .unwrap();
    super::check_with_imports(
        &module,
        &[
            super::ResolvedImport {
                provider: &num,
                import: &module.imports[0],
                known: &known_num,
            },
            super::ResolvedImport {
                provider: &num,
                import: &module.imports[1],
                known: &known_num,
            },
        ],
    )
    .unwrap();
}

#[test]
fn an_unlisted_type_does_not_enter_the_importer() {
    let element = parse(
        "..data Prop | Mark .key Str .value Str ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let child = parse(
        ".data Mark .host Int .walk Int .data Int ;\n\n..data Child | Child ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_element = vec![super::KnownModule::new(
        "Element".to_string(),
        element.clone(),
    )];
    let known_child = vec![super::KnownModule::new("Child".to_string(), child.clone())];
    let module = parse(
        ".use \"Element\" Prop Mark ;\n.use \"Child\" Child ;\n\n.def page ( Str Str -- Prop ) Mark ;\n",
        ParseMode::Source,
    )
    .unwrap();
    super::check_with_imports(
        &module,
        &[
            super::ResolvedImport {
                provider: &element,
                import: &module.imports[0],
                known: &known_element,
            },
            super::ResolvedImport {
                provider: &child,
                import: &module.imports[1],
                known: &known_child,
            },
        ],
    )
    .unwrap();
}

#[test]
fn a_public_scheme_cannot_mention_a_private_type() {
    err(
        ".data Secret | Secret ;\n\n..def show ( Secret -- Secret ) dup drop ;\n",
        "public scheme mentions private Secret",
    );
    ok(".data Secret | Secret ;\n\n.def show ( Secret -- Secret ) dup drop ;\n");
}

#[test]
fn fields_follow_data_opacity_not_constructor_import() {
    // Defining module can always read fields of its own `..opaque` type.
    ok("..opaque Box a | Mk .one a .two a ;\n\n.def read ( a. (Box a) -- a ) one>> ;\n");

    // External module CANNOT read fields of an `..opaque` type (PL0132).
    let opaque_provider = parse(
        "..opaque Box a | Mk .one a .two a ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let opaque_known = vec![super::KnownModule::new(
        "Data/OpaqueBox".to_string(),
        opaque_provider.clone(),
    )];
    let opaque_reader = parse(
        ".use \"Data/OpaqueBox\" Box ;\n\n.def read ( a. (Box a) -- a ) one>> ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let error = super::check_with_imports(
        &opaque_reader,
        &[super::ResolvedImport {
            provider: &opaque_provider,
            import: &opaque_reader.imports[0],
            known: &opaque_known,
        }],
    )
    .unwrap_err();
    assert_eq!(error.message, "fields of Box are private");

    // External module CAN read fields of a public `..data` type without importing its constructor.
    let public_provider = parse(
        "..data Box a | Mk .one a .two a ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let public_known = vec![super::KnownModule::new(
        "Data/Box".to_string(),
        public_provider.clone(),
    )];
    let type_only = parse(
        ".use \"Data/Box\" Box ;\n\n.def read ( a. (Box a) -- a ) one>> ;\n",
        ParseMode::Source,
    )
    .unwrap();
    super::check_with_imports(
        &type_only,
        &[super::ResolvedImport {
            provider: &public_provider,
            import: &type_only.imports[0],
            known: &public_known,
        }],
    )
    .unwrap();

    // Qualified import `.use "Data/Box" .B ;` opens both field access and `{ ... } B/Mk` construction.
    let qualified = parse(
        ".use \"Data/Box\" .B ;\n\n.def makeAndRead ( -- Num ) { 1 .one 2 .two } B/Mk one>> ;\n",
        ParseMode::Source,
    )
    .unwrap();
    super::check_with_imports(
        &qualified,
        &[super::ResolvedImport {
            provider: &public_provider,
            import: &qualified.imports[0],
            known: &public_known,
        }],
    )
    .unwrap();
}

#[test]
fn a_data_type_does_not_receive_an_instance() {
    err(
        "\
.class Setoid a .eq ( a a -- Bool ) ;

.def eqInt ( Int Int -- Bool ) drop drop true ;

.impl Setoid Int .eq eqInt ;

.data Person .name Int .age Int ;

.def same ( Person Person -- Bool ) eq ;
",
        "no instance for Setoid Person",
    );
    err(
        "\
.class Show a .show ( a -- Str ) ;

.def showInt ( Int -- Str ) drop \"n\" ;

.impl Show Int .show showInt ;

.data Person | Person Int ;

.def shown ( Person -- Str ) show ;
",
        "no instance for Show Person",
    );
    err(
        "\
.class Setoid a .eq ( a a -- Bool ) ;

.class Setoid a => Ord a .lte ( a a -- Bool ) ;

.def eqInt ( Int Int -- Bool ) drop drop true ;

.def lteInt ( Int Int -- Bool ) drop drop true ;

.impl Setoid Int .eq eqInt ;

.impl Ord Int .lte lteInt ;

.data Answer | No | Yes Int ;

.def ordered ( Answer Answer -- Bool ) lte ;
",
        "no instance for Ord Answer",
    );
    err(
        "\
.class Setoid a .eq ( a a -- Bool ) ;

.class Setoid a => Hash a .hash ( a -- Int ) ;

.def eqInt ( Int Int -- Bool ) drop drop true ;

.def hashInt ( Int -- Int ) dup drop ;

.impl Setoid Int .eq eqInt ;

.impl Hash Int .hash hashInt ;

.data Person .name Int .age Int ;

.def hashed ( Person -- Int ) hash ;
",
        "no instance for Hash Person",
    );
    ok("\
.class Show a .show ( a -- Str ) ;

.def showInt ( Int -- Str ) drop \"n\" ;

.impl Show Int .show showInt ;

.data Person | Person Int ;

.def showPerson ( Person -- Str ) drop \"hand\" ;

.impl Show Person .show showPerson ;

.def shown ( Person -- Str ) show ;
");
}

#[test]
fn checks_arrays_strings_and_maps() {
    ok(".def none ( -- (Array Int) ) <> ;");
    ok(".def nums ( -- (Array Num) ) < 1 2 3 > ;");
    ok(".def paired ( -- (Array Num) ) < 1 dup > ;");
    ok(".def kept ( -- (Array Num) ) < 1 9 drop 2 > ;");
    ok(".def one ( -- Num ) 1 ;\n\n.def two ( -- Num ) 2 ;\n\n.def both ( -- (Array Num) ) < one two > ;");
    ok(".def pair ( -- Num Num ) 1 2 ;\n\n.def fromPair ( -- (Array Num) ) < pair > ;");
    ok(".def ran ( -- (Array Num) ) < [ 1 ] call [ 2 ] call > ;");
    ok(".data Maybe a | Nothing | Just a ;\n\n.def opts ( -- (Array (Maybe Num)) ) < 1 Just Nothing > ;");
    ok(".def grid ( -- (Array (Array Num)) ) < < 1 dup > < 3 > > ;");
    ok(".def repeat ( Num -- (Array Num) ) .n : < n dup > ;");
    ok(".def hidden ( Num -- (Array Num) ) drop < 1 > ;");
    ok(".def quotes ( -- (Array (Num -- Num)) ) < [ dup drop ] [ dup drop ] > ;");
    err(".def bad ( Num -- (Array Num) ) < dup > ;", "stack underflow");
    err(
        ".def pair ( -- Num Str ) 1 \"a\" ;\n\n.def bad ( -- (Array Num) ) < pair > ;",
        "type mismatch: expected Num, found Str",
    );
    ok(".data Person .name Str .age Num ;\n\n.def person ( -- Person ) \"Ada\" 36 Person ;");
    ok(".data Person .name Str .age Num ;\n\n.def older ( Person -- Person ) 37 >>age ;");
    ok(".def text ( -- Str ) \"ab\" ;");
    ok(".foreign StrMap a ;\n\n.def hold ( (StrMap Num) -- (StrMap Num) ) dup drop ;");
    err(
        ".def bad ( -- (Array Num) ) < 1 \"a\" > ;",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".data Person .name Str .age Num ;\n\n.def bad ( Person -- Person ) 1 >>city ;",
        "Person has no field city",
    );
    err(".data Array a | Mk a ;", "cannot redefine builtin Array");
    err(".def bad ( Int Int -- Int ) iadd ;", "undefined word iadd");
    err(
        ".def bad ( -- (Array Num) ) < 1 2 3 > [ dup drop ] amap ;",
        "undefined word amap",
    );
}

#[test]
fn locals_are_captured_by_quotations() {
    ok(".def addToAll ( Num (Array Num) -- (Array Num) )\n  .xs : .n : xs [ n ] drop ;\n");
    ok(".def curry ( a b c. a (a b -- c) -- (b -- c) )\n  .q : .x : [ x swap q call ] ;\n");
    ok(".def both ( Int Int -- Int Int ) .x : .y : y x ;\n");
    ok(".def inner ( Int Int -- Int )\n  .n : .x : x [ .n : n ] call ;\n\n.def quoted ( a b. a b -- b a ) [ .y : .x : y x ] call ;\n\n.def one ( a. a -- a ) [ .x : x ] call ;\n");
    err(
        ".def bad ( Int Int -- Int ) .n : .n : n ;\n",
        "duplicate definition n",
    );
    err(".def bad ( -- Int ) .n : n ;\n", "stack underflow");
    err(".def bad ( Int -- Int ) -> n ;", "expected term");
    err(".def bad ( Int -- Int ) [ -> n ] ;", "expected term");
}

#[test]
fn synonyms_expand_and_newtypes_stay_nominal() {
    ok(".data Person .name Str .age Num ;\n.alias Human = Person ;\n\n.def older ( Human -- Human ) 37 >>age ;\n");
    ok(".data Pair a b .left a .right b ;\n.alias Twin a = Pair a a ;\n\n.def id ( (Twin Int) -- (Pair Int Int) ) dup drop ;\n");
    ok(".alias Alias = Int ;\n\n.def use ( Alias -- Int ) dup drop ;\n");
    ok(".data Maybe a | Nothing | Just a ;\n.alias Answer = Maybe Int ;\n\n.def get ( Answer -- Int )\n  Nothing -> drop 0n,\n  Just -> Just>> ;\n");
    ok(".class Eq a .eq ( a a -- Bool ) ;\n\n.data Person .name Str .age Num ;\n.alias Human = Person ;\n\n.def eqHuman ( Human Human -- Bool ) drop drop true ;\n\n.impl Eq Human .eq eqHuman ;\n\n.def same ( Human Human -- Bool ) eq ;\n");
    ok(".data Person | Person Str ;\n.alias Alias = Person ;\n\n.class Eq a .eq ( a a -- Bool ) ;\n\n.def eqPerson ( Person Person -- Bool ) drop drop true ;\n\n.impl Eq Alias .eq eqPerson ;\n");
    ok(".newtype Age = Num ;\n\n.def older ( Age -- Age ) Age -> Age>> Age ;\n");
    ok(".newtype Age = Num ;\n\n.class Eq a .eq ( a a -- Bool ) ;\n\n.def eqAge ( Age Age -- Bool ) drop drop true ;\n\n.impl Eq Age .eq eqAge ;\n");
    err(".alias A = A ;", "cyclic type A");
    err(
        ".alias A = Maybe A ;\n\n.data Maybe a | Nothing | Just a ;",
        "cyclic type A",
    );
    err(".alias A = B ;\n\n.alias B = A ;", "cyclic type A");
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.alias F = Maybe ;",
        "type constructor Maybe expects 1 argument",
    );
    err(".alias Int = Num ;", "cannot redefine builtin Int");
    err(
        ".data Person | Person ;\n\n.alias Person = Int ;",
        "duplicate definition Person",
    );
    err(
        ".newtype Age = Num ;\n\n.def bad ( Age -- Num ) dup drop ;\n",
        "type mismatch: expected Num, found Age",
    );
    err(
        ".newtype Pair | Left Int | Right Int ;",
        "expected ';'",
    );
    err(".newtype Unitish | Unitish ;", "expected type");
    err(
        ".newtype Two | Two .one Int .two Int ;",
        "expected type",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.data Person .name Str .age Num ;\n.alias Human = Person ;\n\n.def eqHuman ( Human Human -- Bool ) drop drop true ;\n\n.def eqPerson ( Person Person -- Bool ) drop drop true ;\n\n.impl Eq Human .eq eqHuman ;\n\n.impl Eq Person .eq eqPerson ;\n",
        "incoherent instance Eq Person",
    );
    err(".alias Pair a a = a ;", "duplicate type variable a");
}

#[test]
fn a_foreign_type_is_indexed_by_its_parameter() {
    ok("\
.foreign Hub a ;

.foreign make ( a. -- (Hub a) ) ;

.def pass ( (Hub a) -- (Hub a) ) .hub : hub ;

.class Tag a .tag ( a -- Str ) ;

.def tagHub ( a. (Hub a) -- Str ) drop \"hub\" ;

.impl Tag (Hub a) .tag tagHub ;
");
    err(
        ".foreign Hub a ;\n\n.def bad ( (Hub a) -- (Hub a) ) Listeners -> Listeners ;\n",
        "constructor Listeners is not a constructor of Hub",
    );
    err(
        "\
.foreign Hub a ;

.foreign num ( -- (Hub Num) ) ;
.foreign text ( -- (Hub Str) ) ;

.def mix ( -- (Hub Num) ) text ;
",
        "type mismatch: expected Num, found Str",
    );
}

#[test]
fn braces_and_plus_are_not_syntax() {
    err(".def bad ( -- Str ) {} ;", "expected field name");
    err(".def bad ( Int -- Int ) +name ;", "unexpected character");
    err(
        ".data Person .name Str .age Num ;\n\n.def bad ( Person -- Person ) \"Paris\" +city ;",
        "unexpected character",
    );
}

#[test]
fn record_construct_and_update_typecheck_and_reject_errors() {
    ok("\
.data Person .name Str .age Num .city Str ;
.def mk ( -- Person ) { \"Paris\" .city 30 .age \"Ada\" .name } Person ;
.def mkFromStack ( Str Num -- Person ) { .age .name \"Lyon\" .city } Person ;
.def upd ( Person -- Person ) { \"Grace\" .name dup age>> .age } >> ;
.def updPoly ( Person -- Person ) [ { \"Berlin\" .city } >> ] call ;
");
    err(
        ".data Person .name Str .age Num ;\n.def bad ( -- Person ) { \"Ada\" .name } Person ;",
        "Person is missing field: age",
    );
    err(
        ".data Person .name Str .age Num ;\n.def bad ( -- Person ) { \"Ada\" .name 1 .age 2 .extra } Person ;",
        "Person has no field extra",
    );
    err(
        ".data Person .name Str .age Num ;\n.def bad ( -- Person ) { \"Ada\" .name \"Bob\" .name } Person ;",
        "duplicate field name",
    );
    err(
        ".data Person .name Str .age Num ;\n.def bad ( -- Person ) { \"Ada\" .name \"notnum\" .age } Person ;",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".data Person .name Str .age Num ;\n.def bad ( Person -- Person ) { \"notnum\" .age } >> ;",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".def bad ( -- Str ) { \"Ada\" .name } ;",
        "expected constructor or '>>' after '}'",
    );
}

#[test]
fn named_signature_parameters_check_and_reject_errors() {
    ok("\
.data Person .name Str .age Num ;
.def mk ( .name Str .age Num -- Person ) { name .name age .age } Person ;
.def mixed ( Str .age Num -- Person ) { .name age .age } Person ;
.def applyTwice ( a. .f ( a -- a ) a -- a ) f call f call ;
.def inQuote ( .x Num -- ( -- Num ) ) [ x ] ;
.data Maybe a | Nothing | Just a ;
.def withDefault ( a. .fallback a ( Maybe a ) -- a )
  Just -> Just>>,
  Nothing -> drop fallback ;
.def outer ( Num -- Num )
  .def inner ( .x Num -- Num ) x ;
  inner ;
");
    err(
        ".def bad ( .x Num .x Str -- Num ) x ;",
        "duplicate definition x",
    );
    err(
        ".def bad ( .dup Num -- Num ) dup ;",
        "cannot redefine builtin dup",
    );
    err(
        ".def bad ( .x Num -- Num ) 2 .x = x ;",
        "no variable x",
    );
    err(
        ".def bad ( .x Num -- Num ) drop x ;",
        "stack underflow",
    );
}

#[test]
fn imports_publish_synonym_names() {
    let provider = parse(
        "..data Person .name Str .age Num ;\n..alias Human = Person ;\n\n..def older ( Human -- Human ) 37 >>age ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known = vec![super::KnownModule::new(
        "Data/Person".to_string(),
        provider.clone(),
    )];
    let check_import = |source: &str| {
        let module = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &module,
            &[super::ResolvedImport {
                provider: &provider,
                import: &module.imports[0],
                known: &known,
            }],
        )
    };
    check_import(".use \"Data/Person\" older Human ;\n\n.def use ( Human -- Human ) older ;\n")
        .unwrap();
    check_import(
        ".use \"Data/Person\" .Person ;\n\n.def use ( Person/Human -- Person/Human ) Person/older ;\n",
    )
    .unwrap();
    let missing =
        check_import(".use \"Data/Person\" older ;\n\n.def use ( Human -- Human ) older ;\n")
            .unwrap_err();
    assert_eq!(missing.message, "undefined type Human");
    let hidden =
        check_import(".use \"Data/Person\" older Human ;\n\n.def use ( Person -- Person ) drop ;\n")
            .unwrap_err();
    assert_eq!(hidden.message, "undefined type Person");
    let sneak = check_import(
        ".use \"Data/Person\" older ;\n\n.alias Sneak = Person ;\n\n.def use ( Sneak -- Sneak ) drop ;\n",
    )
    .unwrap_err();
    assert_eq!(sneak.message, "undefined type Person");
}

#[test]
fn clauses_match_literals_slots_and_nesting() {
    ok(".def toString ( Bool -- Str )\n  true -> drop \"true\",\n  false -> drop \"false\" ;\n");
    ok(".def fact ( Int -- Int )\n  0n -> drop 1n,\n  _ -> ;\n");
    ok(
        ".data Maybe a | Nothing | Just a ;\n\n.def mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )\n  Nothing _ -> drop2 Nothing,\n  Just _ -> [ Just>> ] dip call Just ;\n\n.def divInt ( Int Int -- (Maybe Int) )\n  _ 0n -> drop2 Nothing,\n  _ _ -> drop2 Nothing ;\n\n.def fromMaybe ( a. a (Maybe a) -- a )\n  _ Nothing -> drop,\n  _ Just -> Just>> nip ;\n\n.def flatten ( a. (Maybe (Maybe a)) -- (Maybe a) )\n  Nothing -> drop Nothing,\n  (Just Nothing) -> drop Nothing,\n  (Just (Just _)) -> Just>> ;\n\n.def fromJust ( (Maybe Int) -- Int )\n  Nothing -> drop 0n,\n  Just -> Just>> ;\n\n.def isJust ( a. (Maybe a) -- Bool )\n  Nothing -> drop false,\n  (Just _) -> drop true ;\n",
    );
    ok(".def addToAll ( Num (Array Num) -- (Array Num) ) .xs : .n : xs [ n ] drop ;\n");
    ok(".def id ( a. a -- a ) _ -> ;\n");
    ok(".def swapped ( a b. a b -- b a ) _ _ -> swap ;\n");
    ok(".def held ( a. a Bool -- a ) true -> drop, false -> drop ;\n");
    ok(
        ".data Pair a b .frs a .snd b ;\n\n.def snd ( a b. (Pair a b) -- b ) (Pair _ _) -> Pair>> nip ;\n\n.def both ( (Pair Bool Bool) -- Int )\n  (Pair true true) -> drop 1n,\n  (Pair true false) -> drop 2n,\n  (Pair false true) -> drop 3n,\n  (Pair false false) -> drop 4n ;\n",
    );
    ok(
        ".newtype Age = Num ;\n\n.def years ( Age -- Num ) (Age _) -> Age>> ;\n\n.def bare ( Age -- Num ) Age -> Age>> ;\n",
    );
    ok(".def bump ( Int -- Int ) 0n -> drop 1n, _ -> .n : [ n ] call ;\n");
    err(
        ".def bad ( Int -- Int ) 0n -> drop 1n ;\n",
        "non-exhaustive match: Int",
    );
    err(
        ".def bad ( Bool -- Int ) true -> drop 1n ;\n",
        "non-exhaustive match: false",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( (Maybe Int) -- Int ) Just -> Just>> ;\n",
        "non-exhaustive match: Nothing",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( a. (Maybe (Maybe a)) -- Int )\n  Nothing -> drop 0n,\n  (Just Nothing) -> drop 0n ;\n",
        "non-exhaustive match: Just Just",
    );
    err(
        ".def bad ( Bool -- Bool )\n  true -> ,\n  false -> ,\n  _ -> drop true ;\n",
        "redundant pattern",
    );
    err(
        ".def bad ( Int -- Int )\n  0n -> drop 1n,\n  0n -> drop 2n,\n  _ -> ;\n",
        "redundant pattern",
    );
    err(
        ".def bad ( Bool -- Bool )\n  _ -> drop true,\n  true -> drop false ;\n",
        "redundant pattern",
    );
    err(
        ".def bad ( Bool Bool -- Bool )\n  true -> drop,\n  false false -> drop2 false ;\n",
        "expected 1 pattern",
    );
    err(
        ".def bad ( Bool Bool -- Bool )\n  true false -> drop2 true,\n  _ -> drop true ;\n",
        "expected 2 patterns",
    );
    err(".def bad ( Int -- Int ) _ _ -> drop ;\n", "stack underflow");
    err(
        ".def bad ( Bool -- Bool ) 0n -> drop true, _ -> ;\n",
        "type mismatch: expected Int, found Bool",
    );
    err(
        ".def bad ( a. a -- a ) 0n -> drop 0n, _ -> ;\n",
        "type mismatch: expected Int, found a",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( (Maybe Int) -- Int )\n  (Just) -> drop 0n,\n  Nothing -> drop 0n ;\n",
        "pattern Just needs a field name or ..",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( (Maybe Int) -- Int ) Foo -> drop 0n ;\n",
        "constructor Foo is not a constructor of Maybe",
    );
    err(
        ".def bad ( Int -- Int ) Foo -> drop 0n, _ -> ;\n",
        "type mismatch: expected a data type, found Int",
    );
    err(
        ".data Pair a b .frs a .snd b ;\n\n.def bad ( (Pair Int Int) -- Int ) (Pair x x) -> x ;\n",
        "expected pattern",
    );
    err(
        ".newtype Age = Num ;\n\n.def bad ( Age -- Num ) (Age 0) -> drop 0 ;\n",
        "non-exhaustive match: Age Num",
    );
}

#[test]
fn a_branching_recursive_type_is_shared() {
    ok(
        ".data Tree | Branch (Array Tree) | Left Tree | Right Tree | Leaf Str ;\n\n.def label ( Tree -- Str )\n  (Branch _) -> drop \"\",\n  (Left (Leaf _)) -> Left>> Leaf>>,\n  (Left _) -> drop \"\",\n  (Right _) -> drop \"\",\n  (Leaf _) -> drop \"\" ;\n",
    );
    err(
        ".data Tree | Branch (Array Tree) | Left Tree | Right Tree | Leaf Str ;\n\n.def label ( Tree -- Str ) (Leaf _) -> Leaf>> ;\n",
        "non-exhaustive match: Branch Array, Left Branch Array, Left Left Branch Array, Left Left Left Branch Array, Left Left Left Left Branch Array, Left Left Left Left Left Branch Array, Left Left Left Left Left Left Branch Array, Left Left Left Left Left Left Left Branch Array",
    );
}

#[test]
fn a_deep_constructor_is_covered() {
    let mut ty = "Int".to_string();
    let mut pat = "_".to_string();
    for _ in 0..17 {
        ty = format!("(Box {ty})");
        pat = format!("(Mk {pat})");
    }
    ok(&format!(
        ".data Box a | Mk a ;\n\n.def unwrap ( {ty} -- Int ) {pat} -> drop 0n ;\n"
    ));
    let mut deep_ty = "Int".to_string();
    let mut deep_pat = "_".to_string();
    for _ in 0..18 {
        deep_ty = format!("(Box {deep_ty})");
        deep_pat = format!("(Mk {deep_pat})");
    }
    err(
        &format!(".data Box a | Mk a ;\n\n.def unwrap ( {deep_ty} -- Int ) {deep_pat} -> drop 0n ;\n"),
        "redundant pattern",
    );
    ok(".data Rec | More Rec | Stop ;\n\n.def kind ( Rec -- Int ) Stop -> drop 0n, (More _) -> drop 0n ;\n");
    let mut chain = String::from("Stop -> drop 0n");
    let mut nested = "Stop".to_string();
    for _ in 0..16 {
        nested = format!("(More {nested})");
        chain.push_str(&format!(",\n  {nested} -> drop 0n"));
    }
    let mut missing = "More".to_string();
    for _ in 1..17 {
        missing = format!("More {missing}");
    }
    err(
        &format!(".data Rec | More Rec | Stop ;\n\n.def kind ( Rec -- Int )\n  {chain} ;\n"),
        &format!("non-exhaustive match: {missing}"),
    );
}

#[test]
fn array_patterns_match_a_fixed_length() {
    ok(
        ".def isEmpty ( (Array a) -- Bool )\n  <> -> drop true,\n  _ -> drop false ;\n\n.def takeFive ( (Array Int) -- (Array Int) )\n  < 0n 1n _ _ _ > -> ,\n  _ -> ;\n\n.def flags ( (Array Bool) -- Bool )\n  < true > -> drop true,\n  < false > -> drop false,\n  _ -> drop false ;\n\n.data Maybe a | Nothing | Just a ;\n\n.def onlyJust ( (Array (Maybe Int)) -- Bool )\n  < (Just _) > -> drop true,\n  _ -> drop false ;\n\n.def nested ( (Array (Array Num)) -- Bool )\n  < < _ > > -> drop true,\n  _ -> drop false ;\n\n.alias Ages = Array Int ;\n\n.def oneAge ( Ages -- Int )\n  < 1n > -> drop 1n,\n  _ -> drop 0n ;\n\n.def pair ( (Array Int) Bool -- Bool )\n  < 0n > true -> drop2 true,\n  < 0n > false -> drop2 false,\n  _ _ -> drop2 false ;\n",
    );
    err(
        ".def bad ( (Array Int) -- Int ) <> -> drop 0n ;\n",
        "non-exhaustive match: Array",
    );
    err(
        ".def bad ( (Array Int) -- Int )\n  < 0n > -> drop 0n,\n  < 0n > -> drop 1n,\n  _ -> drop 0n ;\n",
        "redundant pattern",
    );
    err(
        ".def bad ( (Array Int) -- Int )\n  < _ > -> drop 0n,\n  < 0n > -> drop 0n,\n  _ -> drop 0n ;\n",
        "redundant pattern",
    );
    err(
        ".def bad ( (Array Bool) -- Bool )\n  < true > -> drop true,\n  < false > -> drop false,\n  < _ > -> drop false ;\n",
        "redundant pattern",
    );
    err(
        ".def bad ( (Array Int) Bool -- Bool )\n  < _ > _ -> drop2 true,\n  < 0n > true -> drop2 false ;\n",
        "redundant pattern",
    );
    ok(".def wider ( (Array Int) -- Int )\n  < 0n > -> drop 0n,\n  < _ > -> drop 1n,\n  _ -> drop 0n ;\n");
    err(
        ".def bad ( (Array Int) -- Int )\n  < 0 > -> drop 0n,\n  _ -> drop 0n ;\n",
        "type mismatch: expected Num, found Int",
    );
    err(
        ".def bad ( Int -- Int ) <> -> drop 0n, _ -> ;\n",
        "type mismatch: expected (Array _), found Int",
    );
    err(
        ".def bad ( (Array Int) -- Int ) < a a > -> a, _ -> drop 0n ;\n",
        "expected pattern",
    );
}

#[test]
fn one_head_can_implement_several_classes() {
    ok(
        ".data Box a | Mk a ;\n\n.class Comparable a .eq ( a a -- Bool ) ;\n\n.class Sortable a .compare ( a a -- Bool ) ;\n\n.def eqBox ( (Box a) (Box a) -- Bool ) drop drop true ;\n\n.def cmpBox ( (Box a) (Box a) -- Bool ) drop drop true ;\n\n.impl Comparable, Sortable (Box a) .eq eqBox .compare cmpBox ;\n\n.def useEq ( (Box Int) (Box Int) -- Bool ) eq ;\n\n.def useCmp ( (Box Int) (Box Int) -- Bool ) compare ;\n",
    );
    err(
        ".data Box a | Mk a ;\n\n.class Comparable a .eq ( a a -- Bool ) ;\n\n.class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;\n\n.def eqBox ( (Box a) (Box a) -- Bool ) drop drop true ;\n\n.def mapBox ( (Box a) (a -- b) -- (Box b) ) drop Mk ;\n\n.impl Comparable, Mappable (Box a) .eq eqBox .map mapBox ;\n",
        "kind mismatch: expected Type -> Type, found Type",
    );
}

#[test]
fn an_instance_word_must_cover_the_method() {
    err(
        ".data Pair a b .frs a .snd b ;\n\n.class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;\n\n.def mapLeft ( (Pair a b) (a -- c) -- (Pair c b) ) [ Pair>> ] dip swap [ call ] dip Pair ;\n\n.impl Mappable (Pair a) .map mapLeft ;\n",
        "Mappable (Pair a) method map: type mismatch: expected _, found a",
    );
    ok(
        ".data Pair a b .frs a .snd b ;\n\n.class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;\n\n.def mapRight ( (Pair a b) (b -- c) -- (Pair a c) ) [ Pair>> ] dip call Pair ;\n\n.impl Mappable (Pair a) .map mapRight ;\n\n.def use ( (Pair Int Str) (Str -- Bool) -- (Pair Int Bool) ) map ;\n",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.class Comparable a .eq ( a a -- Bool ) ;\n\n.class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;\n\n.def mapCmp ( Comparable b => (Maybe a) (a -- b) -- (Maybe b) ) drop drop Nothing ;\n\n.impl Mappable Maybe .map mapCmp ;\n",
        "Mappable Maybe method map: ambiguous constraint Comparable b",
    );
}

#[test]
fn a_superclass_constraint_brings_the_method() {
    ok(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.class Eq a => Ord a .compare ( a a -- Bool ) ;\n\n.class Ord a => Sort a .sort ( a -- a ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.def cmpInt ( Int Int -- Bool ) drop drop true ;\n\n.def sortInt ( Int -- Int ) dup drop ;\n\n.impl Eq Int .eq eqInt ;\n\n.impl Ord Int .compare cmpInt ;\n\n.impl Sort Int .sort sortInt ;\n\n.def both ( Sort a => a a -- Bool ) eq ;\n\n.def use ( Int Int -- Bool ) both ;\n\n.def exact ( Eq a, Ord a => a a -- Bool ) eq ;\n",
    );
    ok(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.class Show a .show ( a -- Str ) ;\n\n.class Eq a, Show a => Both a .id ( a -- a ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.def showInt ( Int -- Str ) drop \"n\" ;\n\n.def idInt ( Int -- Int ) dup drop ;\n\n.impl Eq Int .eq eqInt ;\n\n.impl Show Int .show showInt ;\n\n.impl Both Int .id idInt ;\n\n.def both ( Both a => a a -- Bool ) eq ;\n\n.def shown ( Both a => a -- Str ) show ;\n",
    );
    ok(
        ".data Box a | Mk a ;\n\n.class Eq a .eq ( a a -- Bool ) ;\n\n.class Eq a => Ord a .compare ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.def eqBox ( Eq a => (Box a) (Box a) -- Bool ) drop drop true ;\n\n.def cmpBox ( (Box a) (Box a) -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n\n.impl Eq (Box a) .eq eqBox ;\n\n.impl Ord (Box a) .compare cmpBox ;\n\n.def both ( Ord (Box a) => (Box a) (Box a) -- Bool ) eq ;\n\n.def use ( (Box Int) (Box Int) -- Bool ) both ;\n",
    );
    ok(
        ".class Liftable m .pure ( a -- (m a) ) ;\n\n.class Chainable m .bind ( (m a) (a -- (m b)) -- (m b) ) ;\n\n.def step ( Liftable m, Chainable m => a (a -- (m b)) -- (m b) ) swap pure swap bind ;\n\n.def step2 ( Liftable m => Chainable m => a (a -- (m b)) -- (m b) ) swap pure swap bind ;\n",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.class Eq a => Ord a .compare ( a a -- Bool ) ;\n\n.def cmpInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Ord Int .compare cmpInt ;\n",
        "Ord Int has no instance for Eq Int",
    );
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.class Eq a => Ord a .compare ( a a -- Bool ) ;\n\n.def cmp ( a a -- Bool ) drop drop true ;\n\n.impl Ord a .compare cmp ;\n",
        "Ord a has no instance for Eq a",
    );
    ok("\
.class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;

.class Mappable f => Sequenceable f ;

.data Box a | Mk a ;

.def mapBox ( (Box a) (a -- b) -- (Box b) )
  [ Mk>> ] dip call Mk ;

.impl Mappable Box .map mapBox ;

.impl Sequenceable Box ;

.def use ( Sequenceable f => (f Int) (Int -- Bool) -- (f Bool) ) map ;
");
    ok("\
.class Eq a .eq ( a a -- Bool ) ;

.class Eq a => Law a ;

.def eqInt ( Int Int -- Bool ) drop drop true ;

.impl Eq Int .eq eqInt ;

.impl Law Int ;

.def use ( Law a => a a -- Bool ) eq ;
");
    err(
        "\
.class Wrappable f .wrap ( a -- (f a) ) ;

.data Box a | Mk a ;

.def wrapBox ( a -- (Box a) ) Mk ;

.impl Wrappable Box .wrap wrapBox ;

.class Walk t .step ( f a. Wrappable f => (t a) -- (f (t a)) ) ;

.def stepBox ( f a. (Box a) -- (f (Box a)) ) drop Mk ;

.impl Walk Box .step stepBox ;
",
        "Walk Box method step: type mismatch: expected Wrappable f, found no constraint",
    );
    err(
        "\
.class Eq a => Eq a .eq ( a a -- Bool ) ;
",
        "cyclic superclass: Eq",
    );
    err(
        "\
.class Missing a => Ord a .compare ( a a -- Bool ) ;
",
        "undefined class Missing",
    );
    err(
        "\
.class Eq a .eq ( a a -- Bool ) ;

.class Eq b => Ord a .compare ( a a -- Bool ) ;
",
        "type variable b is not quantified",
    );
    err(
        "\
.class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;

.class Mappable f => Bad f .id ( f -- f ) ;
",
        "kind mismatch: expected Type -> Type, found Type",
    );
    err(
        "\
.class Eq a .eq ( a a -- Bool ) ;

.class Eq a, Eq a => Ord a .compare ( a a -- Bool ) ;
",
        "duplicate definition Eq",
    );
    ok("\
.class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;

.class Mappable f => Left f ;

.class Mappable f => Right f ;

.class Left f, Right f => Both f ;

.data Box a | Mk a ;

.def mapBox ( (Box a) (a -- b) -- (Box b) )
  [ Mk>> ] dip call Mk ;

.impl Mappable Box .map mapBox ;

.impl Left Box ;

.impl Right Box ;

.impl Both Box ;

.def use ( Both f => (f Int) (Int -- Bool) -- (f Bool) ) map ;
");
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n\n.class Eq a => Ord a .compare ( a a -- Bool ) ;\n\n.class Eq a => Show a .show ( a -- Str ) ;\n\n.def bad ( Ord a, Show a => a a -- Bool ) eq ;\n",
        "incoherent instance",
    );
}

#[test]
fn a_place_reads_writes_and_binds() {
    ok("\
.var base ( Num ) 10 ;

.def seed ( -- Num ) base ;

.var scale ( Num ) seed ;

.def read ( -- Num ) base ;

.def write ( Num -- ) .base = ;

.def poke ( Num -- Num )
  .base =
  4 .base =
  base ;

.def nest ( -- Num )
  20 .base :
  3 .scale :
  base ;
");
    err(".var base ( Num ) base ;\n", "variable base is not ready");
    err(
        ".var early ( Num ) read ;\n\n.def read ( -- Num ) early ;\n",
        "variable early is not ready",
    );
    err(
        ".def read ( -- Num ) later ;\n\n.var early ( Num ) read ;\n\n.var later ( Num ) 1 ;\n",
        "variable later is not ready",
    );
    err(
        ".def mid ( -- Num ) read ;\n\n.def read ( -- Num ) early ;\n\n.var early ( Num ) mid ;\n",
        "variable early is not ready",
    );
    ok("\
.var base ( Num ) 1 ;

.def read ( -- Num ) base ;

.var early ( Num ) read ;
");
    err(
        ".var base ( Num ) [ base ] call ;\n",
        "variable base is not ready",
    );
    err(
        ".run 1 .base = ;\n.var base ( Num ) 0 ;\n",
        "variable base is not ready",
    );
    err(
        ".var base ( Num ) scale ;\n\n.var scale ( Num ) 1 ;\n",
        "variable scale is not ready",
    );
    err(".def w ( Num -- ) .missing = ;\n", "no variable missing");
    err(".var base ( a ) 0 ;\n", "type variable a is not quantified");
}

#[test]
fn an_imported_place_opens_its_writer_and_binder() {
    let provider = parse("..var base ( Num ) 10 ;\n", ParseMode::Source).unwrap();
    let known = vec![super::KnownModule::new("Lib".to_string(), provider.clone())];
    let check_import = |source: &str| {
        let module = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &module,
            &[super::ResolvedImport {
                provider: &provider,
                import: &module.imports[0],
                known: &known,
            }],
        )
    };
    check_import(".use \"Lib\" base ;\n\n.def use ( Num -- Num ) .base = base ;\n").unwrap();
    check_import(".use \"Lib\" base .floor ;\n\n.def use ( Num -- Num ) .floor = floor ;\n")
        .unwrap();
    check_import(".use \"Lib\" .Box ;\n\n.def use ( Num -- Num ) .Box/base = Box/base ;\n").unwrap();
    check_import(".use \"Lib\" * ;\n\n.def use ( Num -- Num ) .base = base ;\n").unwrap();
    let missing = check_import(".use \"Lib\" ;\n\n.def use ( Num -- ) .base = ;\n").unwrap_err();
    assert_eq!(missing.message, "no variable base");
}

#[test]
fn quotation_arithmetic_follows_signatures() {
    // Row-polymorphic quotations survive dup / keep / dip / cons at multiple depths.
    ok(".def dupKeep ( a (a -- Bool) -- a (a -- Bool) Bool a ) dup2 keep ;");
    ok(".def dupCons ( Num -- ( -- Num ) ( -- Num Num ) ) [ 1 ] dup rot swap cons ;");
    ok(".def dupConsCall ( a (a -- Bool) -- ( -- Bool ) Bool ) cons dup call ;");
    ok(".def dupConsTwice ( a (a -- Bool) -- Bool Bool ) cons dup call swap call ;");
    ok(".def nestedCall ( a b. a (a -- b) -- b ) [ [ call ] call ] call ;");
    ok(".def compose ( a b c. (a -- b) (b -- c) -- (a -- c) ) .g : .f : [ f call g call ] ;");
    ok(".def composeCons ( a b c. (a -- b) (b -- c) -- (a -- c) ) [ [ call ] dip call ] cons cons ;");
    ok(".def higher ( a b. ((a -- b) -- b) (a -- b) -- b ) swap call ;\n\n.foreign nadd ( Num Num -- Num ) ;\n.def useHigher ( -- Num ) [ 1 swap call ] [ 2 nadd ] higher ;");

    // Framing: a narrower polymorphic quotation satisfies a wider frame, never the reverse.
    ok(".def dropAsNip ( -- (Num Num -- Num) ) [ drop ] ;");
    ok(".def liftParam ( (Num -- ) -- (Num Num -- Num) ) dup drop ;");
    ok(".def liftBoth ( -- (Num -- ) (Num Num -- Num) ) [ drop ] dup ;");
    ok(".def liftQuote ( Num -- (Num -- Num Num) ) quote ;");
    ok(".def closedFromPoly ( (Num -- Num) -- ( . Num -- . Num ) ) dup drop ;");
    err(".def bad ( -- (Num -- ) ) [ nip ] ;", "stack underflow");
    err(
        ".def bad ( (Num Num -- Num) -- (Num -- ) ) dup drop ;",
        "stack underflow",
    );
    err(
        ".foreign takesDrop ( (Num -- ) -- Unit ) ;\n.def bad ( -- Unit ) [ nip ] takesDrop ;",
        "stack underflow",
    );
    err(
        ".def bad ( ( . Num -- . Num ) -- (Num -- Num) ) dup drop ;",
        "type mismatch: expected ., found .._",
    );

    // Symmetric join in `if` and arrays, without mutating a retained `dup` copy.
    ok(".def join1 ( Bool -- (Num Num -- Num) ) [ [ drop ] ] [ [ nip ] ] if ;");
    ok(".def join2 ( Bool -- (Num Num -- Num) ) [ [ nip ] ] [ [ drop ] ] if ;");
    err(
        ".def badJoin ( Bool -- (Num -- ) ) [ [ nip ] ] [ [ drop ] ] if ;",
        "stack underflow",
    );
    ok(".def keepDup ( Bool -- (Num -- ) (Num Num -- Num) ) [ drop ] dup rot [ drop [ nip ] ] [ ] if ;");
    ok(".def arr1 ( -- (Array (Num Num -- Num)) ) < [ drop ] [ nip ] > ;");
    ok(".def arr2 ( -- (Array (Num Num -- Num)) ) < [ nip ] [ drop ] > ;");

    // Deferred field access inside quotations (chained, returned, mapped, updated).
    ok(".data Person .name Str .age Num ;\n.data Box .inner Person .tag Num ;\n.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;\n.foreign nadd ( Num Num -- Num ) ;\n.def chain ( Box -- Str ) [ inner>> name>> ] call ;\n.def getter ( -- (Person -- Str) ) [ name>> ] ;\n.def names ( (Array Person) -- (Array Str) ) [ name>> ] amap ;\n.def bump ( Person -- Person ) [ dup age>> 1 nadd >>age ] call ;");

    // Uninstantiated `[ call ]` still fails arity check.
    err(
        ".def bad ( ..s -- ..s ) [ call ] drop ;",
        "quotation arity is not known",
    );
    err(
        ".def bad ( ..s (..s -- ..t) -- ..t ) call ;",
        "quotation arity is not known",
    );

    // Two branches calling HOFs that require row-polymorphic quotations do not leak skolems.
    ok("\
.foreign runA ( (Array a) (a -- b) Num Num -- (Array b) ) ;
.foreign runB ( (Array a) (a -- b) Num -- (Array b) ) ;
.def chooseRun ( (Array a) (a -- b) Num Bool -- (Array b) )
  [ 0 swap runA ] [ runB ] if ;
.def arrayRun ( -- (Array ((Array Num) (Num -- Num) Num -- (Array Num))) )
  < [ 0 swap runA ] [ runB ] > ;
");

    // Self-referential and higher-rank quotations defer until their consumer shapes the stack.
    ok("\
.def loop ( a (a -- Bool) (a -- a) -- a )
  [ dup2 call ] dip swap
  [ swapd [ call ] keep swapd loop ]
  [ drop2 ] if ;

.def dupCallFn ( -- (( -- Bool ) -- ( -- Bool ) Bool) )
  [ dup call ] ;

.def nestedDefer ( -- Bool )
  [ true ] 1 [ [ dup call ] dip ] call drop nip ;
");
    err(".def badSelf ( -- ) [ dup call ] drop ;", "occurs check failed");
    err(
        ".def badNestedSelf ( -- ) [ [ dup call ] dip ] drop ;",
        "occurs check failed",
    );
    err(
        ".def badSelfReturn ( -- (( -- Bool ) -- Bool) ) [ dup call ] ;",
        "occurs check failed",
    );
}

#[test]
fn constructor_unpack_and_instance_context() {
    // Full Sum newtype monoid with `.impl Number a => Semigroup, Monoid (Sum a) ... ;` and `Sum>>`.
    ok("\
.foreign nadd ( Num Num -- Num ) ;
.foreign iadd ( Int Int -- Int ) ;

.class Number a .add ( a a -- a ) .zero ( -- a ) ;

.def zeroNum ( -- Num ) 0 ;
.def zeroInt ( -- Int ) 0n ;

.impl Number Num .add nadd .zero zeroNum ;

.impl Number Int .add iadd .zero zeroInt ;

.class Semigroup a .concat ( a a -- a ) ;

.class Semigroup a => Monoid a .empty ( -- a ) ;

.newtype Sum a = a ;

.def concatSum ( Number a => (Sum a) (Sum a) -- (Sum a) )
  [ Sum>> ] dip Sum>> add Sum ;

.def emptySum ( Number a => -- (Sum a) )
  zero Sum ;

.impl Number a => Semigroup, Monoid (Sum a) .concat concatSum .empty emptySum ;

.def sumPair ( Number a => a a -- a )
  [ Sum ] dip Sum concat Sum>> ;

.def sumZeroNum ( -- Num ) empty Sum>> ;

.def sumZeroInt ( -- Int ) empty Sum>> ;
");

    // Product unpacking: 2 fields, 1 field regular data, 0 fields.
    ok("\
.data Pair a b .fst a .snd b ;
.data Box a | Box a ;
.data Token | Token ;

.def swapPair ( (Pair a b) -- (Pair b a) ) Pair>> swap Pair ;

.def unbox ( (Box a) -- a ) Box>> ;

.def dropToken ( Token -- ) Token>> ;
");

    // Multi-constructor unpack is rejected unless narrowed by a clause arm.
    err(
        ".data Maybe a | Nothing | Just a ;\n\n.def bad ( (Maybe Num) -- Num ) Just>> ;\n",
        "Just is one of several constructors",
    );
    ok("\
.data Maybe a | Nothing | Just a ;

.def orZero ( (Maybe Num) -- Num )
  Nothing -> drop 0,
  Just -> Just>> ;
");

    // Instance header context restricts even marker classes with no methods.
    ok("\
.class Number a .zero ( -- a ) ;
.def zeroNum ( -- Num ) 0 ;
.impl Number Num .zero zeroNum ;

.class Numeric a ;
.newtype Sum a = a ;
.impl Number a => Numeric (Sum a) ;

.def requireNumeric ( Numeric a => a -- a ) dup drop ;

.def okNum ( Num -- (Sum Num) ) Sum requireNumeric ;
");
    err(
        "\
.class Number a .zero ( -- a ) ;
.def zeroNum ( -- Num ) 0 ;
.impl Number Num .zero zeroNum ;

.class Numeric a ;
.newtype Sum a = a ;
.impl Number a => Numeric (Sum a) ;

.def requireNumeric ( Numeric a => a -- a ) dup drop ;

.def badStr ( Str -- (Sum Str) ) Sum requireNumeric ;
",
        "no instance for Numeric (Sum Str)",
    );

    // Instance header context must entail every method's own constraints.
    err(
        "\
.class Number a .add ( a a -- a ) ;
.class Show a .show ( a -- Str ) ;
.class Semigroup a .concat ( a a -- a ) ;
.newtype Sum a = a ;
.def concatSum ( Number a => (Sum a) (Sum a) -- (Sum a) )
  [ Sum>> ] dip Sum>> add Sum ;
.impl Show a => Semigroup (Sum a) .concat concatSum ;
",
        "Semigroup (Sum a) method concat: no instance for Number a",
    );

    // `.impl Semigroup a => Semigroup, Monoid (Maybe a)` works even though `emptyMaybe` has no `Semigroup a` constraint itself.
    ok("\
.foreign sconcat ( Str Str -- Str ) ;
.class Semigroup a .concat ( a a -- a ) ;
.class Semigroup a => Monoid a .empty ( -- a ) ;
.impl Semigroup Str .concat sconcat ;

.data Maybe a | Nothing | Just a ;
.def concatMaybe ( Semigroup a => (Maybe a) (Maybe a) -- (Maybe a) )
  Nothing _ -> nip,
  _ Nothing -> drop,
  Just Just -> [ Just>> ] bia concat Just ;
.def emptyMaybe ( -- (Maybe a) ) Nothing ;

.impl Semigroup a => Semigroup, Monoid (Maybe a) .concat concatMaybe .empty emptyMaybe ;

.def okStr ( -- (Maybe Str) ) empty ;
");
    err(
        "\
.foreign sconcat ( Str Str -- Str ) ;
.class Semigroup a .concat ( a a -- a ) ;
.class Semigroup a => Monoid a .empty ( -- a ) ;
.impl Semigroup Str .concat sconcat ;

.data Maybe a | Nothing | Just a ;
.def concatMaybe ( Semigroup a => (Maybe a) (Maybe a) -- (Maybe a) )
  Nothing _ -> nip,
  _ Nothing -> drop,
  Just Just -> [ Just>> ] bia concat Just ;
.def emptyMaybe ( -- (Maybe a) ) Nothing ;

.impl Semigroup a => Semigroup, Monoid (Maybe a) .concat concatMaybe .empty emptyMaybe ;

.def badNum ( -- (Maybe Num) ) empty ;
",
        "no instance for Monoid (Maybe Num)",
    );
}

#[test]
fn newtype_instance_forwarding_checks_and_rejects_bad_heads() {
    // Monomorphic, polymorphic, superclass entailment, chained newtypes, higher-kinded, and multi-param.
    ok("\
.foreign neq ( Num Num -- Bool ) ;
.foreign ncmp ( Num Num -- Num ) ;
.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;

.class Eq a .eq ( a a -- Bool ) ;

.class Eq a => Ord a .compare ( a a -- Num ) ;

.impl Eq Num .eq neq ;

.impl Ord Num .compare ncmp ;

.newtype Age = Num ;
.impl Eq, Ord Age == ;

.newtype Inner = Age ;
.impl Eq Inner == ;

.newtype Sum a = a ;
.impl Eq a => Eq (Sum a) == ;
.impl Ord a => Ord (Sum a) == ;

.newtype OrdOnly a = a ;
.impl Ord a => Eq, Ord (OrdOnly a) == ;

.class Functor f .map ( (f a) (a -- b) -- (f b) ) ;

.impl Functor Array .map amap ;

.newtype Stack a = (Array a) ;
.impl Functor Stack == ;

.data Either a b | Left a | Right b ;
.def mapEither ( (Either e a) (a -- b) -- (Either e b) )
  Left _ -> drop Left>> Left,
  Right _ -> [ Right>> ] dip call Right ;
.impl Functor (Either e) .map mapEither ;

.newtype FMap k v = (Either k v) ;
.impl Functor (FMap k) == ;

.class Tagged t a .tagOf ( t a -- t ) ;
.def tagNum ( t Num -- t ) drop ;
.impl Tagged t Num .tagOf tagNum ;

.newtype Label = Str ;
.newtype Id = Num ;
.impl Tagged Label Id == ;

.def useAge ( Age Age -- Bool Num ) dup2 eq [ compare ] dip swap ;

.def useInner ( Inner Inner -- Bool ) eq ;

.def useSum ( Ord a => (Sum a) (Sum a) -- Bool Num ) dup2 eq [ compare ] dip swap ;

.def useOrdOnly ( (OrdOnly Num) (OrdOnly Num) -- Bool ) eq ;

.def useStack ( (Stack Num) -- (Stack Num) ) [ dup drop ] map ;

.def useFMap ( (FMap Str Num) -- (FMap Str Num) ) [ dup drop ] map ;

.def useTagged ( Label Id -- Label ) tagOf ;
");

    // Non-newtype data type is rejected.
    err(
        "\
.class Eq a .eq ( a a -- Bool ) ;
.data Box a | Box a ;
.impl Eq a => Eq (Box a) == ;
",
        "cannot forward Eq (Box a) through a newtype",
    );

    // Higher-kinded forwarding requires eta-reducible inner type constructor.
    err(
        "\
.class Functor f .map ( (f a) (a -- b) -- (f b) ) ;
.newtype Sum a = a ;
.impl Functor Sum == ;
",
        "cannot forward Functor Sum through a newtype",
    );
    err(
        "\
.class Functor f .map ( (f a) (a -- b) -- (f b) ) ;
.data Pair a b .fst a .snd b ;
.newtype Diag a = (Pair a a) ;
.impl Functor Diag == ;
",
        "cannot forward Functor Diag through a newtype",
    );

    // Explicit context is required for polymorphic newtypes.
    err(
        "\
.class Eq a .eq ( a a -- Bool ) ;
.newtype Sum a = a ;
.impl Eq (Sum a) == ;
",
        "Eq (Sum a) has no instance for Eq a",
    );

    // Underlying monomorphic instance must exist.
    err(
        "\
.class Eq a .eq ( a a -- Bool ) ;
.newtype Age = Num ;
.impl Eq Age == ;
",
        "Eq Age has no instance for Eq Num",
    );

    // Superclass instance for the newtype itself is still required.
    err(
        "\
.foreign neq ( Num Num -- Bool ) ;
.foreign ncmp ( Num Num -- Num ) ;
.class Eq a .eq ( a a -- Bool ) ;
.class Eq a => Ord a .compare ( a a -- Num ) ;
.impl Eq Num .eq neq ;
.impl Ord Num .compare ncmp ;
.newtype Age = Num ;
.impl Ord Age == ;
",
        "Ord Age has no instance for Eq Age",
    );

    // Exported newtype instance requires the newtype constructor to be exported (not `.opaque`).
    err(
        "\
.foreign seq ( Str Str -- Bool ) ;
..class Eq a .eq ( a a -- Bool ) ;
.impl Eq Str .eq seq ;
..opaque UserId = Str ;
.impl Eq UserId == ;
",
        "newtype instance Eq UserId needs constructor UserId",
    );

    // Private newtype may still forward privately.
    ok("\
.foreign seq ( Str Str -- Bool ) ;
.class Eq a .eq ( a a -- Bool ) ;
.impl Eq Str .eq seq ;
.newtype UserId | MkUserId Str ;
.impl Eq UserId == ;
.def same ( UserId UserId -- Bool ) eq ;
");
}

#[test]
fn local_mutable_variables_declare_update_and_reject_errors() {
    // Inferred and annotated local variables, mutation, and quotation capture.
    ok("\
.foreign nadd ( Num Num -- Num ) ;
.data Maybe a | Nothing | Just a ;

.def count ( -- Num )
  0 .x :
  x 1 nadd .x =
  x ;

.def annotated ( -- (Maybe Num) )
  Nothing .slot ( Maybe Num ) :
  42 Just .slot =
  slot ;

.def captured ( -- Num )
  0 .acc :
  [ acc 10 nadd .acc = ] call
  acc ;

.def shadowedInQuote ( -- Num Num )
  1 .x :
  [ 2 .x : x ] call
  x ;
");

    // Duplicate variable in the same scope.
    err(
        ".def bad ( -- Num ) 0 .x : 1 .x : x ;",
        "duplicate definition x",
    );

    // Updating undefined name or word name fails with PL0135.
    err_code(
        ".def bad ( -- ) 1 .missing = ;",
        "PL0135",
        "no variable missing",
    );
    err_code(
        ".def helper ( -- Num ) 1 ;\n.def bad ( -- ) 2 .helper = ;",
        "PL0135",
        "no variable helper",
    );

    // Type mismatches on annotation or update, and stack underflow.
    err(
        ".def bad ( -- Num ) \"hi\" .x ( Num ) : x ;",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".def bad ( -- Num ) 0 .x : \"hi\" .x = x ;",
        "type mismatch: expected Num, found Str",
    );
    err(".def bad ( -- ) .x : ;", "stack underflow");
    err(".def bad ( -- ) 0 .x : .x = ;", "stack underflow");
}

#[test]
fn local_words_support_recursion_and_enclosing_scope_capture() {
    ok("\
.foreign nadd ( Num Num -- Num ) ;
.data Maybe a | Nothing | Just a ;
.class Eq a .eq ( a a -- Bool ) ;

.def withHelper ( Num -- Num )
  .def inc ( Num -- Num ) 1 nadd ;
  inc inc ;

.def withRecursion ( Int -- Int )
  .def loop ( Int -- Int )
    0n -> drop 1n,
    _ -> loop ;
  loop ;

.def withMatchHelper ( (Maybe Num) -- Num )
  .def orZero ( (Maybe Num) -- Num )
    Nothing -> drop 0,
    Just -> Just>> ;
  orZero ;

.def captureTyVar ( a. a -- a )
  .def keepA ( a -- a ) dup drop ;
  keepA ;

.def captureConstraint ( a. Eq a => a a -- Bool )
  .def same ( a a -- Bool ) eq ;
  same ;

.def ownConstraint ( a. Eq a => a a -- Bool )
  .def sameAny ( b. Eq b => b b -- Bool ) eq ;
  sameAny ;

.def captureLocalVar ( Num -- Num )
  10 .k :
  .def addK ( Num -- Num ) k nadd ;
  .def bumpK ( -- ) k 1 nadd .k = ;
  bumpK addK ;
");

    // Duplicate local word in same scope.
    err(
        ".def bad ( Num -- Num )\n  .def f ( Num -- Num ) dup drop ;\n  .def f ( Num -- Num ) dup drop ;\n  f ;",
        "duplicate definition f",
    );

    // Local word does not escape to sibling words.
    err(
        ".def first ( Num -- Num )\n  .def helper ( Num -- Num ) dup drop ;\n  helper ;\n.def second ( Num -- Num ) helper ;",
        "undefined word helper",
    );

    // Local word body is checked against its signature.
    err(
        ".def bad ( Num -- Num )\n  .def wrong ( Num -- Str ) dup drop ;\n  wrong drop 0 ;",
        "type mismatch: expected Str, found Num",
    );
}

#[test]
fn stack_computed_words_and_poly_word_needs_quote() {
    // Top-level and local stack-computed words via `cons`.
    ok("\
.foreign nadd ( Num Num -- Num ) ;

.def add1 ( Num -- Num ) = 1 [ nadd ] cons ;

.def useTop ( Num -- Num ) add1 ;

.def useLocal ( Num -- Num )
  .def add2 ( Num -- Num ) = [ 2 nadd ] ;
  add2 ;
");

    // Regular word `.def name ( ... ) body ;` at top level allows `=>` constraints.
    ok("\
.class Eq a .eq ( a a -- Bool ) ;
.def same ( Eq a => a a -- Bool ) eq ;
");

    // Stack-computed word with wrong quotation type or empty stack fails.
    err(
        ".foreign nadd ( Num Num -- Num ) ;\n.def bad ( Str -- Str ) = 1 [ nadd ] cons ;",
        "type mismatch: expected Num, found Str",
    );
    err(".def bad ( Num -- Num ) = ;", "stack underflow");

    // PL0150: top-level stack-computed word with `=>` constraints.
    err_code(
        ".class Eq a .eq ( a a -- Bool ) ;\n.def bad ( Eq a => a a -- Bool ) = 0 [ drop eq ] cons ;",
        "PL0150",
        "polymorphic word bad needs a literal quotation",
    );

    // PL0150: local stack-computed word with `=>` constraints.
    err_code(
        ".class Eq a .eq ( a a -- Bool ) ;\n.def outer ( -- )\n  .def bad ( Eq a => a a -- Bool ) = [ eq ] ; ;",
        "PL0150",
        "polymorphic word bad needs a literal quotation",
    );
}

#[test]
fn local_types_work_inside_words_and_reject_escaping() {
    // Local data (sum + named-field product), local newtype, and local synonym.
    ok("\
.foreign nadd ( Num Num -- Num ) ;

.def useLocalData ( Num -- Num )
  .data Step | Done Num | More Num ;
  .data Point .x Num .y Num ;
  dup 1 nadd Point
  dup x>> swap y>> nadd
  Done
  [ Done -> Done>>, More -> More>> ] call ;

.def useLocalNewtype ( Num -- Num )
  .newtype Tag | MkTag Num ;
  MkTag MkTag>> ;

.def useLocalSynonym ( Num -- Num )
  .alias Score = Num ;
  .def bump ( Score -- Score ) 1 nadd ;
  .s ( Score ) :
  s bump ;
");

    // PL0149: local data type escapes directly on output stack.
    err_code(
        ".def bad ( Num -- a )\n  .data Box | Mk Num ;\n  Mk ;",
        "PL0149",
        "local type Box escapes its scope",
    );

    // PL0149: local data type escapes inside Array.
    err_code(
        ".def bad ( -- (Array a) )\n  .data Box | Mk Num ;\n  < 1 Mk > ;",
        "PL0149",
        "local type Box escapes its scope",
    );

    // PL0149: local data type escapes inside a quotation type.
    err_code(
        ".def bad ( -- (Num -- a) )\n  .data Box | Mk Num ;\n  [ Mk ] ;",
        "PL0149",
        "local type Box escapes its scope",
    );

    // PL0149: local newtype escapes on output stack.
    err_code(
        ".def bad ( Num -- a )\n  .newtype Tag = Num ;\n  Tag ;",
        "PL0149",
        "local type Tag escapes its scope",
    );

    // PL0149: local data type declared inside a quotation escapes from the quotation.
    err_code(
        ".def bad ( -- )\n  [ .data Box | Mk Num ; 1 Mk ] call drop ;",
        "PL0149",
        "local type Box escapes its scope",
    );

    // Local data/synonym cannot redefine builtin types.
    err(
        ".def bad ( -- ) .data Int | Mk Num ; ;",
        "cannot redefine builtin Int",
    );
    err(
        ".def bad ( -- ) .alias Num = Str ; ;",
        "cannot redefine builtin Num",
    );

    // Local type does not remain visible after its enclosing word ends.
    err(
        ".def first ( -- ) .data Local | Mk ; Mk drop ;\n.def second ( -- Local ) Mk ;",
        "undefined type Local",
    );
}

#[test]
fn first_class_match_quotations_work_with_higher_order_words() {
    ok("\
.data Maybe a | Nothing | Just a ;
.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;

.def unwrapAll ( (Array (Maybe Num)) -- (Array Num) )
  [ Just -> Just>>, Nothing -> drop 0 ] amap ;

.def unwrapAllKeep ( (Array (Maybe Num)) -- (Array Num) )
  [ (Just _) -> Just>>, Nothing -> drop 0 ] amap ;

.def callDirect ( (Maybe Num) -- Num )
  [ Just -> Just>>, Nothing -> drop 0 ] call ;

.def multiSlot ( Int Int -- Int )
  [ 0n _ -> nip, _ _ -> drop ] call ;

.def returnMatchQuote ( -- ( (Maybe Num) -- Num ) )
  [ Just -> Just>>, Nothing -> drop 0 ] ;

.def inIf ( Bool -- ( (Maybe Num) -- Num ) )
  [ [ Just -> Just>>, Nothing -> drop 0 ] ]
  [ [ (Just _) -> drop 1, Nothing -> drop 0 ] ]
  if ;
");

    // Exhaustiveness, redundancy, and arm type agreement inside match quotations.
    err(
        ".data Maybe a | Nothing | Just a ;\n.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;\n.def bad ( (Array (Maybe Num)) -- (Array Num) ) [ Just -> Just>> ] amap ;",
        "non-exhaustive match: Nothing",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) -- Num )\n  [ Nothing -> drop 0, Nothing -> drop 1, Just -> Just>> ] call ;",
        "redundant pattern",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) -- Num )\n  [ Just -> Just>>, Nothing -> drop \"nope\" ] call ;",
        "type mismatch: expected Str, found Num",
    );
}

#[test]
fn inline_instance_method_quotations_check_and_synthesize() {
    // Inline normal quotation, inline match quotation, instance context, HKT, and mixed methods.
    let source = "\
.data Maybe a | Nothing | Just a ;
.data Box a | Mk a ;
.class Eq a .eq ( a a -- Bool ) ;
.class Functor f .map ( (f a) (a -- b) -- (f b) ) ;
.class Show a .show ( a -- Str ) ;

.impl Eq Bool
  .eq [
    true true -> drop2 true,
    false false -> drop2 true,
    _ _ -> drop2 false
  ] ;

.impl Eq Int
  .eq [ drop drop true ] ;

.impl Eq a => Eq (Box a)
  .eq [ Mk Mk -> [ Mk>> ] bia eq ] ;

.impl Functor Maybe
  .map [
    Nothing _ -> drop2 Nothing,
    Just _ -> [ Just>> ] dip call Just
  ] ;

.def showBool ( Bool -- Str ) true -> drop \"true\", false -> drop \"false\" ;

.impl Eq, Show Str
  .eq [ drop drop true ]
  .show [ dup drop ] ;

.def useBool ( Bool Bool -- Bool ) eq ;
.def useBox ( (Box Bool) (Box Bool) -- Bool ) eq ;
.def useMaybe ( (Maybe Int) -- (Maybe Int) ) [ dup drop ] map ;
.def useStr ( Str Str -- Bool Str ) dup2 eq [ show ] dip rot drop swap ;
";
    let module = parse(source, ParseMode::Source).unwrap();
    let checked = super::check_with_imports(&module, &[]).unwrap();
    assert!(!checked.synth_sigs.is_empty());

    // Inline method quotation with wrong type fails cleanly.
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n.impl Eq Bool .eq [ drop drop 0 ] ;",
        "type mismatch: expected Bool, found Num",
    );

    // Inline match method quotation with non-exhaustive match fails cleanly.
    err(
        ".class Eq a .eq ( a a -- Bool ) ;\n.impl Eq Bool .eq [ true true -> drop2 true ] ;",
        "non-exhaustive match: false true, false false, true false",
    );
}

#[test]
fn top_level_exec_and_module_variable_readiness() {
    // Top-level exec initializes annotated & inferred vars, calls words, mutates vars, ends empty.
    let source = "\
.foreign nadd ( Num Num -- Num ) ;
.var counter ( Num ) 10 ;
.var limit ( Num ) 20 ;

.def bump ( Num -- ) counter nadd .counter = ;

.run 5 bump ;
.run counter limit nadd .counter = ;
";
    let module = parse(source, ParseMode::Source).unwrap();
    let _checked = super::check_with_imports(&module, &[]).unwrap();

    // Top-level exec leaving a value on the stack fails.
    err(".run 1 2 ;", "type mismatch: expected ., found . Num Num");

    // Top-level exec underflowing stack fails.
    err(".run drop ;", "stack underflow");

    // PL0134 (PlaceNotReady): direct self-use, forward reference, transitive word, mutation before init.
    err_code(
        ".var base ( Num ) base ;",
        "PL0134",
        "variable base is not ready",
    );
    err_code(
        ".var early ( Num ) later ;\n.var later ( Num ) 1 ;",
        "PL0134",
        "variable later is not ready",
    );
    err_code(
        ".def getLater ( -- Num ) later ;\n.var early ( Num ) getLater ;\n.var later ( Num ) 1 ;",
        "PL0134",
        "variable later is not ready",
    );
    err_code(
        ".foreign nadd ( Num Num -- Num ) ;\n.run 1 later nadd drop ;\n.var later ( Num ) 1 ;",
        "PL0134",
        "variable later is not ready",
    );
    err_code(
        ".run 1 .x = ;\n.var x ( Num ) 0 ;",
        "PL0134",
        "variable x is not ready",
    );
}

#[test]
fn throw_builtin_diverges_with_any_expected_stack() {
    ok(r#"
.data Maybe a | Just a | Nothing ;

.def fromJust ( ( Maybe a ) -- a )
  Just -> Just>>,
  _ -> "fromJust :: value is Nothing" throw ;

.def abort ( Str -- ) throw ;
.def fail ( Str -- a ) throw ;
.def boom ( -- Num Str ) "boom" throw ;
.def guardIf ( Bool Num -- Num )
  swap [ ] [ "failed" throw ] if ;
.def guardIfLeft ( Bool Num -- Num )
  swap [ "failed" throw ] [ ] if ;
.def bothThrow ( Bool -- a )
  [ "yes" throw ] [ "no" throw ] if ;
.def matchQuote ( ( Maybe a ) -- a )
  [ Just -> Just>>, _ -> "missing" throw ] call ;
.def matchQuoteReversed ( ( Maybe a ) -- a )
  [ Nothing -> "missing" throw, Just -> Just>> ] call ;
.def inDip ( Num -- Num ) [ "boom" throw ] dip ;
.def inBi ( Num -- Num Str ) [ ] [ "boom" throw ] bi ;
.def deadCodeAfterThrow ( -- Num ) "boom" throw 1 ;
"#);

    err(
        ".def bad ( -- a ) 123 throw ;",
        "type mismatch: expected Str, found Num",
    );
    err(".def underflow ( -- a ) throw ;", "stack underflow");
    err(
        ".def throw ( Str -- ) drop ;",
        "cannot redefine builtin throw",
    );
}

#[test]
fn pattern_binders_and_spill_are_rejected_by_parser() {
    err(".def bad ( Num -- Num ) x -> x ;", "expected term");
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) -- Num ) (Just x) -> x, Nothing -> drop 0 ;",
        "expected pattern",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) -- Num ) (Just ..) -> , Nothing -> drop 0 ;",
        "expected pattern",
    );
    err(
        ".data Pair a b .frs a .snd b ;\n.def bad ( (Pair Num Num) -- Num ) (Pair a b) -> a ;",
        "expected pattern",
    );
    err(
        ".def bad ( (Array Num) -- Num ) < a b > -> a, _ -> drop 0 ;",
        "expected pattern",
    );
}

#[test]
fn pure_patterns_leave_matched_values_on_the_stack() {
    ok("\
.data Maybe a | Nothing | Just a ;

.def keepNum ( Num -- Num )
  0 -> ,
  _ -> ;

.def keepBool ( Bool -- Bool )
  true -> ,
  false -> ;

.def keepStr ( Str -- Str )
  \"hi\" -> ,
  _ -> ;

.def keepUnit ( Unit -- Unit )
  unit -> ;

.def keepNested ( (Maybe Num) -- (Maybe Num) )
  (Just 0) -> ,
  Just -> ,
  Nothing -> ;

.def keepArray ( (Array Num) -- (Array Num) )
  < 0 _ > -> ,
  _ -> ;
");
    // Forgetting to drop a matched literal leaves it on the stack.
    err(
        ".def bad ( Num -- Str ) 0 -> \"zero\", _ -> drop \"other\" ;",
        "type mismatch: expected .._, found Num",
    );
    err(
        ".def bad ( Bool -- Str ) true -> \"yes\", false -> drop \"no\" ;",
        "type mismatch: expected .._, found Bool",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) -- Num ) (Just 0) -> 1, _ -> drop 0 ;",
        "type mismatch: expected .._, found (Maybe Num)",
    );
    err(
        ".def bad ( (Array Num) -- Num ) < 0 _ > -> 1, _ -> drop 0 ;",
        "type mismatch: expected .._, found (Array Num)",
    );
}

#[test]
fn recursive_nested_refinements_unpack_deep_constructors() {
    ok("\
.data Maybe a | Nothing | Just a ;
.data Pair a b .frs a .snd b ;

.def unwrapTwice ( (Maybe (Maybe Num)) -- Num )
  (Just (Just _)) -> Just>> Just>>,
  (Just Nothing) -> drop 0,
  Nothing -> drop 0 ;

.def unwrapPairLeft ( (Pair (Maybe Num) Str) -- Num )
  (Pair (Just _) _) -> Pair>> drop Just>>,
  (Pair Nothing _) -> drop 0 ;

.def unwrapPairField ( (Pair (Maybe Num) Str) -- Num )
  (Pair (Just _) _) -> frs>> Just>>,
  (Pair Nothing _) -> drop 0 ;

.def throughShuffles ( (Maybe (Maybe Num)) Str -- Num Str )
  (Just (Just _)) _ -> swap Just>> Just>> swap,
  _ _ -> nip 0 swap ;
");
    // Unpacking a nested constructor that was NOT refined is rejected.
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe (Maybe Num)) -- Num )\n  Just -> Just>> Just>>,\n  Nothing -> drop 0 ;",
        "Just is one of several constructors",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n.data Pair a b .frs a .snd b ;\n.def bad ( (Pair (Maybe Num) (Maybe Num)) -- Num )\n  (Pair (Just _) _) -> Pair>> nip Just>>,\n  (Pair Nothing _) -> drop 0 ;",
        "Just is one of several constructors",
    );
}

#[test]
fn refinements_propagate_into_combinators_and_reject_disagreement() {
    let prelude = ".data Maybe a | Nothing | Just a ;\n.foreign nadd ( Num Num -- Num ) ;\n";
    ok(&format!(
        "{prelude}.def inDip ( (Maybe Num) Num -- Num )\n  Just _ -> [ Just>> ] dip nadd,\n  Nothing _ -> nip ;\n"
    ));
    ok(&format!(
        "{prelude}.def inDip2 ( (Maybe Num) Num Num -- Num )\n  Just _ _ -> [ Just>> ] dip2 nadd nadd,\n  Nothing _ _ -> rot drop nadd ;\n"
    ));
    ok(&format!(
        "{prelude}.def inDip3 ( (Maybe Num) Num Num Num -- Num )\n  Just _ _ _ -> [ Just>> ] dip3 nadd nadd nadd,\n  Nothing _ _ _ -> drop drop drop drop 0 ;\n"
    ));
    ok(&format!(
        "{prelude}.def inKeep ( (Maybe Num) -- Num (Maybe Num) )\n  Just -> [ Just>> ] keep,\n  Nothing -> 0 swap ;\n"
    ));
    ok(&format!(
        "{prelude}.def inKeep2 ( (Maybe Num) Num -- Num (Maybe Num) Num )\n  Just _ -> [ [ Just>> ] dip nadd ] keep2,\n  Nothing _ -> 0 unrot ;\n"
    ));
    ok(&format!(
        "{prelude}.def inBi ( (Maybe Num) -- Num Num )\n  Just -> [ Just>> ] [ Just>> ] bi,\n  Nothing -> drop 0 0 ;\n"
    ));
    ok(&format!(
        "{prelude}.def inTri ( (Maybe Num) -- Num Num Num )\n  Just -> [ Just>> ] [ Just>> ] [ Just>> ] tri,\n  Nothing -> drop 0 0 0 ;\n"
    ));
    ok(&format!(
        "{prelude}.def inBis ( (Maybe Num) (Maybe Str) -- Num Str )\n  Just Just -> [ Just>> ] [ Just>> ] bis,\n  _ _ -> drop2 0 \"\" ;\n"
    ));
    ok(&format!(
        "{prelude}.def inBia ( (Maybe Num) (Maybe Num) -- Num Num )\n  Just Just -> [ Just>> ] bia,\n  _ _ -> drop2 0 0 ;\n"
    ));
    ok(&format!(
        "{prelude}.def inIf ( (Maybe Num) Bool -- Num )\n  Just _ -> [ Just>> ] [ drop 0 ] if,\n  Nothing _ -> drop2 0 ;\n"
    ));
    ok(&format!(
        "{prelude}.def inIfReversed ( (Maybe Num) Bool -- Num )\n  Just _ -> [ drop 0 ] [ Just>> ] if,\n  Nothing _ -> drop2 0 ;\n"
    ));
    ok(&format!(
        "{prelude}.def inCall ( (Maybe Num) -- Num )\n  Just -> [ Just>> ] call,\n  Nothing -> drop 0 ;\n"
    ));

    // When two slots share a scheme variable in `bia` and disagree on refinement, unpack is rejected.
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) (Maybe Num) -- Num Num )\n  Just Nothing -> [ Just>> ] bia,\n  _ _ -> drop2 0 0 ;",
        "Just is one of several constructors",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) (Maybe Num) -- Num Num )\n  Nothing Just -> [ Just>> ] bia,\n  _ _ -> drop2 0 0 ;",
        "Just is one of several constructors",
    );
    err(
        ".data Maybe a | Nothing | Just a ;\n.def bad ( (Maybe Num) (Maybe Num) -- Num Num )\n  Just _ -> [ Just>> ] bia,\n  Nothing _ -> drop2 0 0 ;",
        "Just is one of several constructors",
    );
}

#[test]
fn flexible_and_freeze_respect_quantified_fun_tails_and_shared_dags() {
    let mut checker = super::Checker::new();
    let tail = checker.stack_var();
    let int_ty = checker.ty_ctor("Int", Vec::new());
    let bool_ty = checker.ty_ctor("Bool", Vec::new());
    let input = checker.stack_cons(tail, int_ty);
    let output = checker.stack_cons(tail, bool_ty);
    let eff = checker.effect_var();
    let concrete_fun = checker.ty_fun_quant(vec![tail], input, output, eff);
    assert!(
        !checker.flexible(concrete_fun, &mut super::Seen::default()),
        "quantified Fun tail is locally bound, not a free flexible var"
    );

    let free_var = checker.ty_var();
    let in_flex = checker.stack_cons(tail, free_var);
    let flex_fun = checker.ty_fun_quant(vec![tail], in_flex, output, eff);
    assert!(checker.flexible(flex_fun, &mut super::Seen::default()));

    checker.freeze_ty(concrete_fun);
    assert!(
        !checker.frozen_stack.contains(&tail),
        "freeze_ty must not freeze locally quantified Fun tails"
    );

    // Build a 25-deep binary DAG of shared pairs and ensure freeze + show finish immediately.
    let mut dag = checker.ty_ctor("Int", Vec::new());
    for _ in 0..25 {
        dag = checker.ty_ctor("Pair", vec![dag, dag]);
    }
    checker.freeze_ty(dag);
    let printed = checker.show_ty(dag);
    assert!(printed.len() < 4096, "show_ty must bound DAG output: {}", printed.len());
}

#[test]
fn local_data_deferred_fields_and_closed_quotes() {
    // Deferred field projection/update on a local data type inside a quotation
    // passed to a higher-order word, and closed-over quotes returning non-escaping types.
    ok(r#"
.foreign foldArr ( a b. (Array a) b (b a -- b) -- b ) ;
.foreign appendArr ( a. (Array a) a -- (Array a) ) ;
.foreign nadd ( Num Num -- Num ) ;

.def extractItems ( a. (Array a) -- (Array a) )
  .data Keyed a .idx Num .item a ;
  <> [ 0 swap Keyed appendArr ] foldArr
  <> [ item>> appendArr ] foldArr ;

.def bumpField ( (Array Num) -- Num )
  .data Box .val Num .tag Num ;
  <> [ 0 Box appendArr ] foldArr
  0 [ 10 >>val val>> nadd ] foldArr ;

.def closedOverLocalData ( -- Num Num )
  [ .data Box .val Num .tag Num ; [ 42 0 Box val>> ] ] call call
  [ .data Wrap | Wrap Num ; [ 7 Wrap Wrap>> ] ] call call ;
"#);

    // Local type still cannot escape its defining scope.
    err(
        r#"
.def leak ( -- ( -- Num ) )
  .data Wrap | Wrap Num ;
  1 Wrap ;
"#,
        "local type Wrap escapes its scope",
    );

    // Local type stays out of scope in sibling definitions.
    err(
        r#"
.def usesLocal ( -- Num )
  .data Wrap | Wrap Num ;
  1 Wrap Wrap>> ;
.def outside ( Wrap -- Num ) Wrap>> ;
"#,
        "undefined type Wrap",
    );
}

#[test]
fn val_immutability_and_var_mutability() {
    // Module-level `.val` is readable in words and `.run`, while `.var` is also mutable.
    ok("\
.val limit ( Num ) 10 ;
.val extra ( Num ) 20 ;
.var count ( Num ) 0 ;
.var other ( Num ) 1 ;

.def readAll ( -- Num Num Num Num ) limit extra count other ;
.def writeVars ( Num -- ) dup .count = .other = ;

.run 5 writeVars ;
.run limit .count = ;
");

    // Local `.x :` inside a word shadows an immutable module `.val` with a mutable local binding.
    ok("\
.val x ( Num ) 10 ;

.def shadowLocal ( -- Num )
  1 .x :
  2 .x =
  x ;
");

    // Assigning to a module-level `.val` fails with PL0155.
    err_code(
        ".val theme ( Str ) \"dark\" ;\n.def setTheme ( Str -- ) .theme = ;\n",
        "PL0155",
        "cannot assign to immutable .val theme",
    );
    err_code(
        ".val answer ( Num ) 42 ;\n.def setAnswer ( Num -- ) .answer = ;\n",
        "PL0155",
        "cannot assign to immutable .val answer",
    );
    err_code(
        ".val theme ( Str ) \"dark\" ;\n.run \"light\" .theme = ;\n",
        "PL0155",
        "cannot assign to immutable .val theme",
    );

    // Imported `..val` stays immutable across direct, renamed, qualified, and wildcard imports,
    // while imported `..var` remains mutable.
    let provider = parse(
        "..val theme ( Str ) \"dark\" ;\n..var count ( Num ) 0 ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known = vec![super::KnownModule::new("Cfg".to_string(), provider.clone())];
    let check_import = |source: &str| {
        let module = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &module,
            &[super::ResolvedImport {
                provider: &provider,
                import: &module.imports[0],
                known: &known,
            }],
        )
    };

    check_import(".use \"Cfg\" theme count ;\n.def use ( Num -- Str Num ) .count = theme count ;\n")
        .unwrap();
    check_import(
        ".use \"Cfg\" .Cfg ;\n.def use ( Num -- Str Num ) .Cfg/count = Cfg/theme Cfg/count ;\n",
    )
    .unwrap();
    check_import(".use \"Cfg\" * ;\n.def use ( Num -- Str Num ) .count = theme count ;\n")
        .unwrap();

    let direct_err = check_import(".use \"Cfg\" theme ;\n.def bad ( Str -- ) .theme = ;\n")
        .unwrap_err();
    assert_eq!(direct_err.code, "PL0155");
    assert_eq!(direct_err.message, "cannot assign to immutable .val theme");

    let renamed_err = check_import(".use \"Cfg\" theme .mode ;\n.def bad ( Str -- ) .mode = ;\n")
        .unwrap_err();
    assert_eq!(renamed_err.code, "PL0155");
    assert_eq!(renamed_err.message, "cannot assign to immutable .val mode");

    let qualified_err =
        check_import(".use \"Cfg\" .Cfg ;\n.def bad ( Str -- ) .Cfg/theme = ;\n").unwrap_err();
    assert_eq!(qualified_err.code, "PL0155");
    assert_eq!(
        qualified_err.message,
        "cannot assign to immutable .val Cfg/theme"
    );

    let wildcard_err = check_import(".use \"Cfg\" * ;\n.def bad ( Str -- ) .theme = ;\n")
        .unwrap_err();
    assert_eq!(wildcard_err.code, "PL0155");
    assert_eq!(
        wildcard_err.message,
        "cannot assign to immutable .val theme"
    );

    // Interface `.d.ply` files also preserve `.val` immutability vs `.var` mutability.
    let iface = parse(
        ".language 3 ;\n..val theme ( Str ) ;\n..var count ( Num ) ;\n",
        ParseMode::Interface,
    )
    .unwrap();
    let known_iface = vec![super::KnownModule::new("Cfg.d.ply".to_string(), iface.clone())];
    let check_iface = |source: &str| {
        let module = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &module,
            &[super::ResolvedImport {
                provider: &iface,
                import: &module.imports[0],
                known: &known_iface,
            }],
        )
    };
    check_iface(".use \"Cfg\" theme count ;\n.def use ( Num -- Str Num ) .count = theme count ;\n")
        .unwrap();
    let iface_err = check_iface(".use \"Cfg\" theme ;\n.def bad ( Str -- ) .theme = ;\n")
        .unwrap_err();
    assert_eq!(iface_err.code, "PL0155");
    assert_eq!(iface_err.message, "cannot assign to immutable .val theme");
}

#[test]
fn pub_opaque_data_and_newtype_hide_constructors() {
    let provider = parse(
        "\
..opaque Token | MkToken .secret Str ;
..opaque Secret .val Num ;
..opaque UserId | MkUserId Str ;
..opaque Age = Num ;
..data OpenBox | MkOpen .item Num ;
..newtype OpenId | MkOpenId Str ;

..def makeToken ( Str -- Token ) MkToken ;
..def readToken ( Token -- Str ) secret>> ;
..def makeSecret ( Num -- Secret ) Secret ;
..def makeUserId ( Str -- UserId ) MkUserId ;
..def readUserId ( UserId -- Str ) MkUserId>> ;
..def makeAge ( Num -- Age ) Age ;
..def readAge ( Age -- Num ) Age>> ;
",
        ParseMode::Source,
    )
    .unwrap();
    // Defining module itself checks cleanly using constructors and fields of its own opaque types.
    super::check(&provider).unwrap();

    let known = vec![super::KnownModule::new("Auth".to_string(), provider.clone())];
    let check_import = |source: &str| {
        let module = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &module,
            &[super::ResolvedImport {
                provider: &provider,
                import: &module.imports[0],
                known: &known,
            }],
        )
    };

    // Importers can use opaque types and public helper words, and can use non-opaque constructors.
    check_import(
        "\
.use \"Auth\" Token Secret UserId Age makeToken readToken makeSecret makeUserId readUserId makeAge readAge OpenBox MkOpen OpenId MkOpenId ;

.def useOpaque ( Str Num -- Str Str Num )
  swap dup makeToken readToken
  swap makeUserId readUserId
  rot dup makeSecret drop makeAge readAge ;

.def useOpen ( Num Str -- Num Str )
  swap MkOpen item>>
  swap MkOpenId MkOpenId>> ;
",
    )
    .unwrap();

    // Importing constructors of `..opaque` or `..opaque` fails with PL0091.
    let opaque_data_ctor = check_import(".use \"Auth\" Token MkToken ;\n").unwrap_err();
    assert_eq!(opaque_data_ctor.code, "PL0091");
    assert_eq!(
        opaque_data_ctor.message,
        ".use \"Auth\" does not export MkToken"
    );

    let opaque_newtype_ctor = check_import(".use \"Auth\" UserId MkUserId ;\n").unwrap_err();
    assert_eq!(opaque_newtype_ctor.code, "PL0091");
    assert_eq!(
        opaque_newtype_ctor.message,
        ".use \"Auth\" does not export MkUserId"
    );

    // Same-name `..opaque` and `..opaque` export the type, NOT the constructor word or fields.
    let opaque_record_ctor =
        check_import(".use \"Auth\" Secret ;\n.def bad ( Num -- Secret ) Secret ;\n").unwrap_err();
    assert_eq!(opaque_record_ctor.message, "undefined word Secret");

    let opaque_record_field =
        check_import(".use \"Auth\" Secret ;\n.def bad ( Secret -- Num ) val>> ;\n").unwrap_err();
    assert_eq!(opaque_record_field.message, "fields of Secret are private");

    let opaque_newtype_same_ctor =
        check_import(".use \"Auth\" Age ;\n.def bad ( Num -- Age ) Age ;\n").unwrap_err();
    assert_eq!(opaque_newtype_same_ctor.message, "undefined word Age");

    // Wildcard `.use "Auth" * ;` brings opaque types and public words without exposing hidden constructors.
    check_import(
        ".use \"Auth\" * ;\n.def useStar ( Str -- Str ) makeToken readToken ;\n",
    )
    .unwrap();
    let star_hidden = check_import(
        ".use \"Auth\" * ;\n.def bad ( Str -- Token ) MkToken ;\n",
    )
    .unwrap_err();
    assert_eq!(star_hidden.message, "undefined word MkToken");
    let star_hidden_newtype = check_import(
        ".use \"Auth\" * ;\n.def bad ( Str -- UserId ) MkUserId ;\n",
    )
    .unwrap_err();
    assert_eq!(star_hidden_newtype.message, "undefined word MkUserId");
}

#[test]
fn pub_use_binds_locally_and_reexports() {
    let base = parse(
        "\
..data Box a | MkBox .val a ;
..def wrap ( a. a -- (Box a) ) MkBox ;
..val defaultNum ( Num ) 42 ;
..var counter ( Num ) 0 ;
",
        ParseMode::Source,
    )
    .unwrap();

    // `..use` binds locally inside `Mid` AND re-exports (including renames) to downstream importers.
    let mid = parse(
        "\
..use \"Base\" Box MkBox wrap .pack defaultNum counter ;

..def makeDefault ( -- (Box Num) ) defaultNum pack ;
..def bumpAndBox ( Num -- (Box Num) ) dup .counter = MkBox ;
",
        ParseMode::Source,
    )
    .unwrap();

    let base_known = super::KnownModule::new("Base.ply".to_string(), base.clone());
    super::check_with_imports(
        &mid,
        &[super::ResolvedImport {
            provider: &base,
            import: &mid.imports[0],
            known: std::slice::from_ref(&base_known),
        }],
    )
    .unwrap();

    let mut mid_known = super::KnownModule::new("Mid.ply".to_string(), mid.clone());
    mid_known.deps = vec!["Base.ply".to_string()];
    let known_for_app = vec![
        mid_known,
        super::KnownModule::new("Base.ply".to_string(), base.clone()),
    ];

    let check_app = |source: &str| {
        let app = parse(source, ParseMode::Source).unwrap();
        super::check_with_imports(
            &app,
            &[super::ResolvedImport {
                provider: &mid,
                import: &app.imports[0],
                known: &known_for_app,
            }],
        )
    };

    check_app(
        "\
.use \"Mid\" Box MkBox pack defaultNum counter makeDefault bumpAndBox ;

.def runAll ( Num -- Num )
  dup .counter =
  pack val>> drop
  defaultNum MkBox val>> drop
  makeDefault val>> drop
  counter bumpAndBox val>> ;
",
    )
    .unwrap();

    // The pre-rename name `wrap` is not exported by `Mid` (it was re-exported as `pack`).
    let old_name = check_app(".use \"Mid\" wrap ;\n").unwrap_err();
    assert_eq!(old_name.code, "PL0091");
    assert_eq!(old_name.message, ".use \"Mid\" does not export wrap");

    // Re-exported `.val` remains immutable in downstream consumers.
    let immut = check_app(".use \"Mid\" defaultNum ;\n.def bad ( Num -- ) .defaultNum = ;\n")
        .unwrap_err();
    assert_eq!(immut.code, "PL0155");
    assert_eq!(immut.message, "cannot assign to immutable .val defaultNum");

    // Wildcard `..use "Base" * ;` binds locally AND re-exports all public items from `Base`.
    let mid_star = parse(
        "\
..use \"Base\" * ;

..def localUse ( -- Num ) defaultNum wrap val>> ;
",
        ParseMode::Source,
    )
    .unwrap();
    super::check_with_imports(
        &mid_star,
        &[super::ResolvedImport {
            provider: &base,
            import: &mid_star.imports[0],
            known: std::slice::from_ref(&base_known),
        }],
    )
    .unwrap();

    let mut mid_star_known = super::KnownModule::new("MidStar.ply".to_string(), mid_star.clone());
    mid_star_known.deps = vec!["Base.ply".to_string()];
    let known_star = vec![
        mid_star_known,
        super::KnownModule::new("Base.ply".to_string(), base.clone()),
    ];
    let app_star = parse(
        ".use \"MidStar\" Box MkBox wrap defaultNum counter localUse ;\n.def use ( -- Num ) defaultNum wrap val>> drop counter MkBox val>> drop localUse ;\n",
        ParseMode::Source,
    )
    .unwrap();
    super::check_with_imports(
        &app_star,
        &[super::ResolvedImport {
            provider: &mid_star,
            import: &app_star.imports[0],
            known: &known_star,
        }],
    )
    .unwrap();

    // Duplicate re-export of the same name is rejected.
    let dup = parse(
        "..use \"Base\" wrap ;\n..def wrap ( Num -- Num ) dup drop ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let dup_err = super::check_with_imports(
        &dup,
        &[super::ResolvedImport {
            provider: &base,
            import: &dup.imports[0],
            known: std::slice::from_ref(&base_known),
        }],
    )
    .unwrap_err();
    assert_eq!(dup_err.message, "duplicate definition wrap");
}

#[test]
fn qualified_and_renamed_types_in_exported_signatures_do_not_leak_provider_aliases() {
    let reactive = parse(
        "\
..data Stream a | MkStream a ;
..data Behavior a | MkBehavior a ;
..class Mappable f
  .fmap ( (f a) ( a -- b ) -- (f b) ) ;
.impl Mappable Stream
  .fmap [ swap MkStream>> swap call MkStream ] ;
",
        ParseMode::Source,
    )
    .unwrap();

    // Provider uses qualified module alias `.R` in ..alias, ..data, ..def, ..val, and renamed `.MyBehavior`.
    let model = parse(
        "\
.use \"Reactive\" .R ;
.use \"Reactive\" Behavior .MyBehavior ;

..alias NumStream = ( R/Stream Num ) ;
..alias NumBehavior = ( MyBehavior Num ) ;

..data Holder
  .stream ( R/Stream Num )
  .behavior ( MyBehavior Num ) ;

..val defaultStream ( R/Stream Num ) 1 R/MkStream ;

..def makeStream ( Num -- ( R/Stream Num ) ) R/MkStream ;
..def toBehavior ( ( R/Stream Num ) -- ( MyBehavior Num ) ) R/MkStream>> R/MkBehavior ;
..def readBehavior ( NumBehavior -- Num ) R/MkBehavior>> ;
..def mapAny ( R/Mappable f => (f a) ( a -- b ) -- (f b) ) R/fmap ;
",
        ParseMode::Source,
    )
    .unwrap();

    let reactive_known = super::KnownModule::new("Reactive.ply".to_string(), reactive.clone());
    super::check_with_imports(
        &model,
        &[
            super::ResolvedImport {
                provider: &reactive,
                import: &model.imports[0],
                known: std::slice::from_ref(&reactive_known),
            },
            super::ResolvedImport {
                provider: &reactive,
                import: &model.imports[1],
                known: std::slice::from_ref(&reactive_known),
            },
        ],
    )
    .unwrap();

    let mut model_known = super::KnownModule::new("Model.ply".to_string(), model.clone());
    model_known.deps = vec!["Reactive.ply".to_string(), "Reactive.ply".to_string()];
    let known_for_consumer = vec![
        model_known,
        super::KnownModule::new("Reactive.ply".to_string(), reactive.clone()),
    ];

    // Consumer imports ONLY from Model — does NOT import Reactive or define `.R` or `MyBehavior`.
    let consumer = parse(
        "\
.use \"Model\" NumStream NumBehavior Holder defaultStream makeStream toBehavior readBehavior mapAny ;

.def bumpStream ( NumStream -- NumStream )
  [ drop 1 ] mapAny ;

.def run ( Num -- Num )
  makeStream bumpStream toBehavior readBehavior drop
  defaultStream dup toBehavior Holder stream>> toBehavior readBehavior ;
",
        ParseMode::Source,
    )
    .unwrap();

    super::check_with_imports(
        &consumer,
        &[super::ResolvedImport {
            provider: &model,
            import: &consumer.imports[0],
            known: &known_for_consumer,
        }],
    )
    .unwrap();

    // Consumer importing Model via its own qualified alias `.M` also works without importing Reactive.
    let qualified_consumer = parse(
        "\
.use \"Model\" .M ;

.def pipe ( M/NumStream -- M/NumBehavior )
  [ drop 2 ] M/mapAny M/toBehavior ;

.def run2 ( Num -- Num )
  M/makeStream pipe M/readBehavior ;
",
        ParseMode::Source,
    )
    .unwrap();

    super::check_with_imports(
        &qualified_consumer,
        &[super::ResolvedImport {
            provider: &model,
            import: &qualified_consumer.imports[0],
            known: &known_for_consumer,
        }],
    )
    .unwrap();
}

#[test]
fn qualified_class_and_type_in_instance_propagate_without_provider_alias() {
    let classes = parse(
        "\
..class Showable a
  .render ( a -- Str ) ;
",
        ParseMode::Source,
    )
    .unwrap();

    let inst_mod = parse(
        "\
.use \"Classes\" .C ;

..data Tag | MkTag Str ;

.impl C/Showable Tag
  .render [ MkTag>> ] ;

..def mkTag ( Str -- Tag ) MkTag ;
",
        ParseMode::Source,
    )
    .unwrap();

    let classes_known = super::KnownModule::new("Classes.ply".to_string(), classes.clone());
    super::check_with_imports(
        &inst_mod,
        &[super::ResolvedImport {
            provider: &classes,
            import: &inst_mod.imports[0],
            known: std::slice::from_ref(&classes_known),
        }],
    )
    .unwrap();

    let mut inst_known = super::KnownModule::new("Inst.ply".to_string(), inst_mod.clone());
    inst_known.deps = vec!["Classes.ply".to_string()];
    let known_for_app = vec![inst_known, classes_known.clone()];

    // App imports `render` from Classes and `mkTag` from Inst, without importing `.C`.
    let app = parse(
        "\
.use \"Classes\" render ;
.use \"Inst\" mkTag ;

.def showTag ( Str -- Str )
  mkTag render ;
",
        ParseMode::Source,
    )
    .unwrap();

    super::check_with_imports(
        &app,
        &[
            super::ResolvedImport {
                provider: &classes,
                import: &app.imports[0],
                known: std::slice::from_ref(&classes_known),
            },
            super::ResolvedImport {
                provider: &inst_mod,
                import: &app.imports[1],
                known: &known_for_app,
            },
        ],
    )
    .unwrap();
}
