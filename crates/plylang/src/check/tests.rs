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

fn checks(body: &str) -> String {
    format!("{}{body}", super::SERVICE_CHECKS)
}

#[test]
fn checks_the_maybe_example() {
    let source = ".Maybe ( a. Nothing | Just a ) ;\n\n.fromMaybe ( a (Maybe a) -- a ) [\n  Nothing -> drop,\n  Just -> Just>> nip\n] ::\n\n.mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) ) [\n  Nothing _ -> drop2 Nothing,\n  Just _ -> [ Just>> ] dip call Just\n] ::\n";
    check_source(source, ParseMode::Source).unwrap_or_else(|error| panic!("{error}\n{source}"));
}

#[test]
fn named_fields_of_one_constructor() {
    ok(".Pair ( a b. Pair .frs a .snd b ) ;\n\n.frs ( a b. (Pair a b) -- a ) [ frs>> ] ::\n");
    ok(".Entry ( Entry .id Num .at Num ) ;\n\n.get ( Entry -- Num ) [ at>> ] ::\n");
    ok(".Entry ( Entry .id Num .at Num ) ;\n\n.set ( Entry Num -- Entry ) [ >>at ] ::\n");
    ok(".Entry ( Entry .id Num .at Num ) ;\n\n.shift ( Entry -- Entry ) [ dup at>> over id>> drop >>at ] ::\n");
    ok(".Entry ( Entry .id Num .at Num ) ;\n\n.taken ( Entry Bool -- Num ) [ [ at>> ] [ id>> ] if ] ::\n");
    err(
        ".Shape ( Circle Num | Rect .w Num .h Num ) ;\n\n.width ( Shape -- Num ) [ w>> ] ::\n",
        "field w is not the same on every constructor",
    );
    err(
        ".Effect ( a. Effect ( -- a ) ) ;\n\n.act ( a. (Effect a) -- ( -- a ) ) [ act>> ] ::\n",
        "Effect has no field act",
    );
    err(
        ".Entry ( Entry .id Num .at Num ) ;\n\n.city ( Entry -- Str ) [ city>> ] ::\n",
        "Entry has no field city",
    );
}

#[test]
fn builtins_match_dip_and_if() {
    ok(".double ( Int -- Int ) [ dup drop ] ::");
    ok(".swapped ( a b. a b -- b a ) [ swap ] ::");
    ok(".nipped ( a b. a b -- b ) [ nip ] ::");
    ok(".overed ( a b. a b -- a b a ) [ over ] ::");
    ok(".wrap ( a. a -- (-- a) ) [ quote ] ::");
    ok(".held ( a. a -- a ) [ [ ] dip ] ::");
    ok(".held2 ( a b. a b -- a b ) [ [ ] dip ] ::");
    ok(".chosen ( a. a a Bool -- a ) [ [ nip ] [ nip ] if ] ::");
    ok(".either ( a. a a Bool -- a ) [ [ drop ] [ nip ] if ] ::");
    ok(".from_just ( a. a (Maybe a) -- a ) [\n  Nothing -> drop,\n  Just -> Just>> nip\n] ::\n\n.Maybe ( a. Nothing | Just a ) ;");
    ok(".fact ( Int -- Int ) [ fact ] ::");
    ok(".even ( Int -- Bool ) [ odd ] ::\n\n.odd ( Int -- Bool ) [ even ] ::");
    ok(".flag ( -- Bool ) [ true ] ::");
    ok(".label ( -- Str ) [ \"hi\" ] ::");
    ok(".half ( (Num) (Num) -- Num ) [ drop ] ::");
    ok(".unit_value ( -- Unit ) [ unit ] ::");
    ok(".match_unit ( Unit -- Int ) [ unit -> drop 1n ] ::");
    ok(".maybe_int ( (Maybe Int) -- Int ) [\n  Nothing -> drop 0n,\n  Just -> Just>>\n] ::\n\n.Maybe ( a. Nothing | Just a ) ;");
    ok(".add ( (Int) (Int) -- Int ) **\n\n.use ( (Int) (Int) -- Int ) [ add ] ::");
    ok(".ignore_quote ( a. a -- a ) [ [ drop ] drop ] ::");
    ok(".run_dup ( a. a -- a a ) [ [ dup ] call ] ::");
    ok(".run_drop ( a. a -- ) [ [ drop ] call ] ::");
}

#[test]
fn stack_words_follow_factor() {
    ok(".r ( a b c. a b c -- b c a ) [ rot ] ::");
    ok(".r ( a b c. a b c -- c a b ) [ unrot ] ::");
    ok(".r ( a b. a b -- a a b ) [ dupd ] ::");
    ok(".r ( a b c. a b c -- b a c ) [ swapd ] ::");
    ok(".r ( a b c. a b c -- a b c a ) [ pick ] ::");
    ok(".r ( a b. a b -- b a b ) [ tuck ] ::");
    ok(".r ( a b. a b -- a b a b ) [ dup2 ] ::");
    ok(".r ( a b. a b -- ) [ drop2 ] ::");
    ok(".r ( a b c. a b c -- c ) [ nip2 ] ::");
    ok(".r ( a b c d. a b c d -- c d a b ) [ swap2 ] ::");
    ok(".r ( a b c d. a b c d -- a b c d a b ) [ over2 ] ::");
    ok(".r ( a b. a b -- a b ) [ [ ] dip2 ] ::");
    ok(".r ( a b c. a b c -- a b c ) [ [ ] dip3 ] ::");
    ok(".r ( a. a (a -- b) -- b a ) [ keep ] ::");
    ok(".r ( a b. a b (a b -- c) -- c a b ) [ keep2 ] ::");
    ok(".r ( a. a (a -- b) (a -- c) -- b c ) [ bi ] ::");
    ok(".r ( a. a (a -- b) (a -- c) (a -- d) -- b c d ) [ tri ] ::");
    ok(".r ( a b. a b (a -- c) (b -- d) -- c d ) [ bis ] ::");
    ok(".r ( a. a a (a -- b) -- b b ) [ bia ] ::");
    ok(".r ( a. a (a -- b) -- ( -- b) ) [ cons ] ::");
    ok(".test ( a (a -- Bool) -- a (a -- Bool) Bool ) [ dup2 call ] ::");
    ok(".testLiteral ( a -- a (a -- Bool) Bool ) [ [ drop true ] dup2 call ] ::");

    ok(".testCons ( a (a -- Bool) -- Bool ) [ cons call ] ::");
    ok(".testConsCopy ( a (a -- Bool) -- ( -- Bool ) Bool ) [ cons dup call ] ::");
    ok(".testConsTwice ( a (a -- Bool) -- Bool Bool ) [ cons dup call swap call ] ::");

    ok(".r ( a b. b (a b -- c) -- (a -- c) ) [ cons ] ::");
    ok(".r ( a. a -- ( -- a) ) [ [ ] cons ] ::");
    ok(".r ( a. a -- ( -- a Num) ) [ [ 1 ] cons ] ::");
    err(
        ".bad ( a. (a -- b) -- ( -- b) ) [ cons ] ::",
        "stack underflow",
    );
    ok(
        ".nmul ( Num Num -- Num ) **\n.nadd ( Num Num -- Num ) **\n\n.both ( Num -- Num Num ) [ [ 2 nmul ] [ 3 nadd ] bi ] ::",
    );
    err(".bad ( a. a -- a ) [ rot ] ::", "stack underflow");
    err(
        ".bad ( Num -- Num ) [ [ dup ] [ drop ] bi ] ::",
        "occurs check failed",
    );
}

#[test]
fn a_second_check_repeats_the_first() {
    let bad = ".bad ( Str -- Int ) [ dup drop ] ::";
    err(bad, "type mismatch: expected Int, found Str");
    err(bad, "type mismatch: expected Int, found Str");
    ok(".double ( Int -- Int ) [ dup drop ] ::");
    ok(".double ( Int -- Int ) [ dup drop ] ::");
}

#[test]
fn rejects_the_spec_errors() {
    err(".bad ( ..s -- ..s ) [ drop ] ::", "stack underflow");
    err(".bad ( ..s -- ..s ) [ [ dup ] call ] ::", "stack underflow");
    err(
        ".bad ( Str -- Int ) [ dup drop ] ::",
        "type mismatch: expected Int, found Str",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( a. a (Maybe a) -- a ) [ Nothing -> drop ] ::",
        "non-exhaustive match: Just",
    );
    err(
        ".bad ( ..s -- ..s ) [ [ [ dup ] call ] drop ] ::",
        "quotation arity is not known",
    );
    ok(".run ( a b. a (a -- b) -- b ) [ [ call ] call ] ::");
    err(
        ".Person ( Person .name Str .name Int ) ;\n",
        "duplicate field name",
    );
    err(
        ".bad ( Int -- Int ) [ name>> ] ::",
        "type mismatch: expected a data type, found Int",
    );
    err(".bad ( Int -- Int ) [ nope ] ::", "undefined word nope");
    err(
        ".dup ( Int -- Int ) [ dup drop ] ::",
        "cannot redefine builtin dup",
    );
    err(".Int ( Int ) ;", "cannot redefine builtin Int");
    err(
        ".bad ( Int -- Num ) [ dup drop ] ::",
        "type mismatch: expected Num, found Int",
    );
    err(
        ".bad ( Num -- Int ) [ dup drop ] ::",
        "type mismatch: expected Int, found Num",
    );
    err(
        ".bad ( Int -- Int ! {} ) [ dup drop ] ::",
        "unexpected character",
    );
    err(
        ".bad ( a b. a -- b ) [ dup drop ] ::",
        "type mismatch: expected b, found a",
    );
    err(
        ".bad ( (Int Int) -- Int ) [ drop ] ::",
        "type constructor Int expects 0 arguments",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( Maybe -- Maybe ) [ drop ] ::",
        "type constructor Maybe expects 1 argument",
    );
    err(
        ".bad ( a b f. (a -- b) (f a) -- (f b) ) [ drop ] ::",
        "type mismatch: expected (f b), found (.._ a -- .._ b)",
    );
    err(".bad ( Foo -- Foo ) [ drop ] ::", "undefined type Foo");
    ok(".id ( a -- a ) [ dup drop ] ::");
    err(".Box ( Mk a ) ;", "type variable a is not quantified");
    err(".bad ( a. a -- a a ) [ [ dup ] dip ] ::", "stack underflow");
    err(
        ".bad ( Int -- Int ) [ Nothing -> ] ::",
        "type mismatch: expected a data type, found Int",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.Either ( a b. Left a | Right b ) ;\n\n.bad ( a. (Maybe a) -- a ) [\n  Left -> ,\n  Nothing -> ,\n  Just -> Just>>\n] ::",
        "constructor Left is not a constructor of Maybe",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( a. (Maybe a) -- a ) [\n  Nothing -> ,\n  Nothing -> ,\n  Just -> Just>>\n] ::",
        "redundant pattern",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( a. (Maybe a) -- a ) [\n  (Nothing _) -> ,\n  Just -> Just>>\n] ::",
        "pattern Nothing expects 0 fields",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( a. (Maybe a) -- a ) [\n  Nothing -> ,\n  (Just _ _) -> Just>>\n] ::",
        "pattern Just expects 1 field",
    );
}

#[test]
fn a_constructor_check_keeps_the_value() {
    ok("\
.Response ( Sent .status Num .headers Str .body Str | Redirect .status Num .headers Str .location Str | Failure .status Num .headers Str .message Str ) ;
.Option ( a. None | Some a ) ;
.Entry ( Entry .id Num .at Num ) ;
.Effect ( a. Effect ( -- a ) ) ;
.Cancel ( Cancel (Effect Unit) ) ==
.Side ( Left Str | Right Str ) ;

.emptied ( Response -- Response ) [
  Sent -> \"\" >>body,
  Redirect -> ,
  Failure ->
] ::

.bodyOf ( Response -- Str ) [
  Sent -> body>>,
  Redirect -> location>>,
  Failure -> message>>
] ::

.headersOf ( Response -- Str ) [
  headers>>
] ::

.setStatus ( Response Num -- Response ) [
  >>status
] ::

.atOf ( (Option Entry) -- (Option Num) ) [
  None -> drop None,
  Some -> Some>> at>> Some
] ::

.stop ( Cancel -- (Effect Unit) ) [
  Cancel -> Cancel>>
] ::

.again ( Response -- Response ) [
  Sent -> Sent>> Sent,
  Redirect -> Redirect>> Redirect,
  Failure -> Failure>> Failure
] ::

.named ( Response -- Str ) [
  Sent -> headers>>,
  Redirect -> location>>,
  Failure -> message>>
] ::

.one ( a. a (Option a) -- a ) [
  _ Some -> Some>> nip,
  _ None -> drop
] ::

.nested ( (Option Side) -- Str ) [
  (Some (Right _)) -> Some>> Right>>,
  (Some (Left _)) -> Some>> Left>>,
  None -> drop \"\"
] ::

.kept ( Str Response -- Response ) [
  _ _ -> nip
] ::

.copied ( Response -- Str Str ) [
  Sent -> dup body>> swap body>>,
  Redirect -> location>> dup,
  Failure -> message>> dup
] ::
");
    ok("\
.Person ( Person .name Str .age Num ) ;

.swapped ( Person -- Num Str ) [
  Person -> Person>> swap
] ::
");
    ok("\
.Age ( Age Num ) ==

.kept ( Age -- Age ) [
  Age ->
] ::

.years ( Age -- Num ) [
  Age -> Age>>
] ::
");
    err(
        ".Page ( Page .id Num .paths Str ) ;\n\n.bad ( Page -- Num ) [ (Page a) -> a ] ::\n",
        "expected pattern",
    );
    err(
        ".Page ( Page .id Num .paths Str ) ;\n\n.bad ( Page -- Page ) [ (Page) -> ] ::\n",
        "pattern Page needs a field name or ..",
    );
    err(
        ".Option ( a. None | Some a ) ;\n\n.bad ( a. (Option a) -- a ) [ (None _) -> None>> ] ::\n",
        "pattern None expects 0 fields",
    );
    err(
        &checks(".Option ( a. None | Some a ) ;\n\n.bad ( a. (Option a) -- a ) [ (Some (Array Num)) -> ] ::\n"),
        "non-exhaustive match: None, Some",
    );
    err(
        &checks(
            ".Option ( a. None | Some a ) ;\n\n.bad ( a. (Option a) -- a ) [ (Some Array) -> ] ::\n",
        ),
        "non-exhaustive match: None, Some",
    );
    err(
        ".Response ( Sent .status Num .body Str | Failure .code Num .message Str ) ;\n\n.bad ( Response -- Str ) [ [ body>> ] call ] ::\n",
        "field body is not the same on every constructor",
    );
    err(
        ".Response ( Sent .status Num .body Str | Failure .code Num .message Str ) ;\n\n.bad ( Response -- Str ) [\n  Sent -> [ body>> ] call,\n  Failure -> drop \"\"\n] ::\n",
        "field body is not the same on every constructor",
    );
    err(
        ".Response ( Sent .status Num .body Str | Failure .code Num .body Num ) ;\n\n.bad ( Response -- Str ) [ body>> ] ::\n",
        "field body is not the same on every constructor",
    );
}

#[test]
fn a_type_test_names_the_array() {
    ok(&checks(
        "\
.Option ( a. None | Some a ) ;

.normalizedItems ( (Option a) -- (Array Num) ) [
  (Some (Array Num)) -> Some>>,
  (Some (Array Str)) -> drop < 0 >,
  _ -> drop < >
] ::

.strings ( (Option a) -- (Array Str) ) [
  (Some (Array Str)) -> Some>>,
  _ -> drop < >
] ::

.amount ( (Option a) -- Num ) [
  (Some (Num)) -> Some>>,
  _ -> drop 0
] ::

.code ( (Option a) -- Int ) [
  (Some (Int)) -> Some>>,
  _ -> drop 0n
] ::

.anyArray ( (Option a) -- Bool ) [
  (Some (Array _)) -> drop true,
  _ -> drop false
] ::

.take ( (Option (Array Num)) -- (Array Num) ) [
  (Some (Array Num)) -> Some>>,
  None -> drop < >
] ::

.both ( (Option a) -- (Array Num) ) [
  (Some (Array Num)) -> Some>>,
  (Some (Array _)) -> drop < >,
  _ -> drop < >
] ::
",
    ));
    ok(&checks(
        "\
.Option ( a. None | Some a ) ;
.Pair ( a b. Pair .frs a .snd b ) ;
.Time ( Num ) -

.saved ( (Option (Pair Num Str)) -- (Option (Pair Num Str)) ) [
  (Some (Pair Num Str)) -> ,
  None -> drop None
] ::

.time ( (Option a) -- Num ) [
  (Some (Time)) -> Some>>,
  _ -> drop 0
] ::
",
    ));
    ok(&checks(
        "\
.Option ( a. None | Some a ) ;
.Person ( Person .who (Option Str) .age Num ) ;

.years ( Person -- Num ) [
  (Person (Some _) (Num)) -> age>>,
  (Person None _) -> drop 0
] ::

.nested ( Person -- Str ) [
  (Person (Some _) _) -> Person>> drop Some>>,
  (Person None _) -> drop \"\"
] ::
",
    ));
    err(
        &checks(".Option ( a. None | Some a ) ;\n\n.bad ( (Option a) -- (Array Num) ) [ (Some (Array Num)) -> Some>> ] ::\n"),
        "non-exhaustive match: None, Some",
    );
    err(
        &checks(".Option ( a. None | Some a ) ;\n\n.bad ( (Option (Array Str)) -- (Array Num) ) [\n  (Some (Array Num)) -> Some>>,\n  None -> drop < >\n] ::\n"),
        "type mismatch: expected Str, found Num",
    );
    err(
        ".Option ( a. None | Some a ) ;\n\n.bad ( (Option a) -- (Option Num) ) [\n  (Some (Option Num)) -> Some>>,\n  _ -> drop None\n] ::\n",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".StrMap ( a. ) *\n.Option ( a. None | Some a ) ;\n\n.bad ( (Option a) -- Num ) [\n  (Some (StrMap Num)) -> drop 0,\n  _ -> drop 0\n] ::\n",
        "no instance for Unary StrMap",
    );
    ok(&checks(
        ".Option ( a. None | Some a ) ;\n\n.seen ( (Option a) -- Num ) [\n  (Some (Unit)) -> drop 0,\n  _ -> drop 1\n] ::\n",
    ));
    err(
        ".Option ( a. None | Some a ) ;\n\n.bad ( (Option a) -- Num ) [\n  (Some (Array)) -> drop 0,\n  _ -> drop 0\n] ::\n",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".Option ( a. None | Some a ) ;\n.Side ( Left Str | Right Str ) ;\n\n.bad ( (Option Side) -- Str ) [\n  (Some (Right _) _) -> Some>> Right>>\n] ::\n",
        "pattern Some expects 1 field",
    );
    err(
        &checks(".Option ( a. None | Some a ) ;\n\n.bad ( (Option (Array Num)) -- (Array Num) ) [\n  (Some (Array Num)) -> Some>>,\n  (Some (Array Num)) -> Some>>,\n  None -> drop < >\n] ::\n"),
        "redundant pattern",
    );
}

#[test]
fn a_type_test_spills_the_value() {
    ok(&checks(
        "\
.Option ( a. None | Some a ) ;
.Pair ( a b. Pair .frs a .snd b ) ;
.Age ( Age Num ) ==

.amount ( (Option a) -- Num ) [
  (Some (Num)) -> Some>>,
  _ -> drop 0
] ::

.items ( (Option a) -- (Array Num) ) [
  (Some (Array Num)) -> Some>>,
  _ -> drop < >
] ::

.halves ( a b. (Pair a b) -- Num Str ) [
  (Pair (Num) (Str)) -> Pair>>,
  _ -> drop 0 \"\"
] ::

.take ( (Option Num) -- Num ) [
  (Some (Num)) -> Some>>,
  None -> drop 0
] ::

.years ( Age -- Num ) [
  (Age (Num)) -> Age>>
] ::

.checked ( (Option a) -- Num ) [
  (Some (Num)) -> drop 1,
  _ -> drop 0
] ::

.plain ( a. a (Option a) -- a ) [
  _ Some -> Some>> nip,
  _ None -> drop
] ::
",
    ));
    err(
        &checks(
            ".Option ( a. None | Some a ) ;\n\n.bad ( (Option a) -- Num ) [ (Some (Num)) -> Some>> ] ::\n",
        ),
        "non-exhaustive match: None, Some",
    );
    err(
        ".Pair ( a b. Pair .frs a .snd b ) ;\n\n.bad ( a b. (Pair a b) -- Num ) [ (Pair (Num) ..) -> drop 0 ] ::\n",
        "expected pattern",
    );
    err(
        ".Option ( a. None | Some a ) ;\n.Side ( Left Str | Right Str ) ;\n\n.bad ( (Option Side) -- Str ) [ (Some (Right _) ..) -> Some>> Right>> ] ::\n",
        "expected pattern",
    );
    err(
        ".Pair ( a b. Pair .frs a .snd b ) ;\n\n.bad ( a b. (Pair a b) -- a ) [ (Pair x ..) -> x ] ::\n",
        "expected pattern",
    );
    err(
        ".Option ( a. None | Some a ) ;\n\n.bad ( (Option a) -- Num ) [\n  (Some (Num) n ..) -> n,\n  _ -> drop 0\n] ::\n",
        "expected pattern",
    );
    err(
        ".Option ( a. None | Some a ) ;\n\n.bad ( (Option a) -- Num ) [\n  (Some (Num) .. ..) -> ,\n  _ -> drop 0\n] ::\n",
        "expected pattern",
    );
}

#[test]
fn a_shape_specializes_only_its_arm() {
    ok(&checks(
        "\
.held ( a. a -- a ) [
  Num -> ,
  _ ->
] ::

.fromNum ( -- Num ) [
  1 held
] ::

.fromStr ( -- Str ) [
  \"hi\" held
] ::

.nadd ( Num Num -- Num ) **

.sum ( a. a a -- a ) [
  _ Num -> nadd,
  _ _ -> drop
] ::

.two ( -- Num ) [
  1 2 sum
] ::

.text ( -- Str ) [
  \"a\" \"b\" sum
] ::
",
    ));
    ok(&checks(
        "\
.Option ( a. None | Some a ) ;

.chosen ( a. a (Option a) -- a ) [
  _ (Some (Num)) -> Some>> nip,
  _ Some -> Some>> nip,
  _ None -> drop
] ::

.fromNum ( -- Num ) [
  0 1 Some chosen
] ::

.fromStr ( -- Str ) [
  \"z\" \"hi\" Some chosen
] ::
",
    ));
    err(
        &checks(".Option ( a. None | Some a ) ;\n\n.bad ( a. a (Option a) -- a ) [\n  _ (Some (Num)) -> Some>> nip,\n  _ Some -> Some>> nip,\n  _ None -> drop drop 0\n] ::\n"),
        "type mismatch: expected a, found Num",
    );
    ok(&checks(
        "\
.Foldable ( f. .fold ( (f a) b (b a -- b) -- b ) ) &

.foldArray ( (Array a) b (b a -- b) -- b ) **
.size_array ( (Array a) -- Num ) **

( Foldable Array ) [ .fold foldArray ] #

.size ( Foldable f => (f a) -- Num ) [
  Array -> size_array,
  _ -> 0 [ drop ] fold
] ::

.counted ( (Array Num) -- Num ) [
  size
] ::

.take ( f a. (f a) -- (Array Num) ) [
  (Array Num) -> ,
  _ -> drop < >
] ::
",
    ));
    err(
        &checks(".Foldable ( f. .fold ( (f a) b (b a -- b) -- b ) ) &\n\n.foldArray ( (Array a) b (b a -- b) -- b ) **\n\n( Foldable Array ) [ .fold foldArray ] #\n\n.bad ( Foldable f => (f a) -- Num ) [\n  Array -> drop 0,\n  _ -> fold\n] ::\n"),
        "type mismatch: expected (.._ _ _ -- .._ _), found (f a)",
    );
    err(
        &checks(".Option ( a. None | Some a ) ;\n\n.bad ( a. (Option a) -- a ) [\n  Array -> ,\n  _ ->\n] ::\n"),
        "type mismatch: expected (Option a), found (Array _)",
    );
    err(
        ".StrMap ( a. ) *\n\n.bad ( a. (StrMap a) -- a ) [\n  StrMap -> ,\n  _ ->\n] ::\n",
        "no instance for Unary StrMap",
    );
    ok(&checks(
        "\
.id ( Num -- Num ) [
  1 -> drop 1,
  Num ->
] ::

.flag ( Bool -- Bool ) [
  Bool ->
] ::

.nothing ( Unit -- Unit ) [
  Unit ->
] ::

.same ( (Array a) -- (Array a) ) [
  Array ->
] ::
",
    ));
    err(
        &checks(".bad ( a. a -- a ) [ Num -> ] ::\n"),
        "non-exhaustive match: _",
    );
    err(
        &checks(".bad ( Num -- Num ) [ Num -> , _ -> drop 0 ] ::\n"),
        "redundant pattern",
    );
    err(
        &checks(".size_array ( (Array a) -- Num ) **\n\n.bad ( a. a -- Num ) [\n  (Array x) -> x,\n  _ -> drop 0\n] ::\n"),
        "expected pattern",
    );
    ok(&checks(
        "\
.size_array ( (Array a) -- Num ) **

.size ( a. a -- Num ) [
  (Array _) -> size_array,
  _ -> drop 0
] ::
",
    ));
    err(
        &checks(".bad ( a. a -- a ) [ Num -> , Num -> , _ -> ] ::\n"),
        "redundant pattern",
    );
    ok(&checks(
        "\
.kind ( a. a -- Num ) [
  Num -> drop 1,
  Str -> drop 2,
  _ -> drop 0
] ::
",
    ));
    err(
        ".bad ( a. a -- Bool ) [ checkNullary ] ::\n",
        "ambiguous constraint Nullary _",
    );
    err(
        ".Buffer () *\n\n.bad ( a. a -- a ) [ Buffer -> , _ -> ] ::\n",
        "no instance for Nullary Buffer",
    );
    err(
        ".Hub ( a. ) *\n.Option ( a. None | Some a ) ;\n\n.bad ( a. (Option a) -- Num ) [\n  (Some (Hub Num)) -> drop 0,\n  _ -> drop 0\n] ::\n",
        "no instance for Unary Hub",
    );
    err(
        ".Map ( k a. ) *\n.Option ( a. None | Some a ) ;\n\n.bad ( a. (Option a) -- Num ) [\n  (Some (Map Str)) -> drop 0,\n  _ -> drop 0\n] ::\n",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".Map ( k a. ) *\n.Option ( a. None | Some a ) ;\n\n.bad ( a. (Option a) -- Num ) [\n  (Some (Map Str Num)) -> drop 0,\n  _ -> drop 0\n] ::\n",
        "no instance for Binary Map",
    );
    ok(&checks(
        "\
.Buffer () *
.isBuffer ( b. b -- Bool ) **
.sizeBuffer ( Buffer -- Num ) **
( Nullary Buffer ) [ .checkNullary isBuffer ] #

.bytes ( b. b -- Num ) [
  Buffer -> sizeBuffer,
  Array -> drop 0,
  Num -> ,
  _ -> drop 0
] ::

.held ( a. a -- a ) [
  Num -> ,
  _ ->
] ::

.Map ( k a. ) *
.isMap ( b. b -- Bool ) **
.keyMap ( k a. (Map k a) (k -- Bool) -- Bool ) **
.valMap ( k a. (Map k a) (a -- Bool) -- Bool ) **
( Binary Map ) [ .checkBinary isMap .checkBinary_1 keyMap .checkBinary_2 valMap ] #

.picked ( f a. (f a) -- Num ) [
  (Map Str Num) -> drop 1,
  Map -> drop 2,
  _ -> drop 0
] ::

.values ( a. (Map Str a) -- Num ) [
  (Map _ Num) -> drop 1,
  _ -> drop 0
] ::
",
    ));
}

#[test]
fn fields_read_a_product() {
    ok(".Person ( Person .name Str .age Num ) ;\n.Human ( Person ) -\n\n.older ( Human -- Human ) [ 37 >>age ] ::\n");
    ok(".Pair ( a b. Pair .frs a .snd b ) ;\n\n.frs ( (Pair Int Str) -- Int ) [ frs>> ] ::\n");
    err(
        ".bad ( a. a -- Str ) [ name>> ] ::",
        "type mismatch: expected a data type, found a",
    );
    err(
        ".Time ( Num ) -\n\n.bad ( Time -- Str ) [ name>> ] ::",
        "type mismatch: expected a data type, found Num",
    );
    err(
        ".bad ( Int -- Int ) [ 1 >>age ] ::",
        "type mismatch: expected a data type, found Int",
    );
    err(
        ".bad ( -- Str ) [ { name: \"Ada\" } ] ::",
        "expected term",
    );
    err(".bad ( Int -- Int ) [ +city ] ::", "unexpected character");
    err(
        ".Person ( Person .name Str .age Num ) ;\n\n.bad ( Person -- Str ) [ age>> ] ::",
        "type mismatch: expected Str, found Num",
    );
}

#[test]
fn checks_classes() {
    ok(".Show ( a. .show ( a -- Str ) ) &\n");
    ok(".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n( Eq Int ) [ .eq eqInt ] #\n\n.use ( Int Int -- Bool ) [ eq ] ::\n\n.same ( a. Eq a => a a -- Bool ) [ eq ] ::\n\n.useSame ( Int Int -- Bool ) [ same ] ::\n\n.eqBool ( Bool Bool -- Bool ) [ drop drop true ] ::\n\n( Eq Bool ) [ .eq eqBool ] #\n");
    ok(".Maybe ( a. Nothing | Just a ) ;\n\n.Functor ( f. .map ( a b. (f a) (a -- b) -- (f b) ) ) &\n\n.mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) ) [\n  Nothing _ -> drop2 Nothing,\n  Just _ -> [ Just>> ] dip call Just\n] ::\n\n( Functor Maybe ) [ .map mapMaybe ] #\n\n.use ( (Maybe Int) -- (Maybe Int) ) [ [ dup drop ] map ] ::\n");
    ok(".idf ( f a. (f a) -- (f a) ) [ dup drop ] ::");
    err("( Show Int ) [ .show showInt ] #", "undefined class Show");
    err(
        ".bad ( a. Show a => a -- a ) [ dup drop ] ::",
        "undefined class Show",
    );
    err(
        ".Eq ( .eq ( Int -- Int ) ) &\n",
        "expected type variable",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) .differ ( a a -- Bool ) ) &\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n( Eq Int ) [ .eq eqInt ] #\n",
        "Eq Int is missing method differ",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) .differ ( a a -- Bool ) ) &\n\n( Eq Int ) #\n",
        "Eq Int is missing methods eq, differ",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Show ( a. .show ( a -- Str ) ) &\n\n( Eq, Show Int ) #\n",
        "Eq Int is missing method eq",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.bad ( Int -- Int ) [ dup drop ] ::\n\n( Eq Int ) [ .eq bad ] #\n",
        "Eq Int method eq: type mismatch: expected Bool, found Int",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n( Eq Int ) [ .eq missing ] #\n",
        "Eq Int method eq: undefined word missing",
    );
    ok(".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n( Eq Int ) [ .eq eqInt ] #\n");
    ok(".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.eqInt ( Int Int -- Bool ) **\n\n( Eq Int ) [ .eq eqInt ] #\n");
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.use ( Str Str -- Bool ) [ eq ] ::\n",
        "no instance for Eq Str",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n( Eq Int ) [ .eq eqInt ] #\n\n( Eq Int ) [ .eq eqInt ] #\n",
        "incoherent instance Eq Int",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Maybe ( a. Nothing | Just a ) ;\n\n.eqMaybe ( a. (Maybe a) (Maybe a) -- Bool ) [ drop drop true ] ::\n\n( Eq (Maybe a) ) [ .eq eqMaybe ] #\n\n( Eq (Maybe Int) ) [ .eq eqMaybe ] #\n",
        "incoherent instance Eq (Maybe Int)",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Maybe ( a. Nothing | Just a ) ;\n\n.eqMaybe ( a. Eq (Maybe a) => (Maybe a) (Maybe a) -- Bool ) [ drop drop true ] ::\n\n( Eq (Maybe a) ) [ .eq eqMaybe ] #\n\n.use ( (Maybe Int) (Maybe Int) -- Bool ) [ eq ] ::\n",
        "cyclic instance: Eq (Maybe Int)",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.eqWeird ( b. Eq b => Int Int -- Bool ) [ drop drop true ] ::\n\n( Eq Int ) [ .eq eqWeird ] #\n",
        "Eq Int method eq: ambiguous constraint Eq _",
    );
    err(
        ".Neutral ( a. .empty ( -- a ) ) &\n\n.emptyString ( -- Str ) [ \"\" ] ::\n\n( Neutral Str ) [ .empty emptyString ] #\n\n.bad ( -- Int ) [ empty drop 1n ] ::\n",
        "ambiguous constraint Neutral _",
    );
}

#[test]
fn bang_is_not_syntax() {
    err(
        ".bad ( Int -- Int ! {} ) [ dup drop ] ::",
        "unexpected character",
    );
    err(
        ".print ( Str -- ! { console } ) **\n",
        "unexpected character",
    );
}

#[test]
fn different_branch_effects_fail_the_occurs_check() {
    err(
        ".bad ( a. a Bool -- a ) [ [ drop ] [ dup ] if ] ::",
        "occurs check failed",
    );
}

#[test]
fn interface_checks_signatures_only() {
    check_source("language 2\n.id ( a. a -- a ) ::\n", ParseMode::Interface).unwrap();
    check_source(
        "language 2\n.read ( -- Str ) **\n",
        ParseMode::Interface,
    )
    .unwrap();
    check_source("language 2\n.x ( Num ) :\n", ParseMode::Interface).unwrap();
    check_source(
        "language 2\n.hidden ( Int -- Int ) [ dup drop ] ::\n",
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
    ok(&checks(".kept ( a. a -- a ) [ Num -> , _ -> ] ::\n.fromNum ( -- Num ) [ 1 kept ] ::\n.fromStr ( -- Str ) [ \"hi\" kept ] ::\n"));
    ok(".Option ( a. None | Some a ) ;\n.peek ( a. (Option a) -- Num ) [ (Some _) -> drop 0, None -> drop 1 ] ::\n");
    err(
        ".bad ( a. a -- Num ) [ _ -> 0 ] ::\n",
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
        ".Maybe ( a. Nothing | Just a ) ;\n\n.gone ( {ty} -- ) [ drop ] ::\n"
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
        "( Comparable, eq ) @\n\n.Comparable ( a. .eq ( a a -- Bool ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let ints = parse(
        "() @\n\"Ply/Comparable\" ( Comparable ) ~\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n( Comparable Int ) [ .eq eqInt ] #\n",
        ParseMode::Source,
    )
    .unwrap();
    let hashable = parse(
        "( Hashable, hash ) @\n\"Ply/Comparable\" ( Comparable ) ~\n\"Ply/Int\" ~\n\n.Hashable ( a. Comparable a => .hash ( a -- Int ) ) &\n\n.hashInt ( Int -- Int ) [ dup drop ] ::\n\n( Hashable Int ) [ .hash hashInt ] #\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(
        "\"Ply/Hashable\" ( hash ) ~\n\n.use ( Int -- Int ) [ hash ] ::\n",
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
        "( Mappable ) @\n\n.Mappable ( f. .map ( a b. (f a) (a -- b) -- (f b) ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let applicable = parse(
        "( Applicable ) @\n\"Ply/Mappable\" ( Mappable ) ~\n\n.Applicable ( f. Mappable f => .apply ( a b. (f a) (f (a -- b)) -- (f b) ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let flat = parse(
        "( Flatmappable ) @\n\"Ply/Applicable\" ( Applicable ) ~\n\n.Flatmappable ( f. Applicable f => .flatmap ( a b. (f a) (a -- (f b)) -- (f b) ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse("\"Ply/Flatmappable\" ( Flatmappable ) ~\n", ParseMode::Source).unwrap();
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
        "( Mappable ) @\n\n.Mappable ( f. .map ( a b. (f a) (a -- b) -- (f b) ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let applicable = parse(
        "( Applicable ) @\n\"Ply/Mappable\" ( Mappable ) ~\n\n.Applicable ( f. Mappable f => .apply ( a b. (f a) (f (a -- b)) -- (f b) ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let flat = parse(
        "( Flatmappable ) @\n\"Ply/Applicable\" ( Applicable ) ~\n\n.Flatmappable ( f. Applicable f => .flatmap ( a b. (f a) (a -- (f b)) -- (f b) ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse("\"Ply/Flatmappable\" ( Flatmappable ) ~\n", ParseMode::Source).unwrap();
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
        "( Comparable, eq ) @\n\n.Comparable ( a. .eq ( a a -- Bool ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let number = parse(
        "\"Ply/Comparable\" ( Comparable ) ~\n\n.eq ( Num Num -- Bool ) [ drop drop true ] ::\n\n( Comparable Num ) [ .eq eq ] #\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(
        "\"Ply/Comparable\" ( Comparable, eq ) ~\n\"Ply/Number\" ~\n\n.use ( Num Num -- Bool ) [ eq ] ::\n",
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
        "( Maybe, Nothing, Just, fromMaybe ) @\n\n.Maybe ( a. Nothing | Just a ) ;\n\n.fromMaybe ( a. a (Maybe a) -- a ) [\n  Nothing -> drop,\n  Just -> Just>> nip\n] ::\n\n.hidden ( Int -- Int ) [ dup drop ] ::\n",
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
        "\"Data/Maybe\" ( fromMaybe, Nothing ) ~\n\n.use ( Int -- Int ) [ Nothing fromMaybe ] ::\n",
    )
    .unwrap();
    let missing_word =
        check_import("\"Data/Maybe\" ( Maybe ) ~\n\n.use ( a. -- (Maybe a) ) [ Nothing ] ::\n")
            .unwrap_err();
    assert_eq!(missing_word.message, "undefined word Nothing");
    let missing_type =
        check_import("\"Data/Maybe\" ( Nothing ) ~\n\n.use ( a. -- (Maybe a) ) [ Nothing ] ::\n")
            .unwrap_err();
    assert_eq!(missing_type.message, "undefined type Maybe");
    let hidden = check_import("\"Data/Maybe\" ( hidden ) ~\n\n.use ( Int -- Int ) [ hidden ] ::\n")
        .unwrap_err();
    assert_eq!(hidden.message, "~ \"Data/Maybe\" does not export hidden");
}

#[test]
fn a_renamed_import_keeps_the_canonical_name() {
    let provider = parse(
        "( Maybe, Nothing, Just, fromMaybe ) @\n\n.Maybe ( a. Nothing | Just a ) ;\n\n.fromMaybe ( a. a (Maybe a) -- a ) [\n  Nothing -> drop,\n  Just -> Just>> nip\n] ::\n",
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
        "\"Data/Maybe\" .Bus ~\n\n.open ( (Bus:Maybe Int) -- Int ) [\n  Bus:Just -> Bus:Just>>,\n  Bus:Nothing -> drop 0n\n] ::\n\n.use ( Int -- Int ) [ Bus:Nothing Bus:fromMaybe ] ::\n",
    )
    .unwrap();
    let js = alias.anf.javascript();
    assert!(js.contains(".$$tag === \"Just\""), "{js}");
    assert!(js.contains("Bus$Nothing"), "{js}");
    assert!(js.contains("Bus$fromMaybe"), "{js}");
    assert!(!js.contains(".$$tag === \"Bus"), "{js}");
    let partial = check_import(
        "\"Data/Maybe\" .Bus ~\n\n.open ( (Bus:Maybe Int) -- Int ) [ Bus:Just -> Bus:Just>> ] ::\n",
    )
    .unwrap_err();
    assert_eq!(partial.message, "non-exhaustive match: Nothing");
    let hidden_type =
        check_import("\"Data/Maybe\" .Bus ~\n\n.use ( a. -- (Maybe a) ) [ Nothing ] ::\n")
            .unwrap_err();
    assert_eq!(hidden_type.message, "undefined type Maybe");
    let hidden_word = check_import(
        "\"Data/Maybe\" .Bus ~\n\n.use ( a. a (Bus:Maybe a) -- a ) [ Nothing Bus:fromMaybe ] ::\n",
    )
    .unwrap_err();
    assert_eq!(hidden_word.message, "undefined word Nothing");
    let renamed = check_import(
        "\"Data/Maybe\" ( Maybe .Option, Just .Yes, Nothing .No, fromMaybe ) ~\n\n.open ( (Option Int) -- Int ) [\n  No -> drop 0n,\n  Yes -> Yes>>\n] ::\n\n.make ( Int -- (Option Int) ) [ Yes ] ::\n",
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
        "\"Data/Maybe\" ( Maybe, Nothing .a, Nothing .b ) ~\n\n.use ( -- (Maybe Int) (Maybe Int) ) [ a b ] ::\n",
    )
    .unwrap();
    let module = parse(
        "\"Data/Maybe\" .Bus ~\n\"Data/Maybe\" .Bus ~\n\n.open ( (Bus:Maybe Int) -- Int ) [\n  Bus:Nothing -> drop 0n,\n  Bus:Just -> Bus:Just>>\n] ::\n",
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
    assert_eq!(duplicate.message, "duplicate definition Bus:Maybe");

    let equal = parse(
        "( Equal, eq ) @\n\n.Equal ( a. .eq ( a a -- Bool ) ) &\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_equal = vec![super::KnownModule::new("Equal".to_string(), equal.clone())];
    let caller = parse(
        "\"Equal\" ( Equal .Eq, eq .same ) ~\n\n.use ( Eq a => a a -- Bool ) [ same ] ::\n",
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
        "( Box, Mk ) @\n\n.Box ( a. Mk .one a .two a ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let other = parse(
        "( Box, wrap ) @\n\n.Box ( a. Box a ) ;\n\n.wrap ( a. a -- (Box a) ) [ Box ] ::\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_num = vec![super::KnownModule::new("Num.ply".to_string(), num.clone())];
    let known_other = vec![super::KnownModule::new(
        "Other.ply".to_string(),
        other.clone(),
    )];
    let module = parse(
        "\"Num\" ( Mk ) ~\n\"Other\" ( wrap ) ~\n\n.id ( Int -- Int ) [ dup drop ] ::\n",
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
        "( Box, Mk ) @\n\n.Box ( a. Mk .one a .two a ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_twin = vec![super::KnownModule::new(
        "Twin.ply".to_string(),
        twin.clone(),
    )];
    let again = parse(
        "\"Num\" ( Box ) ~\n\"Twin\" ( Box ) ~\n\n.id ( Int -- Int ) [ dup drop ] ::\n",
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
        "\"Num\" ( Box ) ~\n\"Num\" ( Mk ) ~\n\n.pair ( a. a a -- (Box a) ) [ Mk ] ::\n",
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
        "( Prop, Mark ) @\n\n.Prop ( Mark .key Str .value Str ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let child = parse(
        "( Child ) @\n\n.Mark ( Mark .host Int .walk Int .data Int ) ;\n\n.Child ( Child ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_element = vec![super::KnownModule::new(
        "Element".to_string(),
        element.clone(),
    )];
    let known_child = vec![super::KnownModule::new("Child".to_string(), child.clone())];
    let module = parse(
        "\"Element\" ( Prop, Mark ) ~\n\"Child\" ( Child ) ~\n\n.page ( Str Str -- Prop ) [ Mark ] ::\n",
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
        "( show ) @\n\n.Secret ( Secret ) ;\n\n.show ( Secret -- Secret ) [ dup drop ] ::\n",
        "public scheme mentions private Secret",
    );
    ok("() @\n\n.Secret ( Secret ) ;\n\n.show ( Secret -- Secret ) [ dup drop ] ::\n");
}

#[test]
fn fields_stay_with_the_constructor() {
    ok("( Box ) @\n\n.Box ( a. Mk .one a .two a ) ;\n\n.read ( a. (Box a) -- a ) [ one>> ] ::\n");
    let provider = parse(
        "( Box, Mk ) @\n\n.Box ( a. Mk .one a .two a ) ;\n",
        ParseMode::Source,
    )
    .unwrap();
    let known = vec![super::KnownModule::new(
        "Data/Box".to_string(),
        provider.clone(),
    )];
    let hidden = parse(
        "\"Data/Box\" ( Box ) ~\n\n.read ( a. (Box a) -- a ) [ one>> ] ::\n",
        ParseMode::Source,
    )
    .unwrap();
    let error = super::check_with_imports(
        &hidden,
        &[super::ResolvedImport {
            provider: &provider,
            import: &hidden.imports[0],
            known: &known,
        }],
    )
    .unwrap_err();
    assert_eq!(error.message, "fields of Box are private");
    let open = parse(
        "\"Data/Box\" ( Box, Mk ) ~\n\n.read ( a. (Box a) -- a ) [ one>> ] ::\n",
        ParseMode::Source,
    )
    .unwrap();
    super::check_with_imports(
        &open,
        &[super::ResolvedImport {
            provider: &provider,
            import: &open.imports[0],
            known: &known,
        }],
    )
    .unwrap();
}

#[test]
fn a_data_type_does_not_receive_an_instance() {
    err(
        "\
.Setoid ( a. .eq ( a a -- Bool ) ) &

.eqInt ( Int Int -- Bool ) [ drop drop true ] ::

( Setoid Int ) [ .eq eqInt ] #

.Person ( Person .name Int .age Int ) ;

.same ( Person Person -- Bool ) [ eq ] ::
",
        "no instance for Setoid Person",
    );
    err(
        "\
.Show ( a. .show ( a -- Str ) ) &

.showInt ( Int -- Str ) [ drop \"n\" ] ::

( Show Int ) [ .show showInt ] #

.Person ( Person Int ) ;

.shown ( Person -- Str ) [ show ] ::
",
        "no instance for Show Person",
    );
    err(
        "\
.Setoid ( a. .eq ( a a -- Bool ) ) &

.Ord ( a. Setoid a => .lte ( a a -- Bool ) ) &

.eqInt ( Int Int -- Bool ) [ drop drop true ] ::

.lteInt ( Int Int -- Bool ) [ drop drop true ] ::

( Setoid Int ) [ .eq eqInt ] #

( Ord Int ) [ .lte lteInt ] #

.Answer ( No | Yes Int ) ;

.ordered ( Answer Answer -- Bool ) [ lte ] ::
",
        "no instance for Ord Answer",
    );
    err(
        "\
.Setoid ( a. .eq ( a a -- Bool ) ) &

.Hash ( a. Setoid a => .hash ( a -- Int ) ) &

.eqInt ( Int Int -- Bool ) [ drop drop true ] ::

.hashInt ( Int -- Int ) [ dup drop ] ::

( Setoid Int ) [ .eq eqInt ] #

( Hash Int ) [ .hash hashInt ] #

.Person ( Person .name Int .age Int ) ;

.hashed ( Person -- Int ) [ hash ] ::
",
        "no instance for Hash Person",
    );
    ok("\
.Show ( a. .show ( a -- Str ) ) &

.showInt ( Int -- Str ) [ drop \"n\" ] ::

( Show Int ) [ .show showInt ] #

.Person ( Person Int ) ;

.showPerson ( Person -- Str ) [ drop \"hand\" ] ::

( Show Person ) [ .show showPerson ] #

.shown ( Person -- Str ) [ show ] ::
");
}

#[test]
fn checks_arrays_strings_and_maps() {
    ok(".none ( -- (Array Int) ) [ <> ] ::");
    ok(".nums ( -- (Array Num) ) [ < 1 2 3 > ] ::");
    ok(".paired ( -- (Array Num) ) [ < 1 dup > ] ::");
    ok(".kept ( -- (Array Num) ) [ < 1 9 drop 2 > ] ::");
    ok(".one ( -- Num ) [ 1 ] ::\n\n.two ( -- Num ) [ 2 ] ::\n\n.both ( -- (Array Num) ) [ < one two > ] ::");
    ok(".pair ( -- Num Num ) [ 1 2 ] ::\n\n.fromPair ( -- (Array Num) ) [ < pair > ] ::");
    ok(".ran ( -- (Array Num) ) [ < [ 1 ] call [ 2 ] call > ] ::");
    ok(".Maybe ( a. Nothing | Just a ) ;\n\n.opts ( -- (Array (Maybe Num)) ) [ < 1 Just Nothing > ] ::");
    ok(".grid ( -- (Array (Array Num)) ) [ < < 1 dup > < 3 > > ] ::");
    ok(".repeat ( Num -- (Array Num) ) [ .n : < n dup > ] ::");
    ok(".hidden ( Num -- (Array Num) ) [ drop < 1 > ] ::");
    ok(".quotes ( -- (Array (Num -- Num)) ) [ < [ dup drop ] [ dup drop ] > ] ::");
    err(".bad ( Num -- (Array Num) ) [ < dup > ] ::", "stack underflow");
    err(
        ".pair ( -- Num Str ) [ 1 \"a\" ] ::\n\n.bad ( -- (Array Num) ) [ < pair > ] ::",
        "type mismatch: expected Num, found Str",
    );
    ok(".Person ( Person .name Str .age Num ) ;\n\n.person ( -- Person ) [ \"Ada\" 36 Person ] ::");
    ok(".Person ( Person .name Str .age Num ) ;\n\n.older ( Person -- Person ) [ 37 >>age ] ::");
    ok(".text ( -- Str ) [ \"ab\" ] ::");
    ok(".StrMap ( a. ) *\n\n.hold ( (StrMap Num) -- (StrMap Num) ) [ dup drop ] ::");
    err(
        ".bad ( -- (Array Num) ) [ < 1 \"a\" > ] ::",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".Person ( Person .name Str .age Num ) ;\n\n.bad ( Person -- Person ) [ 1 >>city ] ::",
        "Person has no field city",
    );
    err(".Array ( a. Mk a ) ;", "cannot redefine builtin Array");
    err(".bad ( Int Int -- Int ) [ iadd ] ::", "undefined word iadd");
    err(
        ".bad ( -- (Array Num) ) [ < 1 2 3 > [ dup drop ] amap ] ::",
        "undefined word amap",
    );
}

#[test]
fn locals_are_captured_by_quotations() {
    ok(".addToAll ( Num (Array Num) -- (Array Num) ) [\n  .xs : .n : xs [ n ] drop\n] ::\n");
    ok(".curry ( a b c. a (a b -- c) -- (b -- c) ) [\n  .q : .x : [ x swap q call ]\n] ::\n");
    ok(".both ( Int Int -- Int Int ) [ .x : .y : y x ] ::\n");
    ok(".inner ( Int Int -- Int ) [\n  .n : .x : x [ .n : n ] call\n] ::\n\n.quoted ( a b. a b -- b a ) [ [ .y : .x : y x ] call ] ::\n\n.one ( a. a -- a ) [ [ .x : x ] call ] ::\n");
    err(
        ".bad ( Int Int -- Int ) [ .n : .n : n ] ::\n",
        "duplicate definition n",
    );
    err(".bad ( -- Int ) [ .n : n ] ::\n", "stack underflow");
    err(".bad ( Int -- Int ) [ -> n ] ::", "expected term");
    err(".bad ( Int -- Int ) [ [ -> n ] ] ::", "expected term");
}

#[test]
fn synonyms_expand_and_newtypes_stay_nominal() {
    ok(".Person ( Person .name Str .age Num ) ;\n.Human ( Person ) -\n\n.older ( Human -- Human ) [ 37 >>age ] ::\n");
    ok(".Pair ( a b. Pair .left a .right b ) ;\n.Twin ( a. Pair a a ) -\n\n.id ( (Twin Int) -- (Pair Int Int) ) [ dup drop ] ::\n");
    ok(".Alias ( Int ) -\n\n.use ( Alias -- Int ) [ dup drop ] ::\n");
    ok(".Maybe ( a. Nothing | Just a ) ;\n.Answer ( Maybe Int ) -\n\n.get ( Answer -- Int ) [\n  Nothing -> drop 0n,\n  Just -> Just>>\n] ::\n");
    ok(".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Person ( Person .name Str .age Num ) ;\n.Human ( Person ) -\n\n.eqHuman ( Human Human -- Bool ) [ drop drop true ] ::\n\n( Eq Human ) [ .eq eqHuman ] #\n\n.same ( Human Human -- Bool ) [ eq ] ::\n");
    ok(".Person ( Person Str ) ;\n.Alias ( Person ) -\n\n.Eq ( a. .eq ( a a -- Bool ) ) &\n\n.eqPerson ( Person Person -- Bool ) [ drop drop true ] ::\n\n( Eq Alias ) [ .eq eqPerson ] #\n");
    ok(".Age ( Age Num ) ==\n\n.older ( Age -- Age ) [ Age -> Age>> Age ] ::\n");
    ok(".Age ( Age Num ) ==\n\n.Eq ( a. .eq ( a a -- Bool ) ) &\n\n.eqAge ( Age Age -- Bool ) [ drop drop true ] ::\n\n( Eq Age ) [ .eq eqAge ] #\n");
    err(".A ( A ) -", "cyclic type A");
    err(
        ".A ( Maybe A ) -\n\n.Maybe ( a. Nothing | Just a ) ;",
        "cyclic type A",
    );
    err(".A ( B ) -\n\n.B ( A ) -", "cyclic type A");
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.F ( Maybe ) -",
        "type constructor Maybe expects 1 argument",
    );
    err(".Int ( Num ) -", "cannot redefine builtin Int");
    err(
        ".Person ( Person ) ;\n\n.Person ( Int ) -",
        "duplicate definition Person",
    );
    err(".Pair ( a a. a ) -", "duplicate type variable a");
    err(
        ".Age ( Age Num ) ==\n\n.bad ( Age -- Num ) [ dup drop ] ::\n",
        "type mismatch: expected Num, found Age",
    );
    err(
        ".Pair ( Left Int | Right Int ) ==",
        "newtype expects one constructor",
    );
    err(".Unitish ( Unitish ) ==", "newtype expects one field");
    err(
        ".Two ( Two .one Int .two Int ) ==",
        "newtype expects one field",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Person ( Person .name Str .age Num ) ;\n.Human ( Person ) -\n\n.eqHuman ( Human Human -- Bool ) [ drop drop true ] ::\n\n.eqPerson ( Person Person -- Bool ) [ drop drop true ] ::\n\n( Eq Human ) [ .eq eqHuman ] #\n\n( Eq Person ) [ .eq eqPerson ] #\n",
        "incoherent instance Eq Person",
    );
}

#[test]
fn a_foreign_type_is_indexed_by_its_parameter() {
    ok("\
.Hub ( a. ) *

.make ( a. -- (Hub a) ) **

.pass ( (Hub a) -- (Hub a) ) [ .hub : hub ] ::

.Tag ( a. .tag ( a -- Str ) ) &

.tagHub ( a. (Hub a) -- Str ) [ drop \"hub\" ] ::

( Tag (Hub a) ) [ .tag tagHub ] #
");
    err(
        ".Hub ( a. ) *\n\n.bad ( (Hub a) -- (Hub a) ) [ Listeners -> Listeners ] ::\n",
        "constructor Listeners is not a constructor of Hub",
    );
    err(
        "\
.Hub ( a. ) *

.num ( -- (Hub Num) ) **
.text ( -- (Hub Str) ) **

.mix ( -- (Hub Num) ) [ text ] ::
",
        "type mismatch: expected Num, found Str",
    );
}

#[test]
fn braces_and_plus_are_not_syntax() {
    err(".bad ( -- Str ) [ {} ] ::", "expected field name");
    err(".bad ( Int -- Int ) [ +name ] ::", "unexpected character");
    err(
        ".Person ( Person .name Str .age Num ) ;\n\n.bad ( Person -- Person ) [ \"Paris\" +city ] ::",
        "unexpected character",
    );
}

#[test]
fn record_construct_and_update_typecheck_and_reject_errors() {
    ok("\
.Person ( Person .name Str .age Num .city Str ) ;
.mk ( -- Person ) [ { \"Paris\" .city 30 .age \"Ada\" .name } Person ] ::
.mkFromStack ( Str Num -- Person ) [ { .age .name \"Lyon\" .city } Person ] ::
.upd ( Person -- Person ) [ { \"Grace\" .name dup age>> .age } >> ] ::
.updPoly ( Person -- Person ) [ [ { \"Berlin\" .city } >> ] call ] ::
");
    err(
        ".Person ( Person .name Str .age Num ) ;\n.bad ( -- Person ) [ { \"Ada\" .name } Person ] ::",
        "Person is missing field: age",
    );
    err(
        ".Person ( Person .name Str .age Num ) ;\n.bad ( -- Person ) [ { \"Ada\" .name 1 .age 2 .extra } Person ] ::",
        "Person has no field extra",
    );
    err(
        ".Person ( Person .name Str .age Num ) ;\n.bad ( -- Person ) [ { \"Ada\" .name \"Bob\" .name } Person ] ::",
        "duplicate field name",
    );
    err(
        ".Person ( Person .name Str .age Num ) ;\n.bad ( -- Person ) [ { \"Ada\" .name \"notnum\" .age } Person ] ::",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".Person ( Person .name Str .age Num ) ;\n.bad ( Person -- Person ) [ { \"notnum\" .age } >> ] ::",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".bad ( -- Str ) [ { \"Ada\" .name } ] ::",
        "expected constructor or '>>' after '}'",
    );
}

#[test]
fn named_signature_parameters_check_and_reject_errors() {
    ok("\
.Person ( Person .name Str .age Num ) ;
.mk ( .name Str .age Num -- Person ) [ { name .name age .age } Person ] ::
.mixed ( Str .age Num -- Person ) [ { .name age .age } Person ] ::
.applyTwice ( a. .f ( a -- a ) a -- a ) [ f call f call ] ::
.inQuote ( .x Num -- ( -- Num ) ) [ [ x ] ] ::
.Maybe ( a. Nothing | Just a ) ;
.withDefault ( a. .fallback a ( Maybe a ) -- a ) [
  Just -> Just>>,
  Nothing -> drop fallback
] ::
.outer ( Num -- Num ) [
  .inner ( .x Num -- Num ) [ x ] ::
  inner
] ::
");
    err(
        ".bad ( .x Num .x Str -- Num ) [ x ] ::",
        "duplicate definition x",
    );
    err(
        ".bad ( .dup Num -- Num ) [ dup ] ::",
        "cannot redefine builtin dup",
    );
    err(
        ".bad ( .x Num -- Num ) [ 2 .x = x ] ::",
        "no variable x",
    );
    err(
        ".bad ( .x Num -- Num ) [ drop x ] ::",
        "stack underflow",
    );
}

#[test]
fn imports_publish_synonym_names() {
    let provider = parse(
        "( Person, Human, older ) @\n\n.Person ( Person .name Str .age Num ) ;\n.Human ( Person ) -\n\n.older ( Human -- Human ) [ 37 >>age ] ::\n",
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
    check_import("\"Data/Person\" ( older, Human ) ~\n\n.use ( Human -- Human ) [ older ] ::\n")
        .unwrap();
    check_import(
        "\"Data/Person\" .Person ~\n\n.use ( Person:Human -- Person:Human ) [ Person:older ] ::\n",
    )
    .unwrap();
    let missing =
        check_import("\"Data/Person\" ( older ) ~\n\n.use ( Human -- Human ) [ older ] ::\n")
            .unwrap_err();
    assert_eq!(missing.message, "undefined type Human");
    let hidden =
        check_import("\"Data/Person\" ( older, Human ) ~\n\n.use ( Person -- Person ) [ drop ] ::\n")
            .unwrap_err();
    assert_eq!(hidden.message, "undefined type Person");
    let sneak = check_import(
        "\"Data/Person\" ( older ) ~\n\n.Sneak ( Person ) -\n\n.use ( Sneak -- Sneak ) [ drop ] ::\n",
    )
    .unwrap_err();
    assert_eq!(sneak.message, "undefined type Person");
}

#[test]
fn clauses_match_literals_slots_and_nesting() {
    ok(".toString ( Bool -- Str ) [\n  true -> drop \"true\",\n  false -> drop \"false\"\n] ::\n");
    ok(".fact ( Int -- Int ) [\n  0n -> drop 1n,\n  _ ->\n] ::\n");
    ok(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) ) [\n  Nothing _ -> drop2 Nothing,\n  Just _ -> [ Just>> ] dip call Just\n] ::\n\n.divInt ( Int Int -- (Maybe Int) ) [\n  _ 0n -> drop2 Nothing,\n  _ _ -> drop2 Nothing\n] ::\n\n.fromMaybe ( a. a (Maybe a) -- a ) [\n  _ Nothing -> drop,\n  _ Just -> Just>> nip\n] ::\n\n.flatten ( a. (Maybe (Maybe a)) -- (Maybe a) ) [\n  Nothing -> drop Nothing,\n  (Just Nothing) -> drop Nothing,\n  (Just (Just _)) -> Just>>\n] ::\n\n.fromJust ( (Maybe Int) -- Int ) [\n  Nothing -> drop 0n,\n  Just -> Just>>\n] ::\n\n.isJust ( a. (Maybe a) -- Bool ) [\n  Nothing -> drop false,\n  (Just _) -> drop true\n] ::\n",
    );
    ok(".addToAll ( Num (Array Num) -- (Array Num) ) [ .xs : .n : xs [ n ] drop ] ::\n");
    ok(".id ( a. a -- a ) [ _ -> ] ::\n");
    ok(".swapped ( a b. a b -- b a ) [ _ _ -> swap ] ::\n");
    ok(".held ( a. a Bool -- a ) [ true -> drop, false -> drop ] ::\n");
    ok(
        ".Pair ( a b. Pair .frs a .snd b ) ;\n\n.snd ( a b. (Pair a b) -- b ) [ (Pair _ _) -> Pair>> nip ] ::\n\n.both ( (Pair Bool Bool) -- Int ) [\n  (Pair true true) -> drop 1n,\n  (Pair true false) -> drop 2n,\n  (Pair false true) -> drop 3n,\n  (Pair false false) -> drop 4n\n] ::\n",
    );
    ok(
        ".Age ( Age Num ) ==\n\n.years ( Age -- Num ) [ (Age _) -> Age>> ] ::\n\n.bare ( Age -- Num ) [ Age -> Age>> ] ::\n",
    );
    ok(".bump ( Int -- Int ) [ 0n -> drop 1n, _ -> .n : [ n ] call ] ::\n");
    err(
        ".bad ( Int -- Int ) [ 0n -> drop 1n ] ::\n",
        "non-exhaustive match: Int",
    );
    err(
        ".bad ( Bool -- Int ) [ true -> drop 1n ] ::\n",
        "non-exhaustive match: false",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( (Maybe Int) -- Int ) [ Just -> Just>> ] ::\n",
        "non-exhaustive match: Nothing",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( a. (Maybe (Maybe a)) -- Int ) [\n  Nothing -> drop 0n,\n  (Just Nothing) -> drop 0n\n] ::\n",
        "non-exhaustive match: Just Just",
    );
    err(
        ".bad ( Bool -- Bool ) [\n  true -> ,\n  false -> ,\n  _ -> drop true\n] ::\n",
        "redundant pattern",
    );
    err(
        ".bad ( Int -- Int ) [\n  0n -> drop 1n,\n  0n -> drop 2n,\n  _ ->\n] ::\n",
        "redundant pattern",
    );
    err(
        ".bad ( Bool -- Bool ) [\n  _ -> drop true,\n  true -> drop false\n] ::\n",
        "redundant pattern",
    );
    err(
        ".bad ( Bool Bool -- Bool ) [\n  true -> drop,\n  false false -> drop2 false\n] ::\n",
        "expected 1 pattern",
    );
    err(
        ".bad ( Bool Bool -- Bool ) [\n  true false -> drop2 true,\n  _ -> drop true\n] ::\n",
        "expected 2 patterns",
    );
    err(".bad ( Int -- Int ) [ _ _ -> drop ] ::\n", "stack underflow");
    err(
        ".bad ( Bool -- Bool ) [ 0n -> drop true, _ -> ] ::\n",
        "type mismatch: expected Int, found Bool",
    );
    err(
        ".bad ( a. a -- a ) [ 0n -> drop 0n, _ -> ] ::\n",
        "type mismatch: expected Int, found a",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( (Maybe Int) -- Int ) [\n  (Just) -> drop 0n,\n  Nothing -> drop 0n\n] ::\n",
        "pattern Just needs a field name or ..",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( (Maybe Int) -- Int ) [ Foo -> drop 0n ] ::\n",
        "constructor Foo is not a constructor of Maybe",
    );
    err(
        ".bad ( Int -- Int ) [ Foo -> drop 0n, _ -> ] ::\n",
        "type mismatch: expected a data type, found Int",
    );
    err(
        ".Pair ( a b. Pair .frs a .snd b ) ;\n\n.bad ( (Pair Int Int) -- Int ) [ (Pair x x) -> x ] ::\n",
        "expected pattern",
    );
    err(
        ".Age ( Age Num ) ==\n\n.bad ( Age -- Num ) [ (Age 0) -> drop 0 ] ::\n",
        "non-exhaustive match: Age Num",
    );
}

#[test]
fn a_branching_recursive_type_is_shared() {
    ok(
        ".Tree ( Branch (Array Tree) | Left Tree | Right Tree | Leaf Str ) ;\n\n.label ( Tree -- Str ) [\n  (Branch _) -> drop \"\",\n  (Left (Leaf _)) -> Left>> Leaf>>,\n  (Left _) -> drop \"\",\n  (Right _) -> drop \"\",\n  (Leaf _) -> drop \"\"\n] ::\n",
    );
    err(
        ".Tree ( Branch (Array Tree) | Left Tree | Right Tree | Leaf Str ) ;\n\n.label ( Tree -- Str ) [ (Leaf _) -> Leaf>> ] ::\n",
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
        ".Box ( a. Mk a ) ;\n\n.unwrap ( {ty} -- Int ) [ {pat} -> drop 0n ] ::\n"
    ));
    let mut deep_ty = "Int".to_string();
    let mut deep_pat = "_".to_string();
    for _ in 0..18 {
        deep_ty = format!("(Box {deep_ty})");
        deep_pat = format!("(Mk {deep_pat})");
    }
    err(
        &format!(".Box ( a. Mk a ) ;\n\n.unwrap ( {deep_ty} -- Int ) [ {deep_pat} -> drop 0n ] ::\n"),
        "redundant pattern",
    );
    ok(".Rec ( More Rec | Stop ) ;\n\n.kind ( Rec -- Int ) [ Stop -> drop 0n, (More _) -> drop 0n ] ::\n");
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
        &format!(".Rec ( More Rec | Stop ) ;\n\n.kind ( Rec -- Int ) [\n  {chain}\n] ::\n"),
        &format!("non-exhaustive match: {missing}"),
    );
}

#[test]
fn array_patterns_match_a_fixed_length() {
    ok(
        ".isEmpty ( (Array a) -- Bool ) [\n  <> -> drop true,\n  _ -> drop false\n] ::\n\n.takeFive ( (Array Int) -- (Array Int) ) [\n  < 0n 1n _ _ _ > -> ,\n  _ ->\n] ::\n\n.flags ( (Array Bool) -- Bool ) [\n  < true > -> drop true,\n  < false > -> drop false,\n  _ -> drop false\n] ::\n\n.Maybe ( a. Nothing | Just a ) ;\n\n.onlyJust ( (Array (Maybe Int)) -- Bool ) [\n  < (Just _) > -> drop true,\n  _ -> drop false\n] ::\n\n.nested ( (Array (Array Num)) -- Bool ) [\n  < < _ > > -> drop true,\n  _ -> drop false\n] ::\n\n.Ages ( Array Int ) -\n\n.oneAge ( Ages -- Int ) [\n  < 1n > -> drop 1n,\n  _ -> drop 0n\n] ::\n\n.pair ( (Array Int) Bool -- Bool ) [\n  < 0n > true -> drop2 true,\n  < 0n > false -> drop2 false,\n  _ _ -> drop2 false\n] ::\n",
    );
    err(
        ".bad ( (Array Int) -- Int ) [ <> -> drop 0n ] ::\n",
        "non-exhaustive match: Array",
    );
    err(
        ".bad ( (Array Int) -- Int ) [\n  < 0n > -> drop 0n,\n  < 0n > -> drop 1n,\n  _ -> drop 0n\n] ::\n",
        "redundant pattern",
    );
    err(
        ".bad ( (Array Int) -- Int ) [\n  < _ > -> drop 0n,\n  < 0n > -> drop 0n,\n  _ -> drop 0n\n] ::\n",
        "redundant pattern",
    );
    err(
        ".bad ( (Array Bool) -- Bool ) [\n  < true > -> drop true,\n  < false > -> drop false,\n  < _ > -> drop false\n] ::\n",
        "redundant pattern",
    );
    err(
        ".bad ( (Array Int) Bool -- Bool ) [\n  < _ > _ -> drop2 true,\n  < 0n > true -> drop2 false\n] ::\n",
        "redundant pattern",
    );
    ok(".wider ( (Array Int) -- Int ) [\n  < 0n > -> drop 0n,\n  < _ > -> drop 1n,\n  _ -> drop 0n\n] ::\n");
    err(
        ".bad ( (Array Int) -- Int ) [\n  < 0 > -> drop 0n,\n  _ -> drop 0n\n] ::\n",
        "type mismatch: expected Num, found Int",
    );
    err(
        ".bad ( Int -- Int ) [ <> -> drop 0n, _ -> ] ::\n",
        "type mismatch: expected (Array _), found Int",
    );
    err(
        ".bad ( (Array Int) -- Int ) [ < a a > -> a, _ -> drop 0n ] ::\n",
        "expected pattern",
    );
}

#[test]
fn one_head_can_implement_several_classes() {
    ok(
        ".Box ( a. Mk a ) ;\n\n.Comparable ( a. .eq ( a a -- Bool ) ) &\n\n.Sortable ( a. .compare ( a a -- Bool ) ) &\n\n.eqBox ( (Box a) (Box a) -- Bool ) [ drop drop true ] ::\n\n.cmpBox ( (Box a) (Box a) -- Bool ) [ drop drop true ] ::\n\n( Comparable, Sortable (Box a) ) [ .eq eqBox .compare cmpBox ] #\n\n.useEq ( (Box Int) (Box Int) -- Bool ) [ eq ] ::\n\n.useCmp ( (Box Int) (Box Int) -- Bool ) [ compare ] ::\n",
    );
    err(
        ".Box ( a. Mk a ) ;\n\n.Comparable ( a. .eq ( a a -- Bool ) ) &\n\n.Mappable ( f. .map ( (f a) (a -- b) -- (f b) ) ) &\n\n.eqBox ( (Box a) (Box a) -- Bool ) [ drop drop true ] ::\n\n.mapBox ( (Box a) (a -- b) -- (Box b) ) [ drop Mk ] ::\n\n( Comparable, Mappable (Box a) ) [ .eq eqBox .map mapBox ] #\n",
        "kind mismatch: expected Type -> Type, found Type",
    );
}

#[test]
fn an_instance_word_must_cover_the_method() {
    err(
        ".Pair ( a b. Pair .frs a .snd b ) ;\n\n.Mappable ( f. .map ( (f a) (a -- b) -- (f b) ) ) &\n\n.mapLeft ( (Pair a b) (a -- c) -- (Pair c b) ) [ [ Pair>> ] dip swap [ call ] dip Pair ] ::\n\n( Mappable (Pair a) ) [ .map mapLeft ] #\n",
        "Mappable (Pair a) method map: type mismatch: expected _, found a",
    );
    ok(
        ".Pair ( a b. Pair .frs a .snd b ) ;\n\n.Mappable ( f. .map ( (f a) (a -- b) -- (f b) ) ) &\n\n.mapRight ( (Pair a b) (b -- c) -- (Pair a c) ) [ [ Pair>> ] dip call Pair ] ::\n\n( Mappable (Pair a) ) [ .map mapRight ] #\n\n.use ( (Pair Int Str) (Str -- Bool) -- (Pair Int Bool) ) [ map ] ::\n",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.Comparable ( a. .eq ( a a -- Bool ) ) &\n\n.Mappable ( f. .map ( (f a) (a -- b) -- (f b) ) ) &\n\n.mapCmp ( Comparable b => (Maybe a) (a -- b) -- (Maybe b) ) [ drop drop Nothing ] ::\n\n( Mappable Maybe ) [ .map mapCmp ] #\n",
        "Mappable Maybe method map: ambiguous constraint Comparable b",
    );
}

#[test]
fn a_superclass_constraint_brings_the_method() {
    ok(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Ord ( a. Eq a => .compare ( a a -- Bool ) ) &\n\n.Sort ( a. Ord a => .sort ( a -- a ) ) &\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n.cmpInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n.sortInt ( Int -- Int ) [ dup drop ] ::\n\n( Eq Int ) [ .eq eqInt ] #\n\n( Ord Int ) [ .compare cmpInt ] #\n\n( Sort Int ) [ .sort sortInt ] #\n\n.both ( Sort a => a a -- Bool ) [ eq ] ::\n\n.use ( Int Int -- Bool ) [ both ] ::\n\n.exact ( Eq a, Ord a => a a -- Bool ) [ eq ] ::\n",
    );
    ok(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Show ( a. .show ( a -- Str ) ) &\n\n.Both ( a. Eq a, Show a => .id ( a -- a ) ) &\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n.showInt ( Int -- Str ) [ drop \"n\" ] ::\n\n.idInt ( Int -- Int ) [ dup drop ] ::\n\n( Eq Int ) [ .eq eqInt ] #\n\n( Show Int ) [ .show showInt ] #\n\n( Both Int ) [ .id idInt ] #\n\n.both ( Both a => a a -- Bool ) [ eq ] ::\n\n.shown ( Both a => a -- Str ) [ show ] ::\n",
    );
    ok(
        ".Box ( a. Mk a ) ;\n\n.Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Ord ( a. Eq a => .compare ( a a -- Bool ) ) &\n\n.eqInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n.eqBox ( Eq a => (Box a) (Box a) -- Bool ) [ drop drop true ] ::\n\n.cmpBox ( (Box a) (Box a) -- Bool ) [ drop drop true ] ::\n\n( Eq Int ) [ .eq eqInt ] #\n\n( Eq (Box a) ) [ .eq eqBox ] #\n\n( Ord (Box a) ) [ .compare cmpBox ] #\n\n.both ( Ord (Box a) => (Box a) (Box a) -- Bool ) [ eq ] ::\n\n.use ( (Box Int) (Box Int) -- Bool ) [ both ] ::\n",
    );
    ok(
        ".Liftable ( m. .pure ( a -- (m a) ) ) &\n\n.Chainable ( m. .bind ( (m a) (a -- (m b)) -- (m b) ) ) &\n\n.step ( Liftable m, Chainable m => a (a -- (m b)) -- (m b) ) [ swap pure swap bind ] ::\n\n.step2 ( Liftable m => Chainable m => a (a -- (m b)) -- (m b) ) [ swap pure swap bind ] ::\n",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Ord ( a. Eq a => .compare ( a a -- Bool ) ) &\n\n.cmpInt ( Int Int -- Bool ) [ drop drop true ] ::\n\n( Ord Int ) [ .compare cmpInt ] #\n",
        "Ord Int has no instance for Eq Int",
    );
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Ord ( a. Eq a => .compare ( a a -- Bool ) ) &\n\n.cmp ( a a -- Bool ) [ drop drop true ] ::\n\n( Ord a ) [ .compare cmp ] #\n",
        "Ord a has no instance for Eq a",
    );
    ok("\
.Mappable ( f. .map ( (f a) (a -- b) -- (f b) ) ) &

.Sequenceable ( f. Mappable f => ) &

.Box ( a. Mk a ) ;

.mapBox ( (Box a) (a -- b) -- (Box b) ) [
  [ Mk>> ] dip call Mk
] ::

( Mappable Box ) [ .map mapBox ] #

( Sequenceable Box ) #

.use ( Sequenceable f => (f Int) (Int -- Bool) -- (f Bool) ) [ map ] ::
");
    ok("\
.Eq ( a. .eq ( a a -- Bool ) ) &

.Law ( a. Eq a => ) &

.eqInt ( Int Int -- Bool ) [ drop drop true ] ::

( Eq Int ) [ .eq eqInt ] #

( Law Int ) #

.use ( Law a => a a -- Bool ) [ eq ] ::
");
    err(
        "\
.Wrappable ( f. .wrap ( a -- (f a) ) ) &

.Box ( a. Mk a ) ;

.wrapBox ( a -- (Box a) ) [ Mk ] ::

( Wrappable Box ) [ .wrap wrapBox ] #

.Walk ( t. .step ( f a. Wrappable f => (t a) -- (f (t a)) ) ) &

.stepBox ( f a. (Box a) -- (f (Box a)) ) [ drop Mk ] ::

( Walk Box ) [ .step stepBox ] #
",
        "Walk Box method step: type mismatch: expected Wrappable f, found no constraint",
    );
    err(
        "\
.Eq ( a. Eq a => .eq ( a a -- Bool ) ) &
",
        "cyclic superclass: Eq",
    );
    err(
        "\
.Ord ( a. Missing a => .compare ( a a -- Bool ) ) &
",
        "undefined class Missing",
    );
    err(
        "\
.Eq ( a. .eq ( a a -- Bool ) ) &

.Ord ( a. Eq b => .compare ( a a -- Bool ) ) &
",
        "type variable b is not quantified",
    );
    err(
        "\
.Mappable ( f. .map ( (f a) (a -- b) -- (f b) ) ) &

.Bad ( f. Mappable f => .id ( f -- f ) ) &
",
        "kind mismatch: expected Type -> Type, found Type",
    );
    err(
        "\
.Eq ( a. .eq ( a a -- Bool ) ) &

.Ord ( a. Eq a, Eq a => .compare ( a a -- Bool ) ) &
",
        "duplicate definition Eq",
    );
    ok("\
.Mappable ( f. .map ( (f a) (a -- b) -- (f b) ) ) &

.Left ( f. Mappable f => ) &

.Right ( f. Mappable f => ) &

.Both ( f. Left f, Right f => ) &

.Box ( a. Mk a ) ;

.mapBox ( (Box a) (a -- b) -- (Box b) ) [
  [ Mk>> ] dip call Mk
] ::

( Mappable Box ) [ .map mapBox ] #

( Left Box ) #

( Right Box ) #

( Both Box ) #

.use ( Both f => (f Int) (Int -- Bool) -- (f Bool) ) [ map ] ::
");
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n\n.Ord ( a. Eq a => .compare ( a a -- Bool ) ) &\n\n.Show ( a. Eq a => .show ( a -- Str ) ) &\n\n.bad ( Ord a, Show a => a a -- Bool ) [ eq ] ::\n",
        "incoherent instance",
    );
}

#[test]
fn a_place_reads_writes_and_binds() {
    ok("\
10 .base ( Num ) :

.seed ( -- Num ) [ base ] ::

seed .scale ( Num ) :

.read ( -- Num ) [ base ] ::

.write ( Num -- ) [ .base = ] ::

.poke ( Num -- Num ) [
  .base =
  4 .base =
  base
] ::

.nest ( -- Num ) [
  20 .base :
  3 .scale :
  base
] ::
");
    err("base .base ( Num ) :\n", "variable base is not ready");
    err(
        "read .early ( Num ) :\n\n.read ( -- Num ) [ early ] ::\n",
        "variable early is not ready",
    );
    err(
        ".read ( -- Num ) [ later ] ::\n\nread .early ( Num ) :\n\n1 .later ( Num ) :\n",
        "variable later is not ready",
    );
    err(
        ".mid ( -- Num ) [ read ] ::\n\n.read ( -- Num ) [ early ] ::\n\nmid .early ( Num ) :\n",
        "variable early is not ready",
    );
    ok("\
1 .base ( Num ) :

.read ( -- Num ) [ base ] ::

read .early ( Num ) :
");
    err(
        "[ base ] call .base ( Num ) :\n",
        "variable base is not ready",
    );
    err(
        "1 .base = 0 .base ( Num ) :\n",
        "variable base is not ready",
    );
    err(
        "scale .base ( Num ) :\n\n1 .scale ( Num ) :\n",
        "variable scale is not ready",
    );
    err(".w ( Num -- ) [ .missing = ] ::\n", "no variable missing");
    err("0 .base ( a ) :\n", "type variable a is not quantified");
}

#[test]
fn an_imported_place_opens_its_writer_and_binder() {
    let provider = parse("( base ) @\n\n10 .base ( Num ) :\n", ParseMode::Source).unwrap();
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
    check_import("\"Lib\" ( base ) ~\n\n.use ( Num -- Num ) [ .base = base ] ::\n").unwrap();
    check_import("\"Lib\" ( base .floor ) ~\n\n.use ( Num -- Num ) [ .floor = floor ] ::\n")
        .unwrap();
    check_import("\"Lib\" .Box ~\n\n.use ( Num -- Num ) [ .Box:base = Box:base ] ::\n").unwrap();
    check_import("\"Lib\" ~\n\n.use ( Num -- Num ) [ .base = base ] ::\n").unwrap();
    let missing = check_import("\"Lib\" () ~\n\n.use ( Num -- ) [ .base = ] ::\n").unwrap_err();
    assert_eq!(missing.message, "no variable base");
}

#[test]
fn quotation_arithmetic_follows_signatures() {
    // Row-polymorphic quotations survive dup / keep / dip / cons at multiple depths.
    ok(".dupKeep ( a (a -- Bool) -- a (a -- Bool) Bool a ) [ dup2 keep ] ::");
    ok(".dupCons ( Num -- ( -- Num ) ( -- Num Num ) ) [ [ 1 ] dup rot swap cons ] ::");
    ok(".dupConsCall ( a (a -- Bool) -- ( -- Bool ) Bool ) [ cons dup call ] ::");
    ok(".dupConsTwice ( a (a -- Bool) -- Bool Bool ) [ cons dup call swap call ] ::");
    ok(".nestedCall ( a b. a (a -- b) -- b ) [ [ [ call ] call ] call ] ::");
    ok(".compose ( a b c. (a -- b) (b -- c) -- (a -- c) ) [ .g : .f : [ f call g call ] ] ::");
    ok(".composeCons ( a b c. (a -- b) (b -- c) -- (a -- c) ) [ [ [ call ] dip call ] cons cons ] ::");
    ok(".higher ( a b. ((a -- b) -- b) (a -- b) -- b ) [ swap call ] ::\n\n.nadd ( Num Num -- Num ) **\n.useHigher ( -- Num ) [ [ 1 swap call ] [ 2 nadd ] higher ] ::");

    // Framing: a narrower polymorphic quotation satisfies a wider frame, never the reverse.
    ok(".dropAsNip ( -- (Num Num -- Num) ) [ [ drop ] ] ::");
    ok(".liftParam ( (Num -- ) -- (Num Num -- Num) ) [ dup drop ] ::");
    ok(".liftBoth ( -- (Num -- ) (Num Num -- Num) ) [ [ drop ] dup ] ::");
    ok(".liftQuote ( Num -- (Num -- Num Num) ) [ quote ] ::");
    ok(".closedFromPoly ( (Num -- Num) -- ( . Num -- . Num ) ) [ dup drop ] ::");
    err(".bad ( -- (Num -- ) ) [ [ nip ] ] ::", "stack underflow");
    err(
        ".bad ( (Num Num -- Num) -- (Num -- ) ) [ dup drop ] ::",
        "stack underflow",
    );
    err(
        ".takesDrop ( (Num -- ) -- Unit ) **\n.bad ( -- Unit ) [ [ nip ] takesDrop ] ::",
        "stack underflow",
    );
    err(
        ".bad ( ( . Num -- . Num ) -- (Num -- Num) ) [ dup drop ] ::",
        "type mismatch: expected ., found .._",
    );

    // Symmetric join in `if` and arrays, without mutating a retained `dup` copy.
    ok(".join1 ( Bool -- (Num Num -- Num) ) [ [ [ drop ] ] [ [ nip ] ] if ] ::");
    ok(".join2 ( Bool -- (Num Num -- Num) ) [ [ [ nip ] ] [ [ drop ] ] if ] ::");
    err(
        ".badJoin ( Bool -- (Num -- ) ) [ [ [ nip ] ] [ [ drop ] ] if ] ::",
        "stack underflow",
    );
    ok(".keepDup ( Bool -- (Num -- ) (Num Num -- Num) ) [ [ drop ] dup rot [ drop [ nip ] ] [ ] if ] ::");
    ok(".arr1 ( -- (Array (Num Num -- Num)) ) [ < [ drop ] [ nip ] > ] ::");
    ok(".arr2 ( -- (Array (Num Num -- Num)) ) [ < [ nip ] [ drop ] > ] ::");

    // Deferred field access inside quotations (chained, returned, mapped, updated).
    ok(".Person ( Person .name Str .age Num ) ;\n.Box ( Box .inner Person .tag Num ) ;\n.amap ( (Array a) (a -- b) -- (Array b) ) **\n.nadd ( Num Num -- Num ) **\n.chain ( Box -- Str ) [ [ inner>> name>> ] call ] ::\n.getter ( -- (Person -- Str) ) [ [ name>> ] ] ::\n.names ( (Array Person) -- (Array Str) ) [ [ name>> ] amap ] ::\n.bump ( Person -- Person ) [ [ dup age>> 1 nadd >>age ] call ] ::");

    // Uninstantiated `[ call ]` still fails arity check.
    err(
        ".bad ( ..s -- ..s ) [ [ call ] drop ] ::",
        "quotation arity is not known",
    );
    err(
        ".bad ( ..s (..s -- ..t) -- ..t ) [ call ] ::",
        "quotation arity is not known",
    );

    // Two branches calling HOFs that require row-polymorphic quotations do not leak skolems.
    ok("\
.runA ( (Array a) (a -- b) Num Num -- (Array b) ) **
.runB ( (Array a) (a -- b) Num -- (Array b) ) **
.chooseRun ( (Array a) (a -- b) Num Bool -- (Array b) ) [
  [ 0 swap runA ] [ runB ] if
] ::
.arrayRun ( -- (Array ((Array Num) (Num -- Num) Num -- (Array Num))) ) [
  < [ 0 swap runA ] [ runB ] >
] ::
");

    // Self-referential and higher-rank quotations defer until their consumer shapes the stack.
    ok("\
.loop ( a (a -- Bool) (a -- a) -- a ) [
  [ dup2 call ] dip swap
  [ swapd [ call ] keep swapd loop ]
  [ drop2 ] if
] ::

.dupCallFn ( -- (( -- Bool ) -- ( -- Bool ) Bool) ) [
  [ dup call ]
] ::

.nestedDefer ( -- Bool ) [
  [ true ] 1 [ [ dup call ] dip ] call drop nip
] ::
");
    err(".badSelf ( -- ) [ [ dup call ] drop ] ::", "occurs check failed");
    err(
        ".badNestedSelf ( -- ) [ [ [ dup call ] dip ] drop ] ::",
        "occurs check failed",
    );
    err(
        ".badSelfReturn ( -- (( -- Bool ) -- Bool) ) [ [ dup call ] ] ::",
        "occurs check failed",
    );
}

#[test]
fn constructor_unpack_and_instance_context() {
    // Full Sum newtype monoid with `( Number a => Semigroup, Monoid (Sum a) ) ... #` and `Sum>>`.
    ok("\
.nadd ( Num Num -- Num ) **
.iadd ( Int Int -- Int ) **

.Number ( a. .add ( a a -- a ) .zero ( -- a ) ) &

.zeroNum ( -- Num ) [ 0 ] ::
.zeroInt ( -- Int ) [ 0n ] ::

( Number Num ) [ .add nadd .zero zeroNum ] #

( Number Int ) [ .add iadd .zero zeroInt ] #

.Semigroup ( a. .concat ( a a -- a ) ) &

.Monoid ( a. Semigroup a => .empty ( -- a ) ) &

.Sum ( a. Sum a ) ==

.concatSum ( Number a => (Sum a) (Sum a) -- (Sum a) ) [
  [ Sum>> ] dip Sum>> add Sum
] ::

.emptySum ( Number a => -- (Sum a) ) [
  zero Sum
] ::

( Number a => Semigroup, Monoid (Sum a) ) [ .concat concatSum .empty emptySum ] #

.sumPair ( Number a => a a -- a ) [
  [ Sum ] dip Sum concat Sum>>
] ::

.sumZeroNum ( -- Num ) [ empty Sum>> ] ::

.sumZeroInt ( -- Int ) [ empty Sum>> ] ::
");

    // Product unpacking: 2 fields, 1 field regular data, 0 fields.
    ok("\
.Pair ( a b. Pair .fst a .snd b ) ;
.Box ( a. Box a ) ;
.Token ( Token ) ;

.swapPair ( (Pair a b) -- (Pair b a) ) [ Pair>> swap Pair ] ::

.unbox ( (Box a) -- a ) [ Box>> ] ::

.dropToken ( Token -- ) [ Token>> ] ::
");

    // Multi-constructor unpack is rejected unless narrowed by a clause arm.
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n\n.bad ( (Maybe Num) -- Num ) [ Just>> ] ::\n",
        "Just is one of several constructors",
    );
    ok("\
.Maybe ( a. Nothing | Just a ) ;

.orZero ( (Maybe Num) -- Num ) [
  Nothing -> drop 0,
  Just -> Just>>
] ::
");

    // Instance header context restricts even marker classes with no methods.
    ok("\
.Number ( a. .zero ( -- a ) ) &
.zeroNum ( -- Num ) [ 0 ] ::
( Number Num ) [ .zero zeroNum ] #

.Numeric ( a. ) &
.Sum ( a. Sum a ) ==
( Number a => Numeric (Sum a) ) #

.requireNumeric ( Numeric a => a -- a ) [ dup drop ] ::

.okNum ( Num -- (Sum Num) ) [ Sum requireNumeric ] ::
");
    err(
        "\
.Number ( a. .zero ( -- a ) ) &
.zeroNum ( -- Num ) [ 0 ] ::
( Number Num ) [ .zero zeroNum ] #

.Numeric ( a. ) &
.Sum ( a. Sum a ) ==
( Number a => Numeric (Sum a) ) #

.requireNumeric ( Numeric a => a -- a ) [ dup drop ] ::

.badStr ( Str -- (Sum Str) ) [ Sum requireNumeric ] ::
",
        "no instance for Numeric (Sum Str)",
    );

    // Instance header context must entail every method's own constraints.
    err(
        "\
.Number ( a. .add ( a a -- a ) ) &
.Show ( a. .show ( a -- Str ) ) &
.Semigroup ( a. .concat ( a a -- a ) ) &
.Sum ( a. Sum a ) ==
.concatSum ( Number a => (Sum a) (Sum a) -- (Sum a) ) [
  [ Sum>> ] dip Sum>> add Sum
] ::
( Show a => Semigroup (Sum a) ) [ .concat concatSum ] #
",
        "Semigroup (Sum a) method concat: no instance for Number a",
    );

    // `( Semigroup a => Monoid (Maybe a) )` works even though `emptyMaybe` has no `Semigroup a` constraint itself.
    ok("\
.sconcat ( Str Str -- Str ) **
.Semigroup ( a. .concat ( a a -- a ) ) &
.Monoid ( a. Semigroup a => .empty ( -- a ) ) &
( Semigroup Str ) [ .concat sconcat ] #

.Maybe ( a. Nothing | Just a ) ;
.concatMaybe ( Semigroup a => (Maybe a) (Maybe a) -- (Maybe a) ) [
  Nothing _ -> nip,
  _ Nothing -> drop,
  Just Just -> [ Just>> ] bia concat Just
] ::
.emptyMaybe ( -- (Maybe a) ) [ Nothing ] ::

( Semigroup a => Semigroup, Monoid (Maybe a) ) [ .concat concatMaybe .empty emptyMaybe ] #

.okStr ( -- (Maybe Str) ) [ empty ] ::
");
    err(
        "\
.sconcat ( Str Str -- Str ) **
.Semigroup ( a. .concat ( a a -- a ) ) &
.Monoid ( a. Semigroup a => .empty ( -- a ) ) &
( Semigroup Str ) [ .concat sconcat ] #

.Maybe ( a. Nothing | Just a ) ;
.concatMaybe ( Semigroup a => (Maybe a) (Maybe a) -- (Maybe a) ) [
  Nothing _ -> nip,
  _ Nothing -> drop,
  Just Just -> [ Just>> ] bia concat Just
] ::
.emptyMaybe ( -- (Maybe a) ) [ Nothing ] ::

( Semigroup a => Semigroup, Monoid (Maybe a) ) [ .concat concatMaybe .empty emptyMaybe ] #

.badNum ( -- (Maybe Num) ) [ empty ] ::
",
        "no instance for Monoid (Maybe Num)",
    );
}

#[test]
fn newtype_instance_forwarding_checks_and_rejects_bad_heads() {
    // Monomorphic, polymorphic, superclass entailment, chained newtypes, higher-kinded, and multi-param.
    ok("\
.neq ( Num Num -- Bool ) **
.ncmp ( Num Num -- Num ) **
.amap ( (Array a) (a -- b) -- (Array b) ) **

.Eq ( a. .eq ( a a -- Bool ) ) &

.Ord ( a. Eq a => .compare ( a a -- Num ) ) &

( Eq Num ) [ .eq neq ] #

( Ord Num ) [ .compare ncmp ] #

.Age ( Age Num ) ==
( Eq, Ord Age ) == #

.Inner ( Inner Age ) ==
( Eq Inner ) == #

.Sum ( a. Sum a ) ==
( Eq a => Eq (Sum a) ) == #
( Ord a => Ord (Sum a) ) == #

.OrdOnly ( a. OrdOnly a ) ==
( Ord a => Eq, Ord (OrdOnly a) ) == #

.Functor ( f. .map ( (f a) (a -- b) -- (f b) ) ) &

( Functor Array ) [ .map amap ] #

.Stack ( a. Stack (Array a) ) ==
( Functor Stack ) == #

.Either ( a b. Left a | Right b ) ;
.mapEither ( (Either e a) (a -- b) -- (Either e b) ) [
  Left _ -> drop Left>> Left,
  Right _ -> [ Right>> ] dip call Right
] ::
( Functor (Either e) ) [ .map mapEither ] #

.FMap ( k v. FMap (Either k v) ) ==
( Functor (FMap k) ) == #

.Tagged ( t a. .tagOf ( t a -- t ) ) &
.tagNum ( t Num -- t ) [ drop ] ::
( Tagged t Num ) [ .tagOf tagNum ] #

.Label ( Label Str ) ==
.Id ( Id Num ) ==
( Tagged Label Id ) == #

.useAge ( Age Age -- Bool Num ) [ dup2 eq [ compare ] dip swap ] ::

.useInner ( Inner Inner -- Bool ) [ eq ] ::

.useSum ( Ord a => (Sum a) (Sum a) -- Bool Num ) [ dup2 eq [ compare ] dip swap ] ::

.useOrdOnly ( (OrdOnly Num) (OrdOnly Num) -- Bool ) [ eq ] ::

.useStack ( (Stack Num) -- (Stack Num) ) [ [ dup drop ] map ] ::

.useFMap ( (FMap Str Num) -- (FMap Str Num) ) [ [ dup drop ] map ] ::

.useTagged ( Label Id -- Label ) [ tagOf ] ::
");

    // Non-newtype data type is rejected.
    err(
        "\
.Eq ( a. .eq ( a a -- Bool ) ) &
.Box ( a. Box a ) ;
( Eq a => Eq (Box a) ) == #
",
        "cannot forward Eq (Box a) through a newtype",
    );

    // Higher-kinded forwarding requires eta-reducible inner type constructor.
    err(
        "\
.Functor ( f. .map ( (f a) (a -- b) -- (f b) ) ) &
.Sum ( a. Sum a ) ==
( Functor Sum ) == #
",
        "cannot forward Functor Sum through a newtype",
    );
    err(
        "\
.Functor ( f. .map ( (f a) (a -- b) -- (f b) ) ) &
.Pair ( a b. Pair .fst a .snd b ) ;
.Diag ( a. Diag (Pair a a) ) ==
( Functor Diag ) == #
",
        "cannot forward Functor Diag through a newtype",
    );

    // Explicit context is required for polymorphic newtypes.
    err(
        "\
.Eq ( a. .eq ( a a -- Bool ) ) &
.Sum ( a. Sum a ) ==
( Eq (Sum a) ) == #
",
        "Eq (Sum a) has no instance for Eq a",
    );

    // Underlying monomorphic instance must exist.
    err(
        "\
.Eq ( a. .eq ( a a -- Bool ) ) &
.Age ( Age Num ) ==
( Eq Age ) == #
",
        "Eq Age has no instance for Eq Num",
    );

    // Superclass instance for the newtype itself is still required.
    err(
        "\
.neq ( Num Num -- Bool ) **
.ncmp ( Num Num -- Num ) **
.Eq ( a. .eq ( a a -- Bool ) ) &
.Ord ( a. Eq a => .compare ( a a -- Num ) ) &
( Eq Num ) [ .eq neq ] #
( Ord Num ) [ .compare ncmp ] #
.Age ( Age Num ) ==
( Ord Age ) == #
",
        "Ord Age has no instance for Eq Age",
    );

    // Exported newtype instance requires the newtype constructor to be exported on `@`.
    err(
        "\
( Eq, UserId ) @
.seq ( Str Str -- Bool ) **
.Eq ( a. .eq ( a a -- Bool ) ) &
( Eq Str ) [ .eq seq ] #
.UserId ( MkUserId Str ) ==
( Eq UserId ) == #
",
        "newtype instance Eq UserId needs constructor MkUserId",
    );

    // Private newtype (not on `@`) may still forward privately.
    ok("\
() @
.seq ( Str Str -- Bool ) **
.Eq ( a. .eq ( a a -- Bool ) ) &
( Eq Str ) [ .eq seq ] #
.UserId ( MkUserId Str ) ==
( Eq UserId ) == #
.same ( UserId UserId -- Bool ) [ eq ] ::
");
}

#[test]
fn local_mutable_variables_declare_update_and_reject_errors() {
    // Inferred and annotated local variables, mutation, and quotation capture.
    ok("\
.nadd ( Num Num -- Num ) **
.Maybe ( a. Nothing | Just a ) ;

.count ( -- Num ) [
  0 .x :
  x 1 nadd .x =
  x
] ::

.annotated ( -- (Maybe Num) ) [
  Nothing .slot ( Maybe Num ) :
  42 Just .slot =
  slot
] ::

.captured ( -- Num ) [
  0 .acc :
  [ acc 10 nadd .acc = ] call
  acc
] ::

.shadowedInQuote ( -- Num Num ) [
  1 .x :
  [ 2 .x : x ] call
  x
] ::
");

    // Duplicate variable in the same scope.
    err(
        ".bad ( -- Num ) [ 0 .x : 1 .x : x ] ::",
        "duplicate definition x",
    );

    // Updating undefined name or word name fails with PL0135.
    err_code(
        ".bad ( -- ) [ 1 .missing = ] ::",
        "PL0135",
        "no variable missing",
    );
    err_code(
        ".helper ( -- Num ) [ 1 ] ::\n.bad ( -- ) [ 2 .helper = ] ::",
        "PL0135",
        "no variable helper",
    );

    // Type mismatches on annotation or update, and stack underflow.
    err(
        ".bad ( -- Num ) [ \"hi\" .x ( Num ) : x ] ::",
        "type mismatch: expected Num, found Str",
    );
    err(
        ".bad ( -- Num ) [ 0 .x : \"hi\" .x = x ] ::",
        "type mismatch: expected Num, found Str",
    );
    err(".bad ( -- ) [ .x : ] ::", "stack underflow");
    err(".bad ( -- ) [ 0 .x : .x = ] ::", "stack underflow");
}

#[test]
fn local_words_support_recursion_and_enclosing_scope_capture() {
    ok("\
.nadd ( Num Num -- Num ) **
.Maybe ( a. Nothing | Just a ) ;
.Eq ( a. .eq ( a a -- Bool ) ) &

.withHelper ( Num -- Num ) [
  .inc ( Num -- Num ) [ 1 nadd ] ::
  inc inc
] ::

.withRecursion ( Int -- Int ) [
  .loop ( Int -- Int ) [
    0n -> drop 1n,
    _ -> loop
  ] ::
  loop
] ::

.withMatchHelper ( (Maybe Num) -- Num ) [
  .orZero ( (Maybe Num) -- Num ) [
    Nothing -> drop 0,
    Just -> Just>>
  ] ::
  orZero
] ::

.captureTyVar ( a. a -- a ) [
  .keepA ( a -- a ) [ dup drop ] ::
  keepA
] ::

.captureConstraint ( a. Eq a => a a -- Bool ) [
  .same ( a a -- Bool ) [ eq ] ::
  same
] ::

.ownConstraint ( a. Eq a => a a -- Bool ) [
  .sameAny ( b. Eq b => b b -- Bool ) [ eq ] ::
  sameAny
] ::

.captureLocalVar ( Num -- Num ) [
  10 .k :
  .addK ( Num -- Num ) [ k nadd ] ::
  .bumpK ( -- ) [ k 1 nadd .k = ] ::
  bumpK addK
] ::
");

    // Duplicate local word in same scope.
    err(
        ".bad ( Num -- Num ) [\n  .f ( Num -- Num ) [ dup drop ] ::\n  .f ( Num -- Num ) [ dup drop ] ::\n  f\n] ::",
        "duplicate definition f",
    );

    // Local word does not escape to sibling words.
    err(
        ".first ( Num -- Num ) [\n  .helper ( Num -- Num ) [ dup drop ] ::\n  helper\n] ::\n.second ( Num -- Num ) [ helper ] ::",
        "undefined word helper",
    );

    // Local word body is checked against its signature.
    err(
        ".bad ( Num -- Num ) [\n  .wrong ( Num -- Str ) [ dup drop ] ::\n  wrong drop 0\n] ::",
        "type mismatch: expected Str, found Num",
    );
}

#[test]
fn stack_computed_words_and_poly_word_needs_quote() {
    // Top-level and local stack-computed words via `cons`.
    ok("\
.nadd ( Num Num -- Num ) **

1 [ nadd ] cons .add1 ( Num -- Num ) ::

.useTop ( Num -- Num ) [ add1 ] ::

.useLocal ( Num -- Num ) [
  [ 2 nadd ] .add2 ( Num -- Num ) ::
  add2
] ::
");

    // Literal quotation `[ ... ] .name ( ... ) ::` at top level allows `=>` constraints.
    ok("\
.Eq ( a. .eq ( a a -- Bool ) ) &
[ eq ] .same ( Eq a => a a -- Bool ) ::
");

    // Stack-computed word with wrong quotation type or empty stack fails.
    err(
        ".nadd ( Num Num -- Num ) **\n1 [ nadd ] cons .bad ( Str -- Str ) ::",
        "type mismatch: expected Num, found Str",
    );
    err(".bad ( Num -- Num ) ::", "stack underflow");

    // PL0150: top-level stack-computed word with `=>` constraints.
    err_code(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n0 [ drop eq ] cons .bad ( Eq a => a a -- Bool ) ::",
        "PL0150",
        "polymorphic word bad needs a literal quotation",
    );

    // PL0150: local stack-computed word with `=>` constraints.
    err_code(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n.outer ( -- ) [\n  [ eq ] .bad ( Eq a => a a -- Bool ) ::\n] ::",
        "PL0150",
        "polymorphic word bad needs a literal quotation",
    );
}

#[test]
fn local_types_work_inside_words_and_reject_escaping() {
    // Local data (sum + named-field product), local newtype, and local synonym.
    ok("\
.nadd ( Num Num -- Num ) **

.useLocalData ( Num -- Num ) [
  .Step ( Done Num | More Num ) ;
  .Point ( Point .x Num .y Num ) ;
  dup 1 nadd Point
  dup x>> swap y>> nadd
  Done
  [ Done -> Done>>, More -> More>> ] call
] ::

.useLocalNewtype ( Num -- Num ) [
  .Tag ( MkTag Num ) ==
  MkTag MkTag>>
] ::

.useLocalSynonym ( Num -- Num ) [
  .Score ( Num ) -
  .bump ( Score -- Score ) [ 1 nadd ] ::
  .s ( Score ) :
  s bump
] ::
");

    // PL0149: local data type escapes directly on output stack.
    err_code(
        ".bad ( Num -- a ) [\n  .Box ( Mk Num ) ;\n  Mk\n] ::",
        "PL0149",
        "local type Box escapes its scope",
    );

    // PL0149: local data type escapes inside Array.
    err_code(
        ".bad ( -- (Array a) ) [\n  .Box ( Mk Num ) ;\n  < 1 Mk >\n] ::",
        "PL0149",
        "local type Box escapes its scope",
    );

    // PL0149: local data type escapes inside a quotation type.
    err_code(
        ".bad ( -- (Num -- a) ) [\n  .Box ( Mk Num ) ;\n  [ Mk ]\n] ::",
        "PL0149",
        "local type Box escapes its scope",
    );

    // PL0149: local newtype escapes on output stack.
    err_code(
        ".bad ( Num -- a ) [\n  .Tag ( Tag Num ) ==\n  Tag\n] ::",
        "PL0149",
        "local type Tag escapes its scope",
    );

    // PL0149: local data type declared inside a quotation escapes from the quotation.
    err_code(
        ".bad ( -- ) [\n  [ .Box ( Mk Num ) ; 1 Mk ] call drop\n] ::",
        "PL0149",
        "local type Box escapes its scope",
    );

    // Local data/synonym cannot redefine builtin types.
    err(
        ".bad ( -- ) [ .Int ( Mk Num ) ; ] ::",
        "cannot redefine builtin Int",
    );
    err(
        ".bad ( -- ) [ .Num ( Str ) - ] ::",
        "cannot redefine builtin Num",
    );

    // Local type does not remain visible after its enclosing word ends.
    err(
        ".first ( -- ) [ .Local ( Mk ) ; Mk drop ] ::\n.second ( -- Local ) [ Mk ] ::",
        "undefined type Local",
    );
}

#[test]
fn first_class_match_quotations_work_with_higher_order_words() {
    ok("\
.Maybe ( a. Nothing | Just a ) ;
.amap ( (Array a) (a -- b) -- (Array b) ) **

.unwrapAll ( (Array (Maybe Num)) -- (Array Num) ) [
  [ Just -> Just>>, Nothing -> drop 0 ] amap
] ::

.unwrapAllKeep ( (Array (Maybe Num)) -- (Array Num) ) [
  [ (Just _) -> Just>>, Nothing -> drop 0 ] amap
] ::

.callDirect ( (Maybe Num) -- Num ) [
  [ Just -> Just>>, Nothing -> drop 0 ] call
] ::

.multiSlot ( Int Int -- Int ) [
  [ 0n _ -> nip, _ _ -> drop ] call
] ::

.returnMatchQuote ( -- ( (Maybe Num) -- Num ) ) [
  [ Just -> Just>>, Nothing -> drop 0 ]
] ::

.inIf ( Bool -- ( (Maybe Num) -- Num ) ) [
  [ [ Just -> Just>>, Nothing -> drop 0 ] ]
  [ [ (Just _) -> drop 1, Nothing -> drop 0 ] ]
  if
] ::
");

    // Exhaustiveness, redundancy, and arm type agreement inside match quotations.
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.amap ( (Array a) (a -- b) -- (Array b) ) **\n.bad ( (Array (Maybe Num)) -- (Array Num) ) [ [ Just -> Just>> ] amap ] ::",
        "non-exhaustive match: Nothing",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) -- Num ) [\n  [ Nothing -> drop 0, Nothing -> drop 1, Just -> Just>> ] call\n] ::",
        "redundant pattern",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) -- Num ) [\n  [ Just -> Just>>, Nothing -> drop \"nope\" ] call\n] ::",
        "type mismatch: expected Str, found Num",
    );
}

#[test]
fn inline_instance_method_quotations_check_and_synthesize() {
    // Inline normal quotation, inline match quotation, instance context, HKT, and mixed methods.
    let source = "\
.Maybe ( a. Nothing | Just a ) ;
.Box ( a. Mk a ) ;
.Eq ( a. .eq ( a a -- Bool ) ) &
.Functor ( f. .map ( (f a) (a -- b) -- (f b) ) ) &
.Show ( a. .show ( a -- Str ) ) &

( Eq Bool ) [
  .eq [
    true true -> drop2 true,
    false false -> drop2 true,
    _ _ -> drop2 false
  ]
] #

( Eq Int ) [
  .eq [ drop drop true ]
] #

( Eq a => Eq (Box a) ) [
  .eq [ Mk Mk -> [ Mk>> ] bia eq ]
] #

( Functor Maybe ) [
  .map [
    Nothing _ -> drop2 Nothing,
    Just _ -> [ Just>> ] dip call Just
  ]
] #

.showBool ( Bool -- Str ) [ true -> drop \"true\", false -> drop \"false\" ] ::

( Eq, Show Str ) [
  .eq [ drop drop true ]
  .show [ dup drop ]
] #

.useBool ( Bool Bool -- Bool ) [ eq ] ::
.useBox ( (Box Bool) (Box Bool) -- Bool ) [ eq ] ::
.useMaybe ( (Maybe Int) -- (Maybe Int) ) [ [ dup drop ] map ] ::
.useStr ( Str Str -- Bool Str ) [ dup2 eq [ show ] dip rot drop swap ] ::
";
    let module = parse(source, ParseMode::Source).unwrap();
    let checked = super::check_with_imports(&module, &[]).unwrap();
    assert!(!checked.synth_sigs.is_empty());

    // Inline method quotation with wrong type fails cleanly.
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n( Eq Bool ) [ .eq [ drop drop 0 ] ] #",
        "type mismatch: expected Bool, found Num",
    );

    // Inline match method quotation with non-exhaustive match fails cleanly.
    err(
        ".Eq ( a. .eq ( a a -- Bool ) ) &\n( Eq Bool ) [ .eq [ true true -> drop2 true ] ] #",
        "non-exhaustive match: false true, false false, true false",
    );
}

#[test]
fn top_level_exec_and_module_variable_readiness() {
    // Top-level exec initializes annotated & inferred vars, calls words, mutates vars, ends empty.
    let source = "\
.nadd ( Num Num -- Num ) **
10 .counter :
20 .limit ( Num ) :

.bump ( Num -- ) [ counter nadd .counter = ] ::

5 bump
counter limit nadd .counter =
";
    let module = parse(source, ParseMode::Source).unwrap();
    let checked = super::check_with_imports(&module, &[]).unwrap();
    assert!(
        checked
            .var_types
            .iter()
            .any(|(name, ty)| name == "counter" && ty == "Num"),
        "{:?}",
        checked.var_types
    );

    // Top-level exec leaving a value on the stack fails.
    err("1 2", "type mismatch: expected ., found . Num Num");

    // Top-level exec underflowing stack fails.
    err("drop", "stack underflow");

    // PL0134 (PlaceNotReady): direct self-use, forward reference, transitive word, mutation before init.
    err_code(
        "base .base ( Num ) :",
        "PL0134",
        "variable base is not ready",
    );
    err_code(
        "later .early :\n1 .later :",
        "PL0134",
        "variable later is not ready",
    );
    err_code(
        ".getLater ( -- Num ) [ later ] ::\ngetLater .early :\n1 .later :",
        "PL0134",
        "variable later is not ready",
    );
    err_code(
        ".nadd ( Num Num -- Num ) **\n1 later nadd drop\n1 .later :",
        "PL0134",
        "variable later is not ready",
    );
    err_code(
        "1 .x =\n0 .x :",
        "PL0134",
        "variable x is not ready",
    );
}

#[test]
fn throw_builtin_diverges_with_any_expected_stack() {
    ok(r#"
.Maybe ( a. Just a | Nothing ) ;

.fromJust ( ( Maybe a ) -- a ) [
  Just -> Just>>,
  _ -> "fromJust :: value is Nothing" throw
] ::

.abort ( Str -- ) [ throw ] ::
.fail ( Str -- a ) [ throw ] ::
.boom ( -- Num Str ) [ "boom" throw ] ::
.guardIf ( Bool Num -- Num ) [
  swap [ ] [ "failed" throw ] if
] ::
.guardIfLeft ( Bool Num -- Num ) [
  swap [ "failed" throw ] [ ] if
] ::
.bothThrow ( Bool -- a ) [
  [ "yes" throw ] [ "no" throw ] if
] ::
.matchQuote ( ( Maybe a ) -- a ) [
  [ Just -> Just>>, _ -> "missing" throw ] call
] ::
.matchQuoteReversed ( ( Maybe a ) -- a ) [
  [ Nothing -> "missing" throw, Just -> Just>> ] call
] ::
.inDip ( Num -- Num ) [ [ "boom" throw ] dip ] ::
.inBi ( Num -- Num Str ) [ [ ] [ "boom" throw ] bi ] ::
.deadCodeAfterThrow ( -- Num ) [ "boom" throw 1 ] ::
"#);

    err(
        ".bad ( -- a ) [ 123 throw ] ::",
        "type mismatch: expected Str, found Num",
    );
    err(".underflow ( -- a ) [ throw ] ::", "stack underflow");
    err(
        ".throw ( Str -- ) [ drop ] ::",
        "cannot redefine builtin throw",
    );
}

#[test]
fn pattern_binders_and_spill_are_rejected_by_parser() {
    err(".bad ( Num -- Num ) [ x -> x ] ::", "expected term");
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) -- Num ) [ (Just x) -> x, Nothing -> drop 0 ] ::",
        "expected pattern",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) -- Num ) [ (Just ..) -> , Nothing -> drop 0 ] ::",
        "expected pattern",
    );
    err(
        ".Pair ( a b. Pair .frs a .snd b ) ;\n.bad ( (Pair Num Num) -- Num ) [ (Pair a b) -> a ] ::",
        "expected pattern",
    );
    err(
        ".bad ( (Array Num) -- Num ) [ < a b > -> a, _ -> drop 0 ] ::",
        "expected pattern",
    );
}

#[test]
fn pure_patterns_leave_matched_values_on_the_stack() {
    ok("\
.Maybe ( a. Nothing | Just a ) ;

.keepNum ( Num -- Num ) [
  0 -> ,
  _ ->
] ::

.keepBool ( Bool -- Bool ) [
  true -> ,
  false ->
] ::

.keepStr ( Str -- Str ) [
  \"hi\" -> ,
  _ ->
] ::

.keepUnit ( Unit -- Unit ) [
  unit ->
] ::

.keepNested ( (Maybe Num) -- (Maybe Num) ) [
  (Just 0) -> ,
  Just -> ,
  Nothing ->
] ::

.keepArray ( (Array Num) -- (Array Num) ) [
  < 0 _ > -> ,
  _ ->
] ::
");
    // Forgetting to drop a matched literal leaves it on the stack.
    err(
        ".bad ( Num -- Str ) [ 0 -> \"zero\", _ -> drop \"other\" ] ::",
        "type mismatch: expected .._, found Num",
    );
    err(
        ".bad ( Bool -- Str ) [ true -> \"yes\", false -> drop \"no\" ] ::",
        "type mismatch: expected .._, found Bool",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) -- Num ) [ (Just 0) -> 1, _ -> drop 0 ] ::",
        "type mismatch: expected .._, found (Maybe Num)",
    );
    err(
        ".bad ( (Array Num) -- Num ) [ < 0 _ > -> 1, _ -> drop 0 ] ::",
        "type mismatch: expected .._, found (Array Num)",
    );
}

#[test]
fn recursive_nested_refinements_unpack_deep_constructors() {
    ok("\
.Maybe ( a. Nothing | Just a ) ;
.Pair ( a b. Pair .frs a .snd b ) ;

.unwrapTwice ( (Maybe (Maybe Num)) -- Num ) [
  (Just (Just _)) -> Just>> Just>>,
  (Just Nothing) -> drop 0,
  Nothing -> drop 0
] ::

.unwrapPairLeft ( (Pair (Maybe Num) Str) -- Num ) [
  (Pair (Just _) _) -> Pair>> drop Just>>,
  (Pair Nothing _) -> drop 0
] ::

.unwrapPairField ( (Pair (Maybe Num) Str) -- Num ) [
  (Pair (Just _) _) -> frs>> Just>>,
  (Pair Nothing _) -> drop 0
] ::

.throughShuffles ( (Maybe (Maybe Num)) Str -- Num Str ) [
  (Just (Just _)) _ -> swap Just>> Just>> swap,
  _ _ -> nip 0 swap
] ::
");
    // Unpacking a nested constructor that was NOT refined is rejected.
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe (Maybe Num)) -- Num ) [\n  Just -> Just>> Just>>,\n  Nothing -> drop 0\n] ::",
        "Just is one of several constructors",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.Pair ( a b. Pair .frs a .snd b ) ;\n.bad ( (Pair (Maybe Num) (Maybe Num)) -- Num ) [\n  (Pair (Just _) _) -> Pair>> nip Just>>,\n  (Pair Nothing _) -> drop 0\n] ::",
        "Just is one of several constructors",
    );
}

#[test]
fn refinements_propagate_into_combinators_and_reject_disagreement() {
    let prelude = ".Maybe ( a. Nothing | Just a ) ;\n.nadd ( Num Num -- Num ) **\n";
    ok(&format!(
        "{prelude}.inDip ( (Maybe Num) Num -- Num ) [\n  Just _ -> [ Just>> ] dip nadd,\n  Nothing _ -> nip\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inDip2 ( (Maybe Num) Num Num -- Num ) [\n  Just _ _ -> [ Just>> ] dip2 nadd nadd,\n  Nothing _ _ -> rot drop nadd\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inDip3 ( (Maybe Num) Num Num Num -- Num ) [\n  Just _ _ _ -> [ Just>> ] dip3 nadd nadd nadd,\n  Nothing _ _ _ -> drop drop drop drop 0\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inKeep ( (Maybe Num) -- Num (Maybe Num) ) [\n  Just -> [ Just>> ] keep,\n  Nothing -> 0 swap\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inKeep2 ( (Maybe Num) Num -- Num (Maybe Num) Num ) [\n  Just _ -> [ [ Just>> ] dip nadd ] keep2,\n  Nothing _ -> 0 unrot\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inBi ( (Maybe Num) -- Num Num ) [\n  Just -> [ Just>> ] [ Just>> ] bi,\n  Nothing -> drop 0 0\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inTri ( (Maybe Num) -- Num Num Num ) [\n  Just -> [ Just>> ] [ Just>> ] [ Just>> ] tri,\n  Nothing -> drop 0 0 0\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inBis ( (Maybe Num) (Maybe Str) -- Num Str ) [\n  Just Just -> [ Just>> ] [ Just>> ] bis,\n  _ _ -> drop2 0 \"\"\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inBia ( (Maybe Num) (Maybe Num) -- Num Num ) [\n  Just Just -> [ Just>> ] bia,\n  _ _ -> drop2 0 0\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inIf ( (Maybe Num) Bool -- Num ) [\n  Just _ -> [ Just>> ] [ drop 0 ] if,\n  Nothing _ -> drop2 0\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inIfReversed ( (Maybe Num) Bool -- Num ) [\n  Just _ -> [ drop 0 ] [ Just>> ] if,\n  Nothing _ -> drop2 0\n] ::\n"
    ));
    ok(&format!(
        "{prelude}.inCall ( (Maybe Num) -- Num ) [\n  Just -> [ Just>> ] call,\n  Nothing -> drop 0\n] ::\n"
    ));

    // When two slots share a scheme variable in `bia` and disagree on refinement, unpack is rejected.
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) (Maybe Num) -- Num Num ) [\n  Just Nothing -> [ Just>> ] bia,\n  _ _ -> drop2 0 0\n] ::",
        "Just is one of several constructors",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) (Maybe Num) -- Num Num ) [\n  Nothing Just -> [ Just>> ] bia,\n  _ _ -> drop2 0 0\n] ::",
        "Just is one of several constructors",
    );
    err(
        ".Maybe ( a. Nothing | Just a ) ;\n.bad ( (Maybe Num) (Maybe Num) -- Num Num ) [\n  Just _ -> [ Just>> ] bia,\n  Nothing _ -> drop2 0 0\n] ::",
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
.foldArr ( a b. (Array a) b (b a -- b) -- b ) **
.appendArr ( a. (Array a) a -- (Array a) ) **
.nadd ( Num Num -- Num ) **

.extractItems ( a. (Array a) -- (Array a) ) [
  .Keyed ( a. Keyed .idx Num .item a ) ;
  <> [ 0 swap Keyed appendArr ] foldArr
  <> [ item>> appendArr ] foldArr
] ::

.bumpField ( (Array Num) -- Num ) [
  .Box ( Box .val Num .tag Num ) ;
  <> [ 0 Box appendArr ] foldArr
  0 [ 10 >>val val>> nadd ] foldArr
] ::

.closedOverLocalData ( -- Num Num ) [
  [ .Box ( Box .val Num .tag Num ) ; [ 42 0 Box val>> ] ] call call
  [ .Wrap ( Wrap Num ) ; [ 7 Wrap Wrap>> ] ] call call
] ::
"#);

    // Local type still cannot escape its defining scope.
    err(
        r#"
.leak ( -- ( -- Num ) ) [
  .Wrap ( Wrap Num ) ;
  1 Wrap
] ::
"#,
        "local type Wrap escapes its scope",
    );

    // Local type stays out of scope in sibling definitions.
    err(
        r#"
.usesLocal ( -- Num ) [
  .Wrap ( Wrap Num ) ;
  1 Wrap Wrap>>
] ::
.outside ( Wrap -- Num ) [ Wrap>> ] ::
"#,
        "undefined type Wrap",
    );
}
