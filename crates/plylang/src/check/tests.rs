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

fn checks(body: &str) -> String {
    format!("{}{body}", super::SERVICE_CHECKS)
}

#[test]
fn checks_the_maybe_example() {
    let source = "; Maybe a = Nothing | Just a\n\n: fromMaybe ( a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just ..) -> nip\n\n: mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )\n  (Nothing ..) q -> q drop Nothing\n  (Just x) q -> x q call Just\n";
    check_source(source, ParseMode::Source).unwrap_or_else(|error| panic!("{error}\n{source}"));
}

#[test]
fn named_fields_of_one_constructor() {
    ok("; Pair a b = Pair frs : a, snd : b\n\n: frs ( a b. (Pair a b) -- a )\n  frs>>\n");
    ok("; Entry = Entry id : Num, at : Num\n\n: get ( Entry -- Num )\n  at>>\n");
    ok("; Entry = Entry id : Num, at : Num\n\n: set ( Entry Num -- Entry )\n  >>at\n");
    ok("; Entry = Entry id : Num, at : Num\n\n: shift ( Entry -- Entry )\n  dup at>> over id>> drop >>at\n");
    ok("; Entry = Entry id : Num, at : Num\n\n: taken ( Entry Bool -- Num )\n  [ at>> ] [ id>> ] if\n");
    err(
        "; Shape = Circle Num | Rect w : Num, h : Num\n\n: width ( Shape -- Num )\n  w>>\n",
        "field w is not the same on every constructor",
    );
    err(
        "; Effect a = Effect ( -- a )\n\n: act ( a. (Effect a) -- ( -- a ) )\n  act>>\n",
        "Effect has no field act",
    );
    err(
        "; Entry = Entry id : Num, at : Num\n\n: city ( Entry -- Str )\n  city>>\n",
        "Entry has no field city",
    );
}

#[test]
fn builtins_match_dip_and_if() {
    ok(": double ( Int -- Int )\n  dup drop");
    ok(": swapped ( a b. a b -- b a )\n  swap");
    ok(": nipped ( a b. a b -- b )\n  nip");
    ok(": overed ( a b. a b -- a b a )\n  over");
    ok(": wrap ( a. a -- (-- a) )\n  quote");
    ok(": held ( a. a -- a )\n  [ ] dip");
    ok(": held2 ( a b. a b -- a b )\n  [ ] dip");
    ok(": chosen ( a. a a Bool -- a )\n  [ nip ] [ nip ] if");
    ok(": either ( a. a a Bool -- a )\n  [ drop ] [ nip ] if");
    ok(": from_just ( a. a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just x) -> drop x\n\n; Maybe a = Nothing | Just a");
    ok(": fact ( Int -- Int )\n  fact");
    ok(": even ( Int -- Bool )\n  odd\n\n: odd ( Int -- Bool )\n  even");
    ok(": flag ( -- Bool )\n  true");
    ok(": label ( -- Str )\n  \"hi\"");
    ok(": half ( (Num) (Num) -- Num )\n  drop");
    ok(": unit_value ( -- Unit )\n  unit");
    ok(": match_unit ( Unit -- Int )\n  unit -> 1n");
    ok(": maybe_int ( (Maybe Int) -- Int )\n  (Nothing ..) -> 0n\n  (Just ..) ->\n\n; Maybe a = Nothing | Just a");
    ok(": foreign add ( (Int) (Int) -- Int )\n\n: use ( (Int) (Int) -- Int )\n  add");
    ok(": ignore_quote ( a. a -- a )\n  [ drop ] drop");
    ok(": run_dup ( a. a -- a a )\n  [ dup ] call");
    ok(": run_drop ( a. a -- )\n  [ drop ] call");
}

#[test]
fn stack_words_follow_factor() {
    ok(": r ( a b c. a b c -- b c a )\n  rot");
    ok(": r ( a b c. a b c -- c a b )\n  unrot");
    ok(": r ( a b. a b -- a a b )\n  dupd");
    ok(": r ( a b c. a b c -- b a c )\n  swapd");
    ok(": r ( a b c. a b c -- a b c a )\n  pick");
    ok(": r ( a b. a b -- b a b )\n  tuck");
    ok(": r ( a b. a b -- a b a b )\n  dup2");
    ok(": r ( a b. a b -- )\n  drop2");
    ok(": r ( a b c. a b c -- c )\n  nip2");
    ok(": r ( a b c d. a b c d -- c d a b )\n  swap2");
    ok(": r ( a b c d. a b c d -- a b c d a b )\n  over2");
    ok(": r ( a b. a b -- a b )\n  [ ] dip2");
    ok(": r ( a b c. a b c -- a b c )\n  [ ] dip3");
    ok(": r ( a. a (a -- b) -- b a )\n  keep");
    ok(": r ( a b. a b (a b -- c) -- c a b )\n  keep2");
    ok(": r ( a. a (a -- b) (a -- c) -- b c )\n  bi");
    ok(": r ( a. a (a -- b) (a -- c) (a -- d) -- b c d )\n  tri");
    ok(": r ( a b. a b (a -- c) (b -- d) -- c d )\n  bis");
    ok(": r ( a. a a (a -- b) -- b b )\n  bia");
    ok(": r ( a. a (a -- b) -- ( -- b) )\n  cons");
    ok(": test ( a (a -- Bool) -- a (a -- Bool) Bool )\n  dup2 call");
    ok(": testLiteral ( a -- a (a -- Bool) Bool )\n  [ drop true ] dup2 call");

    ok(": testCons ( a (a -- Bool) -- Bool )\n  cons call");
    ok(": testConsCopy ( a (a -- Bool) -- ( -- Bool ) Bool )\n  cons dup call");
    ok(": testConsTwice ( a (a -- Bool) -- Bool Bool )\n  cons dup call swap call");

    ok(": r ( a b. b (a b -- c) -- (a -- c) )\n  cons");
    ok(": r ( a. a -- ( -- a) )\n  [ ] cons");
    ok(": r ( a. a -- ( -- a Num) )\n  [ 1 ] cons");
    err(
        ": bad ( a. (a -- b) -- ( -- b) )\n  cons",
        "stack underflow",
    );
    ok(
        ": foreign nmul ( Num Num -- Num )\n: foreign nadd ( Num Num -- Num )\n\n: both ( Num -- Num Num )\n  [ 2 nmul ] [ 3 nadd ] bi",
    );
    err(": bad ( a. a -- a )\n  rot", "stack underflow");
    err(
        ": bad ( Num -- Num )\n  [ dup ] [ drop ] bi",
        "occurs check failed",
    );
}

#[test]
fn a_second_check_repeats_the_first() {
    let bad = ": bad ( Str -- Int )\n  dup drop";
    err(bad, "type mismatch: expected Int, found Str");
    err(bad, "type mismatch: expected Int, found Str");
    ok(": double ( Int -- Int )\n  dup drop");
    ok(": double ( Int -- Int )\n  dup drop");
}

#[test]
fn rejects_the_spec_errors() {
    err(": bad ( ..s -- ..s )\n  drop", "stack underflow");
    err(": bad ( ..s -- ..s )\n  [ dup ] call", "stack underflow");
    err(
        ": bad ( Str -- Int )\n  dup drop",
        "type mismatch: expected Int, found Str",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( a. a (Maybe a) -- a )\n  (Nothing ..) ->",
        "non-exhaustive match: Just",
    );
    err(
        ": bad ( ..s -- ..s )\n  [ [ dup ] call ] drop",
        "quotation arity is not known",
    );
    ok(": run ( a b. a (a -- b) -- b )\n  [ call ] call");
    err(
        "; Person = Person name : Str, name : Int\n",
        "duplicate field name",
    );
    err(
        ": bad ( Int -- Int )\n  name>>",
        "type mismatch: expected a data type, found Int",
    );
    err(": bad ( Int -- Int )\n  nope", "undefined word nope");
    err(
        ": dup ( Int -- Int )\n  dup drop",
        "cannot redefine builtin dup",
    );
    err("; Int = Int", "cannot redefine builtin Int");
    err(
        ": bad ( Int -- Num )\n  dup drop",
        "type mismatch: expected Num, found Int",
    );
    err(
        ": bad ( Num -- Int )\n  dup drop",
        "type mismatch: expected Int, found Num",
    );
    err(
        ": bad ( Int -- Int ! {} )\n  dup drop",
        "unexpected character",
    );
    err(
        ": bad ( a b. a -- b )\n  dup drop",
        "type mismatch: expected b, found a",
    );
    err(
        ": bad ( (Int Int) -- Int )\n  drop",
        "type constructor Int expects 0 arguments",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( Maybe -- Maybe )\n  drop",
        "type constructor Maybe expects 1 argument",
    );
    err(
        ": bad ( a b f. (a -- b) (f a) -- (f b) )\n  drop",
        "type mismatch: expected (f b), found (.._ a -- .._ b)",
    );
    err(": bad ( Foo -- Foo )\n  drop", "undefined type Foo");
    ok(": id ( a -- a )\n  dup drop");
    err("; Box = Mk a", "type variable a is not quantified");
    err(": bad ( a. a -- a a )\n  [ dup ] dip", "stack underflow");
    err(
        ": bad ( Int -- Int )\n  (Nothing ..) ->",
        "type mismatch: expected a data type, found Int",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n; Either a b = Left a | Right b\n\n: bad ( a. (Maybe a) -- a )\n  (Left ..) ->\n  (Nothing ..) ->\n  (Just ..) ->",
        "constructor Left is not a constructor of Maybe",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe a) -- a )\n  (Nothing ..) ->\n  (Nothing ..) ->\n  (Just ..) ->",
        "redundant pattern",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe a) -- a )\n  (Nothing x) ->\n  (Just ..) ->",
        "Nothing has no field x",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just x y) -> drop",
        "pattern Just expects 1 field",
    );
}

#[test]
fn a_constructor_check_keeps_the_value() {
    ok("\
; Response = Sent status : Num, headers : Str, body : Str | Redirect status : Num, headers : Str, location : Str | Failure status : Num, headers : Str, message : Str
; Option a = None | Some a
; Entry = Entry id : Num, at : Num
; Effect a = Effect ( -- a )
; Cancel == Cancel (Effect Unit)
; Side = Left Str | Right Str

: emptied ( Response -- Response )
  Sent -> \"\" >>body
  Redirect ->
  Failure ->

: bodyOf ( Response -- Str )
  Sent -> body>>
  Redirect -> location>>
  Failure -> message>>

: headersOf ( Response -- Str )
  headers>>

: setStatus ( Response Num -- Response )
  >>status

: atOf ( (Option Entry) -- (Option Num) )
  (None ..) -> None
  (Some ..) -> at>> Some

: stop ( Cancel -- (Effect Unit) )
  (Cancel ..) ->

: again ( Response -- Response )
  (Sent ..) -> Sent
  (Redirect ..) -> Redirect
  (Failure ..) -> Failure

: named ( Response -- Str )
  (Sent headers) -> headers
  (Redirect location) -> location
  (Failure message) -> message

: one ( a. a (Option a) -- a )
  spare (Some text) -> text
  spare (None ..) -> spare

: nested ( (Option Side) -- Str )
  (Some (Right text)) -> text
  (Some (Left text)) -> text
  (None ..) -> \"\"

: kept ( Str Response -- Response )
  code reply -> reply

: copied ( Response -- Str Str )
  Sent -> dup body>> swap body>>
  Redirect -> location>> dup
  Failure -> message>> dup
");
    ok("\
; Person = Person name : Str, age : Num

: swapped ( Person -- Num Str )
  (Person age name) -> age name
");
    ok("\
; Age == Age Num

: kept ( Age -- Age )
  Age ->

: years ( Age -- Num )
  (Age ..) ->
");
    err(
        "; Page = Page id : Num, paths : Str\n\n: bad ( Page -- Num )\n  (Page a) -> a\n",
        "Page has no field a",
    );
    err(
        "; Page = Page id : Num, paths : Str\n\n: bad ( Page -- Page )\n  (Page) ->\n",
        "pattern Page needs a field name or ..",
    );
    err(
        "; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  (None a) -> a\n",
        "None has no field a",
    );
    err(
        &checks("; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  (Some (Array Num)) ->\n"),
        "non-exhaustive match: None, Some",
    );
    err(
        &checks(
            "; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  (Some Array) ->\n",
        ),
        "non-exhaustive match: None, Some",
    );
    err(
        "; Response = Sent status : Num, body : Str | Failure code : Num, message : Str\n\n: bad ( Response -- Str )\n  [ body>> ] call\n",
        "field body is not the same on every constructor",
    );
    err(
        "; Response = Sent status : Num, body : Str | Failure code : Num, message : Str\n\n: bad ( Response -- Str )\n  Sent -> [ body>> ] call\n  (Failure ..) -> \"\"\n",
        "field body is not the same on every constructor",
    );
    err(
        "; Response = Sent status : Num, body : Str | Failure code : Num, body : Num\n\n: bad ( Response -- Str )\n  body>>\n",
        "field body is not the same on every constructor",
    );
}

#[test]
fn a_type_test_names_the_array() {
    ok(&checks(
        "\
; Option a = None | Some a

: normalizedItems ( (Option a) -- (Array Num) )
  (Some (Array Num) items) -> items
  (Some (Array Str) _) -> < 0 >
  _ -> drop < >

: strings ( (Option a) -- (Array Str) )
  (Some (Array Str) text) -> text
  _ -> drop < >

: amount ( (Option a) -- Num )
  (Some (Num) n) -> n
  _ -> drop 0

: code ( (Option a) -- Int )
  (Some (Int) n) -> n
  _ -> drop 0n

: anyArray ( (Option a) -- Bool )
  (Some (Array _) _) -> true
  _ -> drop false

: take ( (Option (Array Num)) -- (Array Num) )
  (Some (Array Num) items) -> items
  (None ..) -> < >

: both ( (Option a) -- (Array Num) )
  (Some (Array Num) items) -> items
  (Some (Array Num) _) -> < >
  _ -> drop < >
",
    ));
    ok(&checks(
        "\
; Option a = None | Some a
; Pair a b = Pair frs : a, snd : b
- Time Num

: saved ( (Option (Pair Num Str)) -- (Option (Pair Num Str)) )
  (Some (Pair Num Str) p) -> p Some
  (None ..) -> None

: time ( (Option a) -- Num )
  (Some (Time) n) -> n
  _ -> drop 0
",
    ));
    ok(&checks(
        "\
; Option a = None | Some a
; Person = Person who : (Option Str), age : Num

: years ( Person -- Num )
  (Person (Some _) (Num) n) -> n
  (Person (None ..) _) -> 0

: nested ( Person -- Str )
  (Person (Some name) age) -> age drop name
  (Person (None ..) _) -> \"\"
",
    ));
    err(
        &checks("; Option a = None | Some a\n\n: bad ( (Option a) -- (Array Num) )\n  (Some (Array Num) items) -> items\n"),
        "non-exhaustive match: None, Some",
    );
    err(
        &checks("; Option a = None | Some a\n\n: bad ( (Option (Array Str)) -- (Array Num) )\n  (Some (Array Num) items) -> items\n  (None ..) -> < >\n"),
        "type mismatch: expected (Array Str), found (Array Num)",
    );
    err(
        "; Option a = None | Some a\n\n: bad ( (Option a) -- (Option Num) )\n  (Some (Option Num) value) -> value\n  _ -> None\n",
        "pattern cannot test (Option Num)",
    );
    err(
        "; foreign StrMap a\n; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (StrMap Num) value) -> 0\n  _ -> drop 0\n",
        "no instance for Unary StrMap",
    );
    ok(&checks(
        "; Option a = None | Some a\n\n: seen ( (Option a) -- Num )\n  (Some (Unit) _) -> 0\n  _ -> drop 1\n",
    ));
    err(
        "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Array) value) -> 0\n  _ -> drop 0\n",
        "type constructor Array expects 1 argument",
    );
    err(
        "; Option a = None | Some a\n; Side = Left Str | Right Str\n\n: bad ( (Option Side) -- Str )\n  (Some (Right text) extra) -> text\n",
        "pattern Some needs a field name or ..",
    );
    err(
        &checks("; Option a = None | Some a\n\n: bad ( (Option (Array Num)) -- (Array Num) )\n  (Some (Array Num) items) -> items\n  (Some (Array Num) items) -> items\n  (None ..) -> < >\n"),
        "redundant pattern",
    );
}

#[test]
fn a_type_test_spills_the_value() {
    ok(&checks(
        "\
; Option a = None | Some a
; Pair a b = Pair frs : a, snd : b
; Age == Age Num

: amount ( (Option a) -- Num )
  (Some (Num) ..) ->
  _ -> drop 0

: items ( (Option a) -- (Array Num) )
  (Some (Array Num) ..) ->
  _ -> drop < >

: halves ( a b. (Pair a b) -- Num Str )
  (Pair (Num) .. (Str) ..) ->
  _ -> drop 0 \"\"

: take ( (Option Num) -- Num )
  (Some (Num) ..) ->
  (None ..) -> 0

: years ( Age -- Num )
  (Age (Num) ..) ->

: checked ( (Option a) -- Num )
  (Some (Num) _) -> 1
  _ -> drop 0

: plain ( a. a (Option a) -- a )
  spare (Some ..) -> spare drop
  spare (None ..) -> spare
",
    ));
    err(
        &checks(
            "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Num) ..) ->\n",
        ),
        "non-exhaustive match: None, Some",
    );
    err(
        "; Pair a b = Pair frs : a, snd : b\n\n: bad ( a b. (Pair a b) -- Num )\n  (Pair (Num) ..) -> 0\n",
        "pattern Pair needs a field name or ..",
    );
    err(
        "; Option a = None | Some a\n; Side = Left Str | Right Str\n\n: bad ( (Option Side) -- Str )\n  (Some (Right text) ..) -> text\n",
        "pattern Some needs a field name or ..",
    );
    err(
        "; Pair a b = Pair frs : a, snd : b\n\n: bad ( a b. (Pair a b) -- a )\n  (Pair x ..) -> x\n",
        "expected pattern",
    );
    err(
        "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Num) n ..) -> n\n  _ -> drop 0\n",
        "expected pattern",
    );
    err(
        "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Num) .. ..) ->\n  _ -> drop 0\n",
        "expected pattern",
    );
    err(
        "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Array (Num) ..) xs) -> 0\n  _ -> drop 0\n",
        "pattern cannot test that pattern",
    );
}

#[test]
fn a_shape_specializes_only_its_arm() {
    ok(&checks(
        "\
: held ( a. a -- a )
  Num ->
  x -> x

: fromNum ( -- Num )
  1 held

: fromStr ( -- Str )
  \"hi\" held

: foreign nadd ( Num Num -- Num )

: sum ( a. a a -- a )
  x Num -> x nadd
  x y -> x

: two ( -- Num )
  1 2 sum

: text ( -- Str )
  \"a\" \"b\" sum
",
    ));
    ok(&checks(
        "\
; Option a = None | Some a

: chosen ( a. a (Option a) -- a )
  spare (Some (Num) n) -> n
  spare (Some x) -> x
  spare (None ..) -> spare

: fromNum ( -- Num )
  0 1 Some chosen

: fromStr ( -- Str )
  \"z\" \"hi\" Some chosen
",
    ));
    err(
        &checks("; Option a = None | Some a\n\n: bad ( a. a (Option a) -- a )\n  spare (Some (Num) n) -> n\n  spare (Some x) -> x\n  spare (None ..) -> 0\n"),
        "type mismatch: expected a, found Num",
    );
    ok(&checks(
        "\
& Foldable f
  fold ( (f a) b (b a -- b) -- b )

: foreign foldArray ( (Array a) b (b a -- b) -- b )
: foreign size_array ( (Array a) -- Num )

# Foldable Array
  fold = foldArray

: size ( Foldable f => (f a) -- Num )
  Array -> size_array
  _ -> 0 [ drop ] fold

: counted ( (Array Num) -- Num )
  size

: take ( f a. (f a) -- (Array Num) )
  (Array Num) ->
  _ -> drop < >
",
    ));
    err(
        &checks("& Foldable f\n  fold ( (f a) b (b a -- b) -- b )\n\n: foreign foldArray ( (Array a) b (b a -- b) -- b )\n\n# Foldable Array\n  fold = foldArray\n\n: bad ( Foldable f => (f a) -- Num )\n  Array -> drop 0\n  _ -> fold\n"),
        "type mismatch: expected (.._ _ _ -- .._ _), found (f a)",
    );
    err(
        &checks("; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  Array ->\n  x -> x\n"),
        "type mismatch: expected (Option a), found (Array _)",
    );
    err(
        "; foreign StrMap a\n\n: bad ( a. (StrMap a) -- a )\n  StrMap ->\n  x -> x\n",
        "no instance for Unary StrMap",
    );
    ok(&checks(
        "\
: id ( Num -- Num )
  1 -> 1
  Num ->

: flag ( Bool -- Bool )
  Bool ->

: nothing ( Unit -- Unit )
  Unit ->

: same ( (Array a) -- (Array a) )
  Array ->
",
    ));
    err(
        &checks(": bad ( a. a -- a )\n  Num ->\n"),
        "non-exhaustive match: _",
    );
    err(
        &checks(": bad ( Num -- Num )\n  Num ->\n  _ -> drop 0\n"),
        "redundant pattern",
    );
    err(
        &checks(": foreign size_array ( (Array a) -- Num )\n\n: bad ( a. a -- Num )\n  (Array x) -> x\n  _ -> drop 0\n"),
        "undefined word x",
    );
    ok(&checks(
        "\
: foreign size_array ( (Array a) -- Num )

: size ( a. a -- Num )
  (Array _) -> size_array
  _ -> drop 0
",
    ));
    err(
        &checks(": bad ( a. a -- a )\n  Num ->\n  Num ->\n  _ ->\n"),
        "redundant pattern",
    );
    ok(&checks(
        "\
: kind ( a. a -- Num )
  Num -> drop 1
  Str -> drop 2
  _ -> drop 0
",
    ));
    err(
        ": bad ( a. a -- Bool )\n  checkNullary\n",
        "ambiguous constraint Nullary _",
    );
    err(
        "; foreign Buffer\n\n: bad ( a. a -- a )\n  Buffer ->\n  _ ->\n",
        "no instance for Nullary Buffer",
    );
    err(
        "; foreign Hub a\n; Option a = None | Some a\n\n: bad ( a. (Option a) -- Num )\n  (Some (Hub Num) value) -> 0\n  _ -> drop 0\n",
        "no instance for Unary Hub",
    );
    err(
        "; foreign Map k a\n; Option a = None | Some a\n\n: bad ( a. (Option a) -- Num )\n  (Some (Map Str) value) -> 0\n  _ -> drop 0\n",
        "type constructor Map expects 2 arguments",
    );
    err(
        "; foreign Map k a\n; Option a = None | Some a\n\n: bad ( a. (Option a) -- Num )\n  (Some (Map Str Num) value) -> 0\n  _ -> drop 0\n",
        "no instance for Binary Map",
    );
    ok(&checks(
        "\
; foreign Buffer
: foreign isBuffer ( b. b -- Bool )
: foreign sizeBuffer ( Buffer -- Num )
# Nullary Buffer
  checkNullary = isBuffer

: bytes ( b. b -- Num )
  Buffer -> sizeBuffer
  Array -> drop 0
  Num ->
  _ -> drop 0

: held ( a. a -- a )
  Num ->
  _ ->

; foreign Map k a
: foreign isMap ( b. b -- Bool )
: foreign keyMap ( k a. (Map k a) (k -- Bool) -- Bool )
: foreign valMap ( k a. (Map k a) (a -- Bool) -- Bool )
# Binary Map
  checkBinary = isMap
  checkBinary_1 = keyMap
  checkBinary_2 = valMap

: picked ( f a. (f a) -- Num )
  (Map Str Num) -> drop 1
  Map -> drop 2
  _ -> drop 0

: values ( a. (Map Str a) -- Num )
  (Map _ Num) -> drop 1
  _ -> drop 0
",
    ));
}

#[test]
fn fields_read_a_product() {
    ok("; Person = Person name : Str, age : Num\n- Human Person\n\n: older ( Human -- Human )\n  37 >>age\n");
    ok("; Pair a b = Pair frs : a, snd : b\n\n: frs ( (Pair Int Str) -- Int )\n  frs>>\n");
    err(
        ": bad ( a. a -- Str )\n  name>>",
        "type mismatch: expected a data type, found a",
    );
    err(
        "- Time Num\n\n: bad ( Time -- Str )\n  name>>",
        "type mismatch: expected a data type, found Num",
    );
    err(
        ": bad ( Int -- Int )\n  1 >>age",
        "type mismatch: expected a data type, found Int",
    );
    err(
        ": bad ( -- Str )\n  { name: \"Ada\" }",
        "unexpected character",
    );
    err(": bad ( Int -- Int )\n  +city", "unexpected character");
    err(
        "; Person = Person name : Str, age : Num\n\n: bad ( Person -- Str )\n  age>>",
        "type mismatch: expected Str, found Num",
    );
}

#[test]
fn checks_classes() {
    ok("& Show a\n  show ( a -- Str )\n");
    ok("& Eq a\n  eq ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n\n: use ( Int Int -- Bool )\n  eq\n\n: same ( a. Eq a => a a -- Bool )\n  eq\n\n: useSame ( Int Int -- Bool )\n  same\n\n: eqBool ( Bool Bool -- Bool )\n  drop drop true\n\n# Eq Bool\n  eq = eqBool\n");
    ok("; Maybe a = Nothing | Just a\n\n& Functor f\n  map ( a b. (f a) (a -- b) -- (f b) )\n\n: mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )\n  (Nothing ..) q -> q drop Nothing\n  (Just x) q -> x q call Just\n\n# Functor Maybe\n  map = mapMaybe\n\n: use ( (Maybe Int) -- (Maybe Int) )\n  [ dup drop ] map\n");
    ok(": idf ( f a. (f a) -- (f a) )\n  dup drop");
    err("# Show Int\n  show = showInt", "undefined class Show");
    err(
        ": bad ( a. Show a => a -- a )\n  dup drop",
        "undefined class Show",
    );
    err(
        "& Eq\n  eq ( Int -- Int )\n",
        "class Eq expects a parameter",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n  differ ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n",
        "Eq Int is missing method differ",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n  differ ( a a -- Bool )\n\n# Eq Int\n",
        "Eq Int is missing methods eq, differ",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n& Show a\n  show ( a -- Str )\n\n# Eq, Show Int\n",
        "Eq Int is missing method eq",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n: bad ( Int -- Int )\n  dup drop\n\n# Eq Int\n  eq = bad\n",
        "Eq Int method eq: type mismatch: expected Bool, found Int",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n# Eq Int\n  eq = missing\n",
        "Eq Int method eq: undefined word missing",
    );
    ok("& Eq a\n  eq ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n");
    ok("& Eq a\n  eq ( a a -- Bool )\n\n: foreign eqInt ( Int Int -- Bool )\n\n# Eq Int\n  eq = eqInt\n");
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n: use ( Str Str -- Bool )\n  eq\n",
        "no instance for Eq Str",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n\n# Eq Int\n  eq = eqInt\n",
        "incoherent instance Eq Int",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n; Maybe a = Nothing | Just a\n\n: eqMaybe ( a. (Maybe a) (Maybe a) -- Bool )\n  drop drop true\n\n# Eq (Maybe a)\n  eq = eqMaybe\n\n# Eq (Maybe Int)\n  eq = eqMaybe\n",
        "incoherent instance Eq (Maybe Int)",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n; Maybe a = Nothing | Just a\n\n: eqMaybe ( a. Eq (Maybe a) => (Maybe a) (Maybe a) -- Bool )\n  drop drop true\n\n# Eq (Maybe a)\n  eq = eqMaybe\n\n: use ( (Maybe Int) (Maybe Int) -- Bool )\n  eq\n",
        "cyclic instance: Eq (Maybe Int)",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n: eqWeird ( b. Eq b => Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqWeird\n",
        "Eq Int method eq: ambiguous constraint Eq _",
    );
    err(
        "& Neutral a\n  empty ( -- a )\n\n: emptyString ( -- Str )\n  \"\"\n\n# Neutral Str\n  empty = emptyString\n\n: bad ( -- Int )\n  empty drop 1n\n",
        "ambiguous constraint Neutral _",
    );
}

#[test]
fn bang_is_not_syntax() {
    err(
        ": bad ( Int -- Int ! {} )\n  dup drop",
        "unexpected character",
    );
    err(
        ": foreign print ( Str -- ! { console } )\n",
        "unexpected character",
    );
}

#[test]
fn different_branch_effects_fail_the_occurs_check() {
    err(
        ": bad ( a. a Bool -- a )\n  [ drop ] [ dup ] if",
        "occurs check failed",
    );
}

#[test]
fn interface_checks_signatures_only() {
    check_source("language 1\n: id ( a. a -- a )\n", ParseMode::Interface).unwrap();
    check_source(
        "language 1\n: foreign read ( -- Str )\n",
        ParseMode::Interface,
    )
    .unwrap();
    check_source(
        "language 1\n: private hidden ( Int -- Int )\n",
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
    ok(&checks(": kept ( a. a -- a )\n  Num ->\n  _ ->\n: fromNum ( -- Num )\n  1 kept\n: fromStr ( -- Str )\n  \"hi\" kept\n"));
    ok("; Option a = None | Some a\n: peek ( a. (Option a) -- Num )\n  (Some _) -> 0\n  (None ..) -> 1\n");
    err(
        ": bad ( a. a -- Num )\n  _ -> 0\n",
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
        "; Maybe a = Nothing | Just a\n\n: gone ( {ty} -- )\n  drop\n"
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
        "@ Comparable, eq\n\n& Comparable a\n  eq ( a a -- Bool )\n",
        ParseMode::Source,
    )
    .unwrap();
    let ints = parse(
        "@\n~ \"Ply/Comparable\" Comparable\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Comparable Int\n  eq = eqInt\n",
        ParseMode::Source,
    )
    .unwrap();
    let hashable = parse(
        "@ Hashable, hash\n~ \"Ply/Comparable\" Comparable\n~ \"Ply/Int\"\n\n& Comparable a => Hashable a\n  hash ( a -- Int )\n\n: hashInt ( Int -- Int )\n  dup drop\n\n# Hashable Int\n  hash = hashInt\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(
        "~ \"Ply/Hashable\" hash\n\n: use ( Int -- Int )\n  hash\n",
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
        "@ Mappable\n\n& Mappable f\n  map ( a b. (f a) (a -- b) -- (f b) )\n",
        ParseMode::Source,
    )
    .unwrap();
    let applicable = parse(
        "@ Applicable\n~ \"Ply/Mappable\" Mappable\n\n& Mappable f => Applicable f\n  apply ( a b. (f a) (f (a -- b)) -- (f b) )\n",
        ParseMode::Source,
    )
    .unwrap();
    let flat = parse(
        "@ Flatmappable\n~ \"Ply/Applicable\" Applicable\n\n& Applicable f => Flatmappable f\n  flatmap ( a b. (f a) (a -- (f b)) -- (f b) )\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse("~ \"Ply/Flatmappable\" Flatmappable\n", ParseMode::Source).unwrap();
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
        "@ Mappable\n\n& Mappable f\n  map ( a b. (f a) (a -- b) -- (f b) )\n",
        ParseMode::Source,
    )
    .unwrap();
    let applicable = parse(
        "@ Applicable\n~ \"Ply/Mappable\" Mappable\n\n& Mappable f => Applicable f\n  apply ( a b. (f a) (f (a -- b)) -- (f b) )\n",
        ParseMode::Source,
    )
    .unwrap();
    let flat = parse(
        "@ Flatmappable\n~ \"Ply/Applicable\" Applicable\n\n& Applicable f => Flatmappable f\n  flatmap ( a b. (f a) (a -- (f b)) -- (f b) )\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse("~ \"Ply/Flatmappable\" Flatmappable\n", ParseMode::Source).unwrap();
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
        "@ Comparable, eq\n\n& Comparable a\n  eq ( a a -- Bool )\n",
        ParseMode::Source,
    )
    .unwrap();
    let number = parse(
        "~ \"Ply/Comparable\" Comparable\n\n: eq ( Num Num -- Bool )\n  drop drop true\n\n# Comparable Num\n  eq = eq\n",
        ParseMode::Source,
    )
    .unwrap();
    let consumer = parse(
        "~ \"Ply/Comparable\" Comparable, eq\n~ \"Ply/Number\"\n\n: use ( Num Num -- Bool )\n  eq\n",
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
        "@ Maybe, Nothing, Just, fromMaybe\n\n; Maybe a = Nothing | Just a\n\n: fromMaybe ( a. a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just ..) -> nip\n\n: hidden ( Int -- Int )\n  dup drop\n",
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
        "~ \"Data/Maybe\" fromMaybe, Nothing\n\n: use ( Int -- Int )\n  Nothing fromMaybe\n",
    )
    .unwrap();
    let missing_word =
        check_import("~ \"Data/Maybe\" Maybe\n\n: use ( a. -- (Maybe a) )\n  Nothing\n")
            .unwrap_err();
    assert_eq!(missing_word.message, "undefined word Nothing");
    let missing_type =
        check_import("~ \"Data/Maybe\" Nothing\n\n: use ( a. -- (Maybe a) )\n  Nothing\n")
            .unwrap_err();
    assert_eq!(missing_type.message, "undefined type Maybe");
    let hidden = check_import("~ \"Data/Maybe\" hidden\n\n: use ( Int -- Int )\n  hidden\n")
        .unwrap_err();
    assert_eq!(hidden.message, "~ \"Data/Maybe\" does not export hidden");
}

#[test]
fn a_renamed_import_keeps_the_canonical_name() {
    let provider = parse(
        "@ Maybe, Nothing, Just, fromMaybe\n\n; Maybe a = Nothing | Just a\n\n: fromMaybe ( a. a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just ..) -> nip\n",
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
        "~ \"Data/Maybe\" : Bus\n\n: open ( (Bus:Maybe Int) -- Int )\n  (Bus:Just x) -> x\n  (Bus:Nothing ..) -> 0n\n\n: use ( Int -- Int )\n  Bus:Nothing Bus:fromMaybe\n",
    )
    .unwrap();
    let js = alias.anf.javascript();
    assert!(js.contains(".$$tag === \"Just\""), "{js}");
    assert!(js.contains("Bus$Nothing"), "{js}");
    assert!(js.contains("Bus$fromMaybe"), "{js}");
    assert!(!js.contains(".$$tag === \"Bus"), "{js}");
    let partial = check_import(
        "~ \"Data/Maybe\" : Bus\n\n: open ( (Bus:Maybe Int) -- Int )\n  (Bus:Just x) -> x\n",
    )
    .unwrap_err();
    assert_eq!(partial.message, "non-exhaustive match: Nothing");
    let hidden_type =
        check_import("~ \"Data/Maybe\" : Bus\n\n: use ( a. -- (Maybe a) )\n  Nothing\n")
            .unwrap_err();
    assert_eq!(hidden_type.message, "undefined type Maybe");
    let hidden_word = check_import(
        "~ \"Data/Maybe\" : Bus\n\n: use ( a. a (Bus:Maybe a) -- a )\n  Nothing Bus:fromMaybe\n",
    )
    .unwrap_err();
    assert_eq!(hidden_word.message, "undefined word Nothing");
    let renamed = check_import(
        "~ \"Data/Maybe\" Maybe : Option, Just : Yes, Nothing : No, fromMaybe\n\n: open ( (Option Int) -- Int )\n  (No ..) -> 0n\n  (Yes x) -> x\n\n: make ( Int -- (Option Int) )\n  Yes\n",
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
        "~ \"Data/Maybe\" Maybe, Nothing : a, Nothing : b\n\n: use ( -- (Maybe Int) (Maybe Int) )\n  a b\n",
    )
    .unwrap();
    let module = parse(
        "~ \"Data/Maybe\" : Bus\n~ \"Data/Maybe\" : Bus\n\n: open ( (Bus:Maybe Int) -- Int )\n  (Bus:Nothing ..) -> 0n\n  (Bus:Just x) -> x\n",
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
        "@ Equal, eq\n\n& Equal a\n  eq ( a a -- Bool )\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_equal = vec![super::KnownModule::new("Equal".to_string(), equal.clone())];
    let caller = parse(
        "~ \"Equal\" Equal : Eq, eq : same\n\n: use ( Eq a => a a -- Bool )\n  same\n",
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
        "@ Box, Mk\n\n; Box a = Mk one : a, two : a\n",
        ParseMode::Source,
    )
    .unwrap();
    let other = parse(
        "@ Box, wrap\n\n; Box a = Box a\n\n: wrap ( a. a -- (Box a) )\n  Box\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_num = vec![super::KnownModule::new("Num.ply".to_string(), num.clone())];
    let known_other = vec![super::KnownModule::new(
        "Other.ply".to_string(),
        other.clone(),
    )];
    let module = parse(
        "~ \"Num\" Mk\n~ \"Other\" wrap\n\n: id ( Int -- Int )\n  dup drop\n",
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
        "@ Box, Mk\n\n; Box a = Mk one : a, two : a\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_twin = vec![super::KnownModule::new(
        "Twin.ply".to_string(),
        twin.clone(),
    )];
    let again = parse(
        "~ \"Num\" Box\n~ \"Twin\" Box\n\n: id ( Int -- Int )\n  dup drop\n",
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
        "~ \"Num\" Box\n~ \"Num\" Mk\n\n: pair ( a. a a -- (Box a) )\n  Mk\n",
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
        "@ Prop, Mark\n\n; Prop = Mark key : Str, value : Str\n",
        ParseMode::Source,
    )
    .unwrap();
    let child = parse(
        "@ Child\n\n; Mark = Mark host : Int, walk : Int, data : Int\n\n; Child = Child\n",
        ParseMode::Source,
    )
    .unwrap();
    let known_element = vec![super::KnownModule::new(
        "Element".to_string(),
        element.clone(),
    )];
    let known_child = vec![super::KnownModule::new("Child".to_string(), child.clone())];
    let module = parse(
        "~ \"Element\" Prop, Mark\n~ \"Child\" Child\n\n: page ( Str Str -- Prop )\n  Mark\n",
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
        "@ show\n\n; Secret = Secret\n\n: show ( Secret -- Secret )\n  dup drop\n",
        "public scheme mentions private Secret",
    );
    ok("@\n\n; Secret = Secret\n\n: show ( Secret -- Secret )\n  dup drop\n");
}

#[test]
fn fields_stay_with_the_constructor() {
    ok("@ Box\n\n; Box a = Mk one : a, two : a\n\n: read ( a. (Box a) -- a )\n  one>>\n");
    let provider = parse(
        "@ Box, Mk\n\n; Box a = Mk one : a, two : a\n",
        ParseMode::Source,
    )
    .unwrap();
    let known = vec![super::KnownModule::new(
        "Data/Box".to_string(),
        provider.clone(),
    )];
    let hidden = parse(
        "~ \"Data/Box\" Box\n\n: read ( a. (Box a) -- a )\n  one>>\n",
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
        "~ \"Data/Box\" Box, Mk\n\n: read ( a. (Box a) -- a )\n  one>>\n",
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
& Setoid a
  eq ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  drop drop true

# Setoid Int
  eq = eqInt

; Person = Person name : Int, age : Int

: same ( Person Person -- Bool )
  eq
",
        "no instance for Setoid Person",
    );
    err(
        "\
& Show a
  show ( a -- Str )

: showInt ( Int -- Str )
  drop \"n\"

# Show Int
  show = showInt

; Person = Person Int

: shown ( Person -- Str )
  show
",
        "no instance for Show Person",
    );
    err(
        "\
& Setoid a
  eq ( a a -- Bool )

& Setoid a => Ord a
  lte ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  drop drop true

: lteInt ( Int Int -- Bool )
  drop drop true

# Setoid Int
  eq = eqInt

# Ord Int
  lte = lteInt

; Answer = No | Yes Int

: ordered ( Answer Answer -- Bool )
  lte
",
        "no instance for Ord Answer",
    );
    err(
        "\
& Setoid a
  eq ( a a -- Bool )

& Setoid a => Hash a
  hash ( a -- Int )

: eqInt ( Int Int -- Bool )
  drop drop true

: hashInt ( Int -- Int )
  dup drop

# Setoid Int
  eq = eqInt

# Hash Int
  hash = hashInt

; Person = Person name : Int, age : Int

: hashed ( Person -- Int )
  hash
",
        "no instance for Hash Person",
    );
    ok("\
& Show a
  show ( a -- Str )

: showInt ( Int -- Str )
  drop \"n\"

# Show Int
  show = showInt

; Person = Person Int

: showPerson ( Person -- Str )
  drop \"hand\"

# Show Person
  show = showPerson

: shown ( Person -- Str )
  show
");
}

#[test]
fn checks_arrays_strings_and_maps() {
    ok(": none ( -- (Array Int) )\n  <>");
    ok(": nums ( -- (Array Num) )\n  < 1 2 3 >");
    ok(": paired ( -- (Array Num) )\n  < 1 dup >");
    ok(": kept ( -- (Array Num) )\n  < 1 9 drop 2 >");
    ok(": one ( -- Num )\n  1\n\n: two ( -- Num )\n  2\n\n: both ( -- (Array Num) )\n  < one two >");
    ok(": pair ( -- Num Num )\n  1 2\n\n: fromPair ( -- (Array Num) )\n  < pair >");
    ok(": ran ( -- (Array Num) )\n  < [ 1 ] call [ 2 ] call >");
    ok("; Maybe a = Nothing | Just a\n\n: opts ( -- (Array (Maybe Num)) )\n  < 1 Just Nothing >");
    ok(": grid ( -- (Array (Array Num)) )\n  < < 1 dup > < 3 > >");
    ok(": repeat ( Num -- (Array Num) )\n  n -> < n dup >");
    ok(": hidden ( Num -- (Array Num) )\n  drop < 1 >");
    ok(": quotes ( -- (Array (Num -- Num)) )\n  < [ dup drop ] [ dup drop ] >");
    err(": bad ( Num -- (Array Num) )\n  < dup >", "stack underflow");
    err(
        ": pair ( -- Num Str )\n  1 \"a\"\n\n: bad ( -- (Array Num) )\n  < pair >",
        "type mismatch: expected Num, found Str",
    );
    ok("; Person = Person name : Str, age : Num\n\n: person ( -- Person )\n  \"Ada\" 36 Person");
    ok("; Person = Person name : Str, age : Num\n\n: older ( Person -- Person )\n  37 >>age");
    ok(": text ( -- Str )\n  \"ab\"");
    ok("; foreign StrMap a\n\n: hold ( (StrMap Num) -- (StrMap Num) )\n  dup drop");
    err(
        ": bad ( -- (Array Num) )\n  < 1 \"a\" >",
        "type mismatch: expected Num, found Str",
    );
    err(
        "; Person = Person name : Str, age : Num\n\n: bad ( Person -- Person )\n  1 >>city",
        "Person has no field city",
    );
    err("; Array a = Mk a", "cannot redefine builtin Array");
    err(": bad ( Int Int -- Int )\n  iadd", "undefined word iadd");
    err(
        ": bad ( -- (Array Num) )\n  < 1 2 3 > [ dup drop ] amap",
        "undefined word amap",
    );
}

#[test]
fn locals_are_captured_by_quotations() {
    ok(": addToAll ( Num (Array Num) -- (Array Num) )\n  n xs ->\n    xs [ n ] drop\n");
    ok(": curry ( a b c. a (a b -- c) -- (b -- c) )\n  x q ->\n    [ x swap q call ]\n");
    ok(": both ( Int Int -- Int Int )\n  y x ->\n    y x\n");
    ok(": shadow ( Int -- Int )\n  dup -> dup\n");
    ok(": inner ( Int Int -- Int )\n  x n ->\n    x\n    [ n ->\n      n ] call\n\n: quoted ( a b. a b -- b a )\n  [ x y -> y x ] call\n\n: one ( a. a -- a )\n  [ x -> x ] call\n");
    err(
        ": bad ( Int Int -- Int )\n  n n -> n\n",
        "duplicate definition n",
    );
    err(": bad ( -- Int )\n  n -> n\n", "stack underflow");
    err(": bad ( Int -- Int )\n  -> n", "expected term");
    err(": bad ( Int -- Int )\n  [ -> n ]", "expected term");
}

#[test]
fn synonyms_expand_and_newtypes_stay_nominal() {
    ok("; Person = Person name : Str, age : Num\n- Human Person\n\n: older ( Human -- Human )\n  37 >>age\n");
    ok("; Pair a b = Pair left : a, right : b\n- Twin a (Pair a a)\n\n: id ( (Twin Int) -- (Pair Int Int) )\n  dup drop\n");
    ok("- Alias Int\n\n: use ( Alias -- Int )\n  dup drop\n");
    ok("; Maybe a = Nothing | Just a\n- Answer (Maybe Int)\n\n: get ( Answer -- Int )\n  (Nothing ..) -> 0n\n  (Just ..) ->\n");
    ok("& Eq a\n  eq ( a a -- Bool )\n\n; Person = Person name : Str, age : Num\n- Human Person\n\n: eqHuman ( Human Human -- Bool )\n  drop drop true\n\n# Eq Human\n  eq = eqHuman\n\n: same ( Human Human -- Bool )\n  eq\n");
    ok("; Person = Person Str\n- Alias Person\n\n& Eq a\n  eq ( a a -- Bool )\n\n: eqPerson ( Person Person -- Bool )\n  drop drop true\n\n# Eq Alias\n  eq = eqPerson\n");
    ok("; Age == Age Num\n\n: older ( Age -- Age )\n  (Age ..) -> Age\n");
    ok("; Age == Age Num\n\n& Eq a\n  eq ( a a -- Bool )\n\n: eqAge ( Age Age -- Bool )\n  drop drop true\n\n# Eq Age\n  eq = eqAge\n");
    err("- A A", "cyclic type A");
    err(
        "- A (Maybe A)\n\n; Maybe a = Nothing | Just a",
        "cyclic type A",
    );
    err("- A B\n\n- B A", "cyclic type A");
    err(
        "; Maybe a = Nothing | Just a\n\n- F Maybe",
        "type constructor Maybe expects 1 argument",
    );
    err("- Int Num", "cannot redefine builtin Int");
    err(
        "; Person = Person\n\n- Person Int",
        "duplicate definition Person",
    );
    err("- Pair a a a", "duplicate type variable a");
    err(
        "; Age == Age Num\n\n: bad ( Age -- Num )\n  dup drop\n",
        "type mismatch: expected Num, found Age",
    );
    err(
        "; Pair == Left Int | Right Int",
        "newtype expects one constructor",
    );
    err("; Unitish == Unitish", "newtype expects one field");
    err(
        "; Two == Two one : Int, two : Int",
        "newtype expects one field",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n; Person = Person name : Str, age : Num\n- Human Person\n\n: eqHuman ( Human Human -- Bool )\n  drop drop true\n\n: eqPerson ( Person Person -- Bool )\n  drop drop true\n\n# Eq Human\n  eq = eqHuman\n\n# Eq Person\n  eq = eqPerson\n",
        "incoherent instance Eq Person",
    );
}

#[test]
fn a_foreign_type_is_indexed_by_its_parameter() {
    ok("\
; foreign Hub a

: foreign make ( a. -- (Hub a) )

: pass ( (Hub a) -- (Hub a) )
  hub -> hub

& Tag a
  tag ( a -- Str )

: tagHub ( a. (Hub a) -- Str )
  drop \"hub\"

# Tag (Hub a)
  tag = tagHub
");
    err(
        "; foreign Hub a\n\n: bad ( (Hub a) -- (Hub a) )\n  (Listeners ..) -> Listeners\n",
        "constructor Listeners is not a constructor of Hub",
    );
    err(
        "\
; foreign Hub a

: foreign num ( -- (Hub Num) )
: foreign text ( -- (Hub Str) )

: mix ( -- (Hub Num) )
  text
",
        "type mismatch: expected Num, found Str",
    );
}

#[test]
fn braces_and_plus_are_not_syntax() {
    err(": bad ( -- Str )\n  {}", "unexpected character");
    err(": bad ( Int -- Int )\n  +name", "unexpected character");
    err(
        "; Person = Person name : Str, age : Num\n\n: bad ( Person -- Person )\n  \"Paris\" +city",
        "unexpected character",
    );
}

#[test]
fn imports_publish_synonym_names() {
    let provider = parse(
        "@ Person, Human, older\n\n; Person = Person name : Str, age : Num\n- Human Person\n\n: older ( Human -- Human )\n  37 >>age\n",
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
    check_import("~ \"Data/Person\" older, Human\n\n: use ( Human -- Human )\n  older\n")
        .unwrap();
    check_import(
        "~ \"Data/Person\" : Person\n\n: use ( Person:Human -- Person:Human )\n  Person:older\n",
    )
    .unwrap();
    let missing =
        check_import("~ \"Data/Person\" older\n\n: use ( Human -- Human )\n  older\n")
            .unwrap_err();
    assert_eq!(missing.message, "undefined type Human");
    let hidden =
        check_import("~ \"Data/Person\" older, Human\n\n: use ( Person -- Person )\n  drop\n")
            .unwrap_err();
    assert_eq!(hidden.message, "undefined type Person");
    let sneak = check_import(
        "~ \"Data/Person\" older\n\n- Sneak Person\n\n: use ( Sneak -- Sneak )\n  drop\n",
    )
    .unwrap_err();
    assert_eq!(sneak.message, "undefined type Person");
}

#[test]
fn clauses_match_literals_slots_and_nesting() {
    ok(": toString ( Bool -- Str )\n  true -> \"true\"\n  false -> \"false\"\n");
    ok(": fact ( Int -- Int )\n  0n -> 1n\n  n -> n\n");
    ok(
        "; Maybe a = Nothing | Just a\n\n: mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )\n  (Nothing ..) q -> q drop Nothing\n  (Just x) q -> x q call Just\n\n: divInt ( Int Int -- (Maybe Int) )\n  x 0n -> Nothing\n  x y -> Nothing\n\n: fromMaybe ( a. a (Maybe a) -- a )\n  x (Nothing ..) -> x\n  x (Just y) -> y\n\n: flatten ( a. (Maybe (Maybe a)) -- (Maybe a) )\n  (Nothing ..) -> Nothing\n  (Just (Nothing ..)) -> Nothing\n  (Just (Just x)) -> x Just\n\n: fromJust ( (Maybe Int) -- Int )\n  (Nothing ..) -> 0n\n  (Just ..) ->\n\n: isJust ( a. (Maybe a) -- Bool )\n  (Nothing ..) -> false\n  (Just _) -> true\n",
    );
    ok(": addToAll ( Num (Array Num) -- (Array Num) )\n  n xs ->\n    xs [ n ] drop\n");
    ok(": id ( a. a -- a )\n  n -> n\n");
    ok(": swapped ( a b. a b -- b a )\n  x y -> y x\n");
    ok(": held ( a. a Bool -- a )\n  true ->\n  false ->\n");
    ok(
        "; Pair a b = Pair frs : a, snd : b\n\n: snd ( a b. (Pair a b) -- b )\n  (Pair _ y) -> y\n\n: both ( (Pair Bool Bool) -- Int )\n  (Pair true true) -> 1n\n  (Pair true false) -> 2n\n  (Pair false true) -> 3n\n  (Pair false false) -> 4n\n",
    );
    ok(
        "; Age == Age Num\n\n: years ( Age -- Num )\n  (Age n) -> n\n\n: bare ( Age -- Num )\n  (Age ..) ->\n",
    );
    ok(": bump ( Int -- Int )\n  0n -> 1n\n  n -> [ n ] call\n");
    err(
        ": bad ( Int -- Int )\n  0n -> 1n\n",
        "non-exhaustive match: Int",
    );
    err(
        ": bad ( Bool -- Int )\n  true -> 1n\n",
        "non-exhaustive match: false",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( (Maybe Int) -- Int )\n  (Just x) -> x\n",
        "non-exhaustive match: Nothing",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe (Maybe a)) -- Int )\n  (Nothing ..) -> 0n\n  (Just (Nothing ..)) -> 0n\n",
        "non-exhaustive match: Just Just",
    );
    err(
        ": bad ( Bool -- Bool )\n  true -> true\n  false -> false\n  _ -> true\n",
        "redundant pattern",
    );
    err(
        ": bad ( Int -- Int )\n  0n -> 1n\n  0n -> 2n\n  n -> n\n",
        "redundant pattern",
    );
    err(
        ": bad ( Bool -- Bool )\n  _ -> true\n  true -> false\n",
        "redundant pattern",
    );
    err(
        ": bad ( Bool Bool -- Bool )\n  true -> true\n  false false -> false\n",
        "expected 1 pattern",
    );
    err(
        ": bad ( Bool Bool -- Bool )\n  true false -> true\n  x -> x\n",
        "expected 2 patterns",
    );
    err(": bad ( Int -- Int )\n  x y -> x\n", "stack underflow");
    err(
        ": bad ( Bool -- Bool )\n  0n -> true\n  b -> b\n",
        "type mismatch: expected Int, found Bool",
    );
    err(
        ": bad ( a. a -- a )\n  0n -> 0n\n  x -> x\n",
        "type mismatch: expected Int, found a",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( (Maybe Int) -- Int )\n  (Just) -> 0n\n  (Nothing ..) -> 0n\n",
        "pattern Just needs a field name or ..",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( (Maybe Int) -- Int )\n  (Foo ..) -> 0n\n",
        "constructor Foo is not a constructor of Maybe",
    );
    err(
        ": bad ( Int -- Int )\n  (Foo ..) -> 0n\n  n -> n\n",
        "type mismatch: expected a data type, found Int",
    );
    err(
        "; Pair a b = Pair frs : a, snd : b\n\n: bad ( (Pair Int Int) -- Int )\n  (Pair x x) -> x\n",
        "duplicate definition x",
    );
    err(
        "; Age == Age Num\n\n: bad ( Age -- Num )\n  (Age 0) -> 0\n",
        "non-exhaustive match: Age Num",
    );
}

#[test]
fn a_branching_recursive_type_is_shared() {
    ok(
        "; Tree = Branch (Array Tree) | Left Tree | Right Tree | Leaf Str\n\n: label ( Tree -- Str )\n  (Branch _) -> \"\"\n  (Left (Leaf text)) -> text\n  (Left _) -> \"\"\n  (Right _) -> \"\"\n  (Leaf _) -> \"\"\n",
    );
    err(
        "; Tree = Branch (Array Tree) | Left Tree | Right Tree | Leaf Str\n\n: label ( Tree -- Str )\n  (Leaf text) -> text\n",
        "non-exhaustive match: Branch Array, Left Branch Array, Left Left Branch Array, Left Left Left Branch Array, Left Left Left Left Branch Array, Left Left Left Left Left Branch Array, Left Left Left Left Left Left Branch Array, Left Left Left Left Left Left Left Branch Array",
    );
}

#[test]
fn a_deep_constructor_is_covered() {
    let mut ty = "Int".to_string();
    let mut pat = "n".to_string();
    for _ in 0..17 {
        ty = format!("(Box {ty})");
        pat = format!("(Mk {pat})");
    }
    ok(&format!(
        "; Box a = Mk a\n\n: unwrap ( {ty} -- Int )\n  {pat} -> n\n"
    ));
    let mut deep_ty = "Int".to_string();
    let mut deep_pat = "n".to_string();
    for _ in 0..18 {
        deep_ty = format!("(Box {deep_ty})");
        deep_pat = format!("(Mk {deep_pat})");
    }
    err(
        &format!("; Box a = Mk a\n\n: unwrap ( {deep_ty} -- Int )\n  {deep_pat} -> n\n"),
        "redundant pattern",
    );
    ok("; Rec = More Rec | Stop\n\n: kind ( Rec -- Int )\n  (Stop ..) -> 0n\n  (More _) -> 0n\n");
    let mut chain = String::from("(Stop ..) -> 0n\n");
    let mut nested = "(Stop ..)".to_string();
    for _ in 0..16 {
        nested = format!("(More {nested})");
        chain.push_str(&format!("  {nested} -> 0n\n"));
    }
    let mut missing = "More".to_string();
    for _ in 1..17 {
        missing = format!("More {missing}");
    }
    err(
        &format!("; Rec = More Rec | Stop\n\n: kind ( Rec -- Int )\n  {chain}"),
        &format!("non-exhaustive match: {missing}"),
    );
}

#[test]
fn array_patterns_match_a_fixed_length() {
    ok(
        ": foreign imul ( Int Int -- Int )\n\n: isEmpty ( (Array a) -- Bool )\n  <> -> true\n  _ -> drop false\n\n: takeFive ( (Array Int) -- Int )\n  < 0n 1n a b _ > -> a b imul\n  _ -> drop 0n\n\n: flags ( (Array Bool) -- Bool )\n  < true > -> true\n  < false > -> false\n  _ -> drop false\n\n; Maybe a = Nothing | Just a\n\n: onlyJust ( (Array (Maybe Int)) -- Int )\n  < (Just x) > -> x\n  _ -> drop 0n\n\n: nested ( (Array (Array Num)) -- Num )\n  < < a > > -> a\n  _ -> drop 0\n\n- Ages (Array Int)\n\n: oneAge ( Ages -- Int )\n  < 1n > -> 1n\n  _ -> drop 0n\n\n: pair ( (Array Int) Bool -- Bool )\n  < 0n > true -> true\n  < 0n > false -> false\n  _ _ -> drop drop false\n",
    );
    err(
        ": bad ( (Array Int) -- Int )\n  <> -> 0n\n",
        "non-exhaustive match: Array",
    );
    err(
        ": bad ( (Array Int) -- Int )\n  < 0n > -> 0n\n  < 0n > -> 1n\n  _ -> drop 0n\n",
        "redundant pattern",
    );
    err(
        ": bad ( (Array Int) -- Int )\n  < a > -> a\n  < 0n > -> 0n\n  _ -> drop 0n\n",
        "redundant pattern",
    );
    err(
        ": bad ( (Array Bool) -- Bool )\n  < true > -> true\n  < false > -> false\n  < b > -> b\n",
        "redundant pattern",
    );
    err(
        ": bad ( (Array Int) Bool -- Bool )\n  < a > _ -> true\n  < 0n > true -> false\n",
        "redundant pattern",
    );
    ok(": wider ( (Array Int) -- Int )\n  < 0n > -> 0n\n  < a > -> a\n  _ -> drop 0n\n");
    err(
        ": bad ( (Array Int) -- Int )\n  < 0 > -> 0n\n  _ -> drop 0n\n",
        "type mismatch: expected Num, found Int",
    );
    err(
        ": bad ( Int -- Int )\n  <> -> 0n\n  n -> n\n",
        "type mismatch: expected (Array _), found Int",
    );
    err(
        ": bad ( (Array Int) -- Int )\n  < a a > -> a\n  _ -> drop 0n\n",
        "duplicate definition a",
    );
}

#[test]
fn one_head_can_implement_several_classes() {
    ok(
        "; Box a = Mk a\n\n& Comparable a\n  eq ( a a -- Bool )\n\n& Sortable a\n  compare ( a a -- Bool )\n\n: eqBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n: cmpBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n# Comparable, Sortable (Box a)\n  eq = eqBox\n  compare = cmpBox\n\n: useEq ( (Box Int) (Box Int) -- Bool )\n  eq\n\n: useCmp ( (Box Int) (Box Int) -- Bool )\n  compare\n",
    );
    err(
        "; Box a = Mk a\n\n& Comparable a\n  eq ( a a -- Bool )\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: eqBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n: mapBox ( (Box a) (a -- b) -- (Box b) )\n  drop Mk\n\n# Comparable, Mappable (Box a)\n  eq = eqBox\n  map = mapBox\n",
        "kind mismatch: expected Type -> Type, found Type",
    );
}

#[test]
fn an_instance_word_must_cover_the_method() {
    err(
        "; Pair a b = Pair frs : a, snd : b\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: mapLeft ( (Pair a b) (a -- c) -- (Pair c b) )\n  (Pair x y) f ->\n    x f call y Pair\n\n# Mappable (Pair a)\n  map = mapLeft\n",
        "Mappable (Pair a) method map: type mismatch: expected _, found a",
    );
    ok(
        "; Pair a b = Pair frs : a, snd : b\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: mapRight ( (Pair a b) (b -- c) -- (Pair a c) )\n  (Pair x y) f ->\n    x y f call Pair\n\n# Mappable (Pair a)\n  map = mapRight\n\n: use ( (Pair Int Str) (Str -- Bool) -- (Pair Int Bool) )\n  map\n",
    );
    err(
        "; Maybe a = Nothing | Just a\n\n& Comparable a\n  eq ( a a -- Bool )\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: mapCmp ( Comparable b => (Maybe a) (a -- b) -- (Maybe b) )\n  drop drop Nothing\n\n# Mappable Maybe\n  map = mapCmp\n",
        "Mappable Maybe method map: ambiguous constraint Comparable b",
    );
}

#[test]
fn a_superclass_constraint_brings_the_method() {
    ok(
        "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n& Ord a => Sort a\n  sort ( a -- a )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n: cmpInt ( Int Int -- Bool )\n  drop drop true\n\n: sortInt ( Int -- Int )\n  dup drop\n\n# Eq Int\n  eq = eqInt\n\n# Ord Int\n  compare = cmpInt\n\n# Sort Int\n  sort = sortInt\n\n: both ( Sort a => a a -- Bool )\n  eq\n\n: use ( Int Int -- Bool )\n  both\n\n: exact ( Eq a, Ord a => a a -- Bool )\n  eq\n",
    );
    ok(
        "& Eq a\n  eq ( a a -- Bool )\n\n& Show a\n  show ( a -- Str )\n\n& Eq a, Show a => Both a\n  id ( a -- a )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n: showInt ( Int -- Str )\n  drop \"n\"\n\n: idInt ( Int -- Int )\n  dup drop\n\n# Eq Int\n  eq = eqInt\n\n# Show Int\n  show = showInt\n\n# Both Int\n  id = idInt\n\n: both ( Both a => a a -- Bool )\n  eq\n\n: shown ( Both a => a -- Str )\n  show\n",
    );
    ok(
        "; Box a = Mk a\n\n& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n: eqBox ( Eq a => (Box a) (Box a) -- Bool )\n  drop drop true\n\n: cmpBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n\n# Eq (Box a)\n  eq = eqBox\n\n# Ord (Box a)\n  compare = cmpBox\n\n: both ( Ord (Box a) => (Box a) (Box a) -- Bool )\n  eq\n\n: use ( (Box Int) (Box Int) -- Bool )\n  both\n",
    );
    ok(
        "& Liftable m\n  pure ( a -- (m a) )\n\n& Chainable m\n  bind ( (m a) (a -- (m b)) -- (m b) )\n\n: step ( Liftable m, Chainable m => a (a -- (m b)) -- (m b) )\n  swap pure swap bind\n\n: step2 ( Liftable m => Chainable m => a (a -- (m b)) -- (m b) )\n  swap pure swap bind\n",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n: cmpInt ( Int Int -- Bool )\n  drop drop true\n\n# Ord Int\n  compare = cmpInt\n",
        "Ord Int has no instance for Eq Int",
    );
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n: cmp ( a a -- Bool )\n  drop drop true\n\n# Ord a\n  compare = cmp\n",
        "Ord a has no instance for Eq a",
    );
    ok("\
& Mappable f
  map ( (f a) (a -- b) -- (f b) )

& Mappable f => Sequenceable f

; Box a = Mk a

: mapBox ( (Box a) (a -- b) -- (Box b) )
  (Mk x) f ->
    x f call Mk

# Mappable Box
  map = mapBox

# Sequenceable Box

: use ( Sequenceable f => (f Int) (Int -- Bool) -- (f Bool) )
  map
");
    ok("\
& Eq a
  eq ( a a -- Bool )

& Eq a => Law a

: eqInt ( Int Int -- Bool )
  drop drop true

# Eq Int
  eq = eqInt

# Law Int

: use ( Law a => a a -- Bool )
  eq
");
    err(
        "\
& Wrappable f
  wrap ( a -- (f a) )

; Box a = Mk a

: wrapBox ( a -- (Box a) )
  Mk

# Wrappable Box
  wrap = wrapBox

& Walk t
  step ( f a. Wrappable f => (t a) -- (f (t a)) )

: stepBox ( f a. (Box a) -- (f (Box a)) )
  drop Mk

# Walk Box
  step = stepBox
",
        "Walk Box method step: type mismatch: expected Wrappable f, found no constraint",
    );
    err(
        "\
& Eq a => Eq a
  eq ( a a -- Bool )
",
        "cyclic superclass: Eq",
    );
    err(
        "\
& Missing a => Ord a
  compare ( a a -- Bool )
",
        "undefined class Missing",
    );
    err(
        "\
& Eq a
  eq ( a a -- Bool )

& Eq b => Ord a
  compare ( a a -- Bool )
",
        "type variable b is not quantified",
    );
    err(
        "\
& Mappable f
  map ( (f a) (a -- b) -- (f b) )

& Mappable f => Bad f
  id ( f -- f )
",
        "kind mismatch: expected Type -> Type, found Type",
    );
    err(
        "\
& Eq a
  eq ( a a -- Bool )

& Eq a, Eq a => Ord a
  compare ( a a -- Bool )
",
        "duplicate definition Eq",
    );
    ok("\
& Mappable f
  map ( (f a) (a -- b) -- (f b) )

& Mappable f => Left f

& Mappable f => Right f

& Left f, Right f => Both f

; Box a = Mk a

: mapBox ( (Box a) (a -- b) -- (Box b) )
  (Mk x) f ->
    x f call Mk

# Mappable Box
  map = mapBox

# Left Box

# Right Box

# Both Box

: use ( Both f => (f Int) (Int -- Bool) -- (f Bool) )
  map
");
    err(
        "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n& Eq a => Show a\n  show ( a -- Str )\n\n: bad ( Ord a, Show a => a a -- Bool )\n  eq\n",
        "incoherent instance",
    );
}

#[test]
fn a_place_reads_writes_and_binds() {
    ok("\
= base Num
  10

: seed ( -- Num )
  base

= scale Num
  seed

: read ( -- Num )
  base

: write ( Num -- )
  =base

: around ( Num -- Num )
  [ base ] =>base

: poke ( Num -- Num )
  [ 4 =base ] =>base
  base

: nest ( -- Num )
  20 [ 3 [ base ] =>scale ] =>base
");
    err("= base Num\n  base\n", "place base is not ready");
    err(
        "= early Num\n  read\n\n: read ( -- Num )\n  early\n",
        "place early is not ready",
    );
    err(
        ": read ( -- Num )\n  later\n\n= early Num\n  read\n\n= later Num\n  1\n",
        "place later is not ready",
    );
    err(
        ": mid ( -- Num )\n  read\n\n: read ( -- Num )\n  early\n\n= early Num\n  mid\n",
        "place early is not ready",
    );
    ok("\
= base Num
  1

: read ( -- Num )
  base

= early Num
  read
");
    err("= base Num\n  [ base ] call\n", "place base is not ready");
    err("= base Num\n  1 =base\n", "place base is not ready");
    err(
        "= base Num\n  scale\n\n= scale Num\n  1\n",
        "place scale is not ready",
    );
    err(": w ( Num -- )\n  =missing\n", "no place missing");
    err(
        ": w ( Num ( -- Num ) -- Num )\n  =>missing\n",
        "no place missing",
    );
    err("= base a\n  0\n", "type variable a is not quantified");
}

#[test]
fn an_imported_place_opens_its_writer_and_binder() {
    let provider = parse("@ base\n\n= base Num\n  10\n", ParseMode::Source).unwrap();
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
    check_import("~ \"Lib\" base\n\n: use ( Num -- Num )\n  dup =base [ base ] =>base\n")
        .unwrap();
    check_import(
        "~ \"Lib\" base : floor\n\n: use ( Num -- Num )\n  dup =floor [ floor ] =>floor\n",
    )
    .unwrap();
    check_import(
        "~ \"Lib\" : Box\n\n: use ( Num -- Num )\n  dup =Box:base [ Box:base ] =>Box:base\n",
    )
    .unwrap();
    let missing = check_import("~ \"Lib\"\n\n: use ( Num -- )\n  =base\n").unwrap_err();
    assert_eq!(missing.message, "no place base");
}

#[test]
fn quotation_arithmetic_follows_signatures() {
    // Row-polymorphic quotations survive dup / keep / dip / cons at multiple depths.
    ok(": dupKeep ( a (a -- Bool) -- a (a -- Bool) Bool a )\n  dup2 keep");
    ok(": dupCons ( Num -- ( -- Num ) ( -- Num Num ) )\n  [ 1 ] dup rot swap cons");
    ok(": dupConsCall ( a (a -- Bool) -- ( -- Bool ) Bool )\n  cons dup call");
    ok(": dupConsTwice ( a (a -- Bool) -- Bool Bool )\n  cons dup call swap call");
    ok(": nestedCall ( a b. a (a -- b) -- b )\n  [ [ call ] call ] call");
    ok(": compose ( a b c. (a -- b) (b -- c) -- (a -- c) )\n  f g -> [ f call g call ]");
    ok(": composeCons ( a b c. (a -- b) (b -- c) -- (a -- c) )\n  [ [ call ] dip call ] cons cons");
    ok(": higher ( a b. ((a -- b) -- b) (a -- b) -- b )\n  swap call\n\n: foreign nadd ( Num Num -- Num )\n: useHigher ( -- Num )\n  [ 1 swap call ] [ 2 nadd ] higher");

    // Framing: a narrower polymorphic quotation satisfies a wider frame, never the reverse.
    ok(": dropAsNip ( -- (Num Num -- Num) )\n  [ drop ]");
    ok(": liftParam ( (Num -- ) -- (Num Num -- Num) )\n  dup drop");
    ok(": liftBoth ( -- (Num -- ) (Num Num -- Num) )\n  [ drop ] dup");
    ok(": liftQuote ( Num -- (Num -- Num Num) )\n  quote");
    ok(": closedFromPoly ( (Num -- Num) -- ( . Num -- . Num ) )\n  dup drop");
    err(": bad ( -- (Num -- ) )\n  [ nip ]", "stack underflow");
    err(
        ": bad ( (Num Num -- Num) -- (Num -- ) )\n  dup drop",
        "stack underflow",
    );
    err(
        ": foreign takesDrop ( (Num -- ) -- Unit )\n: bad ( -- Unit )\n  [ nip ] takesDrop",
        "stack underflow",
    );
    err(
        ": bad ( ( . Num -- . Num ) -- (Num -- Num) )\n  dup drop",
        "type mismatch: expected ., found .._",
    );

    // Symmetric join in `if` and arrays, without mutating a retained `dup` copy.
    ok(": join1 ( Bool -- (Num Num -- Num) )\n  [ [ drop ] ] [ [ nip ] ] if");
    ok(": join2 ( Bool -- (Num Num -- Num) )\n  [ [ nip ] ] [ [ drop ] ] if");
    err(
        ": badJoin ( Bool -- (Num -- ) )\n  [ [ nip ] ] [ [ drop ] ] if",
        "stack underflow",
    );
    ok(": keepDup ( Bool -- (Num -- ) (Num Num -- Num) )\n  [ drop ] dup rot [ drop [ nip ] ] [ ] if");
    ok(": arr1 ( -- (Array (Num Num -- Num)) )\n  < [ drop ] [ nip ] >");
    ok(": arr2 ( -- (Array (Num Num -- Num)) )\n  < [ nip ] [ drop ] >");

    // Deferred field access inside quotations (chained, returned, mapped, updated).
    ok("; Person = Person name : Str, age : Num\n; Box = Box inner : Person, tag : Num\n: foreign amap ( (Array a) (a -- b) -- (Array b) )\n: foreign nadd ( Num Num -- Num )\n: chain ( Box -- Str )\n  [ inner>> name>> ] call\n: getter ( -- (Person -- Str) )\n  [ name>> ]\n: names ( (Array Person) -- (Array Str) )\n  [ name>> ] amap\n: bump ( Person -- Person )\n  [ dup age>> 1 nadd >>age ] call");

    // Uninstantiated `[ call ]` still fails arity check.
    err(
        ": bad ( ..s -- ..s )\n  [ call ] drop",
        "quotation arity is not known",
    );
    err(
        ": bad ( ..s (..s -- ..t) -- ..t )\n  call",
        "quotation arity is not known",
    );

    // Two branches calling HOFs that require row-polymorphic quotations do not leak skolems.
    ok("\
: foreign runA ( (Array a) (a -- b) Num Num -- (Array b) )
: foreign runB ( (Array a) (a -- b) Num -- (Array b) )
: chooseRun ( (Array a) (a -- b) Num Bool -- (Array b) )
  [ 0 swap runA ] [ runB ] if
: arrayRun ( -- (Array ((Array Num) (Num -- Num) Num -- (Array Num))) )
  < [ 0 swap runA ] [ runB ] >
");

    // Self-referential and higher-rank quotations defer until their consumer shapes the stack.
    ok("\
: loop ( a (a -- Bool) (a -- a) -- a )
  [ dup2 call ] dip swap
  [ swapd [ call ] keep swapd loop ]
  [ drop2 ] if

: dupCallFn ( -- (( -- Bool ) -- ( -- Bool ) Bool) )
  [ dup call ]

: nestedDefer ( -- Bool )
  [ true ] 1 [ [ dup call ] dip ] call drop nip
");
    err(": badSelf ( -- )\n  [ dup call ] drop", "occurs check failed");
    err(
        ": badNestedSelf ( -- )\n  [ [ dup call ] dip ] drop",
        "occurs check failed",
    );
    err(
        ": badSelfReturn ( -- (( -- Bool ) -- Bool) )\n  [ dup call ]",
        "occurs check failed",
    );
}

#[test]
fn constructor_unpack_and_instance_context() {
    // Full Sum newtype monoid with `# Number a => Semigroup, Monoid (Sum a)` and `Sum>>`.
    ok("\
: foreign nadd ( Num Num -- Num )
: foreign iadd ( Int Int -- Int )

& Number a
  add ( a a -- a )
  zero ( -- a )

: zeroNum ( -- Num )
  0
: zeroInt ( -- Int )
  0n

# Number Num
  add = nadd
  zero = zeroNum

# Number Int
  add = iadd
  zero = zeroInt

& Semigroup a
  concat ( a a -- a )

& Semigroup a => Monoid a
  empty ( -- a )

; Sum a == Sum a

: concatSum ( Number a => (Sum a) (Sum a) -- (Sum a) )
  [ Sum>> ] dip Sum>> add Sum

: emptySum ( Number a => -- (Sum a) )
  zero Sum

# Number a => Semigroup, Monoid (Sum a)
  concat = concatSum
  empty = emptySum

: sumPair ( Number a => a a -- a )
  [ Sum ] dip Sum concat Sum>>

: sumZeroNum ( -- Num )
  empty Sum>>

: sumZeroInt ( -- Int )
  empty Sum>>
");

    // Product unpacking: 2 fields, 1 field regular data, 0 fields.
    ok("\
; Pair a b = Pair fst : a, snd : b
; Box a = Box a
; Token = Token

: swapPair ( (Pair a b) -- (Pair b a) )
  Pair>> swap Pair

: unbox ( (Box a) -- a )
  Box>>

: dropToken ( Token -- )
  Token>>
");

    // Multi-constructor unpack is rejected unless narrowed by a clause arm.
    err(
        "; Maybe a = Nothing | Just a\n\n: bad ( (Maybe Num) -- Num )\n  Just>>\n",
        "Just is one of several constructors",
    );
    ok("\
; Maybe a = Nothing | Just a

: orZero ( (Maybe Num) -- Num )
  Nothing -> drop 0
  Just -> Just>>
");

    // Instance header context restricts even marker classes with no methods.
    ok("\
& Number a
  zero ( -- a )
: zeroNum ( -- Num )
  0
# Number Num
  zero = zeroNum

& Numeric a
; Sum a == Sum a
# Number a => Numeric (Sum a)

: requireNumeric ( Numeric a => a -- a )
  dup drop

: okNum ( Num -- (Sum Num) )
  Sum requireNumeric
");
    err(
        "\
& Number a
  zero ( -- a )
: zeroNum ( -- Num )
  0
# Number Num
  zero = zeroNum

& Numeric a
; Sum a == Sum a
# Number a => Numeric (Sum a)

: requireNumeric ( Numeric a => a -- a )
  dup drop

: badStr ( Str -- (Sum Str) )
  Sum requireNumeric
",
        "no instance for Numeric (Sum Str)",
    );

    // Instance header context must entail every method's own constraints.
    err(
        "\
& Number a
  add ( a a -- a )
& Show a
  show ( a -- Str )
& Semigroup a
  concat ( a a -- a )
; Sum a == Sum a
: concatSum ( Number a => (Sum a) (Sum a) -- (Sum a) )
  [ Sum>> ] dip Sum>> add Sum
# Show a => Semigroup (Sum a)
  concat = concatSum
",
        "Semigroup (Sum a) method concat: no instance for Number a",
    );

    // `# Semigroup a => Monoid (Maybe a)` works even though `emptyMaybe` has no `Semigroup a` constraint itself.
    ok("\
: foreign sconcat ( Str Str -- Str )
& Semigroup a
  concat ( a a -- a )
& Semigroup a => Monoid a
  empty ( -- a )
# Semigroup Str
  concat = sconcat

; Maybe a = Nothing | Just a
: concatMaybe ( Semigroup a => (Maybe a) (Maybe a) -- (Maybe a) )
  (Nothing ..) b -> b
  a (Nothing ..) -> a
  (Just x) (Just y) -> x y concat Just
: emptyMaybe ( -- (Maybe a) )
  Nothing

# Semigroup a => Semigroup, Monoid (Maybe a)
  concat = concatMaybe
  empty = emptyMaybe

: okStr ( -- (Maybe Str) )
  empty
");
    err(
        "\
: foreign sconcat ( Str Str -- Str )
& Semigroup a
  concat ( a a -- a )
& Semigroup a => Monoid a
  empty ( -- a )
# Semigroup Str
  concat = sconcat

; Maybe a = Nothing | Just a
: concatMaybe ( Semigroup a => (Maybe a) (Maybe a) -- (Maybe a) )
  (Nothing ..) b -> b
  a (Nothing ..) -> a
  (Just x) (Just y) -> x y concat Just
: emptyMaybe ( -- (Maybe a) )
  Nothing

# Semigroup a => Semigroup, Monoid (Maybe a)
  concat = concatMaybe
  empty = emptyMaybe

: badNum ( -- (Maybe Num) )
  empty
",
        "no instance for Monoid (Maybe Num)",
    );
}

#[test]
fn newtype_instance_forwarding_checks_and_rejects_bad_heads() {
    // Monomorphic, polymorphic, superclass entailment, chained newtypes, higher-kinded, and multi-param.
    ok("\
: foreign neq ( Num Num -- Bool )
: foreign ncmp ( Num Num -- Num )
: foreign amap ( (Array a) (a -- b) -- (Array b) )

& Eq a
  eq ( a a -- Bool )

& Eq a => Ord a
  compare ( a a -- Num )

# Eq Num
  eq = neq

# Ord Num
  compare = ncmp

; Age == Age Num
# Eq, Ord Age ==

; Inner == Inner Age
# Eq Inner ==

; Sum a == Sum a
# Eq a => Eq (Sum a) ==
# Ord a => Ord (Sum a) ==

; OrdOnly a == OrdOnly a
# Ord a => Eq, Ord (OrdOnly a) ==

& Functor f
  map ( (f a) (a -- b) -- (f b) )

# Functor Array
  map = amap

; Stack a == Stack (Array a)
# Functor Stack ==

; Either a b = Left a | Right b
: mapEither ( (Either e a) (a -- b) -- (Either e b) )
  (Left e) _ -> drop e Left
  (Right x) f -> x f call Right
# Functor (Either e)
  map = mapEither

; FMap k v == FMap (Either k v)
# Functor (FMap k) ==

& Tagged t a
  tagOf ( t a -- t )
: tagNum ( t Num -- t )
  drop
# Tagged t Num
  tagOf = tagNum

; Label == Label Str
; Id == Id Num
# Tagged Label Id ==

: useAge ( Age Age -- Bool Num )
  dup2 eq [ compare ] dip swap

: useInner ( Inner Inner -- Bool )
  eq

: useSum ( Ord a => (Sum a) (Sum a) -- Bool Num )
  dup2 eq [ compare ] dip swap

: useOrdOnly ( (OrdOnly Num) (OrdOnly Num) -- Bool )
  eq

: useStack ( (Stack Num) -- (Stack Num) )
  [ dup drop ] map

: useFMap ( (FMap Str Num) -- (FMap Str Num) )
  [ dup drop ] map

: useTagged ( Label Id -- Label )
  tagOf
");

    // Non-newtype data type is rejected.
    err(
        "\
& Eq a
  eq ( a a -- Bool )
; Box a = Box a
# Eq a => Eq (Box a) ==
",
        "cannot forward Eq (Box a) through a newtype",
    );

    // Higher-kinded forwarding requires eta-reducible inner type constructor.
    err(
        "\
& Functor f
  map ( (f a) (a -- b) -- (f b) )
; Sum a == Sum a
# Functor Sum ==
",
        "cannot forward Functor Sum through a newtype",
    );
    err(
        "\
& Functor f
  map ( (f a) (a -- b) -- (f b) )
; Pair a b = Pair fst : a, snd : b
; Diag a == Diag (Pair a a)
# Functor Diag ==
",
        "cannot forward Functor Diag through a newtype",
    );

    // Explicit context is required for polymorphic newtypes.
    err(
        "\
& Eq a
  eq ( a a -- Bool )
; Sum a == Sum a
# Eq (Sum a) ==
",
        "Eq (Sum a) has no instance for Eq a",
    );

    // Underlying monomorphic instance must exist.
    err(
        "\
& Eq a
  eq ( a a -- Bool )
; Age == Age Num
# Eq Age ==
",
        "Eq Age has no instance for Eq Num",
    );

    // Superclass instance for the newtype itself is still required.
    err(
        "\
: foreign neq ( Num Num -- Bool )
: foreign ncmp ( Num Num -- Num )
& Eq a
  eq ( a a -- Bool )
& Eq a => Ord a
  compare ( a a -- Num )
# Eq Num
  eq = neq
# Ord Num
  compare = ncmp
; Age == Age Num
# Ord Age ==
",
        "Ord Age has no instance for Eq Age",
    );

    // Exported newtype instance requires the newtype constructor to be exported on `@`.
    err(
        "\
@ Eq, UserId
: foreign seq ( Str Str -- Bool )
& Eq a
  eq ( a a -- Bool )
# Eq Str
  eq = seq
; UserId == MkUserId Str
# Eq UserId ==
",
        "newtype instance Eq UserId needs constructor MkUserId",
    );

    // Private newtype (not on `@`) may still forward privately.
    ok("\
@
: foreign seq ( Str Str -- Bool )
& Eq a
  eq ( a a -- Bool )
# Eq Str
  eq = seq
; UserId == MkUserId Str
# Eq UserId ==
: same ( UserId UserId -- Bool )
  eq
");
}
