use std::fs;
use std::process::Command;

use super::{javascript, to_anf};
use crate::parser::parse;
use crate::paths::ParseMode;

fn module(body: &str) -> crate::ast::Module {
    parse(body, ParseMode::Source).unwrap_or_else(|error| panic!("{}\n{body}", error.message))
}

fn anf(body: &str) -> String {
    let module = module(body);
    to_anf(&module)
        .unwrap_or_else(|error| panic!("{}\n{body}", error.message))
        .to_string()
}

fn js(body: &str) -> String {
    let module = module(body);
    javascript(&module).unwrap_or_else(|error| panic!("{}\n{body}", error.message))
}

/// JavaScript for the foreign words in `SERVICE_CHECKS`.
const CHECK_JS: &str = r#"
function isNum(v) { return typeof v === "number" }
function isInt(v) { return typeof v === "bigint" }
function isStr(v) { return typeof v === "string" }
function isBool(v) { return typeof v === "boolean" }
function isUnit(v) { return v === undefined }
function isArray(v) { return Array.isArray(v) }
function everyArray(xs, pred) {
  for (let i = 0; i < xs.length; i += 1) {
    if (!pred(xs[i])) return false
  }
  return true
}
"#;

fn checks(body: &str) -> String {
    format!("{}{body}", super::super::SERVICE_CHECKS)
}

fn js_err(body: &str) -> String {
    let module = module(body);
    javascript(&module).expect_err(body).message
}

fn next_js_test() -> u64 {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

fn run(body: &str, footer: &str) {
    let code = js(body);
    let dir = std::env::temp_dir().join(format!("plylang-js-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("mod-{}.mjs", next_js_test()));
    fs::write(&path, format!("{code}\n{footer}")).unwrap();
    let output = Command::new("node").arg(&path).output().unwrap();
    assert!(
        output.status.success(),
        "js:\n{code}\nstderr:\n{}\nstdout:\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
}

#[test]
fn double_reuses_one_value() {
    assert_eq!(
        anf(".def double ( Int -- Int ) dup drop ;"),
        "def double(v0) {\n  return v0\n}"
    );
    assert_eq!(
        js(".def double ( Int -- Int ) dup drop ;"),
        "export function double(v0) {\n  return v0;\n}\n"
    );
}

/// `docs/Algebra.md`. A shuffle reuses the operands already on the stack, so
/// an inverse pair disappears. A quotation written at its use is inlined.
/// The assertion renumbers locals, so a quotation that was inlined matches
/// the same body written on its own.
#[test]
fn stack_algebra_cancels() {
    fn renumber(code: &str) -> String {
        let mut map = std::collections::HashMap::<String, usize>::new();
        let mut next = 0usize;
        let chars: Vec<char> = code.chars().collect();
        let mut out = String::with_capacity(code.len());
        let mut index = 0;
        while index < chars.len() {
            let boundary = index == 0 || !chars[index - 1].is_ascii_alphanumeric();
            if boundary && chars[index] == 'v' {
                let mut end = index + 1;
                if end < chars.len() && chars[end].is_ascii_digit() {
                    while end < chars.len() && chars[end].is_ascii_digit() {
                        end += 1;
                    }
                    let name: String = chars[index..end].iter().collect();
                    let id = *map.entry(name).or_insert_with(|| {
                        let id = next;
                        next += 1;
                        id
                    });
                    out.push_str(&format!("v{id}"));
                    index = end;
                    continue;
                }
            }
            out.push(chars[index]);
            index += 1;
        }
        out
    }

    fn canonical(body: &str) -> String {
        renumber(&js(body))
    }

    let same = |left: &str, right: &str| {
        assert_eq!(canonical(left), canonical(right), "\n{left}\n---\n{right}");
    };

    let identity = |scheme: &str, body: &str, signature: &str, returned: &str| {
        let source = format!(".def restored {scheme} {body} ;");
        let code = canonical(&source);
        assert_eq!(
            code,
            format!("export function restored{signature} {{\n{returned}}}\n"),
            "{body}\n{code}"
        );
        assert!(!code.contains("=>"), "{body}\n{code}");
    };

    identity(
        "( Int Int -- Int Int )",
        "swap swap",
        "(v0, v1)",
        "  return [v0, v1];\n",
    );
    identity("( Int -- Int )", "dup drop", "(v0)", "  return v0;\n");
    identity("( Int -- Int )", "quote call", "(v0)", "  return v0;\n");
    identity("( Int -- Int )", "[ ] call", "(v0)", "  return v0;\n");
    identity("( Int -- Int )", "[ ] dip", "(v0)", "  return v0;\n");
    identity("( Int -- Int )", "[ drop ] keep", "(v0)", "  return v0;\n");
    identity(
        "( Int -- Int )",
        "dup [ drop ] dip",
        "(v0)",
        "  return v0;\n",
    );
    identity(
        "( Int Int Int -- Int Int Int )",
        "rot unrot",
        "(v0, v1, v2)",
        "  return [v0, v1, v2];\n",
    );
    identity(
        "( Int Int Int -- Int Int Int )",
        "unrot rot",
        "(v0, v1, v2)",
        "  return [v0, v1, v2];\n",
    );
    identity(
        "( Int Int Int -- Int Int Int )",
        "[ swap swap ] dip",
        "(v0, v1, v2)",
        "  return [v0, v1, v2];\n",
    );
    identity(
        "( Int Int -- Int Int )",
        "[ swap swap ] call",
        "(v0, v1)",
        "  return [v0, v1];\n",
    );

    let top = "export function restored(v0, v1) {\n  return v1;\n}\n";
    assert_eq!(canonical(".def restored ( Int Int -- Int ) nip ;"), top);
    assert_eq!(
        canonical(".def restored ( Int Int -- Int ) swap drop ;"),
        top
    );
    assert_eq!(
        canonical(".def restored ( Int Int -- Int ) [ drop ] dip ;"),
        top
    );

    let copied = "export function restored(v0, v1) {\n  return [v0, v1, v0];\n}\n";
    assert_eq!(
        canonical(".def restored ( Int Int -- Int Int Int ) over ;"),
        copied
    );
    assert_eq!(
        canonical(".def restored ( Int Int -- Int Int Int ) dupd swap ;"),
        copied
    );

    let tucked = "export function restored(v0, v1) {\n  return [v1, v0, v1];\n}\n";
    assert_eq!(
        canonical(".def restored ( Int Int -- Int Int Int ) tuck ;"),
        tucked
    );
    assert_eq!(
        canonical(".def restored ( Int Int -- Int Int Int ) swap over ;"),
        tucked
    );

    let gone = "export function restored(v0, v1) {\n}\n";
    assert_eq!(
        canonical(".def restored ( Int Int -- ) drop drop ;"),
        gone
    );
    assert_eq!(canonical(".def restored ( Int Int -- ) drop2 ;"), gone);

    let foreign = ".foreign iadd ( Int Int -- Int ) ;\n";
    same(
        &format!("{foreign}.def restored ( Int Int -- Int ) iadd ;"),
        &format!("{foreign}.def restored ( Int Int -- Int ) [ iadd ] call ;"),
    );
    let added = canonical(&format!("{foreign}.def restored ( Int Int -- Int ) iadd ;"));
    assert_eq!(
        added,
        "export function restored(v0, v1) {\n  return iadd(v0, v1);\n}\n"
    );

    same(
        ".def restored ( -- Int ) 5n ;",
        ".def restored ( -- Int ) 5n quote call ;",
    );

    let next = ".foreign next ( -- Int ) ;\n";
    let once = format!("{next}.def restored ( -- Int ) next ;");
    same(
        &once,
        &format!("{next}.def restored ( -- Int ) next dup drop ;"),
    );
    same(
        &once,
        &format!("{next}.def restored ( -- Int ) next quote call ;"),
    );
    same(
        &once,
        &format!("{next}.def restored ( -- Int ) [ next ] call ;"),
    );
    assert_eq!(canonical(&once).matches("next(").count(), 1);

    let ordered = ".foreign left ( -- Int ) ;\n.foreign right ( -- Int ) ;\n";
    same(
        &format!("{ordered}.def restored ( -- Int Int ) left right ;"),
        &format!("{ordered}.def restored ( -- Int Int ) left right swap swap ;"),
    );
    let order = canonical(&format!(
        "{ordered}.def restored ( -- Int Int ) left right ;"
    ));
    assert_eq!(
        order,
        "export function restored() {\n  const v0 = left();\n  const v1 = right();\n  return [v0, v1];\n}\n"
    );

    assert_eq!(
        canonical(".def restored ( -- ( Int Int -- Int Int ) ) [ swap swap ] ;"),
        "export function restored() {\n  return (v0, v1) => [v0, v1];\n}\n"
    );
    assert_eq!(
        canonical(".def restored ( Int Int -- ( -- Int Int ) ) [ swap swap ] cons cons ;"),
        "export function restored(v0, v1) {\n  return () => [v0, v1];\n}\n"
    );

    let defined = canonical(
        ".def exchange ( a b. a b -- b a ) swap ;\n.def restored ( Int Int -- Int Int ) exchange exchange ;",
    );
    assert_eq!(
        defined,
        "export function exchange(v0, v1) {\n  return [v1, v0];\n}\n\nexport function restored(v2, v3) {\n  const [v4, v5] = exchange(v2, v3);\n  const [v6, v7] = exchange(v4, v5);\n  return [v6, v7];\n}\n"
    );

    let dynamic = canonical(".def restored ( a b. a b (a b -- b a) -- b a ) call ;");
    assert_eq!(
        dynamic,
        "export function restored(v0, v1, v2) {\n  const [v3, v4] = v2(v0, v1);\n  return [v3, v4];\n}\n"
    );

    let both = canonical(
        ".foreign twice ( Int -- Int ) ;\n.foreign thrice ( Int -- Int ) ;\n.def restored ( Int -- Int Int ) [ twice ] [ thrice ] bi ;",
    );
    assert_eq!(
        both,
        "export function restored(v0) {\n  const v1 = twice(v0);\n  const v2 = thrice(v0);\n  return [v1, v2];\n}\n"
    );

    let branch = canonical(".def restored ( Int Int Bool -- Int ) [ drop ] [ nip ] if ;");
    assert_eq!(
        branch,
        "export function restored(v0, v1, v2) {\n  if (v2) {\n    return v0;\n  } else {\n    return v1;\n  }\n}\n"
    );
}

#[test]
fn javascript_runs_the_fragment() {
    run(
        r#"
.foreign iadd ( Int Int -- Int ) ;
.foreign isub ( Int Int -- Int ) ;
.foreign imul ( Int Int -- Int ) ;
.foreign ieq ( Int Int -- Bool ) ;
.foreign not ( Bool -- Bool ) ;
.foreign nadd ( Num Num -- Num ) ;

.data Maybe a | Nothing | Just a ;
.data Pair a b .frs a .snd b ;

.def double ( Int -- Int )
  dup iadd
;

.def fromMaybe ( a. a (Maybe a) -- a )
  Nothing -> drop,
  Just -> Just>> nip
;

.def mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )
  Nothing _ -> drop2 Nothing,
  Just _ -> [ Just>> ] dip call Just
;

.def bumpUnder ( (Int) (Int) -- (Int) (Int) )
  [ 1n iadd ] dip
;

.def held ( a. a -- a )
  [ ] dip
;

.def twice ( a. a (a -- a) -- a )
  call
;

.def runDup ( a. a -- a a )
  [ dup ] call
;

.def chosen ( a. a a Bool -- a )
  [ drop ] [ nip ] if
;

.def fact ( Int -- Int )
  dup 0n ieq [ drop 1n ] [ dup 1n isub fact imul ] if
;

.def takeSnd ( (Pair a b) -- b )
  Pair -> Pair>> nip
;

.def pairSnd ( a b. a b -- b )
  Pair takeSnd
;

.def lone ( -- Unit )
  unit
;

.def label ( -- Str )
  "hi"
;

.def flag ( Bool -- Bool )
  not
;

.def sub ( (Int) (Int) -- Int )
  isub
;

.def wrapCall ( a. a -- a )
  quote call
;

.def addn ( (Num) (Num) -- Num )
  nadd
;

.def under ( a b. a b (a -- b) -- b b )
  dip
;

.def choose ( a. a a (Bool) (a a -- a) (a a -- a) -- a )
  if
;

.def fromRight ( a b. b (Either a b) -- b )
  Left -> drop,
  Right -> Right>> nip
;

.data Either a b | Left a | Right b ;
"#,
        r#"
function iadd(a, b) { return a + b; }
function isub(a, b) { return a - b; }
function imul(a, b) { return a * b; }
function ieq(a, b) { return a === b; }
function not(a) { return !a; }
function nadd(a, b) { return a + b; }
const [lo, hi] = bumpUnder(20n, 5n);
const [a, b] = runDup(7n);
const wrapped = pairSnd(1n, 2n);
if (double(21n) !== 42n) throw new Error("double");
if (fromMaybe(1n, Nothing) !== 1n) throw new Error("from nothing");
if (fromMaybe(1n, Just(2n)) !== 2n) throw new Error("from just");
if (mapMaybe(Nothing, double).$$tag !== "Nothing") throw new Error("map nothing");
const mapped = mapMaybe(Just(21n), double);
if (mapped.$$tag !== "Just" || mapped.value !== 42n) throw new Error("map just");
if (lo !== 21n || hi !== 5n) throw new Error("dip " + lo + " " + hi);
if (held(7n) !== 7n) throw new Error("held");
if (twice(21n, double) !== 42n) throw new Error("call");
if (a !== 7n || b !== 7n) throw new Error("runDup");
if (chosen(1n, 2n, true) !== 1n) throw new Error("chosen true");
if (chosen(1n, 2n, false) !== 2n) throw new Error("chosen false");
if (fact(0n) !== 1n) throw new Error("fact0");
if (fact(5n) !== 120n) throw new Error("fact5 " + fact(5n));
if (wrapped !== 2n) throw new Error("pair");
const pair = Pair(1n, 2n);
if (pair.frs !== 1n || pair.snd !== 2n || pair.value0 !== undefined) throw new Error("pair fields");
if (lone() !== undefined) throw new Error("unit");
if (label() !== "hi") throw new Error("string");
if (flag(true) !== false) throw new Error("not");
if (sub(5n, 1n) !== 4n) throw new Error("sub");
if (wrapCall(9n) !== 9n) throw new Error("quote");
if (addn(1.5, 2) !== 3.5) throw new Error("number");
const dipped = under(3n, 1n, (n) => n + n);
if (dipped[0] !== 6n || dipped[1] !== 1n) throw new Error("dynamic dip");
const keepBottom = (x, y) => x;
const keepTop = (x, y) => y;
if (choose(1n, 2n, true, keepBottom, keepTop) !== 1n) throw new Error("dynamic if");
if (choose(1n, 2n, false, keepBottom, keepTop) !== 2n) throw new Error("dynamic if false");
if (fromRight(0n, Left(1n)) !== 0n) throw new Error("left");
if (fromRight(0n, Right(2n)) !== 2n) throw new Error("right");
console.log("ok");
"#,
    );
}

#[test]
fn javascript_runs_stack_words() {
    let source = r#"
.foreign iadd ( Int Int -- Int ) ;
.foreign imul ( Int Int -- Int ) ;
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;

.def rotated ( Int Int Int -- Int Int Int ) rot ;
.def unrotated ( Int Int Int -- Int Int Int ) unrot ;
.def doubled ( Int Int -- Int Int Int Int ) dup2 ;
.def tucked ( Int Int -- Int Int Int ) tuck ;
.def dipped ( Int Int Int -- Int Int Int ) [ 1n iadd ] dip2 ;
.def kept ( Int -- Int Int ) [ 1n iadd ] keep ;
.def both ( Num -- Num Num ) [ 2 nmul ] [ 3 nadd ] bi ;
.def each ( Num Num -- Num Num ) [ 1 nadd ] bia ;
.def spread ( Int Int -- Int Int ) [ 1n iadd ] [ 2n imul ] bis ;
.def three ( Int -- Int Int Int ) [ 1n iadd ] [ 2n imul ] [ 3n iadd ] tri ;
.def applyBi ( Num (Num -- Num) (Num -- Num) -- Num Num ) bi ;
.def hold ( Int (Int -- Int) -- Int Int ) keep ;
.def added ( Num -- Num ) [ 1 nadd ] cons call ;
.def pushed ( Num -- Num Num ) [ 1 ] cons call ;
.def summed ( Num Num -- Num ) [ nadd ] cons call ;
.def wrapped ( Num -- Num ) [ ] cons call ;
.def closed ( Num (Num -- Num) -- ( -- Num ) ) cons ;
.def closed2 ( Num (Num Num -- Num) -- ( Num -- Num ) ) cons ;
.def applied ( Num (Num -- Num) -- Num ) [ call ] cons call ;
.def applied2 ( Num Num (Num Num -- Num) -- Num ) [ call ] cons call ;
.def choose ( Num Num Bool -- Num ) [ drop ] [ nip ] [ if ] cons cons call ;
"#;
    let code = js(source);
    assert!(!code.contains("rot("), "shuffle became a call:\n{code}");
    assert!(!code.contains("cons("), "cons became a call:\n{code}");
    assert_eq!(
        js(".def rotated ( Int Int Int -- Int Int Int ) rot ;"),
        "export function rotated(v0, v1, v2) {\n  return [v1, v2, v0];\n}\n"
    );
    run(
        source,
        r#"
function iadd(a, b) { return a + b; }
function imul(a, b) { return a * b; }
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
const [rb, rc, ra] = rotated(1n, 2n, 3n);
if (ra !== 1n || rb !== 2n || rc !== 3n) throw new Error("rot " + [ra, rb, rc]);
const [uc, ua, ub] = unrotated(1n, 2n, 3n);
if (uc !== 3n || ua !== 1n || ub !== 2n) throw new Error("unrot " + [uc, ua, ub]);
const [d0, d1, d2, d3] = doubled(4n, 5n);
if (d0 !== 4n || d1 !== 5n || d2 !== 4n || d3 !== 5n) throw new Error("dup2");
const [t0, t1, t2] = tucked(8n, 9n);
if (t0 !== 9n || t1 !== 8n || t2 !== 9n) throw new Error("tuck " + [t0, t1, t2]);
const [x, y, z] = dipped(10n, 20n, 30n);
if (x !== 11n || y !== 20n || z !== 30n) throw new Error("dip2 " + [x, y, z]);
const [k0, k1] = kept(5n);
if (k0 !== 6n || k1 !== 5n) throw new Error("keep " + [k0, k1]);
const [b0, b1] = both(5);
if (b0 !== 10 || b1 !== 8) throw new Error("bi " + [b0, b1]);
const [e0, e1] = each(4, 5);
if (e0 !== 5 || e1 !== 6) throw new Error("bia " + [e0, e1]);
const [s0, s1] = spread(3n, 4n);
if (s0 !== 4n || s1 !== 8n) throw new Error("bis " + [s0, s1]);
const [h0, h1, h2] = three(3n);
if (h0 !== 4n || h1 !== 6n || h2 !== 6n) throw new Error("tri " + [h0, h1, h2]);
const [p, q] = applyBi(5, (n) => n * 2, (n) => n + 3);
if (p !== 10 || q !== 8) throw new Error("dynamic bi " + [p, q]);
const [held, saved] = hold(5n, (n) => n + 1n);
if (held !== 6n || saved !== 5n) throw new Error("dynamic keep " + [held, saved]);
if (added(5) !== 6) throw new Error("cons add " + added(5));
const [p0, p1] = pushed(5);
if (p0 !== 5 || p1 !== 1) throw new Error("cons push " + [p0, p1]);
if (summed(3, 5) !== 8) throw new Error("cons sum " + summed(3, 5));
if (wrapped(5) !== 5) throw new Error("cons wrap " + wrapped(5));
const f = closed(5, (n) => n + 1);
if (f() !== 6) throw new Error("cons fun " + f());
const g = closed2(5, (a, b) => a * 10 + b);
if (g(3) !== 35) throw new Error("cons fun2 " + g(3));
if (applied(5, (n) => n + 1) !== 6) throw new Error("applied " + applied(5, (n) => n + 1));
if (applied2(3, 5, (a, b) => a * 10 + b) !== 35) throw new Error("applied2");
if (choose(1, 2, true) !== 1) throw new Error("choose true " + choose(1, 2, true));
if (choose(1, 2, false) !== 2) throw new Error("choose false " + choose(1, 2, false));
"#,
    );
}

#[test]
fn javascript_runs_the_maybe_example() {
    let source = ".data Maybe a | Nothing | Just a ;\n\n.def fromMaybe ( a (Maybe a) -- a )\n  Nothing -> drop,\n  Just -> Just>> nip\n;\n\n.def mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )\n  Nothing _ -> drop2 Nothing,\n  Just _ -> [ Just>> ] dip call Just\n;\n";
    let module = parse(source, ParseMode::Source).unwrap();
    let code = javascript(&module).unwrap_or_else(|error| panic!("{}", error.message));
    let dir = std::env::temp_dir().join(format!("plylang-maybe-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("mod.mjs");
    fs::write(
        &path,
        format!(
            "{code}\n{}",
            r#"
const double = (n) => n + n;
if (fromMaybe(1n, Nothing) !== 1n) throw new Error("from nothing");
if (fromMaybe(1n, Just(2n)) !== 2n) throw new Error("from just");
if (mapMaybe(Nothing, double).$$tag !== "Nothing") throw new Error("map nothing");
const mapped = mapMaybe(Just(21n), double);
if (mapped.$$tag !== "Just" || mapped.value !== 42n) throw new Error("map just " + mapped.value);
"#
        ),
    )
    .unwrap();
    let output = Command::new("node").arg(&path).output().unwrap();
    assert!(
        output.status.success(),
        "js:\n{code}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn javascript_runs_a_type_test() {
    let code = js(&checks(
        r#"
.data Option a | None | Some a ;

.def take ( (Option (Array Num)) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  None -> drop < >
;
"#,
    ));
    assert!(
        !code.contains("isArray") && !code.contains("isNum") && !code.contains("everyArray"),
        "{code}"
    );
    let code = js(&checks(
        r#"
.data Option a | None | Some a ;

.def normalized ( (Option a) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  (Some (Array (Array Num))) -> drop < >,
  _ -> drop < >
;
"#,
    ));
    assert!(
        code.contains("isArray(v0.value)")
            && code.contains("everyArray(v0.value, isNum)")
            && code.contains("everyArray(e0, isNum)")
            && !code.contains(".every")
            && !code.contains("typeof"),
        "{code}"
    );
    run(
        &checks(
            r#"
.data Option a | None | Some a ;

.def normalized ( (Option a) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  (Some (Array Str)) -> drop < 1 >,
  _ -> drop < 2 >
;

.def kind ( (Option a) -- Num )
  (Some Bool) -> drop 1,
  (Some Int) -> drop 2,
  (Some Str) -> drop 3,
  (Some Num) -> drop 4,
  (Some (Array (Array Num))) -> drop 5,
  _ -> drop 0
;
"#,
        ),
        &format!(
            "{CHECK_JS}{}",
            r#"
const nums = normalized(Some([1, 2]));
if (nums.length !== 2 || nums[0] !== 1 || nums[1] !== 2) throw new Error("nums " + nums);
if (normalized(Some([])).length !== 0) throw new Error("empty");
const strs = normalized(Some(["a"]));
if (strs.length !== 1 || strs[0] !== 1) throw new Error("strs " + strs);
const mixed = normalized(Some([1, "a"]));
if (mixed.length !== 1 || mixed[0] !== 2) throw new Error("mixed " + mixed);
const none = normalized(None);
if (none.length !== 1 || none[0] !== 2) throw new Error("none " + none);
const other = normalized(Some(true));
if (other.length !== 1 || other[0] !== 2) throw new Error("other " + other);
const big = normalized(Some([1n]));
if (big.length !== 1 || big[0] !== 2) throw new Error("bigint elem " + big);
if (kind(Some(true)) !== 1) throw new Error("bool");
if (kind(Some(false)) !== 1) throw new Error("bool false");
if (kind(Some(1n)) !== 2) throw new Error("int");
if (kind(Some("a")) !== 3) throw new Error("str");
if (kind(Some(1)) !== 4) throw new Error("num");
if (kind(Some(NaN)) !== 4) throw new Error("nan");
if (kind(Some([[1, 2]])) !== 5) throw new Error("grid");
if (kind(Some([["a"]])) !== 0) throw new Error("grid str");
if (kind(Some([1, 2])) !== 0) throw new Error("flat");
if (kind(None) !== 0) throw new Error("kind none");
"#
        ),
    );
}

#[test]
fn javascript_tests_a_host_shape() {
    let unit = js(".def both ( Unit Bool -- Bool ) unit true -> drop2 true, unit false -> drop2 false ;\n");
    assert!(unit.contains("=== undefined"), "{unit}");
    assert!(!unit.contains(".tag"), "{unit}");
    run(
        &checks(
            r#"
.def held ( a. a -- a )
  Num -> ,
  _ ->
;

.def kind ( a. a -- Num )
  Num -> drop 1,
  Int -> drop 2,
  Str -> drop 3,
  Bool -> drop 4,
  Array -> drop 5,
  Unit -> drop 6,
  _ -> drop 0
;

.def nums ( a. a -- Num )
  (Array Num) -> drop 1,
  _ -> drop 0
;
"#,
        ),
        &format!(
            "{CHECK_JS}{}",
            r#"
if (held(1) !== 1) throw new Error("held num");
if (held("hi") !== "hi") throw new Error("held str");
if (kind(1) !== 1) throw new Error("num");
if (kind(1n) !== 2) throw new Error("int");
if (kind("a") !== 3) throw new Error("str");
if (kind(true) !== 4) throw new Error("bool");
if (kind(false) !== 4) throw new Error("bool false");
if (kind([1, "a"]) !== 5) throw new Error("array");
if (kind(undefined) !== 6) throw new Error("unit");
if (kind(null) !== 0) throw new Error("null");
if (nums([1, 2]) !== 1) throw new Error("nums");
if (nums([1, "a"]) !== 0) throw new Error("mixed");
if (nums("a") !== 0) throw new Error("not array");
"#
        ),
    );
}

#[test]
fn javascript_runs_a_spilled_type_test() {
    let concrete = js(&checks(
        r#"
.data Option a | None | Some a ;
.newtype Age = Num ;

.def take ( (Option Num) -- Num )
  (Some Num) -> Some>>,
  None -> drop 0
;

.def years ( Age -- Num )
  (Age Num) -> Age>>
;
"#,
    ));
    assert!(
        !concrete.contains("isNum") && !concrete.contains("everyArray"),
        "{concrete}"
    );
    run(
        &checks(
            r#"
.data Option a | None | Some a ;
.data Pair a b .frs a .snd b ;
.newtype Age = Num ;

.def amount ( (Option a) -- Num )
  (Some Num) -> Some>>,
  _ -> drop 0
;

.def items ( (Option a) -- (Array Num) )
  (Some (Array Num)) -> Some>>,
  _ -> drop < 0 >
;

.def halves ( a b. (Pair a b) -- Num Str )
  (Pair Num Str) -> Pair>>,
  _ -> drop 0 ""
;

.def take ( (Option Num) -- Num )
  (Some Num) -> Some>>,
  None -> drop 0
;

.def years ( Age -- Num )
  (Age Num) -> Age>>
;
"#,
        ),
        &format!(
            "{CHECK_JS}{}",
            r#"
if (amount(Some(1)) !== 1) throw new Error("one");
if (amount(Some("a")) !== 0) throw new Error("str");
if (amount(None) !== 0) throw new Error("none");
if (!Number.isNaN(amount(Some(NaN)))) throw new Error("nan");
const empty = items(Some([]));
if (empty.length !== 0) throw new Error("empty " + empty);
const nums = items(Some([1, 2]));
if (nums.length !== 2 || nums[0] !== 1 || nums[1] !== 2) throw new Error("nums " + nums);
const other = items(Some(["a"]));
if (other.length !== 1 || other[0] !== 0) throw new Error("other " + other);
const mixed = items(Some([1, "a"]));
if (mixed.length !== 1 || mixed[0] !== 0) throw new Error("mixed " + mixed);
if (items(None).length !== 1 || items(None)[0] !== 0) throw new Error("items none");
const both = halves(Pair(1, "a"));
if (both[0] !== 1 || both[1] !== "a") throw new Error("both " + both);
const bad = halves(Pair("a", 1));
if (bad[0] !== 0 || bad[1] !== "") throw new Error("bad " + bad);
if (take(Some(4)) !== 4) throw new Error("take");
if (take(None) !== 0) throw new Error("take none");
if (years(36) !== 36) throw new Error("years");
"#
        ),
    );
}

#[test]
fn javascript_leaves_a_wild_slot() {
    run(
        &checks(
            r#"
.def kept ( a. a -- a )
  Num -> ,
  _ ->
;
.def tag ( a. a -- Num )
  Num -> drop 1,
  _ -> drop 0
;
"#,
        ),
        &format!(
            "{CHECK_JS}{}",
            r#"
if (kept(1) !== 1) throw new Error("num");
if (kept("hi") !== "hi") throw new Error("str");
if (tag(1) !== 1) throw new Error("tag num");
if (tag("hi") !== 0) throw new Error("tag str");
if (tag(null) !== 0) throw new Error("tag null");
"#
        ),
    );
}

#[test]
fn javascript_calls_a_buffer_check() {
    let code = js(&checks(
        r#"
.foreign Buffer ;
.foreign isBuffer ( b. b -- Bool ) ;
.foreign sizeBuffer ( Buffer -- Num ) ;
.impl Nullary Buffer .checkNullary isBuffer ;

.def bytes ( b. b -- Num )
  Buffer -> sizeBuffer,
  _ -> drop 0
;
"#,
    ));
    assert!(code.contains("isBuffer("), "{code}");
    assert!(!code.contains("typeof"), "{code}");
}

#[test]
fn javascript_calls_a_binary_check() {
    let code = js(&checks(
        r#"
.foreign Map k a ;
.foreign isMap ( b. b -- Bool ) ;
.foreign keyMap ( k a. (Map k a) (k -- Bool) -- Bool ) ;
.foreign valMap ( k a. (Map k a) (a -- Bool) -- Bool ) ;
.impl Binary Map
  .checkBinary isMap
  .checkBinary_1 keyMap
  .checkBinary_2 valMap
;

.def picked ( b. b -- Num )
  (Map Str Num) -> drop 1,
  _ -> drop 0
;
"#,
    ));
    assert!(
        code.contains("isMap(")
            && code.contains("keyMap(")
            && code.contains("valMap(")
            && code.contains("isStr")
            && code.contains("isNum")
            && !code.contains(".every")
            && !code.contains("typeof"),
        "{code}"
    );
}

#[test]
fn javascript_runs_based_literals() {
    run(
        r#"
.def bin ( -- Num ) 0b1010 ;
.def oct ( -- Num ) 0o10 ;
.def hex ( -- Num ) 0xFF ;
.def grouped ( -- Num ) 1_000 ;
.def frac ( -- Num ) 1.5_0 ;
.def exp ( -- Num ) 1e1_2 ;
.def bits ( -- Int ) 0b1010n ;
.def wide ( -- Int ) -0x10n ;
.def mask ( -- Int ) 0xFF_FFn ;

.def seen ( Num -- Num )
  0b1010 -> drop 1,
  0x10 -> drop 2,
  _ -> drop 0
;

.def seenInt ( Int -- Int )
  0o10n -> drop 1n,
  _ -> drop 0n
;
"#,
        r#"
if (bin() !== 10) throw new Error("bin");
if (oct() !== 8) throw new Error("oct");
if (hex() !== 255) throw new Error("hex");
if (grouped() !== 1000) throw new Error("grouped");
if (frac() !== 1.5) throw new Error("frac");
if (exp() !== 1e12) throw new Error("exp");
if (bits() !== 10n) throw new Error("bits");
if (wide() !== -16n) throw new Error("wide");
if (mask() !== 65535n) throw new Error("mask");
if (seen(10) !== 1) throw new Error("seen bin");
if (seen(16) !== 2) throw new Error("seen hex");
if (seen(3) !== 0) throw new Error("seen other");
if (seenInt(8n) !== 1n) throw new Error("seen int");
if (seenInt(9n) !== 0n) throw new Error("seen int other");
"#,
    );
}

#[test]
fn javascript_runs_a_three_arm_match() {
    run(
        r#"
.data Color | Red | Green | Blue ;

.def code ( Color -- Int )
  Red -> drop 1n,
  Green -> drop 2n,
  Blue -> drop 3n
;
"#,
        r#"
if (code(Red) !== 1n) throw new Error("red");
if (code(Green) !== 2n) throw new Error("green");
if (code(Blue) !== 3n) throw new Error("blue");
"#,
    );
}

#[test]
fn class_method_calls_the_instance_word() {
    let body = r#"
.foreign ieq ( Int Int -- Bool ) ;
.foreign ineg ( Int -- Int ) ;
.foreign idiv ( Int Int -- Int ) ;

.data Maybe a | Nothing | Just a ;

.class Eq a .eq ( a a -- Bool ) ;

.def eqInt ( Int Int -- Bool ) ieq ;

.impl Eq Int .eq eqInt ;

.def use ( Int Int -- Bool ) eq ;
.def same ( a. Eq a => a a -- Bool ) eq ;
.def useSame ( Int Int -- Bool ) same ;

.class Functor f .map ( a b. (f a) (a -- b) -- (f b) ) ;

.def mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )
  Nothing _ -> drop2 Nothing,
  Just _ -> [ Just>> ] dip call Just
;

.impl Functor Maybe .map mapMaybe ;

.def negate ( (Maybe Int) -- (Maybe Int) ) [ ineg ] map ;

.def divInt ( Int Int -- (Maybe Int) )
  dup 0n ieq [ drop drop Nothing ] [ idiv Just ] if
;
"#;
    let code = js(body);
    assert!(code.contains("eqInt("), "{code}");
    assert!(!code.contains("function eq("), "{code}");
    assert!(code.contains(".eq"), "{code}");
    assert!(code.contains("eq: eqInt"), "{code}");
    assert!(code.contains("mapMaybe("), "{code}");
    assert!(!code.contains("function map("), "{code}");
    run(
        body,
        r#"
function ieq(a, b) { return a === b; }
function ineg(a) { return -a; }
function idiv(a, b) { return a / b; }
if (use(1n, 1n) !== true) throw new Error("eq");
if (use(1n, 2n) !== false) throw new Error("neq");
if (useSame(1n, 1n) !== true) throw new Error("same");
const negated = negate(Just(3n));
if (negated.$$tag !== "Just" || negated.value !== -3n) throw new Error("map");
if (negate(Nothing).$$tag !== "Nothing") throw new Error("map nothing");
const quotient = divInt(6n, 2n);
if (quotient.$$tag !== "Just" || quotient.value !== 3n) throw new Error("div");
if (divInt(1n, 0n).$$tag !== "Nothing") throw new Error("div0");
"#,
    );
}

#[test]
fn maybe_equality_closes_over_the_inner_dictionary() {
    let body = r#"
.foreign ieq ( Int Int -- Bool ) ;

.data Maybe a | Nothing | Just a ;

.class Eq a .eq ( a a -- Bool ) ;

.def eqInt ( Int Int -- Bool ) ieq ;

.impl Eq Int .eq eqInt ;

.def eqMaybe ( a. Eq a => (Maybe a) (Maybe a) -- Bool )
  Nothing Nothing -> drop2 true,
  Just Nothing -> drop2 false,
  Nothing Just -> drop2 false,
  Just Just -> [ Just>> ] bia eq
;

.impl Eq (Maybe a) .eq eqMaybe ;

.def same ( a. Eq a => a a -- Bool ) eq ;
.def useEq ( (Maybe Int) (Maybe Int) -- Bool ) eq ;
.def useSame ( (Maybe Int) (Maybe Int) -- Bool ) same ;
"#;
    let code = js(body);
    assert!(code.contains("eqMaybe("), "{code}");
    assert!(code.contains("eq: eqInt"), "{code}");
    assert!(code.contains("=>"), "{code}");
    run(
        body,
        r#"
function ieq(a, b) { return a === b; }
const yes = Just(1n);
const no = Just(2n);
if (useEq(yes, yes) !== true) throw new Error("jj");
if (useEq(yes, no) !== false) throw new Error("jne");
if (useEq(Nothing, Nothing) !== true) throw new Error("nn");
if (useEq(Nothing, yes) !== false) throw new Error("nj");
if (useEq(yes, Nothing) !== false) throw new Error("jn");
if (useSame(yes, no) !== false) throw new Error("same");
if (useSame(Nothing, Nothing) !== true) throw new Error("same nn");
"#,
    );
}

#[test]
fn a_superclass_dictionary_carries_the_parent() {
    let body = r#"
.foreign ieq ( Int Int -- Bool ) ;

.class Eq a .eq ( a a -- Bool ) ;

.class Eq a => Ord a .compare ( a a -- Bool ) ;

.def eqInt ( Int Int -- Bool ) ieq ;
.def cmpInt ( Int Int -- Bool ) drop drop true ;

.impl Eq Int .eq eqInt ;
.impl Ord Int .compare cmpInt ;

.def both ( Ord a => a a -- Bool ) eq ;
.def use ( Int Int -- Bool ) eq ;
.def useBoth ( Int Int -- Bool ) both ;
"#;
    let code = js(body);
    assert!(code.contains("eqInt("), "{code}");
    assert!(code.contains("Eq:"), "{code}");
    assert!(code.contains(".eq"), "{code}");
    run(
        body,
        r#"
function ieq(a, b) { return a === b; }
if (use(1n, 1n) !== true) throw new Error("eq");
if (use(1n, 2n) !== false) throw new Error("neq");
if (useBoth(1n, 1n) !== true) throw new Error("both");
if (useBoth(1n, 2n) !== false) throw new Error("both neq");
"#,
    );
}

#[test]
fn a_concrete_dictionary_is_shared_at_module_scope() {
    let body = r#"
.foreign ieq ( Int Int -- Bool ) ;

.class Eq a .eq ( a a -- Bool ) ;

.def eqInt ( Int Int -- Bool ) ieq ;

.impl Eq Int .eq eqInt ;

.def same ( a. Eq a => a a -- Bool ) eq ;
.def once ( Int Int -- Bool ) same ;
.def twice ( Int Int Int Int -- Bool Bool ) [ same ] dip2 same ;
.def branch ( Int Int Bool -- Bool ) [ same ] [ same ] if ;
.def later ( Int Int -- ( -- Bool ) ) [ same ] cons cons ;
.def open ( a. Eq a => a a -- Bool ) same ;

.data Maybe a | Nothing | Just a ;

.def eqMaybe ( a. Eq a => (Maybe a) (Maybe a) -- Bool )
  Nothing Nothing -> drop2 true,
  Just Nothing -> drop2 false,
  Nothing Just -> drop2 false,
  Just Just -> [ Just>> ] bia eq
;

.impl Eq (Maybe a) .eq eqMaybe ;

.def useOpen ( a. Eq a => (Maybe a) (Maybe a) -- Bool ) same ;
.def useInt ( (Maybe Int) (Maybe Int) -- Bool ) same ;
"#;
    let code = js(body);
    assert_eq!(code.matches("({ eq: eqInt })").count(), 1, "{code}");
    let head = code
        .split("export function")
        .next()
        .unwrap_or(code.as_str());
    assert!(head.contains("({ eq: eqInt })"), "{code}");
    assert!(head.contains("eqMaybe("), "{code}");
    let body_of = |name: &str| -> String {
        let marker = format!("function {name}");
        let rest = code
            .split(&marker)
            .nth(1)
            .unwrap_or_else(|| panic!("missing {name}\n{code}"));
        rest.split("\nexport function ").next().unwrap().to_string()
    };
    let dict_at = |text: &str, at: usize| -> String {
        let rest = &text[at + "same(".len()..];
        let end = rest
            .find(|ch: char| ch == ',' || ch == ')')
            .unwrap_or_else(|| panic!("same call\n{text}"));
        rest[..end].to_string()
    };
    let same_dicts = |name: &str| -> Vec<String> {
        let text = body_of(name);
        text.match_indices("same(")
            .map(|(at, _)| dict_at(&text, at))
            .collect()
    };
    let shared = same_dicts("once");
    assert_eq!(shared.len(), 1, "{code}");
    let shared = &shared[0];
    for name in ["twice", "branch", "later"] {
        let dicts = same_dicts(name);
        assert!(!dicts.is_empty(), "{name}\n{code}");
        assert!(
            dicts.iter().all(|dict| dict == shared),
            "{name} {dicts:?}\n{code}"
        );
    }
    for name in ["once", "twice", "branch", "later", "useInt"] {
        assert!(
            !body_of(name).contains("({"),
            "{name} rebuilt a dictionary\n{code}"
        );
    }
    let open = body_of("open");
    assert!(!open.contains("({"), "{open}");
    assert_ne!(
        dict_at(&open, open.find("same(").expect("open same")),
        *shared
    );
    let use_open = body_of("useOpen");
    assert!(use_open.contains("({"), "{use_open}");
    assert!(use_open.contains("eqMaybe("), "{use_open}");
    assert!(!use_open.contains("eqInt"), "{use_open}");
    let maybe = &same_dicts("useInt")[0];
    assert_ne!(maybe, shared);
    assert!(head.contains(&format!("eqMaybe({shared},")), "{code}");
    let lowered = to_anf(&module(body)).expect("anf");
    let names = crate::anf::referenced_words(&lowered);
    assert!(names.iter().any(|name| name == "eqInt"), "{names:?}");
    assert!(names.iter().any(|name| name == "eqMaybe"), "{names:?}");
    run(
        body,
        r#"
function ieq(a, b) { return a === b; }
if (once(1n, 1n) !== true) throw new Error("once");
if (once(1n, 2n) !== false) throw new Error("once ne");
const pair = twice(1n, 1n, 2n, 3n);
if (pair[0] !== true || pair[1] !== false) throw new Error("twice " + pair);
if (branch(1n, 1n, true) !== true) throw new Error("branch yes");
if (branch(1n, 2n, false) !== false) throw new Error("branch no");
if (later(4n, 4n)() !== true) throw new Error("later");
if (open({ eq: ieq }, 1n, 2n) !== false) throw new Error("open");
if (useOpen({ eq: ieq }, Nothing, Nothing) !== true) throw new Error("open nothing");
if (useOpen({ eq: ieq }, Just(1n), Just(1n)) !== true) throw new Error("open just");
if (useOpen({ eq: ieq }, Just(1n), Just(2n)) !== false) throw new Error("open ne");
if (useOpen({ eq: ieq }, Nothing, Just(1n)) !== false) throw new Error("open mixed");
if (useInt(Just(1n), Just(1n)) !== true) throw new Error("useInt");
if (useInt(Nothing, Nothing) !== true) throw new Error("useInt nothing");
if (useInt(Just(1n), Nothing) !== false) throw new Error("useInt mixed");
"#,
    );
}

#[test]
fn result_type_picks_empty_and_pure() {
    let body = r#"
.foreign scat ( Str Str -- Str ) ;
.foreign iadd ( Int Int -- Int ) ;

.class Neutral a .empty ( -- a ) ;
.class Appendable a .append ( a a -- a ) ;
.class Liftable f .pure ( a -- (f a) ) ;
.class Chainable m .bind ( (m a) (a -- (m b)) -- (m b) ) ;

.def emptyString ( -- Str ) "" ;
.def appendString ( Str Str -- Str ) scat ;

.impl Neutral Str .empty emptyString ;
.impl Appendable Str .append appendString ;

.def blank ( -- Str ) empty ;
.def beside ( Str -- Str ) empty swap append ;

.data Maybe a | Nothing | Just a ;

.def pureMaybe ( a -- (Maybe a) ) Just ;

.def bindMaybe ( (Maybe a) (a -- (Maybe b)) -- (Maybe b) )
  Nothing _ -> drop2 Nothing,
  Just _ -> [ Just>> ] dip call
;

.impl Liftable Maybe .pure pureMaybe ;
.impl Chainable Maybe .bind bindMaybe ;

.def wrapped ( Int -- (Maybe Int) ) pure ;
.def chainInc ( (Maybe Int) -- (Maybe Int) ) [ 1n iadd pure ] bind ;
"#;
    let code = js(body);
    assert!(code.contains("emptyString("), "{code}");
    assert!(code.contains("pureMaybe("), "{code}");
    assert!(code.contains("bindMaybe("), "{code}");
    run(
        body,
        r#"
function scat(a, b) { return a + b; }
function iadd(a, b) { return a + b; }
if (blank() !== "") throw new Error("blank");
if (beside("a") !== "a") throw new Error("beside");
const one = wrapped(1n);
if (one.$$tag !== "Just" || one.value !== 1n) throw new Error("pure");
const inc = chainInc(Just(2n));
if (inc.$$tag !== "Just" || inc.value !== 3n) throw new Error("chain");
if (chainInc(Nothing).$$tag !== "Nothing") throw new Error("chain nothing");
"#,
    );
}

#[test]
fn a_product_field_is_property_access() {
    assert_eq!(
        js(".data Person .name Str .age Num ;\n\n.def nameOf ( Person -- Str ) name>> ;"),
        "export const Person = (v0, v1) => ({ $$tag: \"Person\", name: v0, age: v1 });\n\nexport function nameOf(v0) {\n  return v0.name;\n}\n"
    );
}

#[test]
fn named_constructor_field_is_a_property() {
    assert_eq!(
        js(".data Entry .id Num .at Num ;\n\n.def get ( Entry -- Num ) at>> ;\n"),
        "export const Entry = (v0, v1) => ({ $$tag: \"Entry\", id: v0, at: v1 });\n\nexport function get(v0) {\n  return v0.at;\n}\n"
    );
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;

.data Entry .id Num .at Num ;

.def shift ( Entry -- Entry )
  dup at>> 1 nadd >>at
;
"#,
        r#"
function nadd(a, b) { return a + b; }
const first = Entry(1, 10);
const next = shift(first);
if (first.at !== 10 || first.id !== 1) throw new Error("old " + JSON.stringify(first));
if (next.at !== 11 || next.id !== 1 || next.$$tag !== "Entry") throw new Error("next " + JSON.stringify(next));
"#,
    );
    let tagged = js(
        ".data Entry | Entry .tag Num .at Num | Nope ;\n\n.def read ( Entry -- Num ) Entry -> tag>>, Nope -> drop 0 ;\n",
    );
    assert!(tagged.contains("$$tag: \"Entry\""), "{tagged}");
    assert!(tagged.contains("tag: v0"), "{tagged}");
    assert!(tagged.contains(".$$tag === \"Entry\""), "{tagged}");
    assert!(tagged.contains(".tag"), "{tagged}");
    // `$tag:` is a substring of `$$tag:`. The old rename was a space or a dot before one `$`.
    assert!(!tagged.contains(" $tag:"), "{tagged}");
    assert!(!tagged.contains(".$tag"), "{tagged}");
    run(
        r#"
.data Entry | Entry .tag Num .at Num | Nope ;

.def kind ( Entry -- Int )
  Entry -> drop 0n,
  Nope -> drop 1n
;

.def read ( Entry -- Num )
  Entry -> tag>>,
  Nope -> drop 0
;
"#,
        r#"
const row = Entry(7, 10);
if (row.$$tag !== "Entry" || row.tag !== 7 || row.at !== 10) throw new Error("stored " + JSON.stringify(row));
if (kind(row) !== 0n) throw new Error("kind " + kind(row));
if (kind(Nope) !== 1n) throw new Error("nope");
if (read(row) !== 7) throw new Error("read");
"#,
    );
    run(
        r#"
.data Row .tag Num .at Num ;

.def read ( Row -- Num ) tag>> ;
.def move ( Row Num -- Row ) >>tag ;
"#,
        r#"
const row = Row(7, 10);
if (row.$$tag !== "Row" || row.tag !== 7 || row.at !== 10) throw new Error("stored " + JSON.stringify(row));
if (read(row) !== 7) throw new Error("read");
const next = move(row, 8);
if (row.tag !== 7 || next.tag !== 8 || next.$$tag !== "Row" || next.at !== 10) throw new Error("moved " + JSON.stringify(next));
"#,
    );
}

#[test]
fn a_bare_constructor_keeps_and_updates_its_value() {
    let source = "\
.data Response | Sent .status Num .body Str | Redirect .status Num .location Str ;

.def emptied ( Response -- Response )
  Sent -> \"\" >>body,
  Redirect ->
;

.def bodyOf ( Response -- Str )
  Sent -> body>>,
  Redirect -> location>>
;

.def spill ( Response -- Num Str )
  Sent -> Sent>>,
  Redirect -> Redirect>>
;
";
    let code = js(source);
    assert!(code.contains(".$$tag === \"Sent\""), "{code}");
    assert!(code.contains("body:"), "{code}");
    run(
        source,
        r#"
const sent = Sent(200, "hello");
const cleared = emptied(sent);
if (sent.body !== "hello") throw new Error("old " + JSON.stringify(sent));
if (cleared.$$tag !== "Sent" || cleared.body !== "" || cleared.status !== 200) {
  throw new Error("cleared " + JSON.stringify(cleared));
}
if (bodyOf(sent) !== "hello") throw new Error("body");
const redirect = Redirect(301, "/away");
if (emptied(redirect) !== redirect && JSON.stringify(emptied(redirect)) !== JSON.stringify(redirect)) {
  throw new Error("redirect " + JSON.stringify(emptied(redirect)));
}
const spilled = spill(sent);
if (spilled[0] !== 200 || spilled[1] !== "hello") throw new Error("spill " + JSON.stringify(spilled));
"#,
    );
}

#[test]
fn javascript_reads_product_fields() {
    run(
        r#"
.data Person .name Str .age Int ;

.foreign person ( -- Person ) ;

.def nameOf ( Person -- Str ) name>> ;
.def ageOf ( Person -- Int ) age>> ;
.def keepName ( Person -- Person Str ) dup name>> ;
.def quoted ( Person -- Str ) [ name>> ] call ;
.def personName ( -- Str ) person name>> ;
"#,
        r#"
function person() { return { $$tag: "Person", name: "Ada", age: 36n }; }
const value = { $$tag: "Person", name: "Ada", age: 36n };
if (nameOf(value) !== "Ada") throw new Error("name");
if (ageOf(value) !== 36n) throw new Error("age");
const both = keepName(value);
if (both[0].name !== "Ada" || both[1] !== "Ada") throw new Error("dup");
if (quoted(value) !== "Ada") throw new Error("quote");
if (personName() !== "Ada") throw new Error("foreign");
"#,
    );
}

#[test]
fn javascript_runs_a_local_captured_by_a_quotation() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;

.def addToAll ( Num (Array Num) -- (Array Num) )
  .xs : .n :
  xs [ n nadd ] amap
;

.def curry ( a b c. a (a b -- c) -- (b -- c) )
  .q : .x :
  [ x swap q call ]
;

.def addOne ( Num -- Num )
  1 [ nadd ] curry call
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function amap(arr, fn) { return arr.map(fn); }
const summed = addToAll(10, [1, 2, 3]);
if (summed.join(",") !== "11,12,13") throw new Error("addToAll " + summed);

const addTwo = curry(2, (x, y) => x + y);
if (addTwo(3) !== 5) throw new Error("curry " + addTwo(3));
if (addOne(4) !== 5) throw new Error("addOne");
"#,
    );
}

#[test]
fn call_runs_a_quotation_returned_by_call() {
    run(
        r#"
.def applyTo ( a b. ( -- a ) ( -- (a -- b) ) -- b )
  .getF : .act :
  act call getF call call
;

.def later ( a b. ( -- a ) ( -- (a -- b) ) -- ( -- b ) )
  .getF : .act :
  [ act call getF call call ]
;
"#,
        r#"
const result = applyTo(() => 1, () => (n) => n + 1);
if (result !== 2) throw new Error("applyTo " + result);
const suspended = later(() => 1, () => (n) => n + 1);
if (suspended() !== 2) throw new Error("later " + suspended());
"#,
    );
}

#[test]
fn reserved_name_is_exported_as_the_ply_word() {
    assert_eq!(
        js(".def new ( Num -- Num ) dup drop ;"),
        "\
function ply_new(v0) {
  return v0;
}
export { ply_new as new };
"
    );
}

#[test]
fn call_runs_each_step_of_a_curried_quotation() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;

.def curry ( a b c d. (a b c -- d) -- (a -- (b -- (c -- d))) )
  .f :
  [ .a : [ .b : [ .c : a b c f call ] ] ]
;

.def use ( -- Num )
  3 2 1 [ nadd nadd ] curry call call call
;
"#,
        r#"
function nadd(a, b) { return a + b; }
if (use() !== 6) throw new Error("curry " + use());
"#,
    );
}

#[test]
fn call_uses_function_arity_without_a_binder() {
    js(r#"
.foreign nadd ( Num Num -- Num ) ;
.def run ( Num (Num -- Num) -- Num ) [ call ] call ;
.def use ( -- Num ) 2 [ 3 nadd ] run ;
"#);
}

#[test]
fn call_runs_a_function_bound_in_the_quotation() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign reduce ( a b. (Array a) b (b a -- b) -- b ) ;
.foreign push ( (Array a) a -- (Array a) ) ;

.def run ( Num (Num -- Num) -- Num ) [ call ] call ;

.def applyArray ( a b. (Array a) (Array (a -- b)) -- (Array b) )
  .fs : .xs :
  fs <> [ .f : .acc : xs acc [ .x : .ys : ys x f call push ] reduce ] reduce
;

.def use ( -- Num ) 2 [ 3 nadd ] run ;

.def both ( -- (Array Num) )
  < 1 2 > < [ 10 nadd ] [ 20 nadd ] > applyArray
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function reduce(arr, acc, fn) {
  for (const x of arr) acc = fn(acc, x);
  return acc;
}
function push(arr, x) { return arr.concat([x]); }
if (use() !== 5) throw new Error("run " + use());
const got = both().join(",");
if (got !== "11,12,21,22") throw new Error("apply " + got);
"#,
    );
}

#[test]
fn call_runs_a_function_read_from_a_field() {
    run(
        r#"
.data Task | Task (Num -- Num) ;

.def runTask ( Task Num -- Num ) .n : Task>> .go : n go call ;
.def later ( Task Num -- ( -- Num ) ) .n : Task>> .go : n go [ call ] cons cons ;
"#,
        r#"
const task = Task((n) => n + 1);
if (runTask(task, 3) !== 4) throw new Error("runTask");
if (later(task, 3)() !== 4) throw new Error("later");
"#,
    );
}

#[test]
fn call_runs_a_function_synonym() {
    run(
        "\
.alias Task = ( Num -- Num ) ;

.def run ( Num Task -- Num ) call ;
",
        "\
const inc = (n) => n + 1;
if (run(3, inc) !== 4) throw new Error(\"run \" + run(3, inc));
",
    );
}

#[test]
fn call_runs_a_quotation_returned_by_a_word() {
    assert_eq!(
        js(".foreign print ( Str -- ) ;\n\n.def printer ( -- (Str --) ) [ print ] ;\n\n.def say ( Str -- ) printer call ;\n"),
        "\
export function printer() {
  return (v0) => {
    print(v0);
  };
}

export function say(v2) {
  const v3 = printer();
  v3(v2);
}
"
    );
}

#[test]
fn io_foreign_stays_a_plain_call() {
    assert_eq!(
        js(".foreign read ( -- Str ) ;\n\n.def line ( -- Str ) read ;\n"),
        "export function line() {\n  return read();\n}\n"
    );
}

#[test]
fn javascript_reports_checker_errors() {
    assert_eq!(
        js_err(".def bad ( Str -- Int ) dup drop ;"),
        "type mismatch: expected Int, found Str"
    );
    assert_eq!(
        js_err(".def bad ( ..s -- ..s ) [ [ dup ] call ] drop ;"),
        "quotation arity is not known"
    );
}

#[test]
fn javascript_runs_arrays_and_products() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign iadd ( Int Int -- Int ) ;
.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;
.foreign push ( (Array a) a -- (Array a) ) ;

.def one ( -- Num ) 1 ;
.def two ( -- Num ) 2 ;
.def paired ( -- (Array Num) ) < 1 dup > ;
.def summed ( -- (Array Num) ) < 1 2 nadd > ;
.def bothWords ( -- (Array Num) ) < one two > ;
.def twin ( -- Num Num ) 4 5 ;
.def fromTwin ( -- (Array Num) ) < twin > ;
.def kept ( -- (Array Num) ) < 1 9 drop 2 > ;
.def repeat ( Num -- (Array Num) ) .n : < n dup > ;
.def hidden ( Num -- (Array Num) ) drop < 4 dup > ;
.def shift ( -- (Array Num) ) < 1 2 3 > [ 1 nadd ] amap ;
.def exact ( -- (Array Int) ) < 1n 2n 3n > [ 1n iadd ] amap ;
.def nums ( -- (Array Num) ) < 1 2 > ;
.def grow ( (Array Num) -- (Array Num) ) 3 push ;

.data Person .name Str .age Num ;

.def person ( -- Person ) "Ada" 36 Person ;
.def older ( Person -- Person ) 37 >>age ;
.def bump ( Num Num -- Num Num ) [ 1 nadd ] dip ;
"#,
        r#"
function nadd(a, b) { return a + b; }
function iadd(a, b) { return a + b; }
function amap(arr, fn) { return arr.map(fn); }
function push(arr, elt) { return [...arr, elt]; }
const shifted = shift();
if (shifted.join(",") !== "2,3,4") throw new Error("shift " + shifted);
const ints = exact();
if (ints[0] !== 2n || ints[2] !== 4n) throw new Error("exact");
const base = nums();
const grown = grow(base);
if (base.length !== 2 || grown.length !== 3 || grown[2] !== 3) throw new Error("push");
if (paired().join(",") !== "1,1") throw new Error("paired");
if (summed().join(",") !== "3") throw new Error("summed");
if (bothWords().join(",") !== "1,2") throw new Error("words");
if (fromTwin().join(",") !== "4,5") throw new Error("fromTwin");
if (kept().join(",") !== "1,2") throw new Error("kept");
if (repeat(5).join(",") !== "5,5") throw new Error("repeat");
if (hidden(9).join(",") !== "4,4") throw new Error("hidden");
const p = person();
const q = older(p);
if (p.age !== 36 || q.age !== 37 || q.name !== "Ada" || p.$$tag !== "Person") throw new Error("product");
const pair = bump(20, 5);
if (pair[0] !== 21 || pair[1] !== 5) throw new Error("dip " + pair);
"#,
    );
}

#[test]
fn javascript_rejects_a_record() {
    let braces =
        parse(".def bad ( -- Str ) { name: \"Ada\" } ;\n", ParseMode::Source).unwrap_err();
    assert_eq!(braces.message, "expected term");
    let plus = parse(".def bad ( Int -- Int ) +city ;\n", ParseMode::Source).unwrap_err();
    assert_eq!(plus.message, "unexpected character");
}

#[test]
fn record_construct_and_multi_field_update_run_under_node() {
    let src = "\
.data User .id Str .name Str .age Num .role Str ;
.foreign add ( Num Num -- Num ) ;

.def makeUser ( Str -- User )
  {
    dup .id
    \"Ada\" .name
    42 .age
    .role
  } User
;

.def reordered ( -- User )
  {
    \"admin\" .role
    37 .age
    \"Grace\" .name
    \"u2\" .id
  } User
;

.def promote ( User -- User )
  {
    \"lead\" .role
    dup age>> 1 add .age
  } >>
;

.def inQuote ( ( -- User ) -- User )
  call { \"guest\" .role 10 .age } >>
;
";
    let code = js(src);
    assert!(
        code.contains("{ ...v") && code.contains("role:") && code.contains("age:"),
        "expected single object spread in JS:\n{code}"
    );
    run(
        src,
        r#"
function add(a, b) { return a + b; }
const u1 = makeUser("u1");
if (u1.$$tag !== "User" || u1.id !== "u1" || u1.name !== "Ada" || u1.age !== 42 || u1.role !== "u1") {
  throw new Error("u1: " + JSON.stringify(u1));
}
const u2 = reordered();
if (u2.id !== "u2" || u2.name !== "Grace" || u2.age !== 37 || u2.role !== "admin") {
  throw new Error("u2: " + JSON.stringify(u2));
}
const u3 = promote(u2);
if (u3.id !== "u2" || u3.name !== "Grace" || u3.age !== 38 || u3.role !== "lead" || u2.age !== 37) {
  throw new Error("u3: " + JSON.stringify(u3));
}
const u4 = inQuote(() => u2);
if (u4.role !== "guest" || u4.age !== 10 || u4.name !== "Grace") {
  throw new Error("u4: " + JSON.stringify(u4));
}
"#,
    );
}

#[test]
fn named_signature_parameters_lower_with_zero_overhead_and_run_under_node() {
    let src = "\
.data Person .name Str .age Num ;
.foreign add ( Num Num -- Num ) ;

.def mkPerson ( .name Str .age Num -- Person )
  { name .name age .age } Person
;

.def addBonus ( Num .bonus Num -- Num )
  bonus add
;

.def applyTwice ( a. .f ( a -- a ) a -- a )
  f call f call
;

.def makeAdder ( .base Num -- ( Num -- Num ) )
  [ base add ]
;
";
    let code = js(src);
    assert!(
        code.contains("export function mkPerson(v0, v1) {\n  return Person(v0, v1);\n}"),
        "expected zero-overhead parameter passing in JS:\n{code}"
    );
    run(
        src,
        r#"
function add(a, b) { return a + b; }
const p = mkPerson("Ada", 42);
if (p.name !== "Ada" || p.age !== 42) throw new Error("mkPerson");
if (addBonus(10, 5) !== 15) throw new Error("addBonus");
if (applyTwice(x => x + 3, 10) !== 16) throw new Error("applyTwice");
const add7 = makeAdder(7);
if (add7(5) !== 12) throw new Error("makeAdder");
"#,
    );
}

#[test]
fn at_is_an_ordinary_call() {
    let indexed =
        js(".foreign at ( (Array a) Num -- a ) ;\n\n.def second ( (Array Num) -- Num ) 1 at ;\n");
    assert!(indexed.contains("at(v"));
    assert!(!indexed.contains("function at"));
    assert!(!indexed.contains("array index out of range"));
}

#[test]
fn a_foreign_type_emits_nothing() {
    let code =
        js(".foreign Hub a ;\n.data Box | Box ;\n\n.def pass ( (Hub a) -- (Hub a) ) _ -> ;\n");
    assert_eq!(
        code,
        "export const Box = { $$tag: \"Box\" };\n\nexport function pass(v0) {\n  return v0;\n}\n"
    );
    run(
        r#"
.foreign Box a ;

.foreign make ( a. a -- (Box a) ) ;
.foreign open ( a. (Box a) -- a ) ;

.def round ( a. a -- a ) make open ;
"#,
        r#"
function make(value) { return { value }; }
function open(box) { return box.value; }
if (round(7) !== 7) throw new Error("round");
"#,
    );
}

#[test]
fn javascript_erases_a_newtype_and_expands_a_synonym() {
    let code = js(".newtype Age = Num ;\n\n.def older ( Age -- Age ) Age -> Age>> Age ;\n");
    assert!(code.contains("export const Age = (value) => value;"));
    assert!(!code.contains("tag: \"Age\""));
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;

.data Person .name Str .age Num ;
.alias Human = Person ;

.def olderPerson ( Human -- Human ) 37 >>age ;

.newtype Age = Num ;

.def olderAge ( Age -- Age ) Age -> Age>> 1 nadd Age ;
"#,
        r#"
function nadd(a, b) { return a + b; }
const person = Person("Ada", 36);
const older = olderPerson(person);
if (person.age !== 36 || older.name !== "Ada" || older.age !== 37) throw new Error("synonym");
if (Age(36) !== 36) throw new Error("identity");
if (olderAge(36) !== 37) throw new Error("age");
"#,
    );
}

#[test]
fn javascript_runs_clauses() {
    let code = js(
        ".foreign at ( (Array a) Num -- a ) ;\n\n.data Maybe a | Nothing | Just a ;\n\n.def second ( (Maybe (Array Num)) -- Num )\n  Nothing -> drop 0,\n  Just -> Just>> 0 at\n;\n",
    );
    assert!(code.contains("at("), "{code}");
    assert!(!code.contains("function at"), "{code}");
    run(
        r#"
.foreign isub ( Int Int -- Int ) ;
.foreign imul ( Int Int -- Int ) ;
.foreign idiv ( Int Int -- Int ) ;
.foreign iadd ( Int Int -- Int ) ;
.foreign at ( (Array a) Num -- a ) ;

.data Maybe a | Nothing | Just a ;

.def toString ( Bool -- Str )
  true -> drop "true",
  false -> drop "false"
;

.def fact ( Int -- Int )
  0n -> drop 1n,
  _ -> dup 1n isub fact imul
;

.def mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )
  Nothing _ -> drop2 Nothing,
  Just _ -> [ Just>> ] dip call Just
;

.def divInt ( Int Int -- (Maybe Int) )
  _ 0n -> drop2 Nothing,
  _ _ -> idiv Just
;

.def fromMaybe ( a. a (Maybe a) -- a )
  _ Nothing -> drop,
  _ Just -> Just>> nip
;

.def flatten ( a. (Maybe (Maybe a)) -- (Maybe a) )
  Nothing -> drop Nothing,
  (Just Nothing) -> drop Nothing,
  (Just Just) -> Just>> Just>> Just
;

.def fromJust ( (Maybe Int) -- Int )
  Nothing -> drop 0n,
  Just -> Just>>
;

.def isJust ( a. (Maybe a) -- Bool )
  Nothing -> drop false,
  Just -> drop true
;

.def swapped ( a b. a b -- b a )
  _ _ -> swap
;

.def bump ( Int -- Int )
  0n -> drop 1n,
  _ -> .n : [ n 1n iadd ] call
;

.newtype Age = Num ;

.def years ( Age -- Num )
  Age -> Age>>
;

.def second ( (Maybe (Array Num)) -- Num )
  Nothing -> drop 0,
  Just -> Just>> 0 at
;

.def isEmpty ( (Array a) -- Bool )
  <> -> drop true,
  _ -> drop false
;

.def takeFive ( (Array Int) -- Int )
  < 0n 1n _ _ _ > -> dup 2 at swap 3 at imul,
  _ -> drop 0n
;

.def onlyJust ( (Array (Maybe Int)) -- Int )
  < Just > -> 0 at fromJust,
  _ -> drop 0n
;

.def nested ( (Array (Array Num)) -- Num )
  < < _ > > -> 0 at 0 at,
  _ -> drop 0
;
"#,
        r#"
function isub(a, b) { return a - b; }
function imul(a, b) { return a * b; }
function idiv(a, b) { return a / b; }
function iadd(a, b) { return a + b; }
function at(arr, i) { return arr[i]; }
const double = (n) => n + n;
if (toString(true) !== "true" || toString(false) !== "false") throw new Error("bool");
if (fact(0n) !== 1n || fact(5n) !== 120n) throw new Error("fact " + fact(5n));
if (mapMaybe(Nothing, double).$$tag !== "Nothing") throw new Error("map nothing");
const mapped = mapMaybe(Just(21n), double);
if (mapped.$$tag !== "Just" || mapped.value !== 42n) throw new Error("map just");
if (divInt(4n, 0n).$$tag !== "Nothing") throw new Error("div zero");
const quarter = divInt(4n, 2n);
if (quarter.$$tag !== "Just" || quarter.value !== 2n) throw new Error("div");
if (fromMaybe(1n, Nothing) !== 1n) throw new Error("from nothing");
if (fromMaybe(1n, Just(2n)) !== 2n) throw new Error("from just");
if (flatten(Nothing).$$tag !== "Nothing") throw new Error("flat nothing");
if (flatten(Just(Nothing)).$$tag !== "Nothing") throw new Error("flat just nothing");
const flat = flatten(Just(Just(3n)));
if (flat.$$tag !== "Just" || flat.value !== 3n) throw new Error("flat just just");
if (fromJust(Nothing) !== 0n) throw new Error("fromJust nothing");
if (fromJust(Just(4n)) !== 4n) throw new Error("fromJust");
if (isJust(Nothing) !== false || isJust(Just(1n)) !== true) throw new Error("isJust");
const pair = swapped(1n, 2n);
if (pair[0] !== 2n || pair[1] !== 1n) throw new Error("swap");
if (bump(0n) !== 1n || bump(4n) !== 5n) throw new Error("bump");
if (years(41) !== 41) throw new Error("age");
if (second(Nothing) !== 0) throw new Error("second nothing");
if (second(Just([9, 8])) !== 9) throw new Error("second");
if (isEmpty([]) !== true || isEmpty([1]) !== false) throw new Error("empty");
if (takeFive([0n, 1n, 2n, 3n, 4n]) !== 6n) throw new Error("take five " + takeFive([0n, 1n, 2n, 3n, 4n]));
if (takeFive([1n, 2n, 3n, 4n, 5n]) !== 0n) throw new Error("take other");
if (takeFive([]) !== 0n) throw new Error("take empty");
if (takeFive([0n, 1n, 2n, 3n, 4n, 5n]) !== 0n) throw new Error("take long");
if (onlyJust([Just(4n)]) !== 4n) throw new Error("just");
if (onlyJust([Nothing]) !== 0n || onlyJust([]) !== 0n) throw new Error("just miss");
if (nested([[7]]) !== 7) throw new Error("nested");
if (nested([[]]) !== 0 || nested([]) !== 0 || nested([[1, 2]]) !== 0) throw new Error("nested miss");
"#,
    );
    assert_eq!(
        js_err(".def bad ( Int -- Int ) 0n -> drop 1n ;\n"),
        "non-exhaustive match: Int"
    );
}

#[test]
fn javascript_runs_named_field_patterns() {
    let code = js(
        ".data Person .name Str .year Int ;\n\n.def nameOf ( Person -- Str ) Person -> name>> ;\n",
    );
    assert!(code.contains(".name"), "{code}");
    assert!(!code.contains(".value"), "{code}");
    run(
        r#"
.data Person .name Str .year Int ;

.def nameOf ( Person -- Str ) Person -> name>> ;

.def born ( Person -- Str )
  (Person _ 1815n) -> name>>,
  (Person _ _) -> name>>
;
"#,
        r#"
const ada = Person("Ada", 36n);
if (nameOf(ada) !== "Ada") throw new Error("name");
if (born(Person("Ada", 1815n)) !== "Ada") throw new Error("ada");
if (born(Person("Grace", 1906n)) !== "Grace") throw new Error("grace");
"#,
    );
}

#[test]
fn a_method_constraint_is_passed_at_the_call() {
    run(
        r#"
.class Comparable a .eq ( a a -- Bool ) ;

.def eqInt ( Int Int -- Bool ) drop drop true ;

.impl Comparable Int .eq eqInt ;

.class Wrappable f .wrap ( a -- (f a) ) ;

.data Box a | Mk a ;

.def wrapBox ( a -- (Box a) ) Mk ;

.impl Wrappable Box .wrap wrapBox ;

.class Walk t .step ( f. Wrappable f => (t Int) -- (f (t Int)) ) ;

.def stepBox ( f. Comparable Int, Wrappable f => (Box Int) -- (f (Box Int)) ) wrap ;

.impl Walk Box .step stepBox ;

.def use ( (Box Int) -- (Box (Box Int)) ) step ;
.def usePoly ( t f. Walk t, Wrappable f => (t Int) -- (f (t Int)) ) step ;
.def useVia ( (Box Int) -- (Box (Box Int)) ) usePoly ;
"#,
        r#"
const once = use(Mk(1n));
if (once.$$tag !== "Mk" || once.value.$$tag !== "Mk" || once.value.value !== 1n) {
  throw new Error("use " + JSON.stringify(once));
}
const twice = useVia(Mk(2n));
if (twice.$$tag !== "Mk" || twice.value.$$tag !== "Mk" || twice.value.value !== 2n) {
  throw new Error("via " + JSON.stringify(twice));
}
"#,
    );
}

#[test]
fn javascript_runs_a_place() {
    let source = r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;

.var base ( Num ) 10 ;

.def seed ( -- Num ) base ;

.val scale ( Num ) seed ;

.def bumped ( -- Num )
  base 1 nadd dup .base =
;

.def localScoped ( Num -- Num Num )
  0 .acc :
  acc swap .acc =
  acc
;

.def outer ( -- Num ) base ;
.def scaled ( -- Num ) scale ;
"#;
    let code = js(source);
    assert!(code.contains("let ply$var$base;"), "{code}");
    assert!(code.contains("export function base()"), "{code}");
    assert!(code.contains("export function ply_set_base("), "{code}");
    assert!(code.contains("function ply$init()"), "{code}");
    assert!(code.contains("ply$init();"), "{code}");
    run(
        source,
        r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
if (base() !== 10) throw new Error("init " + base());
if (scale() !== 10) throw new Error("scale init " + scale());
const [before, after] = localScoped(42);
if (before !== 0 || after !== 42) throw new Error("local " + [before, after]);
if (base() !== 10) throw new Error("local leaked " + base());
if (bumped() !== 11) throw new Error("bumped " + bumped());
if (base() !== 11) throw new Error("stored " + base());
if (outer() !== 11) throw new Error("outer " + outer());
if (scaled() !== 10) throw new Error("scale stayed " + scaled());
ply_set_base(25);
if (base() !== 25) throw new Error("setter " + base());
"#,
    );
}

#[test]
fn javascript_runs_quotation_arithmetic() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;
.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;

.data Person .name Str .age Num ;
.data Box .inner Person .tag Num ;

.def dup2Call ( Num (Num -- Num) -- Num (Num -- Num) Num ) dup2 call ;
.def dup2Lit ( Num -- Num (Num -- Num) Num ) [ 10 nadd ] dup2 call ;
.def consCopy ( Num (Num -- Num) -- ( -- Num ) Num ) cons dup call ;
.def consTwice ( Num (Num -- Num) -- Num Num ) cons dup call swap call ;
.def dupConsZero ( Num -- ( -- Num ) ( -- Num Num ) ) [ 1 ] dup rot swap cons ;
.def multiCons ( Num Num Num -- Num ) [ nadd nadd ] cons cons cons call ;
.def nestedCall ( Num (Num -- Num) -- Num ) [ [ call ] call ] call ;
.def compose ( a b c. (a -- b) (b -- c) -- (a -- c) ) .g : .f : [ f call g call ] ;
.def composeCons ( a b c. (a -- b) (b -- c) -- (a -- c) ) [ [ call ] dip call ] cons cons ;
.def higher ( a b. ((a -- b) -- b) (a -- b) -- b ) swap call ;
.def useHigher ( -- Num ) [ 1 swap call ] [ 2 nadd ] higher ;
.def dropAsNip ( -- (Num Num -- Num) ) [ drop ] ;
.def liftParam ( (Num -- ) -- (Num Num -- Num) ) dup drop ;
.def liftBoth ( -- (Num -- ) (Num Num -- Num) ) [ drop ] dup ;
.def liftQuote ( Num -- (Num -- Num Num) ) quote ;
.def run2 ( Num Num (Num Num -- Num) -- Num ) call ;
.def passLifted ( (Num -- ) -- Num ) 10 20 rot run2 ;
.def join1 ( Bool -- (Num Num -- Num) ) [ [ drop ] ] [ [ nip ] ] if ;
.def join2 ( Bool -- (Num Num -- Num) ) [ [ nip ] ] [ [ drop ] ] if ;
.def dynChoose ( Num Num Bool (Num -- ) (Num Num -- Num) -- Num ) [ if ] cons cons call ;
.def arrFns ( -- (Array (Num Num -- Num)) ) < [ drop ] [ nip ] > ;
.def chainField ( Box -- Str ) [ inner>> name>> ] call ;
.def getter ( -- (Person -- Str) ) [ name>> ] ;
.def allNames ( (Array Person) -- (Array Str) ) [ name>> ] amap ;
.def bumpAge ( Person -- Person ) [ dup age>> 1 nadd >>age ] call ;

.foreign nsub ( Num Num -- Num ) ;
.foreign ngt ( Num Num -- Bool ) ;

.def loopRec ( a (a -- Bool) (a -- a) -- a )
  [ dup2 call ] dip swap
  [ swapd [ call ] keep swapd loopRec ]
  [ drop2 ] if
;

.def countDown ( Num -- Num ) [ 0 ngt ] [ 1 nsub ] loopRec ;
.def dupCallFn ( -- (( -- Bool ) -- ( -- Bool ) Bool) ) [ dup call ] ;

.class Boxable f .wrap ( a -- (f a) ) ;

.impl Boxable Array .wrap wrapArr ;

.foreign wrapArr ( a -- (Array a) ) ;
.foreign aconcat ( (Array a) (Array a) -- (Array a) ) ;

.def dipResolvesClass ( Num (Array Num) -- (Array Num) )
  [ [ wrap ] call ] dip aconcat
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
function nsub(a, b) { return a - b; }
function ngt(a, b) { return a > b; }
function amap(xs, f) { return xs.map(f); }
function wrapArr(x) { return [x]; }
function aconcat(a, b) { return a.concat(b); }

const [d0, df, d1] = dup2Call(5, (x) => x * 2);
if (d0 !== 5 || d1 !== 10 || df(7) !== 14) throw new Error("dup2Call");

const [l0, lf, l1] = dup2Lit(5);
if (l0 !== 5 || l1 !== 15 || lf(2) !== 12) throw new Error("dup2Lit");

const [cf, cv] = consCopy(5, (x) => x + 3);
if (cv !== 8 || cf() !== 8) throw new Error("consCopy");

const [t0, t1] = consTwice(5, (x) => x + 3);
if (t0 !== 8 || t1 !== 8) throw new Error("consTwice");

const [z0, z1] = dupConsZero(42);
if (z0() !== 1) throw new Error("dupConsZero z0 " + z0());
const [za, zb] = z1();
if (za !== 42 || zb !== 1) throw new Error("dupConsZero z1 " + [za, zb]);

if (multiCons(1, 2, 3) !== 6) throw new Error("multiCons");
if (nestedCall(4, (x) => x + 5) !== 9) throw new Error("nestedCall");

const c1 = compose((x) => x + 1, (x) => x * 3);
if (c1(4) !== 15) throw new Error("compose " + c1(4));

const c2 = composeCons((x) => x + 1, (x) => x * 3);
if (c2(4) !== 15) throw new Error("composeCons " + c2(4));

if (useHigher() !== 3) throw new Error("useHigher " + useHigher());
if (dropAsNip()(10, 20) !== 10) throw new Error("dropAsNip");

let seen = 0;
const lifted = liftParam((x) => { seen = x; });
if (lifted(10, 20) !== 10 || seen !== 20) throw new Error("liftParam " + seen);

const [lb0, lb1] = liftBoth();
if (lb0(99) !== undefined || lb1(10, 20) !== 10) throw new Error("liftBoth");

const [lq0, lq1] = liftQuote(99)(10);
if (lq0 !== 10 || lq1 !== 99) throw new Error("liftQuote " + [lq0, lq1]);

let seen2 = 0;
if (passLifted((x) => { seen2 = x; }) !== 10 || seen2 !== 20) throw new Error("passLifted " + seen2);

if (join1(true)(10, 20) !== 10 || join1(false)(10, 20) !== 20) throw new Error("join1");
if (join2(true)(10, 20) !== 20 || join2(false)(10, 20) !== 10) throw new Error("join2");

let seen3 = 0;
const rTrue = dynChoose(10, 20, true, (x) => { seen3 = x; }, (a, b) => b);
const rFalse = dynChoose(10, 20, false, (x) => { seen3 = x; }, (a, b) => b);
if (rTrue !== 10 || seen3 !== 20 || rFalse !== 20) throw new Error("dynChoose");

const fns = arrFns();
if (fns[0](10, 20) !== 10 || fns[1](10, 20) !== 20) throw new Error("arrFns");

const ada = Person("Ada", 36);
const bob = Person("Bob", 40);
if (chainField(Box(ada, 1)) !== "Ada") throw new Error("chainField");
if (getter()(ada) !== "Ada") throw new Error("getter");
if (allNames([ada, bob]).join(",") !== "Ada,Bob") throw new Error("allNames");
if (bumpAge(ada).age !== 37 || ada.age !== 36) throw new Error("bumpAge");
if (countDown(5) !== 0 || countDown(0) !== 0 || countDown(-2) !== -2) throw new Error("countDown");
const [dcFn, dcRes] = dupCallFn()(() => true);
if (dcRes !== true || dcFn() !== true) throw new Error("dupCallFn");
if (dipResolvesClass(1, [2, 3]).join(",") !== "1,2,3") throw new Error("dipResolvesClass");
"#,
    );
}

#[test]
fn javascript_runs_constructor_unpack_and_instance_context() {
    let code = js(".newtype Sum a = a ;\n\n.def unSum ( (Sum a) -- a ) Sum>> ;\n");
    assert!(!code.contains(".value"), "{code}");
    assert!(!code.contains("$$tag"), "{code}");

    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign iadd ( Int Int -- Int ) ;
.foreign foldl ( (Array a) b (b a -- b) -- b ) ;

.class Number a .add ( a a -- a ) .zero ( -- a ) ;

.def zeroNum ( -- Num ) 0 ;
.def zeroInt ( -- Int ) 0n ;

.impl Number Num .add nadd .zero zeroNum ;
.impl Number Int .add iadd .zero zeroInt ;

.class Semigroup a .concat ( a a -- a ) ;
.class Semigroup a => Monoid a .empty ( -- a ) ;

.newtype Sum a = a ;

.def concatSum ( Number a => (Sum a) (Sum a) -- (Sum a) )
  [ Sum>> ] dip Sum>> add Sum
;

.def emptySum ( Number a => -- (Sum a) ) zero Sum ;

.impl Number a => Semigroup, Monoid (Sum a)
  .concat concatSum
  .empty emptySum
;

.def foldMap ( Monoid m => (Array a) (a -- m) -- m )
  .f : empty [ f call concat ] foldl
;

.def sumNums ( (Array Num) -- Num ) [ Sum ] foldMap Sum>> ;
.def sumInts ( (Array Int) -- Int ) [ Sum ] foldMap Sum>> ;
.def emptyNum ( -- Num ) empty Sum>> ;

.data Pair a b .fst a .snd b ;
.data Box a | Box a ;
.data Token | Token ;
.data Maybe a | Nothing | Just a ;

.def addPair ( (Pair Num Num) -- Num ) Pair>> nadd ;
.def unbox ( (Box Str) -- Str ) Box>> ;
.def consumeToken ( Num Token -- Num ) Token>> ;

.def orZero ( (Maybe Num) -- Num )
  Nothing -> drop 0,
  Just -> Just>>
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function iadd(a, b) { return a + b; }
function foldl(xs, init, f) { let acc = init; for (const x of xs) acc = f(acc, x); return acc; }

if (sumNums([1, 2, 3, 4]) !== 10) throw new Error("sumNums");
if (sumNums([]) !== 0) throw new Error("sumNums empty");
if (sumInts([10n, 20n, 30n]) !== 60n) throw new Error("sumInts");
if (emptyNum() !== 0) throw new Error("emptyNum");
if (addPair(Pair(3, 4)) !== 7) throw new Error("addPair");
if (unbox(Box("hi")) !== "hi") throw new Error("unbox");
if (consumeToken(9, Token) !== 9) throw new Error("consumeToken");
if (orZero(Nothing) !== 0 || orZero(Just(42)) !== 42) throw new Error("orZero");
"#,
    );
}

#[test]
fn javascript_runs_newtype_instance_forwarding() {
    // Concrete forwarded call emits a direct call to `neq` with zero wrapper overhead.
    let code = js("\
.foreign neq ( Num Num -- Bool ) ;
.class Eq a .eq ( a a -- Bool ) ;
.impl Eq Num .eq neq ;
.newtype Age = Num ;
.impl Eq Age == ;
.def sameAge ( Age Age -- Bool ) eq ;
");
    assert!(code.contains("neq(v0, v1)"), "{code}");
    assert!(!code.contains("$$tag"), "{code}");

    run(
        r#"
.foreign neq ( Num Num -- Bool ) ;
.foreign ncmp ( Num Num -- Num ) ;
.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;
.foreign nadd ( Num Num -- Num ) ;

.class Eq a .eq ( a a -- Bool ) ;

.class Eq a => Ord a .compare ( a a -- Num ) ;

.impl Eq Num .eq neq ;
.impl Ord Num .compare ncmp ;

.class Functor f .map ( (f a) (a -- b) -- (f b) ) ;

.impl Functor Array .map amap ;

.newtype Age = Num ;
.impl Eq, Ord Age == ;

.newtype Sum a = a ;
.impl Eq a => Eq (Sum a) == ;
.impl Ord a => Ord (Sum a) == ;

.newtype Stack a = Array a ;
.impl Functor Stack == ;

.def eqViaOrd ( Ord a => a a -- Bool ) eq ;
.def cmpViaOrd ( Ord a => a a -- Num ) compare ;
.def checkAge ( Age Age -- Bool Num ) dup2 eqViaOrd [ cmpViaOrd ] dip swap ;
.def checkSumPoly ( Ord a => (Sum a) (Sum a) -- Bool Num ) dup2 eqViaOrd [ cmpViaOrd ] dip swap ;
.def checkSumNum ( (Sum Num) (Sum Num) -- Bool Num ) checkSumPoly ;
.def incStack ( (Stack Num) -- (Stack Num) ) [ 1 nadd ] map ;

' Custom superclass (`Eq`) with forwarded subclass (`Ord ==`): concrete and polymorphic.
.newtype Custom a = a ;

.def alwaysFalse ( (Custom a) (Custom a) -- Bool ) drop drop false ;

.impl Eq (Custom a) .eq alwaysFalse ;

.impl Ord a => Ord (Custom a) == ;

.def checkCustomConcrete ( (Custom Num) (Custom Num) -- Bool Num ) dup2 eqViaOrd [ cmpViaOrd ] dip swap ;
.def checkCustomPoly ( Ord a => (Custom a) (Custom a) -- Bool Num ) dup2 eqViaOrd [ cmpViaOrd ] dip swap ;
.def runCustomPoly ( (Custom Num) (Custom Num) -- Bool Num ) checkCustomPoly ;
"#,
        r#"
function neq(a, b) { return a === b; }
function ncmp(a, b) { return a < b ? -1 : a > b ? 1 : 0; }
function amap(xs, f) { return xs.map(f); }
function nadd(a, b) { return a + b; }

const [aeq, acmp] = checkAge(Age(5), Age(5));
if (aeq !== true || acmp !== 0) throw new Error("age eq");
const [aeq2, acmp2] = checkAge(Age(2), Age(9));
if (aeq2 !== false || acmp2 !== -1) throw new Error("age lt");

const [seq, scmp] = checkSumNum(Sum(7), Sum(7));
if (seq !== true || scmp !== 0) throw new Error("sum eq");
const [seq2, scmp2] = checkSumNum(Sum(9), Sum(3));
if (seq2 !== false || scmp2 !== 1) throw new Error("sum gt");

const st = incStack(Stack([1, 2, 3]));
if (st.join(",") !== "2,3,4") throw new Error("stack " + st);

const [ceq, ccmp] = checkCustomConcrete(Custom(5), Custom(5));
if (ceq !== false || ccmp !== 0) throw new Error("custom concrete " + [ceq, ccmp]);
const [peq, pcmp] = runCustomPoly(Custom(5), Custom(5));
if (peq !== false || pcmp !== 0) throw new Error("custom poly " + [peq, pcmp]);
const [peq2, pcmp2] = runCustomPoly(Custom(2), Custom(8));
if (peq2 !== false || pcmp2 !== -1) throw new Error("custom poly lt " + [peq2, pcmp2]);
"#,
    );
}

#[test]
fn javascript_runs_local_mutable_variables() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;
.foreign forEach ( (Array a) (a -- ) -- ) ;

' Snapshot semantics: pushing `x` captures its value at that point before `.x =`.
.def snapshot ( -- Num Num )
  0 .x :
  x
  1 .x =
  x
;

' Explicit type annotation on local variable plus multiple updates.
.def annotated ( Num -- Num Num Num )
  .v ( Num ) :
  v
  v 10 nadd .v =
  v
  v 2 nmul .v =
  v
;

' Mutation inside `if` branches (both branches mutate, and one-sided mutation).
.def branchMutate ( Bool -- Num )
  10 .x :
  [ 20 .x = ] [ 30 .x = ] if
  x
;

.def oneBranchMutate ( Bool -- Num )
  5 .x :
  [ x 7 nadd .x = ] [ ] if
  x
;

' Capture and mutate a local variable from a quotation passed to a higher-order word.
.def sumViaVar ( (Array Num) -- Num )
  0 .total :
  [ total nadd .total = ] forEach
  total
;

' Return a stateful closure capturing and mutating a local variable across invocations.
.def makeCounter ( Num -- ( -- Num ) )
  .n :
  [ n dup 1 nadd .n = ]
;

' Two closures sharing one local variable (increment and read).
.def makeCell ( Num -- (Num -- ) ( -- Num ) )
  .cell :
  [ cell nadd .cell = ]
  [ cell ]
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
function forEach(xs, f) { for (const x of xs) f(x); }

const [s0, s1] = snapshot();
if (s0 !== 0 || s1 !== 1) throw new Error("snapshot " + [s0, s1]);

const [a0, a1, a2] = annotated(5);
if (a0 !== 5 || a1 !== 15 || a2 !== 30) throw new Error("annotated " + [a0, a1, a2]);

if (branchMutate(true) !== 20) throw new Error("branch true");
if (branchMutate(false) !== 30) throw new Error("branch false");
if (oneBranchMutate(true) !== 12) throw new Error("oneBranch true");
if (oneBranchMutate(false) !== 5) throw new Error("oneBranch false");

if (sumViaVar([]) !== 0) throw new Error("sum empty");
if (sumViaVar([1, 2, 3, 4]) !== 10) throw new Error("sum " + sumViaVar([1, 2, 3, 4]));

const c1 = makeCounter(10);
const c2 = makeCounter(100);
if (c1() !== 10 || c1() !== 11 || c1() !== 12) throw new Error("counter c1");
if (c2() !== 100 || c2() !== 101) throw new Error("counter c2");
if (c1() !== 13) throw new Error("counter c1 isolated");

const [addCell, readCell] = makeCell(7);
if (readCell() !== 7) throw new Error("cell init");
addCell(5);
if (readCell() !== 12) throw new Error("cell after add");
addCell(8);
if (readCell() !== 20) throw new Error("cell after add2");
"#,
    );
}

#[test]
fn javascript_runs_module_mutable_variables() {
    let source = r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;

.var counter ( Num ) 0 ;
.var step ( Num ) 10 ;

.def inc ( -- Num )
  counter step nadd dup .counter =
;

.def reset ( Num -- )
  .counter =
;

.def makeStepper ( -- ( -- Num ) )
  [ counter 1 nadd dup .counter = ]
;

.def snapshotMod ( -- Num Num )
  counter
  counter 5 nadd .counter =
  counter
;
"#;
    let code = js(source);
    assert!(code.contains("let ply$var$counter;"), "{code}");
    assert!(code.contains("export function counter()"), "{code}");
    assert!(code.contains("export function ply_set_counter("), "{code}");
    assert!(code.contains("function ply$init()"), "{code}");
    assert!(code.contains("ply$init();"), "{code}");

    run(
        source,
        r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }

if (counter() !== 0) throw new Error("init counter");
if (step() !== 10) throw new Error("init step");
if (inc() !== 10) throw new Error("inc1");
if (inc() !== 20) throw new Error("inc2");
if (counter() !== 20) throw new Error("counter after inc");

const [before, after] = snapshotMod();
if (before !== 20 || after !== 25) throw new Error("snapshotMod " + [before, after]);

const stepper = makeStepper();
if (stepper() !== 26 || stepper() !== 27) throw new Error("stepper");

reset(100);
if (counter() !== 100) throw new Error("reset");
ply_set_step(3);
if (inc() !== 103) throw new Error("after ply_set_step");
"#,
    );
}

#[test]
fn javascript_runs_local_recursive_and_capturing_words() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nsub ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;
.foreign nle ( Num Num -- Bool ) ;
.foreign iadd ( Int Int -- Int ) ;

' Local recursive helper word (tail-recursive accumulator style).
.def factLocal ( Num -- Num )
  .def loop ( Num Num -- Num )
    over 1 nle
    [ nip ]
    [ over nmul [ 1 nsub ] dip loop ]
    if
  ;
  1 loop
;

' Local recursive word using match clauses.
.def triSum ( Num -- Num )
  .def go ( Num Num -- Num )
    0 _ -> nip,
    _ _ -> .acc : .n : n 1 nsub acc n nadd go
  ;
  0 go
;

' Local word capturing an outer local variable and an outer mutable variable.
.def scaledAccum ( Num -- Num Num )
  .k :
  0 .acc :
  .def addScaled ( Num -- )
    k nmul acc nadd .acc =
  ;
  2 addScaled
  3 addScaled
  acc
  4 addScaled
  acc
;

' Local word inside a polymorphic word capturing a class constraint.
.class Number a .add ( a a -- a ) ;
.impl Number Num .add nadd ;
.impl Number Int .add iadd ;

.def quadruple ( a. Number a => a -- a )
  .def twice ( a -- a ) dup add ;
  twice twice
;

.def quadNum ( Num -- Num ) quadruple ;
.def quadInt ( Int -- Int ) quadruple ;

' Local recursive word using an outer class constraint.
.def repeatAdd ( a. Number a => a Num -- a )
  .count : .base :
  .def step ( a Num -- a )
    _ 0 -> drop,
    _ _ -> .n : .acc : acc base add n 1 nsub step
  ;
  base count step
;

.def repNum ( Num Num -- Num ) repeatAdd ;
.def repInt ( Int Num -- Int ) repeatAdd ;
"#,
        r#"
function nadd(a, b) { return a + b; }
function nsub(a, b) { return a - b; }
function nmul(a, b) { return a * b; }
function nle(a, b) { return a <= b; }
function iadd(a, b) { return a + b; }

if (factLocal(0) !== 1) throw new Error("fact0");
if (factLocal(5) !== 120) throw new Error("fact5 " + factLocal(5));
if (triSum(0) !== 0) throw new Error("tri0");
if (triSum(5) !== 15) throw new Error("tri5 " + triSum(5));

const [mid, fin] = scaledAccum(10);
if (mid !== 50 || fin !== 90) throw new Error("scaledAccum " + [mid, fin]);

if (quadNum(3) !== 12) throw new Error("quadNum " + quadNum(3));
if (quadInt(3n) !== 12n) throw new Error("quadInt " + quadInt(3n));

if (repNum(5, 3) !== 20) throw new Error("repNum " + repNum(5, 3));
if (repInt(5n, 3) !== 20n) throw new Error("repInt " + repInt(5n, 3));
"#,
    );
}

#[test]
fn javascript_runs_top_level_stack_computed_words() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;

' Top-level stack-computed word built with `cons`.
.def add1 ( Num -- Num ) = 1 [ nadd ] cons ;

' Top-level stack-computed word built from multiple `cons` calls: x -> x 2 3 nmul nadd = x + 6.
.def add6 ( Num -- Num ) = 2 3 [ nmul nadd ] cons cons ;

' Top-level word calling top-level stack-computed words.
.def useTop ( Num -- Num ) add1 add6 ;
"#,
        r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }

if (add1(41) !== 42) throw new Error("add1 " + add1(41));
if (add6(10) !== 16) throw new Error("add6 " + add6(10));
if (useTop(4) !== 11) throw new Error("useTop " + useTop(4));
"#,
    );
}

#[test]
fn javascript_runs_local_stack_computed_words() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;

' Local stack-computed words capturing stack values and outer bindings.
.def makeAndUseLocal ( Num Num -- Num )
  .b : .a :
  .def addA ( Num -- Num ) = a [ nadd ] cons ;
  .def mulB ( Num -- Num ) = b [ nmul ] cons ;
  10 addA mulB
;

' Local stack-computed word closing over a local mutable variable snapshot.
.def localConsSnapshot ( Num -- Num Num )
  .x :
  .def addOld ( Num -- Num ) = x [ nadd ] cons ;
  100 .x =
  5 addOld
  x
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }

if (makeAndUseLocal(5, 3) !== 45) throw new Error("local " + makeAndUseLocal(5, 3));
const [r0, r1] = localConsSnapshot(7);
if (r0 !== 12 || r1 !== 100) throw new Error("snapshot " + [r0, r1]);
"#,
    );
}

#[test]
fn javascript_runs_local_sum_data_and_distinct_ctor_newtype() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign foldl ( (Array a) b (b a -- b) -- b ) ;

' Local sum type inside a word with match.
.def classifySum ( (Array Num) -- Num )
  .data Acc | Empty | Running Num ;
  Empty [
    Empty _ -> nip Running,
    Running _ -> [ Running>> ] dip nadd Running
  ] foldl
  [ Empty -> drop 0, Running -> Running>> ] call
;

' Local newtype with distinct constructor name (type name != ctor name).
.def sumWithDistinctNewtype ( (Array Num) -- Num )
  .newtype Total | MkTotal Num ;
  0 MkTotal [
    MkTotal _ -> [ MkTotal>> ] dip nadd MkTotal
  ] foldl
  MkTotal>>
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function foldl(xs, init, f) { let acc = init; for (const x of xs) acc = f(acc, x); return acc; }

if (classifySum([]) !== 0) throw new Error("classify empty");
if (classifySum([3, 4, 5]) !== 12) throw new Error("classify sum " + classifySum([3, 4, 5]));

if (sumWithDistinctNewtype([]) !== 0) throw new Error("newtype empty");
if (sumWithDistinctNewtype([10, 20, 30]) !== 60) throw new Error("newtype sum " + sumWithDistinctNewtype([10, 20, 30]));
"#,
    );
}

#[test]
fn javascript_runs_local_data_and_newtypes() {
    run(
        r#"
.foreign scat ( Str Str -- Str ) ;
.foreign nadd ( Num Num -- Num ) ;
.foreign foldl ( (Array a) b (b a -- b) -- b ) ;

.class Semigroup a .concat ( a a -- a ) ;
.class Semigroup a => Monoid a .empty ( -- a ) ;

.impl Semigroup Str .concat scat ;
.impl Monoid Str .empty [ "" ] ;

' `intercalate`-style word with a local product data type using field access, update, match, and unpack.
.def intercalate ( m. Monoid m => (Array m) m -- m )
  .sep : .xs :
  .data Store .isEmpty Bool .value m ;
  xs true empty Store [
    .x : .s :
    s isEmpty>>
    [ false x Store ]
    [ s dup value>> sep concat x concat >>value ]
    if
  ] foldl
  Store>> nip
;

.def joinWords ( (Array Str) Str -- Str ) intercalate ;

' Local newtype inside a word with constructor, unpack, and pattern match.
.def sumWithNewtype ( (Array Num) -- Num )
  .newtype Total = Num ;
  0 Total [
    Total _ -> [ Total>> ] dip nadd Total
  ] foldl
  Total>>
;
"#,
        r#"
function scat(a, b) { return a + b; }
function nadd(a, b) { return a + b; }
function foldl(xs, init, f) { let acc = init; for (const x of xs) acc = f(acc, x); return acc; }

if (joinWords([], ",") !== "") throw new Error("join empty");
if (joinWords(["a"], ",") !== "a") throw new Error("join one");
if (joinWords(["a", "b", "c"], ", ") !== "a, b, c") throw new Error("join three " + joinWords(["a", "b", "c"], ", "));

if (sumWithNewtype([]) !== 0) throw new Error("newtype empty");
if (sumWithNewtype([10, 20, 30]) !== 60) throw new Error("newtype sum " + sumWithNewtype([10, 20, 30]));
"#,
    );
}

#[test]
fn javascript_runs_first_class_match_quotations() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign amap ( (Array a) (a -- b) -- (Array b) ) ;

.data Maybe a | Nothing | Just a ;

' Pass a first-class match quotation to a higher-order word.
.def incAll ( (Array (Maybe Num)) -- (Array Num) )
  [ Just -> Just>> 1 nadd, Nothing -> drop 0 ] amap
;

' Pass a match quotation to a user-defined higher-order word that invokes it with `call`.
.def applyToMaybe ( a b. (Maybe a) ((Maybe a) -- b) -- b ) call ;

.def unwrapOrInc ( (Maybe Num) -- Num )
  [ Just -> Just>> 1 nadd, Nothing -> drop 0 ] applyToMaybe
;

' Return a match quotation from a word so JS can invoke it directly.
.def matcher ( Num -- ((Maybe Num) -- Num) )
  .fallback :
  [ Just -> Just>>, Nothing -> drop fallback ]
;

' Multi-slot match quotation invoked with `call`.
.def combine ( Num Num -- Num )
  [ 0 _ -> nip, _ 0 -> drop, _ _ -> nadd ] call
;

' Match quotation capturing and mutating an outer local variable.
.def countJusts ( (Array (Maybe Num)) -- (Array Num) Num )
  0 .seen :
  [
    Just -> seen 1 nadd .seen = Just>>,
    Nothing -> drop 0
  ] amap
  seen
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function amap(xs, f) { return xs.map(f); }

if (incAll([Just(1), Nothing, Just(9)]).join(",") !== "2,0,10") throw new Error("incAll");
if (unwrapOrInc(Just(4)) !== 5 || unwrapOrInc(Nothing) !== 0) throw new Error("unwrapOrInc");

const m = matcher(99);
if (m(Just(7)) !== 7 || m(Nothing) !== 99) throw new Error("matcher");

if (combine(0, 5) !== 5 || combine(8, 0) !== 8 || combine(3, 4) !== 7) throw new Error("combine");

const [vals, count] = countJusts([Just(10), Nothing, Just(20), Nothing, Just(30)]);
if (vals.join(",") !== "10,0,20,0,30" || count !== 3) throw new Error("countJusts " + [vals, count]);
"#,
    );
}

#[test]
fn javascript_runs_inline_instance_quotations() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign neq ( Num Num -- Bool ) ;

.data Maybe a | Nothing | Just a ;
.newtype Sum a = a ;

.class Eq a .eq ( a a -- Bool ) ;
.class Number a .add ( a a -- a ) .zero ( -- a ) ;
.class Semigroup a .concat ( a a -- a ) ;
.class Semigroup a => Monoid a .empty ( -- a ) ;
.class Eq a => Tagged a ;

.impl Eq Bool
  .eq [
    true true -> drop2 true,
    false false -> drop2 true,
    _ _ -> drop2 false
  ]
;

.impl Eq Num .eq [ neq ] ;

.impl Eq a => Eq (Maybe a)
  .eq [
    Nothing Nothing -> drop2 true,
    Just Just -> [ Just>> ] bia eq,
    _ _ -> drop2 false
  ]
;

.impl Number Num
  .add [ nadd ]
  .zero [ 0 ]
;

.impl Number a => Semigroup, Monoid (Sum a)
  .concat [ [ Sum>> ] dip Sum>> add Sum ]
  .empty [ zero Sum ]
;

.impl Tagged Bool ;

.def eqBool ( Bool Bool -- Bool ) eq ;
.def eqMaybeBool ( (Maybe Bool) (Maybe Bool) -- Bool ) eq ;
.def eqTagged ( a. Tagged a => a a -- Bool ) eq ;
.def useTagged ( Bool Bool -- Bool ) eqTagged ;
.def sumTwo ( Num Num -- Num ) [ Sum ] bia concat Sum>> ;
.def emptySumNum ( -- Num ) empty Sum>> ;
"#,
        r#"
function nadd(a, b) { return a + b; }
function neq(a, b) { return a === b; }

if (eqBool(true, true) !== true || eqBool(false, false) !== true) throw new Error("eqBool same");
if (eqBool(true, false) !== false || eqBool(false, true) !== false) throw new Error("eqBool diff");

if (eqMaybeBool(Nothing, Nothing) !== true) throw new Error("eqMaybe nn");
if (eqMaybeBool(Just(true), Just(true)) !== true) throw new Error("eqMaybe jj");
if (eqMaybeBool(Just(true), Just(false)) !== false) throw new Error("eqMaybe jne");
if (eqMaybeBool(Just(true), Nothing) !== false) throw new Error("eqMaybe jn");
if (eqMaybeBool(Nothing, Just(false)) !== false) throw new Error("eqMaybe nj");

if (useTagged(true, true) !== true || useTagged(true, false) !== false) throw new Error("tagged");
if (sumTwo(12, 30) !== 42) throw new Error("sumTwo " + sumTwo(12, 30));
if (emptySumNum() !== 0) throw new Error("emptySumNum " + emptySumNum());
"#,
    );
}

#[test]
fn javascript_runs_top_level_code_in_source_order() {
    let source = r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign record ( Str -- ) ;
.foreign recordNum ( Num -- ) ;

.run "step-1" record ;

.var x ( Num ) 10 ;
.run x recordNum ;

.def bumpX ( Num -- ) x nadd .x = ;

.run 5 bumpX ;
.run x recordNum ;

.def addInitX ( Num -- Num ) = x [ nadd ] cons ;

.run "step-2" record ;
.run 20 .x = ;
.run x recordNum ;
"#;
    let code = js(source);
    assert!(code.contains("function ply$init()"), "{code}");
    assert!(code.contains("ply$init();"), "{code}");

    run(
        source,
        r#"
function log() {
  if (!globalThis.__events) globalThis.__events = [];
  return globalThis.__events;
}
function nadd(a, b) { return a + b; }
function record(s) { log().push(s); }
function recordNum(n) { log().push(String(n)); }

const got = log().join("|");
if (got !== "step-1|10|15|step-2|20") throw new Error("order " + got);
if (x() !== 20) throw new Error("final x " + x());
if (addInitX(7) !== 22) throw new Error("addInitX " + addInitX(7));
"#,
    );
}

#[test]
fn javascript_runs_throw_builtin_across_clauses_if_and_combinators() {
    let source = r#"
.data Maybe a | Just a | Nothing ;
.foreign nadd ( Num Num -- Num ) ;

.def fromJust ( ( Maybe a ) -- a )
  Just -> Just>>,
  _ -> "fromJust :: value is Nothing" throw
;

.def fail ( Str -- a ) throw ;

.def guard ( Bool Num -- Num )
  swap [ ] [ "guard failed" throw ] if
;

.def guardLeft ( Bool Num -- Num )
  swap [ "left failed" throw ] [ ] if
;

.def bothThrow ( Bool -- Num )
  [ "yes boom" throw ] [ "no boom" throw ] if
;

.def apply ( ( a -- b ) a -- b ) swap call ;

.def applyThrow ( Num -- Str )
  [ "applied boom" throw ] swap apply
;

.def inDip ( Num -- Num ) [ "dip boom" throw ] dip ;

.def inBi ( Num -- Num Num ) [ 1 nadd ] [ "bi boom" throw ] bi ;

.def deadAfter ( -- Num ) "stop here" throw 42 ;
"#;
    let code = js(source);
    assert!(code.contains("throw new Error("), "{code}");

    run(
        source,
        r#"
function nadd(a, b) { return a + b; }
function expectThrow(fn, expected) {
  let caught = null;
  try {
    fn();
  } catch (e) {
    caught = e;
  }
  if (!(caught instanceof Error) || caught.message !== expected) {
    throw new Error("expected Error(" + JSON.stringify(expected) + "), got " + caught);
  }
}

if (fromJust(Just(42)) !== 42) throw new Error("fromJust Just");
expectThrow(() => fromJust(Nothing), "fromJust :: value is Nothing");
expectThrow(() => fail("custom"), "custom");

if (guard(true, 7) !== 7) throw new Error("guard true");
expectThrow(() => guard(false, 7), "guard failed");

if (guardLeft(false, 9) !== 9) throw new Error("guardLeft false");
expectThrow(() => guardLeft(true, 9), "left failed");

expectThrow(() => bothThrow(true), "yes boom");
expectThrow(() => bothThrow(false), "no boom");

expectThrow(() => applyThrow(1), "applied boom");
expectThrow(() => inDip(1), "dip boom");
expectThrow(() => inBi(1), "bi boom");
expectThrow(() => deadAfter(), "stop here");
"#,
    );
}

#[test]
fn javascript_runs_pure_pattern_refinements_and_combinators() {
    run(
        r#"
.foreign nadd ( Num Num -- Num ) ;
.foreign nmul ( Num Num -- Num ) ;
.foreign neq ( Num Num -- Bool ) ;
.foreign at ( (Array a) Num -- a ) ;

.data Maybe a | Nothing | Just a ;
.data Pair a b .fst a .snd b ;

' Nested constructor pattern matching & recursive refinements.
.def deepUnwrap ( (Maybe (Maybe Num)) -- Num )
  ( Just ( Just 0 ) ) -> drop 100,
  ( Just ( Just _ ) ) -> Just>> Just>>,
  ( Just Nothing ) -> drop -1,
  Nothing -> drop 0
;

.def unwrapOrBump ( (Maybe Num) -- Num )
  ( Just 0 ) -> drop 100,
  Just -> Just>> 1 nadd,
  Nothing -> drop 0
;

.def nestedPairJust ( (Pair (Maybe Num) (Maybe Num)) -- Num )
  ( Pair Just Just ) -> Pair>> [ Just>> ] bia nadd,
  ( Pair Just Nothing ) -> Pair>> drop Just>>,
  ( Pair Nothing Just ) -> Pair>> nip Just>>,
  ( Pair Nothing Nothing ) -> drop 0
;

' Combinator refinement propagation: dip, bia, bis, keep.
.def mapJustDip ( (Maybe Num) (Num -- Num) -- (Maybe Num) )
  Just _ -> [ Just>> ] dip call Just,
  Nothing _ -> drop2 Nothing
;

.def eqMaybeNum ( (Maybe Num) (Maybe Num) -- Bool )
  Nothing Nothing -> drop2 true,
  Just Just -> [ Just>> ] bia neq,
  _ _ -> drop2 false
;

.def spreadMaybe ( (Maybe Num) (Maybe Num) -- Num Num )
  Just Nothing -> [ Just>> ] [ drop 0 ] bis,
  Nothing Just -> [ drop 0 ] [ Just>> ] bis,
  Just Just -> [ Just>> ] bia,
  Nothing Nothing -> drop2 0 0
;

.def keepJust ( (Maybe Num) -- Num (Maybe Num) )
  Just -> [ Just>> ] keep,
  Nothing -> 0 swap
;

' Non-mutating literal and array patterns.
.def keepZero ( Num -- Num )
  0 -> ,
  _ -> 10 nadd
;

.def keepPairArray ( (Array Num) -- (Array Num) Num )
  < 1 _ > -> dup 1 at,
  _ -> dup 0 at
;
"#,
        r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
function neq(a, b) { return a === b; }
function at(arr, i) { return arr[i]; }

if (deepUnwrap(Just(Just(0))) !== 100) throw new Error("deep 0");
if (deepUnwrap(Just(Just(42))) !== 42) throw new Error("deep 42");
if (deepUnwrap(Just(Nothing)) !== -1) throw new Error("deep just nothing");
if (deepUnwrap(Nothing) !== 0) throw new Error("deep nothing");

if (unwrapOrBump(Just(0)) !== 100) throw new Error("bump 0");
if (unwrapOrBump(Just(5)) !== 6) throw new Error("bump 5");
if (unwrapOrBump(Nothing) !== 0) throw new Error("bump nothing");

if (nestedPairJust(Pair(Just(3), Just(4))) !== 7) throw new Error("pair jj");
if (nestedPairJust(Pair(Just(9), Nothing)) !== 9) throw new Error("pair jn");
if (nestedPairJust(Pair(Nothing, Just(8))) !== 8) throw new Error("pair nj");
if (nestedPairJust(Pair(Nothing, Nothing)) !== 0) throw new Error("pair nn");

const dipped = mapJustDip(Just(21), (n) => n * 2);
if (dipped.$$tag !== "Just" || dipped.value !== 42) throw new Error("dip just");
if (mapJustDip(Nothing, (n) => n * 2).$$tag !== "Nothing") throw new Error("dip nothing");

if (eqMaybeNum(Nothing, Nothing) !== true) throw new Error("eq nn");
if (eqMaybeNum(Just(5), Just(5)) !== true) throw new Error("eq jj true");
if (eqMaybeNum(Just(5), Just(6)) !== false) throw new Error("eq jj false");
if (eqMaybeNum(Just(5), Nothing) !== false) throw new Error("eq jn");
if (eqMaybeNum(Nothing, Just(5)) !== false) throw new Error("eq nj");

const [s1, s2] = spreadMaybe(Just(7), Nothing);
if (s1 !== 7 || s2 !== 0) throw new Error("bis jn " + [s1, s2]);
const [s3, s4] = spreadMaybe(Nothing, Just(9));
if (s3 !== 0 || s4 !== 9) throw new Error("bis nj " + [s3, s4]);
const [s5, s6] = spreadMaybe(Just(2), Just(3));
if (s5 !== 2 || s6 !== 3) throw new Error("bis jj " + [s5, s6]);
const [s7, s8] = spreadMaybe(Nothing, Nothing);
if (s7 !== 0 || s8 !== 0) throw new Error("bis nn " + [s7, s8]);

const [kv, ko] = keepJust(Just(11));
if (kv !== 11 || ko.$$tag !== "Just" || ko.value !== 11) throw new Error("keep just");
const [knv, kno] = keepJust(Nothing);
if (knv !== 0 || kno.$$tag !== "Nothing") throw new Error("keep nothing");

if (keepZero(0) !== 0) throw new Error("keepZero 0");
if (keepZero(5) !== 15) throw new Error("keepZero 5");

const arr1 = [1, 99];
const [a1, v1] = keepPairArray(arr1);
if (a1 !== arr1 || v1 !== 99) throw new Error("keepPairArray match");
const arr2 = [7, 8, 9];
const [a2, v2] = keepPairArray(arr2);
if (a2 !== arr2 || v2 !== 7) throw new Error("keepPairArray fallback");
"#,
    );
}

#[test]
fn javascript_runs_local_data_deferred_fields_and_closed_quotes() {
    run(
        r#"
.foreign foldArr ( a b. (Array a) b (b a -- b) -- b ) ;
.foreign appendArr ( a. (Array a) a -- (Array a) ) ;
.foreign nadd ( Num Num -- Num ) ;

.def extractItems ( a. (Array a) -- (Array a) )
  .data Keyed a .idx Num .item a ;
  <> [ 0 swap Keyed appendArr ] foldArr
  <> [ item>> appendArr ] foldArr
;

.def bumpField ( (Array Num) -- Num )
  .data Box .val Num .tag Num ;
  <> [ 0 Box appendArr ] foldArr
  0 [ 10 >>val val>> nadd ] foldArr
;

.def closedOverLocalData ( -- Num Num )
  [ .data Box .val Num .tag Num ; [ 42 0 Box val>> ] ] call call
  [ .data Wrap | Wrap Num ; [ 7 Wrap Wrap>> ] ] call call
;
"#,
        r#"
function foldArr(arr, init, f) {
  let acc = init;
  for (const x of arr) acc = f(acc, x);
  return acc;
}
function appendArr(arr, x) { return [...arr, x]; }
function nadd(a, b) { return a + b; }

const items = extractItems(["red", "blue", "green"]);
if (JSON.stringify(items) !== JSON.stringify(["red", "blue", "green"])) {
  throw new Error("extractItems: " + JSON.stringify(items));
}
if (bumpField([1, 2, 3]) !== 30) throw new Error("bumpField");
const [c1, c2] = closedOverLocalData();
if (c1 !== 42 || c2 !== 7) throw new Error("closedOverLocalData: " + [c1, c2]);
"#,
    );
}

#[test]
fn js_emitter_deduplicates_immutable_props_and_inlines_single_use_reads() {
    let src = r#"
.foreign derive ( Core -- Str ) ;

.data Core .a Str .b Str .c Str ;
.data Wrap .core Core .extra Str ;
.data Out .derived Str .a Str .b Str .c Str .extra Str ;

.def build ( Wrap -- Out )
  { dup core>> derive .derived
    dup core>> a>> .a
    dup core>> b>> .b
    dup core>> c>> .c
    extra>> .extra
  } Out
;
"#;
    let code = js(src);
    assert_eq!(
        code.matches(".core").count(),
        1,
        "expected `.core` to be read once via CSE:\n{code}"
    );
    assert!(
        code.contains("return Out("),
        "expected direct return of constructor:\n{code}"
    );
    assert!(
        code.contains(".a, ") && code.contains(".b, ") && code.contains(".c, "),
        "expected single-use property reads to inline directly:\n{code}"
    );
    run(
        src,
        r#"
function derive(c) { return c.a + ":" + c.b; }
const out = build(Wrap(Core("x", "y", "z"), "e"));
if (out.derived !== "x:y" || out.a !== "x" || out.b !== "y" || out.c !== "z" || out.extra !== "e") {
  throw new Error("build: " + JSON.stringify(out));
}
"#,
    );
}

#[test]
fn js_emitter_returns_directly_from_tail_branches() {
    let src = r#"
.data Maybe a | Just a | Nothing ;

.def label ( (Maybe Str) -- Str )
  Just -> Just>>,
  Nothing -> drop "empty"
;
"#;
    let code = js(src);
    assert!(
        !code.contains("let v"),
        "expected tail choice to return directly without temporary `let`:\n{code}"
    );
    assert!(
        code.contains("return v0.value;") && code.contains("return \"empty\";"),
        "expected direct branch returns:\n{code}"
    );
}
