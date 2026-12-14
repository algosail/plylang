# Ply

Ply is a statically typed concatenative language that compiles directly to JavaScript. There is no separate runtime VM.

A program is a sequence of words operating on a single stack, with the **top of the stack on the right**. Top-level declarations start with a `.directive` (private) or `..directive` (public) and end with `;`, while word bodies are pure concatenative postfix. Whitespace and newlines never matter (spaces and newlines are interchangeable everywhere except inside `'` / `''` comments). Types are checked by unification — there are no subtypes.

> **Language version:** `3` · **Compiler:** `@plylang/plylang` (`plylang`) · **LSP:** `@plylang/language-server` (`plylang-ls`)  
> **Reference docs:** [Words](docs/Words.md) · [Types](docs/Types.md) · [Algebra](docs/Algebra.md) · [Errors](docs/Errors.md)

---

## A quick taste

```ply
'' A small module with a type, a word, and an inline test.

.use "@plylang/prelude" * ;

..data Maybe a
  | Just a
  | Nothing ;

..def withDefault ( a (Maybe a) -- a )
  Just -> Just>> nip,
  Nothing -> drop ;

.test "just wins" < 42 > 0 42 Just withDefault ;
.test "nothing falls back" < 0 > 0 Nothing withDefault ;
```

Words for numbers, strings, collections, etc. are not built into the compiler — they live in packages such as `@plylang/prelude` and are imported with `.use`.

---

## Directives & syntax

Every top-level declaration starts with a `.directive` (private) or `..directive` (public/exported) and ends with `;`. Use `..opaque` to export a data type or newtype without its constructors. Inside bodies and declarations, a symbol starting with `.` also names class methods, record fields, local variable targets, renames, or module aliases.

| Directive | Declaration | Example |
| --------- | ----------- | ------- |
| `.use` / `..use` | Imports (`..use` also re-exports) | `.use "@plylang/prelude" * ;`, `.use "Data/Map" .M ;` |
| `.def` / `..def` | Word definition (plain, match, or `= expr`) | `..def inc ( Num -- Num ) 1 add ;` |
| `.val` / `..val` / `.var` / `..var` | Top-level constant / mutable variable | `.val pi ( Num ) 3.14159 ;`, `.var counter ( Num ) 0 ;` |
| `.run` | Top-level executable code | `.run "ready" log ;` |
| `.data` / `..data` | Algebraic data type / record | `..data Maybe a \| Just a \| Nothing ;` |
| `.newtype` / `..newtype` | Zero-cost newtype | `..newtype Age = Num ;` |
| `..opaque` | Public data type or newtype without exported constructors | `..opaque Secret .value Str ;`, `..opaque Tag = Num ;` |
| `.alias` / `..alias` | Type alias | `..alias AppCtx = Context AppState ;` |
| `.class` / `..class` | Type class | `..class Eq a .eq ( a a -- Bool ) ;` |
| `.impl` | Class instance | `.impl Eq Num .eq eqNum ;` |
| `.foreign` / `..foreign` | Foreign JS type or word | `..foreign Element ;`, `..foreign eqNum ( Num Num -- Bool ) ;` |
| `.test` / `.example` | Inline test / doc example | `.test "one" < 2 > 1 inc ;`, `.example "ex" < 2 > 1 inc ;` |

Comments start with `'` and run to the end of the line. Doc comments use `''` directly above a declaration (or at the top of a file separated by a blank line for the module description).

---

## Stack & words

A word's signature describes the stack prefix it consumes and produces. The deeper stack tail stays untouched:

```ply
.use "@plylang/prelude" add ;

.def double ( Num -- Num ) dup add ;
```

- A word body runs left to right: `dup` copies the top `Num`, `add` consumes both and pushes their sum.
- A word can also be defined directly by pattern matching (`pat -> body, ...`) or computed as a quotation on the stack using `=`:
  ```ply
  .def inc2 ( Num -- Num ) = 1 [ add ] cons ;
  ```
- Each name in a scheme is one stack slot. Type applications are parenthesized: `(Maybe a)`, `(Array Num)`.
- Lowercase names are type variables (explicit binders like `a b. a b -- b` are optional). Kinds are inferred: in `(f a)`, `f` has kind `Type -> Type`.
- An omitted stack bottom means the same row variable on both sides. `.` requires an empty stack (`. a -- . a`), and `..s` names an explicit stack tail (`..s a -- ..s a a`).

---

## Built-in types & literals

Six types are built in and cannot be redefined:

| Type | Literals | JavaScript |
| ---- | -------- | ---------- |
| `Num` | `1`, `42`, `1.5`, `1e-3`, `0xFF`, `1_000` | `number` |
| `Int` | `0n`, `42n`, `-42n`, `0b1010n`, `0xFF_FFn` | `bigint` |
| `Str` | `"hi"`, `"a\nb"` (`\\`, `\"`, `\n`, `\t`, `\r`) | `string` |
| `Bool` | `true`, `false` | `boolean` |
| `Unit` | `unit` | `undefined` |
| `(Array a)` | `<>`, `< 1 2 3 >` | `Array` |

An array literal `< ... >` is a small program that runs on an empty stack and collects all values it leaves (leftmost = index 0):

```ply
.def nums ( -- (Array Num) ) < 1 2 3 > ;
.def pair ( -- (Array Num) ) < 1 dup > ;   ' < 1 1 >
```

Arrays are immutable by convention: `dup` shares the reference, and library operations return new arrays. See [docs/Types.md](docs/Types.md) for details.

---

## Stack shuffles & quotations

Built-in stack permutations (no import required, top on the right):

- Core: `dup`, `drop`, `swap`, `nip`, `over`
- Factor-style: `dupd`, `swapd`, `tuck`, `pick`, `rot`, `unrot`, `dup2`, `drop2`, `nip2`, `swap2`, `over2`

A quotation `[ ... ]` is a first-class value (type `( in -- out )`) that does not run until applied by a combinator:

```text
call  ( ..s (..s -- ..t) -- ..t )
dip   ( ..s a (..s -- ..t) -- ..t a )          ' also dip2, dip3
keep  ( ..s a (..s a -- ..t) -- ..t a )        ' also keep2
bi    ( ..s a (a -- b) (a -- c) -- ..s b c )   ' also tri, bis, bia
if    ( ..s Bool (..s -- ..t) (..s -- ..t) -- ..t )
quote ( ..s a -- ..s (-- a) )
cons  ( ..r a (..s a -- ..t) -- ..r (..s -- ..t) )
throw ( ..s Str -- ..t )
```

```ply
.use "@plylang/prelude" equal sub mul ;

.def fact ( Num -- Num )
  dup 0 equal [ drop 1 ] [ dup 1 sub fact mul ] if ;
```

All stack shuffles and combinators compile inline to direct JavaScript without extra call overhead. See [docs/Words.md](docs/Words.md) and [docs/Algebra.md](docs/Algebra.md).

---

## Data, newtypes & aliases

### Algebraic data types (`.data`)

A constructor is a word that pops its fields (last field on top) and pushes the constructed value. Record types list named `.field Type` entries directly under the type name; sum types list constructors with `|`:

```ply
.data Maybe a
  | Just a
  | Nothing ;

.data User
  .id Str
  .name Str ;

.data Pair a b
  .frs a
  .snd b ;
```

- `Ctor>>` unpacks a constructor onto the stack (last field on top). Works directly on single-constructor types/newtypes, and on sum types inside a matched branch (`Just -> Just>>`).
- `field>>` reads a named field (consuming the record — use `dup field>>` to keep it).
- `>>field` pops a new value above the record and returns an updated copy.
- `{ expr .field ... } Ctor` constructs a record by field name, and `{ expr .field ... } >>` updates multiple fields on the record below it.

```ply
.def mkUser ( -- User ) { "u1" .id "Ada" .name } User ;
.def frs ( (Pair a b) -- a ) frs>> ;
.def rename ( User -- User ) "Grace" >>name ;
.def resetUser ( User -- User ) { "u0" .id "Anon" .name } >> ;
```

Use `..opaque` to export a data type without exposing its constructors.

In JavaScript, constructors compile to tagged objects (`{ $$tag: "Nothing" }`, `{ $$tag: "Just", value }`, `{ $$tag: "User", id, name }`).

### Newtypes (`.newtype`) & aliases (`.alias`)

- `.newtype` declares a distinct nominal wrapper with one constructor and one field, compiled with **zero runtime overhead** (`Age` and `Age>>` are identities in JavaScript). Use `= Type` when the constructor shares the type name, or `| Ctor Type` for a separate constructor name:
  ```ply
  .newtype Age = Num ;
  .newtype Meters | MkMeters Num ;
  .def addAge ( Age Age -- Age ) [ Age>> ] bia add Age ;
  ```
  Use `..opaque` to export a newtype without its constructor.
- `.alias` declares a transparent type alias (no constructor):
  ```ply
  .alias AppCtx = Context AppState ;
  .alias PairOf a = Pair a a ;
  ```

---

## Pattern matching

Match arms (`pat -> body`, separated by `,`) can be written directly as a `.def` body or inside a **first-class match quotation** `[ ... ]` — which can be run with `call` or passed to higher-order words like `map`.

**Patterns in Ply are pure**: they inspect values on the stack and **leave them in place** (no pattern variable binders). Use `drop`, `Ctor>>`, or `field>>` in the arm body:

```ply
.def toString ( Bool -- Str )
  true -> drop "true",
  false -> drop "false" ;

.def isEmpty ( (Array a) -- Bool )
  <> -> drop true,
  _ -> drop false ;

.def mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )
  Just _ -> [ Just>> ] dip call Just,
  Nothing _ -> drop2 Nothing ;
```

Patterns can nest arbitrarily (`(Just (Just 0))`, `< 0 _ >`), match multiple stack slots (`true true -> ...`), and perform runtime shape checks (`Num ->`, `(Array Num) ->`) when `Nullary` / `Unary` / `Binary` instances are in scope (see [docs/Types.md](docs/Types.md#matching-a-shape)).

---

## Type classes & instances

`.class` declares a type class with optional superclasses before `=>`. Higher-kinded parameters are inferred automatically:

```ply
.class Eq a
  .eq ( a a -- Bool ) ;

.class Eq a => Ord a
  .compare ( a a -- Ordering ) ;

.class Functor f
  .map ( (f a) (a -- b) -- (f b) ) ;
```

`.impl` declares an instance, binding each `.method` to a word name or an inline quotation `[ ... ]`:

```ply
.data Box a | Box a ;

.impl Eq a => Eq (Box a)
  .eq [ [ Box>> ] bia eq ] ;

.impl Eq Bool
  .eq [
    true true -> drop2 true,
    false false -> drop2 true,
    _ _ -> drop2 false
  ] ;
```

Shortcuts:
- **Multiple classes on one head:** `.impl Number a => Semigroup, Monoid (Sum a) .concat ... .empty ... ;`
- **Methodless class:** `.impl Monad Maybe ;`
- **Newtype forwarding (zero overhead):** `.impl Eq Age == ;` (or `.impl Eq a => Eq (Sum a) == ;`)

Instances are not named exports — they flow transitively through every import and re-export.

---

## Local declarations & variables

Inside a word or quotation, you can declare scoped local words (`.def ... ;`, including recursive loops), local types (`.data`, `.newtype`, `.alias`, which cannot escape their scope), and mutable variables (`.x :` or `.x ( Type ) :` to declare, `.x =` to assign):

```ply
.def factLocal ( Num -- Num )
  .def loop ( Num Num -- Num )
    over 1 lte
    [ nip ]
    [ over mul [ 1 sub ] dip loop ]
    if ;
  1 loop ;

.def swapDemo ( -- Num )
  42 .x :
  10 .x =
  x ;
```

At module top level, use `.val` / `..val` for immutable constants, `.var` / `..var` for mutable variables (both initialized on load), and `.run` for top-level executable code. Reading a constant or variable pushes a snapshot of its current value:

```ply
.val initial ( Num ) 0 ;
.var counter ( Num ) 0 ;
.var last ( Maybe Num ) Nothing ;

..def inc ( -- Num )
  counter 1 add dup .counter = ;
```

Updating a mutable variable imported under an alias uses `.Mod/counter =`.

---

## Modules, imports & exports

One `*.ply` file is one module, named by its path under the source directory (`src/Data/Maybe.ply` → `"Data/Maybe"`). Each path segment starts with a capital letter.

```ply
' Imports (.use)
.use "@plylang/prelude" * ;                    ' everything unqualified + instances
.use "Data/Map" .M ;                           ' everything qualified (M/lookup, M/Map) + instances
.use "Data/Maybe" Maybe fromMaybe .unwrap ;    ' selected names + optional rename
.use "Data/Num" ;                              ' instances only (no names)

' Exports (..directive) & re-exports (..use)
..def localHelper ( Num -- Num ) 1 add ;   ' export a local declaration
..opaque Secret .value Str ;         ' export type without constructor
..use "Data/Either" * ;                    ' bind locally and re-export everything + instances
..use "Data/Result" Result ok .fromOk ;    ' bind locally and re-export selected + rename
```

- `..use` both binds the imported names in the current module's local scope and re-exports them (along with instances). Duplicate exported names are a compile error.
- Unused imported names are automatically omitted from generated JavaScript, so `.use "@plylang/prelude" * ;` carries zero bundle cost.
- Top-level `.run expr ;` blocks execute in order when a module loads (turning a module into a runnable entry point).

### Foreign JavaScript (`.foreign`)

A foreign type (`.foreign Name params ;`) is opaque; a foreign word (`.foreign name ( sig ) ;`) is implemented in the matching file under `foreign/` (`src/Data/Time.ply` → `foreign/Data/Time.js`), with JS parameters matching its stack input count:

```ply
..foreign Element ;
..foreign Promise a ;
..foreign eqNum ( Num Num -- Bool ) ;
```

Generated `.d.ply` interface files begin with `.language 3 ;`.

### Package layout (`package.json`)

```json
{
  "name": "@algosail/example",
  "type": "module",
  "ply": { "language": 3, "entry": "Main" },
  "exports": {
    ".": { "ply": "./dist/Main.d.ply", "import": "./dist/Main.js" }
  }
}
```

By default `source`, `foreign`, and `out` are `src`, `foreign`, and `dist` (configurable under `"ply"`).

---

## Tests & CLI

Inline tests start with `.test` (or `.example` to also include the test as a formatted example in `plylang docs` and editor hover), compare the resulting stack structurally against `< expected >` (bottom to top), and end with `;`. They are checked by `plylang check`, executed by `plylang test`, and stripped from compiled JavaScript:

```ply
.test "double works" < 10 > 5 double ;
.example "double example" < 10 > 5 double ;
```

| Command | Description |
| ------- | ----------- |
| `plylang check [dir]` | Typecheck all modules and `.test` / `.example` blocks without writing files (`--parse`, `--js` for a single file) |
| `plylang build [dir]` | Emit `.js` and `.d.ply` interfaces into `out` (`--watch`, `--exports [--all] [--check]`) |
| `plylang compile [dir]` | Build modules and bundle one standalone browser script from `ply.entry` (`--entry`, `--out`) |
| `plylang test [pattern]` | Build and run `.test` / `.example` blocks matching a glob (default `**/*.ply`) |
| `plylang docs [dir]` | Generate `DOCS.md` from `''` doc comments (`--out`) |

---

## Building & editor support

```bash
cargo build --release
```

This builds `target/release/plylang` (compiler) and `target/release/plylang-ls` (LSP server over stdio with diagnostics, stack-inspection hover, completions, go-to-definition, unused-import hints, and formatting).

- Syntax highlighting: [tree-sitter-ply](https://github.com/algosail/tree-sitter-ply)
- Zed extension: `zed-ply` (installs `@plylang/language-server`)

License: MIT.
