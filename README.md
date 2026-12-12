# Ply

Ply is a statically typed concatenative language that compiles directly to JavaScript. There is no separate runtime VM.

A program is a sequence of words operating on a single stack, with the **top of the stack on the right**. Syntax is postfix and whitespace-independent (spaces and newlines are interchangeable everywhere except inside `'` / `''` comments). Types are checked by unification — there are no subtypes.

> **Language version:** `2` · **Compiler:** `@plylang/plylang` (`plylang`) · **LSP:** `@plylang/language-server` (`plylang-ls`)  
> **Reference docs:** [Words](docs/Words.md) · [Types](docs/Types.md) · [Algebra](docs/Algebra.md) · [Errors](docs/Errors.md)

---

## A quick taste

```ply
'' A small module with a type, a word, and an inline check.

( Maybe, Just, Nothing, withDefault ) @

"@plylang/prelude" ~

.Maybe ( a. Just a | Nothing ) ;

.withDefault ( a (Maybe a) -- a ) [
  Just -> Just>> nip,
  Nothing -> drop
] ::

"just wins" < 42 > [ 0 42 Just withDefault ] ?
"nothing falls back" < 0 > [ 0 Nothing withDefault ] ?
```

Words for numbers, strings, collections, etc. are not built into the compiler — they live in packages such as `@plylang/prelude` and are imported with `~`.

---

## Syntax & runes

Every top-level declaration is postfix and ends with its rune. A symbol starting with `.` names a declaration, variable, class method, record field, rename, or module alias.

| Rune | Declaration | Example |
| ---- | ----------- | ------- |
| `@` | Exports & re-exports | `( foo, Bar ) @`, `"Data/List" @` |
| `~` | Imports | `"@plylang/prelude" ~`, `"Data/Map" .M ~` |
| `;` | Algebraic data type | `.Maybe ( a. Just a \| Nothing ) ;` |
| `==` | Zero-cost newtype | `.Sum ( a. Sum a ) ==` |
| `-` | Type synonym | `.PairOf ( a. Pair a a ) -` |
| `*` | Foreign type | `.Hub ( a. ) *` |
| `&` | Type class | `.Setoid ( a. .equal ( a a -- Bool ) ) &` |
| `#` | Class instance | `( Setoid Num ) [ .equal eqNum ] #` |
| `::` | Word definition | `.inc ( Num -- Num ) [ 1 add ] ::` |
| `**` | Foreign JS word | `.length ( (Array a) -- Num ) **` |
| `:` / `=` | Mutable variable / assign | `0 .counter :`, `1 .counter =` |
| `?` / `??` | Inline check / doc example | `"one" < 2 > [ 1 inc ] ?`, `"ex" < 2 > [ 1 inc ] ??` |

Comments start with `'` and run to the end of the line. Doc comments use `''` directly above a declaration (or at the top of a file separated by a blank line for the module description).

---

## Stack & words

A word's signature describes the stack prefix it consumes and produces. The deeper stack tail stays untouched:

```ply
"@plylang/prelude" ( add ) ~

.double ( Num -- Num ) [ dup add ] ::
```

- A word body runs left to right: `dup` copies the top `Num`, `add` consumes both and pushes their sum.
- The body quotation may also precede the name, or even be computed on the stack:
  ```ply
  [ 1 add ] .inc ( Num -- Num ) ::
  1 [ add ] cons .inc2 ( Num -- Num ) ::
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
.nums ( -- (Array Num) ) [ < 1 2 3 > ] ::
.pair ( -- (Array Num) ) [ < 1 dup > ] ::   ' < 1 1 >
```

Arrays are immutable by convention: `dup` shares the reference, and library operations return new arrays. See [docs/Types.md](docs/Types.md) for details.

---

## Stack shuffles & quotations

Built-in stack permutations (no import required, top on the right):

- Core: `dup`, `drop`, `swap`, `nip`, `over`
- Factor-style: `dupd`, `swapd`, `tuck`, `pick`, `rot`, `unrot`, `dup2`, `drop2`, `nip2`, `swap2`, `over2`

A quotation `[ ... ]` is a first-class value (type `( in -- out )`) that does not run until applied by a combinator:

```text
.call  ( ..s (..s -- ..t) -- ..t )
.dip   ( ..s a (..s -- ..t) -- ..t a )          ' also dip2, dip3
.keep  ( ..s a (..s a -- ..t) -- ..t a )        ' also keep2
.bi    ( ..s a (a -- b) (a -- c) -- ..s b c )   ' also tri, bis, bia
.if    ( ..s Bool (..s -- ..t) (..s -- ..t) -- ..t )
.quote ( ..s a -- ..s (-- a) )
.cons  ( ..r a (..s a -- ..t) -- ..r (..s -- ..t) )
.throw ( ..s Str -- ..t )
```

```ply
"@plylang/prelude" ( equal, sub, mul ) ~

.fact ( Num -- Num ) [
  dup 0 equal [ drop 1 ] [ dup 1 sub fact mul ] if
] ::
```

All stack shuffles and combinators compile inline to direct JavaScript without extra call overhead. See [docs/Words.md](docs/Words.md) and [docs/Algebra.md](docs/Algebra.md).

---

## Data, newtypes & synonyms

### Algebraic data types (`;`)

A constructor is a word that pops its fields (last field on top) and pushes the constructed value. Zero-field and single-field constructors are positional; constructors with two or more fields use named `.field Type` entries:

```ply
.Maybe ( a. Just a | Nothing ) ;

.Person ( Person .name Str .age Num ) ;

.Pair ( a b. Pair .frs a .snd b ) ;
```

- `Ctor>>` unpacks a constructor onto the stack (last field on top). Works directly on single-constructor types/newtypes, and on sum types inside a matched branch (`Just -> Just>>`).
- `field>>` reads a named field (consuming the record — use `dup field>>` to keep it).
- `>>field` pops a new value above the record and returns an updated copy.

```ply
.frs ( a b. (Pair a b) -- a ) [ frs>> ] ::
.birthday ( Person -- Person ) [ dup age>> 1 add >>age ] ::
```

In JavaScript, constructors compile to tagged objects (`{ $$tag: "Nothing" }`, `{ $$tag: "Just", value }`, `{ $$tag: "Person", name, age }`).

### Newtypes (`==`) & synonyms (`-`)

- `==` declares a distinct nominal wrapper with one constructor and one field, compiled with **zero runtime overhead** (`Sum` and `Sum>>` are identities in JavaScript):
  ```ply
  .Sum ( a. Sum a ) ==
  .addSum ( (Sum Num) (Sum Num) -- (Sum Num) ) [ [ Sum>> ] bia add Sum ] ::
  ```
- `-` declares a transparent type alias (no constructor):
  ```ply
  .Human ( Person ) -
  .PairOf ( a. Pair a a ) -
  ```

---

## Pattern matching

A quotation whose arms start with patterns and `->` (separated by `,`) is a **first-class match quotation** — it can be a word body, run with `call`, or passed to higher-order words like `map`.

**Patterns in Ply are pure**: they inspect values on the stack and **leave them in place** (no pattern variable binders). Use `drop`, `Ctor>>`, or `field>>` in the arm body:

```ply
.toString ( Bool -- Str ) [
  true -> drop "true",
  false -> drop "false"
] ::

.isEmpty ( (Array a) -- Bool ) [
  <> -> drop true,
  _ -> drop false
] ::

.mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) ) [
  Just _ -> [ Just>> ] dip call Just,
  Nothing _ -> drop2 Nothing
] ::
```

Patterns can nest arbitrarily (`(Just (Just 0))`, `< 0 _ >`), match multiple stack slots (`true true -> ...`), and perform runtime shape checks (`Num ->`, `(Array Num) ->`) when `Nullary` / `Unary` / `Binary` instances are in scope (see [docs/Types.md](docs/Types.md#matching-a-shape)).

---

## Type classes & instances

`&` declares a type class with optional superclasses before `=>`. Higher-kinded parameters are inferred automatically:

```ply
.Setoid ( a. .equal ( a a -- Bool ) ) &
.Ord ( a. Setoid a => .lte ( a a -- Bool ) ) &
.Functor ( f. .map ( (f a) (a -- b) -- (f b) ) ) &
```

`#` declares an instance, binding each `.method` to a word name or an inline quotation `[ ... ]`:

```ply
.Box ( a. Box a ) ;

( Setoid a => Setoid (Box a) ) [
  .equal [ [ Box>> ] bia equal ]
] #

( Setoid Bool ) [
  .equal [
    true true -> drop2 true,
    false false -> drop2 true,
    _ _ -> drop2 false
  ]
] #
```

Shortcuts:
- **Multiple classes on one head:** `( Number a => Semigroup, Monoid (Sum a) ) [ .concat ... .empty ... ] #`
- **Methodless class:** `( Monad Maybe ) #`
- **Newtype forwarding (zero overhead):** `( Setoid a => Setoid (Sum a) ) == #`

Instances are not named exports — they flow transitively through every import and re-export.

---

## Local declarations & variables

Inside a word or quotation, you can declare scoped local words (`::`, including recursive loops), local types (`;`, `==`, `-`, which cannot escape their scope), and mutable variables (`:` to declare, `=` to assign):

```ply
.factLocal ( Num -- Num ) [
  .loop ( Num Num -- Num ) [
    over 1 lte
    [ nip ]
    [ over mul [ 1 sub ] dip loop ]
    if
  ] ::
  1 loop
] ::
```

Variables also work at module top level (initialized on load, exportable via `@`). Reading a variable pushes a snapshot of its current value:

```ply
0 .counter :
Nothing .last ( Maybe Num ) :

.inc ( -- Num ) [
  counter 1 add dup .counter =
] ::
```

Updating a variable imported under an alias uses `.Mod:counter =`.

---

## Modules, imports & re-exports

One `*.ply` file is one module, named by its path under the source directory (`src/Data/Maybe.ply` → `"Data/Maybe"`). Each path segment starts with a capital letter.

```ply
' Imports (~)
"@plylang/prelude" ~                           ' everything unqualified + instances
"Data/Map" .M ~                                ' everything qualified (M:lookup) + instances
"Data/Maybe" ( Maybe, fromMaybe .unwrap ) ~    ' selected names + optional rename
"Data/Num" () ~                                ' instances only (no names)

' Exports & re-exports (@)
( unwrap, localHelper ) @                      ' local/imported names (at most one list)
"Data/Either" @                                ' re-export everything + instances
"Data/Result" ( Result, ok .fromOk ) @         ' selective re-export + optional rename
```

- Direct module re-exports (`"Mod" @`, `"Mod" ( ... ) @`) publish names and instances without adding them to the current module's local scope. Duplicate exported names are a compile error.
- Unused imported names are automatically omitted from generated JavaScript, so `"@plylang/prelude" ~` carries zero bundle cost.
- Top-level executable terms run in order when a module loads (turning a module into a runnable entry point).

### Foreign JavaScript (`*` and `**`)

A foreign type (`*`) is opaque; a foreign word (`**`) is implemented in the matching file under `foreign/` (`src/Data/Time.ply` → `foreign/Data/Time.js`), with JS parameters matching its stack input count:

```ply
.Instant () *
.now ( -- Instant ) **
```

### Package layout (`package.json`)

```json
{
  "name": "@algosail/example",
  "type": "module",
  "ply": { "language": 2, "entry": "Main" },
  "exports": {
    ".": { "ply": "./dist/Main.d.ply", "import": "./dist/Main.js" }
  }
}
```

By default `source`, `foreign`, and `out` are `src`, `foreign`, and `dist` (configurable under `"ply"`).

---

## Checks & CLI

Inline checks end with `?` (or `??` to also include the check as a formatted example in `plylang docs` and editor hover) and compare the resulting stack structurally against `< expected >` (bottom to top). They are checked by `plylang check`, executed by `plylang test`, and stripped from compiled JavaScript:

```ply
"double works" < 10 > [ 5 double ] ?
```

| Command | Description |
| ------- | ----------- |
| `plylang check [dir]` | Typecheck all modules and `?` checks without writing files (`--parse`, `--js` for a single file) |
| `plylang build [dir]` | Emit `.js` and `.d.ply` interfaces into `out` (`--watch`, `--exports [--all] [--check]`) |
| `plylang compile [dir]` | Build modules and bundle one standalone browser script from `ply.entry` (`--entry`, `--out`) |
| `plylang test [pattern]` | Build and run `?` checks matching a glob (default `**/*.ply`) |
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
