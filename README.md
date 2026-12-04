# Ply in 5 minutes

Ply is a concatenative language. A program is a sequence of words. A word takes values off the single stack and puts new ones on. The type of a word is that transformation. In stack notation the top is always on the right.

The compiler translates a module into JavaScript. There is no separate virtual machine. The language version is 2. Syntax is whitespace-independent and postfix: newlines and spaces are interchangeable everywhere except inside single-line `/` and `//` comments. There are no subtypes: two types are compatible when they unify.

This text walks through the language once, with a short example of each feature.

The repository contains the `plylang` compiler and the `plylang-ls` server. They are separate npm packages. `@plylang/plylang` is the compiler. `@plylang/language-server` is the server. The server command remains `plylang-ls`. A library depends on the compiler. The server is installed by the editor. Words that work on ready-made values are not built into the compiler: they are imported. The neighboring package `@plylang/prelude` is one such place, and it has its own documentation. The import lines below name that package. They check in a package that depends on it.

## Stack

A signature says what a word takes and what it puts. The tail under that prefix stays in place.

```ply
"@plylang/prelude/Classes/Arithmetic" ( add ) ~
"@plylang/prelude/Data/Num" ~

.double ( Num -- Num ) [ dup add ] ::
```

The body runs from left to right. A number is on the stack. `dup` copies the top. `add` takes both numbers and puts the sum.

A symbol starts with `.` and names a declaration, variable, class method, named constructor field, import rename, or module alias. A word ends with `::` and takes its name, its scheme in parentheses, and its body in `[ ... ]`: `.inc ( Num -- Num ) [ 1 add ] ::`. The quotation may also stand before the name: `[ 1 add ] .inc ( Num -- Num ) ::`. A word's quotation can even be built on the stack: `1 [ add ] cons .inc ( Num -- Num ) ::`. Spaces and line breaks inside or between forms do not matter. A foreign word has no body and ends with `**`: `.lte_num ( Num Num -- Bool ) **`.

A name in a scheme is one slot. `Num Num` is two slots. `Maybe a` is also two: the constructor needs an argument, and that argument is written in parentheses, `(Maybe a)`. `(Num)` is the same type as `Num`.

A lowercase name is a scheme variable, in order of appearance. An explicit list before the dot is also accepted: `a b. a b -- b`. The kind is inferred. A stack slot has kind `Type`. In `(f a)` the kind of `f` is `Type -> Type`.

An omitted stack bottom is the same tail on the left and on the right. An explicit empty bottom is written with a dot: `. a -- . a` requires a stack of exactly one value. The tail `..s` takes the rest as a whole. `..s` and `..s a` are different schemes.

## Values

Five built-in types and `Array` are visible in every module. They cannot be redefined.

| Type   | Literal                  | In JavaScript |
| ------ | ------------------------ | ------------- |
| `Num`  | `1`, `42`, `1.5`, `1e-3` | number        |
| `Int`  | `0n`, `42n`, `-42n`      | `bigint`      |
| `Str`  | `"hi"`, `"a\nb"`         | string        |
| `Bool` | `true`, `false`          | boolean       |
| `Unit` | `unit`                   | `undefined`   |

`(Array a)` is an array. Bare digits are `Num`, an ordinary number in JavaScript. `Int` is written with the suffix `n` and becomes a `bigint`. A base prefix is `0b`, `0o`, or `0x`, and the same suffix makes that integer an `Int`: `0b1010`, `0b1010n`, `0o10`, `0xFF`. `_` separates digits: `1_000`, `0xFF_FF`. In the examples below a number is `Num`. `1.0` is a number. `1.` is the number `1` and a separate dot. A string accepts `\\`, `\"`, `\n`, `\t`, and `\r`.

`unit` is the one value of type `Unit`. It needs no import. `Unit ->` leaves that value when `Nullary` for `Unit` is visible.

Operations on these values are imported. This text does not list them.

## Stack words

These words are built in. They need no import. On a stack `x y` the top is `y`:

```ply
.copy ( a -- a a ) [ dup ] ::

.gone ( a b -- a ) [ drop ] ::

.flipped ( a b -- b a ) [ swap ] ::

.top ( a b -- b ) [ nip ] ::

.again ( a b -- a b a ) [ over ] ::
```

The same permutations as in Factor follow, with names made of letters: `dupd`, `swapd`, `tuck`, `pick`, `rot`, `unrot`, `dup2`, `drop2`, `nip2`, `swap2`, `over2`. A name does not start with a digit, so the pair is written `dup2`. On `x y z` with `z` on top, `rot` yields `y z x` and `unrot` yields `z x y`.

## Quotation

`[ ... ]` is a value. It does not capture the stack outside, and it does not run by itself. Square brackets are a quotation. An array is written in angle brackets.

```text
.call  ( ..s (..s -- ..t) -- ..t ) ::
.dip   ( ..s a (..s -- ..t) -- ..t a ) ::
.keep  ( ..s a (..s a -- ..t) -- ..t a ) ::
.bi    ( ..s a (a -- b) (a -- c) -- ..s b c ) ::
.if    ( ..s Bool (..s -- ..t) (..s -- ..t) -- ..t ) ::
.quote ( ..s a -- ..s (-- a) ) ::
.cons  ( ..r a (..s a -- ..t) -- ..r (..s -- ..t) ) ::
```

`call` takes a quotation and runs it on the rest. `dip` hides the value under the quotation, runs the quotation, and returns what it hid to the top. `dip2` and `dip3` hide two and three values. `keep` runs the quotation and returns the value it took. `keep2` returns two.

`bi` applies two quotations to one value. Each returns exactly one. `tri` does the same with three quotations. `bis` gives the deeper value to the first quotation and the top to the second. `bia` applies one quotation to each of two values of the same type.

`if` takes a `Bool` and two quotations. The `true` branch is placed first and the `false` branch second, so `false` ends up on top. The branches agree on the stack.

`quote` wraps the top. `42 quote` is a quotation of type `(-- Num)`.

`cons` pushes a value and then runs a quotation. The value sits under the quotation, so `5 [ 1 add ] cons` is a quotation of type `(-- Num)` that pushes five and then adds one. The call site does not name that value.

```ply
"@plylang/prelude/Classes/Setoid" ( equal ) ~
"@plylang/prelude/Classes/Subtractable" ( sub ) ~
"@plylang/prelude/Classes/Arithmetic" ( multiply ) ~
"@plylang/prelude/Data/Num" ~

.fact ( Num -- Num ) [
  dup 0 equal [ drop 1 ] [ dup 1 sub fact multiply ] if
] ::
```

Zero is replaced by one. Otherwise `n` and `n - 1` remain on the stack, the recursive `fact` computes the second, and `multiply` multiplies.

Names before `->` name stack values. The left name is the deeper value, the right name is the top. A nested quotation sees these names, and they are not part of its stack input. `[ x y -> x y add ]` is an ordinary quotation that names its two inputs.

```ply
.curry ( a (a b -- c) -- (b -- c) ) [
  x q -> [ x swap q call ]
] ::
```

This is an ordinary word of a module. It is not built into the compiler.

`call` requires a known finite length for the quotation's input.

## Pattern matching

A quotation whose body opens with patterns and `->` is a match quotation. Arms are separated by `,`, with an optional trailing comma. Match quotations are first-class values: a match quotation can be the body of a word, passed to a higher-order word such as `map`, or run inline with `call`. The right-hand pattern is the top. A name takes a slot. A literal is compared with the value and taken. `_` matches any value and leaves it. The first match wins.

```ply
.toString ( Bool -- Str ) [
  true -> "true",
  false -> "false"
] ::
```

```ply
/ Inline match quotation passed to `map` or run with `call`.
[ (Just x) -> x inc, (Nothing ..) -> 0 ]
```

`true` together with `false` covers `Bool`. `unit` covers `Unit`. A literal of `Num`, `Int`, or `Str` does not. `Num ->`, `Int ->`, `Str ->`, `Bool ->`, `Array ->`, and `Unit ->` match a visible `Nullary` or `Unary` instance and leave the value. The test calls that instance's word. On a wider type they do not cover the slot, so a later name or `_` remains. The arm sees the scheme with that shape filled in. The other arms do not. A foreign type declared with `*` is matched the same way when its module defines `Nullary`, `Unary`, or `Binary`.

A bare constructor checks the tag and leaves the value. `(Ctor ..)` spills every field, last on top. `(Just x)` names the one field and does not put it until the name is mentioned. `(Person n _)` is positional: the first field is kept under `n` and the second stays off the stack. `(Person age name)` binds by name, in either order, when every name is a field. `(Person)` is an error. `(Some (Array Num) items)` checks that the field is an array of numbers and names that array. The check runs when the field's type is still open. `(Some (Num) ..)` checks and spills that number. `(Some (Num) _)` only checks. `(Array x)` does not bind `x`.

An array in a pattern has a fixed length. `<>` matches only the empty array. One length does not cover every `Array`.

```ply
.isEmpty ( (Array a) -- Bool ) [
  <> -> true,
  _ -> drop false
] ::
```

## Data

`;` declares an algebraic type: `.Name ( [params.] Ctors ) ;`. A constructor is a word. A type and a word with one name live in different spaces.

```ply
.Maybe ( a. Just a | Nothing ) ;

.fromMaybe ( a (Maybe a) -- a ) [
  (Nothing ..) ->,
  (Just ..) -> nip
] ::

.mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) ) [
  (Nothing ..) q -> q drop Nothing,
  (Just x) q -> x q call Just
] ::
```

The empty body of the `(Nothing ..)` branch leaves the fallback value. For `Just`, `(Just ..)` puts the field above it, and `nip` drops what is underneath. In `mapMaybe` the quotation is the top: `q` names it, and `(Just x)` names the field. A bare `Just` would leave the `Maybe` in place.

A list with its own structure is a separate type. The head sits in the constructor, and the tail is another value of that type.

```ply
.List ( a. Nil | Cons .head a .tail (List a) ) ;
```

A `|` may stand before the first constructor.

Zero fields and one field have no names. `Nothing` stores nothing. `Just a` stores one value, and the equation names it. Two or more fields are `.name Type`, separated by whitespace. A second positional type is [PL0117](docs/Errors.md#pl0117). One named field is [PL0118](docs/Errors.md#pl0118).

```ply
.Person ( Person .name Str .age Num ) ;

.Pair ( a b. Pair .frs a .snd b ) ;

.frs ( a b. (Pair a b) -- a ) [ frs>> ] ::

.setSnd ( a b. (Pair a b) b -- (Pair a b) ) [ >>snd ] ::
```

`Pair` the word takes the fields in that order, last on top. `Pair>>` unpacks a `Pair` onto the stack, pushing its fields in declaration order with the last field on top. `Ctor>>` works on any single-constructor data type or newtype, and on a constructor of a sum type after checking its tag (`Just -> Just>>`). Unpacking a constructor of a multi-constructor type without checking its tag is [PL0145](docs/Errors.md#pl0145).

`frs>>` consumes the pair and leaves the field. When the pair is still needed, copy it first: `dup frs>>`. `>>snd` takes the new field above the pair and returns a new pair. The previous pair is a separate value. A field on every constructor, with the same type, is `name>>`. A field of one constructor is read after that constructor's check: `Sent -> body>>`. `name>>` on `Maybe` is [PL0119](docs/Errors.md#pl0119). `frs>>` on `Int`, on a type variable, or on a synonym of `Num` is [PL0063](docs/Errors.md#pl0063). A missing field is [PL0120](docs/Errors.md#pl0120). `(Page)` is [PL0136](docs/Errors.md#pl0136).

In JavaScript a constructor with no fields is `{ $$tag: "Nothing" }`. One field is `(value) => ({ $$tag: "Just", value })`. Named fields are properties: `(v0, v1) => ({ $$tag: "Pair", frs: v0, snd: v1 })`. The key is `$$tag` so a field named `tag`, and a `tag` property from another system, stay separate. `$` cannot start a Ply name.

## Array

`< 1 2 3 >` is an array of three numbers, of type `(Array Num)`. Index 0 is the left element. The empty array is `<>`.

The text between the angles is a program. It starts from an empty stack and does not see the stack outside. The values it leaves are the elements, and they must be one type. `< 1 dup >` is two numbers. `< 1 2 add >` is one number, once `add` is in scope. A quotation is a value, so `< [ 1 add ] [ 2 add ] >` is an array of quotations. `[ call ] map` runs those. A pattern does not run this program. `<>` matches only the empty array.

A word that walks an array is imported. In the example the quotation sits on top. The name comes from one module, and the instance for the array comes from another.

```ply
"@plylang/prelude/Classes/Functor" ( map ) ~
"@plylang/prelude/Classes/Arithmetic" ( add ) ~
"@plylang/prelude/Data/Num" ~
"@plylang/prelude/Data/Array" ~

.shifted ( -- (Array Num) ) [
  < 1 2 3 > [ 1 add ] map
] ::
```

The bare import of `Data/Array` brings the instances of that module and brings no names. The result is `2`, `3`, `4`. `dup` of an array shares the JavaScript reference. A word that writes returns a new array, and the input stays.

## A name for a type

`-` names a type that already exists: `.Alias ( [params.] Type ) -`. It is the same type, and the name has no constructor.

```ply
.Person ( Person .name Str .age Num ) ;
.Human ( Person ) -

.older ( Human -- Human ) [ 37 >>age ] ::
```

Parameters stand before a dot inside the parentheses: `.PairOf ( a. Pair a a ) -`. In a slot a synonym is saturated, `(PairOf Num)`.

## Wrapper

`==` declares a distinct newtype with one constructor and one field: `.Name ( [params.] Ctor Field ) ==`. It does not unify with the field. In JavaScript the constructor returns its argument as it is, and `Ctor>>` unpacks it with zero overhead.

```ply
"@plylang/prelude/Classes/Arithmetic" ( add ) ~
"@plylang/prelude/Data/Num" ~

.Sum ( a. Sum a ) ==

.addSum ( (Sum Num) (Sum Num) -- (Sum Num) ) [
  [ Sum>> ] dip Sum>> add Sum
] ::
```

Zero fields, two fields, or two constructors do not fit `==`. A data declaration `;` is for those.

## Dictionary

`(StrMap a)` comes from `@plylang/prelude/Data/StrMap`. The key is `Str`. The program chooses the key when it runs, and the type does not name that key. There is no literal. An empty dictionary in JavaScript is `Object.create(null)`.

```ply
"@plylang/prelude/Data/StrMap" ( StrMap, emptyStrMap, insertStrMap ) ~

.ages ( -- (StrMap Num) ) [
  emptyStrMap "Ada" 36 insertStrMap
] ::
```

The order in the example is the dictionary, the key, and the value on top.

## Variables and local declarations

`:` pops the top value and declares a mutable variable. An explicit type may appear in parentheses before `:`. `=` pops the top value and updates that variable.

```ply
0 .counter :
Nothing .opt ( Maybe Num ) :

.inc ( -- Num ) [
  counter 1 add dup .counter =
] ::
```

Reading `counter` pushes a snapshot of its current value `( -- Num )`: a later update does not change a value already on the stack. `1 .counter =` updates `counter` `( Num -- )`. A variable imported under a module alias is updated as `10 .Mod:counter =`. Variable names are unique within their scope. Module-level variables are initialized when the module loads, may be listed in `@`, and may be imported by other modules.

Inside a word or quotation body, local declarations introduce bindings scoped to that block: local words with `::` (including recursive helpers and stack-computed words), local variables with `:` and `=`, and local types with `;`, `==`, and `-`. Local variables may be captured and updated by inner quotations. A local type cannot escape its scope ([PL0149](docs/Errors.md#pl0149)).

```ply
.factLocal ( Num -- Num ) [
  .loop ( Num Num -- Num ) [
    over 1 lte
    [ nip ]
    [ over multiply [ 1 sub ] dip loop ]
    if
  ] ::
  1 loop
] ::
```

## Classes

`&` declares a class: `.Name ( params. [Super =>] .method ( scheme ) ... ) &`. A constraint on the class itself is not written in a method signature: the compiler adds it. Superclasses stand to the left of `=>`. A subclass constraint brings a superclass method when that method's name is imported. Several constraints in a scheme are separated by a comma.

```ply
.Setoid ( a. .equal ( a a -- Bool ) ) &

.Ord ( a. Setoid a => .lte ( a a -- Bool ) ) &
```

```ply
"@plylang/prelude/Classes/Setoid" ( Setoid, equal ) ~
"@plylang/prelude/Data/Num" ~

.same ( Setoid a => a a -- Bool ) [ equal ] ::
```

The instance for numbers is declared in `@plylang/prelude/Data/Num`. The bare import brings the instances of that module and brings no names. That import gives `same` that instance.

`#` declares an instance. The header in parentheses holds any context before `=>`, one or more class names separated by commas, and the head type. A module may write an instance when it defines the class, the type, or the wrapper in the head, or when the head contains a built-in constructor `Int`, `Num`, `Bool`, `Str`, `Unit`, or `Array`.

Each method in `[ ... ]` binds `.method` either to a word name or directly to an inline quotation:

```ply
.Equal ( a. .equal ( a a -- Bool ) ) &

.Box ( a. Mk a ) ;

.eqBox ( Equal a => (Box a) (Box a) -- Bool ) [
  (Mk x) (Mk y) -> x y equal
] ::

( Equal a => Equal (Box a) ) [ .equal eqBox ] #

( Equal Bool ) [
  .equal [
    true true -> true,
    false false -> true,
    _ _ -> drop drop false
  ]
] #
```

Multiple classes sharing one head are listed with commas:

```ply
( Number a => Semigroup, Monoid (Sum a) ) [
  .concat concat_sum
  .empty empty_sum
] #
```

A class with no methods takes an empty block or omits it: `( Monad Maybe ) [] #` or `( Monad Maybe ) #`. A newtype can forward an existing instance from its underlying type with `== #`, with no method block and zero wrapper overhead: `( Eq a => Eq (Sum a) ) == #`.

A parameter of kind `Type -> Type` writes the constructor in the head.

```ply
.Mapped ( f. .map ( (f a) (a -- b) -- (f b) ) ) &
```

An instance of such a class is `( Mapped Box ) [ .map mapBox ] #`.

An instance is not a name. Any import carries the instances of that module, and those instances pass along the next import. A named word bound in `[ ... ]` stays in the file that writes `#` unless that name is also in the `@` list. The caller writes the class method. A module may write only instances. Its `@` list can be `() @`, and the build still includes that module.

When an exported word has a constraint in its scheme, the method dictionary becomes the first argument in JavaScript.

## Module

One `*.ply` file is one module. The file itself has no name. The path from the source directory gives it: `src/Data/Maybe.ply` is called `Data.Maybe`. Each segment starts with a capital Latin letter.

A module names what it publishes with one `@` list: `( Maybe, Just, Nothing ) @`. The list may stand anywhere in the file. A name in the list leaves the file. Any other name stays in the file. The same list holds words, variables, types, constructors, synonyms, classes, methods, and names brought in by an import. A type and its constructor share one entry when they share a name. Names are separated by commas. `() @` publishes no names. A module that writes an instance an importer can see is still built. A second `@` is a duplicate definition.

```ply
"Data/Maybe" ( Maybe, fromMaybe .unwrap ) ~
"Data/StrMap" .M ~
"@algosail/example/Num" ( add ) ~

( Maybe, unwrap ) @
```

Imports end with `~`. A path inside this package is written from the source directory. A path into another package is a package specifier. A parenthesized list imports those names, with an optional `.local` rename (`fromMaybe .unwrap`). A symbol alias (`"Data/Maybe" .M ~`) brings every published name as `M:name`, and a call is `M:fromMaybe` (updating an aliased variable is `10 .M:counter =`). A bare `"Data/Maybe" ~` brings instances and no names. Writing a local name again in the `@` list publishes it.

A comment starts with `/` and runs to the end of the line. It is the only newline-terminated construct in Ply. `//` at the first non-space of a line, directly above a declaration with no blank line between them, is the doc comment of that declaration. One space after `//` is not part of the text. A line that is only `//` keeps a paragraph break. A leading `//` block separated by a blank line at the top of a file is the module's description. A type has one text for all of its constructors. The lines above `&` are the text of the class. A `//` block inside a class directly above `.method` is the text of that method; a method without one keeps the class text in hover.

Each top-level declaration ends with its rune: `@` exports, `~` import, `;` data type, `==` newtype, `-` type synonym, `*` foreign type, `&` class, `#` instance, `::` word, `**` foreign word, `:` variable declaration, and `?` check.

Executable terms may also stand at the top level of a module. They run in source order when the module loads, starting and ending with an empty stack. Top-level code initializes module-level variables and top-level stack-computed words, and acts as the program of an entry module.

A package is described by `package.json`.

```json
{
  "name": "@algosail/example",
  "type": "module",
  "ply": { "source": "src", "foreign": "foreign", "out": "dist", "language": 2 },
  "exports": {
    "./Data/Maybe": {
      "ply": "./dist/Data/Maybe.d.ply",
      "import": "./dist/Data/Maybe.js"
    }
  }
}
```

A foreign word ends with `**` and has no body. Its implementation lives in the foreign directory, and the number of JavaScript parameters matches the input length. Leave it out of the `@` list when it stays in this file. A foreign word that receives an array or a `StrMap` does not change that value. It copies, then writes. `dup` shares the reference. `Cell` is the type of a shared cell. A foreign type has no constructors and ends with `*`:

```ply
.Hub ( a. ) *
.Gate () *

.length ( (Array a) -- Num ) **
```

The foreign directory is `foreign` when that directory exists, or the string `ply.foreign` when the field is set. It is required when the package has a `**` word. It lies inside the package and is distinct from the source directory and the output directory. The generated `.js` imports the implementation from there. Those files are not copied into `dist`. A new package writes `ply.language` (`2`) and leaves `source`, `foreign`, and `out` unset: those directories are `src`, `foreign`, and `dist`. `ply.entry` names the module a pathless package import opens, and the `exports` key `.`. `plylang compile` writes one classic script for a page. Without `--out` that file is `script.js` in the output directory. `--entry`, `--out`, and `--foreign` override the entry module, the script path, and the foreign directory for that one run. They are not written back. The entry module's top-level executable code is the root of the script, and the bindings it reaches are inlined.

```text
plylang check [dir]
plylang build [dir] [--exports [--all] [--check] [<module>...]] [--watch] [--entry <module>] [--out <dir>] [--foreign <dir>]
plylang compile [dir] [--entry <module>] [--out <file>] [--foreign <dir>]
plylang test [pattern]
plylang docs [dir] [--out <file>]
plylang check --parse <file>
plylang check --js <file>
```

`plylang check` checks every file under the source directory, the imports, foreign words, and each `?` check. It writes no files. The default directory is the current one. `plylang build` checks the modules and writes them into the output directory. It leaves each `?` check out of that typecheck and out of both files. An import is written when the built program uses that name, when `@` re-exports it, or when an instance in this file binds that imported word. A `.js` file is written when the module has a JavaScript export, top-level executable code, or is `ply.entry`. A `.d.ply` file begins with `language 2` and is written when `@` names something, or when the file writes an instance an importer can see. A file with `() @` (or no `@`), no such instance, no top-level code, and not `ply.entry` writes nothing, and a file already at that path is removed. A `.js` or `.d.ply` under the output directory is removed when its path is a module path and that source file is gone. Any other file stays, including the page script `script.js`. An empty directory under the output directory is removed. The output directory itself stays. `build` does not change `exports`. `plylang build --exports` refreshes the `ply` and `import` paths of modules already listed in `exports`. A source file is added when its name is passed, as in `plylang build --exports Data/Sheet`, or when `--all` is passed. `--all` adds each source module whose `@` names something, and each source module that writes an instance an importer can see. Several names may follow `--exports`. A name that is not a source file is an error, and this run writes nothing. Names that stay out of the list are printed under `not exported`. `plylang build --exports --check` prints that report and leaves `package.json` unchanged. The modules are still written. The exit code is 1 when a path would change, an entry names a module that is gone, or `--all` would add a module whose `@` names something or that writes an instance an importer can see. `not exported` by itself leaves the exit code at 0. `--all` together with a module name is rejected. `--watch` cannot be combined with `--exports`. A module whose file is gone is removed when its entry has a `ply` field. A key that does not name a module of this package stays as written. On a module that stays, the `ply` and `import` strings are updated and the other fields stay. A module with no `.js` keeps `ply` and has no `import`. `.` follows `ply.entry` from the file on disk when that module is listed or is being added. With no `ply.entry`, a hand-written `.` stays. Each written path uses `ply.out` from that file. `--entry`, `--out`, and `--foreign` apply to this run and stay out of `package.json`. A module of this package is imported by its path under the source directory, whether or not `exports` lists it. Another package finds the module through the `exports` entry.

A check (probe) ends with `?`:

```ply
"seed stays" < 0 > [
  < 2 10 Occurrence > streamFrom
  0 stepper
  0 runAt
  1 valueAt
] ?
```

The name is a string literal. The picture is the stack from the bottom upward. The quotation is the program, and it starts from an empty stack. `< 1 2 >` is two values. `<>` is an empty stack. The quotation calls words of this file, including a word that stays off the `@` list. A word the check alone needs is written inside the quotation. The check is not a published name.

`plylang test` builds the package, then finds `?` checks in source files that match one pattern. The pattern is relative to the source directory. The default is `**/*.ply`. `*` matches inside one path segment. `**` matches across directories. Quote the pattern so the shell does not expand `*`. A file with no `?` is left out. The runner typechecks each check and runs it. The comparison is structural. A failure prints the name, `file:line`, and both stack pictures. One failed check still lets the other checks in that file run. A throw is a failure of that named check. One file that does not compile still lets the other files run. The runner writes the check into a temporary directory inside the package and deletes that directory when the run ends, including when a check fails to compile. The modules in the output directory stay, and they contain no check. A source file cannot import a package that is only a `devDependency`. A failed check, a compile error, or a throw exits 1. No file matched exits 1 with `no tests matched`. Color is used when stdout is a terminal and `NO_COLOR` is unset.

A module with top-level executable code runs that code when loaded, so `node dist/App.js` runs the program directly and a `package.json` script can name that file. A module without top-level code is a pure library. `plylang compile` also writes the modules, then one classic page script. `--out` names that file; otherwise it is `script.js` beside the modules. `--entry` names the module for this run, instead of `ply.entry`. The entry module must contain top-level executable code, which roots the page script, and bindings reachable from it are inlined. `compile` does not rewrite `exports`. `--foreign` names the foreign directory for this run. A relative `--out` or `--foreign` stays inside the package.

`plylang docs` writes `DOCS.md` at the package root. `--out` names another file. A module heading is the string used to import it: the package name and the path, or only the path when there is no name. The prose comes from `//`. Inside a module the sections are `Types`, `Classes`, `Instances`, and `Words`. An empty section is left out. The name of a type, a class, or a word is a heading under its section. A method is a heading after its class. The class heading carries the class text. The method heading carries that method's text. `Instances` lists each class written in that file, one class on a line. A line has the class and the type, with no comment and no method bindings.

`plylang check --parse` prints how one file was parsed, and it does not check types. `plylang check --js` prints the JavaScript that `build` would write for that file. Outside a package that is the JavaScript of the one file, and imports are not resolved.

The exit code is 0 for success, 1 for a diagnostic, and 2 for bad arguments. `--help` prints the same lines. Messages are in English: `file:line:column: error: PLxxxx: message`, and the next line is a link to the matching section of `docs/Errors.md`.

What enters a word's function is its own prefix, from the bottom upward. One result is returned by itself. Several results come back as a JavaScript array: that is the calling convention, and it is not an `(Array a)` value. The words from `dup` through `over2` do not become calls. `call`, `dip`, `keep`, `bi`, `if`, and their neighbors inline the body of the quotation. `cons` builds a quotation that pushes the value under it and then runs it.

## Building

From this repository:

```text
cargo build --release
```

`target/release/plylang` and `target/release/plylang-ls` are the compiler and the server. The server speaks LSP over stdio. In a package with a `ply` field it resolves imports the same way `plylang build` does.

`@plylang/plylang` installs the `plylang` command. `@plylang/language-server` installs `plylang-ls` and depends on the same version of the compiler. Publish the compiler and its six platform packages before the server package and its six platform packages. `.github/workflows/publish.yml` does that when a GitHub release is published. Version `2.x` is language `2`. A minor or a patch of the compiler does not change the language number. `PLYLANG_BIN` and `PLYLANG_LS_BIN` supply a binary of their own.

`node script/stage-native.js <platform> <binary-dir> <out-dir> plylang` writes one compiler platform package. The same command with `plylang-ls` writes `@plylang/language-server-<os>-<arch>`. Each archive holds one binary.

Highlighting is the [tree-sitter-ply](https://github.com/algosail/tree-sitter-ply) grammar. The Zed extension is the neighboring repository `zed-ply`. It installs `@plylang/language-server` for the editor. In this repository, `cargo build -p plylang-ls` is what the extension runs.

The license is MIT.
