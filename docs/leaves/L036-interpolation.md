# L036-interpolation — template strings

Template strings `$"…{expr}…"` and `` $`…` `` (OPA's `ast/parser.go` template strings, `format.go`
template rendering): a template is a string whose `{expr}` parts are evaluated and rendered as text, a part
that is undefined rendering as the literal text `<undefined>` while the template still yields a string.

- `$"..."` takes the string escapes (`\" \\ \/ \b \f \n \r \t \uXXXX`) and `\{` for a literal `{`
  that does not open an expression; a newline in one is a parse error, as in a string.
- `` $`...` `` is raw: newlines allowed, a backslash literal except for `\{`.
- Values render as OPA's text of them: a string as itself, a number its text, an array `[1, "a"]`,
  an object `{"a": 1}`, a set `{1, 2}` and the empty set `set()`.
- A template is a term everywhere a term is: a rule value, a function argument, a ref segment, a
  collection element, a rule head key, a query. As a pattern (a function argument, a rule head) it
  matches a string by taking it apart along its literal parts and matching each expression part
  against the text between them, a variable binding to its piece as a string, any other term matching
  when the text it renders as equals the piece.

## How it works

- The lexeme (`$`, in `src/lang/interpolation.js`) scans a template into its parts: a string of
  literal text, or a `{expr}` with the expression's source text and its position in the module. The
  `{expr}` is closed by brace counting that skips strings, raw strings, nested templates and `#`
  comments, so a `}` inside any of those does not close the expression.
- The `template` term function parses each `{expr}` by tokenizing its source text and running the
  parser core's `parseTermImpl` over it, with a Parser-shaped object whose tokens are re-offset to
  the module's coordinates, so the terms it builds carry the module's own source text and positions
  and wildcards stay unique across the module. A `with` after the expression (`{a with input as …}`)
  cannot live on a term — the core only puts `with` on literals — so the part is wrapped in a Call
  to `internal.template_with`, a catalogue entry with no implementation: the modules stage resolves
  its target and recurses into its arguments (the inner term and the modifiers) exactly as for any
  call, and the Template evaluator intercepts the call and evaluates the inner term under the
  input/data the modifiers replace, OPA's rule that a `with` on one part leaves the other parts
  alone. Every modifier is applied, later ones winning for the same path.
- The Template node renders its parts left to right, threading the env as a collection's items are,
  so a variable a part binds is visible to the parts after it; a part that takes no value renders
  once as `<undefined>`. The builtin `internal.template_string` is the same rendering of an
  already-built array of parts.
- The Template matcher (`defineMatch`) only matches a string: literal parts must open it, and an
  expression part takes a prefix of what is left, the prefix ending where the literal part after it
  begins (or the whole of it when it is the last part), every prefix tried when another expression
  follows, so adjacent expressions split the text between them every way.

## Shared-core changes this leaf needs

- `src/core/catalogue.js` — the `internal.template_with` entry (`(any, array[any]) => any`), so the
  modules stage resolves the marker call the `with`-in-a-template-expression part is wrapped in.
  It has no implementation and is never evaluated as a call.
- `src/core/eval.js` — `evalWith` applied only the first `with` modifier of a literal
  (`literal.with.slice(0, 1)`); OPA applies every modifier, later ones winning for the same path.
  Applying all of them makes the leaf's `with`-outside-the-template examples pass, and three
  L029-with-docs examples that were wrong before now match OPA too, with no other case changing.

## What does not land here

Comprehensions inside a template expression (`{[x | some x in a]}`) and templates inside a
comprehension need L024-some-in and L026/L027/L028 (array/set/object comprehensions), none of
which is landed, so those public examples still fail to parse. A variable bound only by a template
pattern, and a variable used in a body before the literal that binds it, are refused by the safety
stage, which is single-pass: OPA's fixpoint accepts them, and the head refuses them for every
construct alike, not only for templates.

## Files

- `src/lang/interpolation.js` — the `template` term function and its sub-parser, the `with` wrapping,
  and the registrations.
- `src/lang/interpolation/scan.js` — the lexeme: scanning a template into its parts.
- `src/lang/interpolation/render.js` — the Template node evaluator and matcher, the
  `internal.template_string` builtin.
- `src/core/catalogue.js` — the `internal.template_with` entry.
- `src/core/eval.js` — `evalWith` applies every `with` modifier; `setAtPath` exported for the leaf.
- `test/L036-interpolation.js` — 13 tests, all against OPA v1.23.0's outcomes.
