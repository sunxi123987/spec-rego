# L035-type-check — the type checker

Two compile stages, both `rego_type_error`, both reported the way OPA v1.23.0 reports them
(`check.go`, `env.go`, `types.go`):

- `functions` — every call of an undefined function, and every call whose arity does not fit,
  in source order, rules first and the query last. A call of a rule that exists but is not a
  function has arity 0. The singular is `got 1 argument`.
- `types` — every rule typed in dependency order, every body checked, the query last. The
  first error is the one reported.

## What it checks

- Builtin arguments against the catalogue declarations, including the generated output
  operand (a call gets one extra operand only as the direct term of an `Expr` literal).
- Rule and function result types, including types inferred across rules: a rule's value type,
  a function's argument and result types, partial sets and objects, defaults, and merged
  multi-definition types (unions).
- `=` between kinds (`match error`), `in` against a collection of the wrong kind
  (`match error`), and refs: missing fields, out-of-bounds indexes, and a function used as a
  reference instead of called (`function <ref> used as reference, not called`).
- Arrays as static tuples, objects with static fields, sets with a union element type, and
  `any` for `input`, base data, and refs to documents that are not rules.

## How it works

Before checking, every body is rewritten the way OPA rewrites it (`RewriteExprTerms`, then
`RewriteDynamicTerms`): nested calls are hoisted into generated call exprs before the expr
that holds them, innermost first, and refs in operand positions of call exprs are hoisted
into generated equalities — except a ref that is a direct operand of `=`. After that every
literal is flat, so one literal is one check. A check error is dropped when the same literal
already has a ref or closure error and the error is caused by a nil type: a bad ref makes the
value it selects unknown, and an error about that unknown value is the same error twice.

An `every` body is ref-checked but never expr-checked (OPA's `CheckBody` never descends into
one for exprs), and its key and value stay unbound. A comprehension body is checked in a
child scope, its term with that scope. A rule whose body or head fails is `any`, so its
readers see no spurious error. Rules are typed in dependency order (a rule after the rules
it reads) and their errors are reported in source order.

## Where the modules stage disagrees

The modules stage already reports most undefined functions, arity mismatches, and shallow
arg-kind and ref errors, but in three narrow ways it disagrees with OPA, and this leaf's
stages are the ones that report them right — so a modules-stage refusal of one of those
kinds is vetoed (`onStageError`) and the compiler goes on:

- it always says `got 1 arguments`; OPA says `got 1 argument`;
- it says `undefined function` for a call of an existing non-function rule; OPA says arity 0;
- its shallow arg-kind check fires inside an `every` body, which OPA never expr-checks.

## Files

- `src/compiler/type-check.js` — the two stages and the vetoes.
- `src/compiler/type-check/types.js` — the type algebra (`any`, scalars, arrays, objects,
  sets, functions) and `unifies`.
- `src/compiler/type-check/infer.js` — `typeOfTerm` / `refType` (OPA's `GetByValue` /
  `GetByRef`) and `unify1` / `unify2`.
- `src/compiler/type-check/expand.js`, `dynamics.js` — the two rewrites.
- `src/compiler/type-check/refcheck.js` — the ref checker.
- `src/compiler/type-check/check.js` — the body checker (`checkExpr`, closures, the nil skip).
- `src/compiler/type-check/rules.js` — rules in dependency order, errors in source order.
- `src/compiler/type-check/env.js`, `render.js` — the type environment and OPA-style rendering.
- `test/L035-type-check.js` — 8 tests.

## Known limits

- When a program has two errors, the first is by source order, which matches OPA's location
  sort except for nested calls that both error (OPA puts the outer call first; this build
  hoists innermost first) and for a shallow arg-kind error that the modules stage reports
  before an earlier ref error (the modules stage checks kinds before refs).
- Comprehensions do not parse in this head (L026–L028 have not landed), so their bodies are
  checked only when a later head parses them.
- A query OPA refuses as unsafe is refused here as a type error when the head's safety stage
  does not flag the var; the safety stage is L013's, not this leaf's.
