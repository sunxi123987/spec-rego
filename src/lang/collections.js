// L014-collections: Array, object and set terms: `[…]`, `{k: v}`, `{a, b}`, `set()`, any value as a key, their
// elements evaluated. Its row is in DESIGN.md "Leaves".
//
// Parsing lives here; evaluation lives in the core (DESIGN.md "Evaluation"): `evaluate` builds the values, so each
// node entry below hands its term straight back to it. What the core did not do is hold a composite value inside a
// set: OPA's sets take any value, so src/core/eval.js lets them through as part of this leaf.

import { evaluate } from '../core/eval.js';
import { defineNode, defineSyntax, syntaxOf } from '../core/registry.js';

// A `|` after the first element hands the term to the comprehension leaf that owns it (L026-array-compr,
// L027-set-compr, L028-object-compr); with none landed the term is no comprehension at all.
function toComprehension(p, kind, first, tok) {
  const fn = syntaxOf('comprehension', kind);
  if (fn === undefined) p.fail('comprehensions are not supported here');
  return fn(p, first, tok);
}

// Read `, <item>` repeats until the close token: true when the close was read here, false when the run ended on
// something else, so the caller still expects the close.
function readTail(p, close, readOne) {
  for (;;) {
    if (!p.accept(',')) return false;
    if (p.accept(close)) return true;
    readOne();
  }
}

// `[` (the bracket is already consumed when this runs): `[]`, `[t | body]`, or `[t, …]` with a trailing comma
// allowed; a `|` hands the term to the array comprehension.
function parseArray(p, tok) {
  if (p.accept(']')) return { kind: 'ArrayTerm', text: p.text(tok), items: [] };
  const first = p.parseTerm(0);
  if (p.accept('|')) return toComprehension(p, 'array', first, tok);
  const items = [first];
  if (!readTail(p, ']', () => items.push(p.parseTerm(0)))) p.expect(']');
  return { kind: 'ArrayTerm', text: p.text(tok), items };
}

// `{` (the brace is already consumed when this runs): `{}`, `{k: v, …}` with a trailing comma allowed,
// `{a, b, …}` likewise, or a comprehension after the first element or the first `k: v` pair.
function parseBrace(p, tok) {
  if (p.accept('}')) return { kind: 'ObjectTerm', text: p.text(tok), entries: [] };
  const first = p.parseTerm(0);
  if (p.accept(':')) {
    const firstValue = p.parseTerm(0);
    if (p.accept('|')) return toComprehension(p, 'object', [first, firstValue], tok);
    const entries = [[first, firstValue]];
    const readEntry = () => {
      const k = p.parseTerm(0);
      p.expect(':');
      entries.push([k, p.parseTerm(0)]);
    };
    if (!readTail(p, '}', readEntry)) p.expect('}');
    return { kind: 'ObjectTerm', text: p.text(tok), entries };
  }
  if (p.accept('|')) return toComprehension(p, 'set', first, tok);
  const items = [first];
  if (!readTail(p, '}', () => items.push(p.parseTerm(0)))) p.expect('}');
  return { kind: 'SetTerm', text: p.text(tok), items };
}

// `set()`: the name is already consumed when this runs, so only `(` and `)` are left to read.
function parseEmptySet(p, tok) {
  p.expect('(');
  p.expect(')');
  return { kind: 'SetTerm', text: p.text(tok), items: [] };
}

// The core evaluates collection terms, so each node entry hands its term back to it.
function* evalCollectionTerm(term, env) {
  yield* evaluate(term, env);
}

defineSyntax('term', '[', parseArray);
defineSyntax('term', '{', parseBrace);
defineSyntax('term', 'set()', parseEmptySet);
defineNode('ArrayTerm', evalCollectionTerm);
defineNode('ObjectTerm', evalCollectionTerm);
defineNode('SetTerm', evalCollectionTerm);
