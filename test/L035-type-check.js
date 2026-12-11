// L035-type-check: the type checker (DESIGN.md "Type checker"). Undefined functions and arity, builtin
// argument kinds, match errors, undefined refs, function-as-reference — each reported the way OPA v1.23.0
// reports it, and only the first error. Programs the head already passes keep passing.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (modules, query, extra = {}) => rego({ modules, query, ...extra });
const typeErr = (message) => (err) => err.code === 'rego_type_error' && err.message === message;
const throwsType = (modules, query, message, extra) =>
  assert.throws(() => run(modules, query, extra), typeErr(message));

test('undefined functions: a bare call, a qualified call, an input call', () => {
  throwsType(['package test\nq := nosuch(1)\n'], 'data.test.q', 'undefined function nosuch');
  throwsType(['package test\nq := data.test.nosuch(1)\n'], 'data.test.q', 'undefined function data.test.nosuch');
  throwsType(['package test\nq := input.f(1)\n'], 'data.test.q', 'undefined function input.f');
  // A bare ref is not a call: a missing rule is undefined, not an error.
  assert.equal(run(['package test\nq := data.test.nosuch\n'], 'data.test.q'), '[]');
});

test('arity: builtins take one generated output, user functions report the count', () => {
  throwsType(['package test\nq := count()\n'], 'data.test.q', 'count: arity mismatch');
  throwsType(['package test\nq := count([1], 2, 3)\n'], 'data.test.q', 'count: arity mismatch');
  // A bare call as an Expr term may carry the output operand.
  assert.equal(run(['package test\nq := 1 if { count([1, 2], n); n == 2 }\n'], 'data.test.q'), '[{"expressions":[{"text":"data.test.q","value":1}]}]');
  throwsType(['package test\nf(x, y) := x\nq := f(1)\n'], 'data.test.q', 'function data.test.f has arity 2, got 1 argument');
  throwsType(['package test\nf(x) := x\nq := f(1, 2)\n'], 'data.test.q', 'function data.test.f has arity 1, got 2 arguments');
  // A call of a rule that is not a function has arity 0.
  throwsType(['package test\np := 1\nq := p(1)\n'], 'data.test.q', 'function data.test.p has arity 0, got 1 argument');
});

test('invalid arguments: literals, rule values, function results, static fields', () => {
  throwsType(['package test\nq := plus("a", 1)\n'], 'data.test.q', 'plus: invalid argument(s)');
  throwsType(['package test\nq := count(1)\n'], 'data.test.q', 'count: invalid argument(s)');
  throwsType(['package test\nf(x) := x + 1\np := f("a")\n'], 'data.test.p', 'data.test.f: invalid argument(s)');
  throwsType(['package test\nx := 1\nq := count(x)\n'], 'data.test.q', 'count: invalid argument(s)');
  throwsType(['package test\nq := {"a": 1}["a"] + "x"\n'], 'data.test.q', 'plus: invalid argument(s)');
  throwsType(['package test\np := 1\nq := p + "a"\n'], 'data.test.q', 'plus: invalid argument(s)');
  throwsType(['package test\nx := [1, "a"]\nq := x[1] + 1\n'], 'data.test.q', 'plus: invalid argument(s)');
  // A string is a countable collection; a var index takes the union of the elements.
  assert.equal(run(['package test\nq := count("abc")\n'], 'x := data.test.q'), '[{"bindings":{"x":3},"expressions":[{"text":"x := data.test.q","value":true}]}]');
  assert.equal(run(['package test\nx := [1, "a"]\nq := x[0] + 1\n'], 'x := data.test.q'), '[{"bindings":{"x":2},"expressions":[{"text":"x := data.test.q","value":true}]}]');
});

test('match errors: `=` between kinds, `in` against a collection of the wrong kind', () => {
  throwsType(['package test\nq := 1 if { x := 1; x = "a" }\n'], 'data.test.q', 'match error');
  throwsType(['package test\nq := 1 if { 1 = "a" }\n'], 'data.test.q', 'match error');
  throwsType(['package test\nq := 1 if { "a" in [1, 2] }\n'], 'data.test.q', 'match error');
  assert.equal(run(['package test\nq := 1 if { 1 in [1, "a"] }\n'], 'data.test.q'), '[{"expressions":[{"text":"data.test.q","value":1}]}]');
});

test('undefined refs: missing fields, out-of-bounds indexes, var-headed refs', () => {
  throwsType(['package test\nq := {"a": 1}["b"]\n'], 'data.test.q', 'undefined ref: {"a": 1}.b');
  throwsType(['package test\np := 1\nq := p.b\n'], 'data.test.q', 'undefined ref: data.test.p.b');
  throwsType(['package test\nx := [1, 2]\nq := x[5]\n'], 'data.test.q', 'undefined ref: data.test.x[5]');
  throwsType(['package test\nq := 1 if { x := {"a": 1}; y := x["b"] }\n'], 'data.test.q', 'undefined ref: x.b');
  // A var key takes the dynamic part; a missing rule under data is undefined, not an error.
  assert.equal(run(['package test\nx := {"a": 1}\nq := x[k] if { k := "a" }\n'], 'x := data.test.q'), '[{"bindings":{"x":1},"expressions":[{"text":"x := data.test.q","value":true}]}]');
  assert.equal(run(['package test\nq := data.test.missing\n'], 'data.test.q'), '[]');
});

test('a function used as a reference, not called', () => {
  throwsType(['package test\nf(x) := x\np := f\n'], 'data.test.p', 'function data.test.f used as reference, not called');
  throwsType(['package test\nf(x) := x\np := data.test.f[0]\n'], 'data.test.p', 'function data.test.f[0] used as reference, not called');
});

test('an every body is ref-checked but never expr-checked', () => {
  // The every body is false at runtime (a number plus a string is undefined), so q is undefined — the
  // point is no type error is thrown for the `x + "a"` inside it.
  assert.equal(run(['package test\nq := 1 if { every x in [1, "a"] { x + "a" > 0 } }\n'], 'data.test.q'), '[]');
  throwsType(['package test\np := 1\nq := 1 if { every x in [1, 2] { x > 0; data.test.p[0] } }\n'], 'data.test.q', 'undefined ref: data.test.p[0]');
});

test('a bad ref hides the error its value would cause, and rules type in dependency order', () => {
  throwsType(['package test\np := 1\ny := plus(data.test.p[0], 1)\n'], 'data.test.y', 'undefined ref: data.test.p[0]');
  throwsType(['package test\np := f("a")\nf(x) := x + 1\n'], 'data.test.p', 'data.test.f: invalid argument(s)');
  throwsType(['package test\ndefault p := "s"\nq := p + 1\n'], 'data.test.q', 'plus: invalid argument(s)');
  // A rule whose body fails is any, so its readers see no spurious error: only the count error reports.
  throwsType(['package test\np := count(1)\nq := p + "a"\n'], 'data.test.q', 'count: invalid argument(s)');
});
