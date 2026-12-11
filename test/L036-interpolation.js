// L036-interpolation: template strings `$"…{expr}…"` and `` $`…` `` (DESIGN.md "Tokens", "The parser", "The AST"
// and "Evaluation"). Expected outcomes are OPA v1.23.0's.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (query, input, data) => rego({ query, input, data });
const bindings = (query, input, data) => JSON.parse(run(query, input, data))
  .map((row) => JSON.stringify(row.bindings ?? {}));
const withModule = (module, query, input, data) => rego({ modules: [module], query, input, data });
const moduleBindings = (module, query, input, data) => JSON.parse(withModule(module, query, input, data))
  .map((row) => JSON.stringify(row.bindings ?? {}));

function parseError(query, input, data) {
  assert.throws(() => rego({ query, input, data }), (err) => {
    assert.equal(err.name, 'RegoError');
    assert.equal(err.code, 'rego_parse_error');
    return true;
  });
}

test('empty and plain templates', () => {
  assert.deepEqual(bindings('x = $""'), ['{"x":""}']);
  assert.deepEqual(bindings('x = $"foo bar baz"'), ['{"x":"foo bar baz"}']);
  assert.deepEqual(bindings('x = $``'), ['{"x":""}']);
  assert.deepEqual(bindings('x = $`foo\nbar\nbaz\n`'), ['{"x":"foo\\nbar\\nbaz\\n"}']);
  assert.deepEqual(moduleBindings('package test\n\np := $""\n', 'data.test.p = x'), ['{"x":""}']);
});

test('escapes', () => {
  assert.deepEqual(bindings('x = $"\\t\\n\\""'), ['{"x":"\\t\\n\\""}']);
  assert.deepEqual(bindings('x = $"\\{42}"'), ['{"x":"{42}"}']);
  assert.deepEqual(bindings('x = $"foo \\{42} bar"'), ['{"x":"foo {42} bar"}']);
  assert.deepEqual(bindings('x = $"\\{{42}"'), ['{"x":"{42"}']);
  assert.deepEqual(bindings('x = $`\\{42}`'), ['{"x":"{42}"}']);
  assert.deepEqual(bindings('x = $`a\\nb`'), ['{"x":"a\\\\nb"}']);
  assert.deepEqual(bindings('x = $"\\\\{42}"'), ['{"x":"\\\\42"}']);
  assert.deepEqual(moduleBindings('package test\n\na := $"\\{42}"\nb := $"foo \\{42} bar"\nc := $"foo \\{42} bar \\{43} baz"\nd := $"\\{{42}"\n', 'data.test = x'),
    ['{"x":{"a":"{42}","b":"foo {42} bar","c":"foo {42} bar {43} baz","d":"{42"}}']);
});

test('values as text', () => {
  assert.deepEqual(bindings('x = $"{42}, {13.37}, {true}, {"foo"}, {null}"'),
    ['{"x":"42, 13.37, true, foo, null"}']);
  assert.deepEqual(bindings('x = $"{[]}, {[42, 13.37, true, "foo", null]}, {set()}, {{42}}, {{}}, {{"a": "b"}}"'),
    ['{"x":"[], [42, 13.37, true, \\"foo\\", null], set(), {42}, {}, {\\"a\\": \\"b\\"}"}']);
  assert.deepEqual(bindings('x = $"{1 + 2 * 3}"'), ['{"x":"7"}']);
  assert.deepEqual(bindings('x = $"{[1, 2]}"'), ['{"x":"[1, 2]"}']);
});

test('variables, refs and undefined parts', () => {
  assert.deepEqual(moduleBindings('package test\n\na := "foo"\nb := "bar"\n\np := $"{a} {b}"\n', 'data.test.p = x'),
    ['{"x":"foo bar"}']);
  assert.deepEqual(moduleBindings('package test\n\na := "foo"\n\np := $"{data.test.a} {data.b} {input.c}"\n',
    'data.test.p = x', '{"c":"baz"}', '{"b":"bar"}'), ['{"x":"foo bar baz"}']);
  assert.deepEqual(bindings('x = $"{input.x}, {data.y}"'), ['{"x":"<undefined>, <undefined>"}']);
  assert.deepEqual(moduleBindings('package test\n\np := $"{input.x}"\n', 'data.test.p = x'), ['{"x":"<undefined>"}']);
  assert.deepEqual(bindings('x = $"q{input.z}"'), ['{"x":"q<undefined>"}']);
});

test('nested templates', () => {
  assert.deepEqual(moduleBindings('package test\n\na := "foo"\nb := "bar"\n\np := $"{$"{a}"} {$"{$"{b}"} baz"}"\n',
    'data.test.p = x'), ['{"x":"foo bar baz"}']);
  assert.deepEqual(moduleBindings('package test\n\np := $"{$"{data.a}"} {$"{$"{data.b}"} baz"}"\n',
    'data.test.p = x', undefined, '{"b":"bar"}'), ['{"x":"<undefined> bar baz"}']);
  assert.deepEqual(moduleBindings('package test\n\np := $"{$"{data.a}"} {$"{$"{data.b}"} baz"}"\n',
    'data.test.p = x', undefined, '{"a":"foo"}'), ['{"x":"foo <undefined> baz"}']);
});

test('multiline templates', () => {
  assert.deepEqual(moduleBindings('package test\n\na := "foo"\nb := "bar"\n\np := $`{a}\n{b}`\n', 'data.test.p = x'),
    ['{"x":"foo\\nbar"}']);
  assert.deepEqual(moduleBindings('package test\n\np := $`{42},\n{13.37},\n{true},\n{"foo"},\n{null}`\n',
    'data.test.p = x'), ['{"x":"42,\\n13.37,\\ntrue,\\nfoo,\\nnull"}']);
  assert.deepEqual(moduleBindings('package test\n\np := $`{$"{data.a}"}\n{$`{$"{data.b}"}\nbaz`}`\n',
    'data.test.p = x', undefined, '{"b":"bar"}'), ['{"x":"<undefined>\\nbar\\nbaz"}']);
});

test('with inside a template expression', () => {
  assert.deepEqual(moduleBindings('package test\n\na := input.a\n\np := $"foo {a with input as {"a": 42}}"\n',
    'data.test.p = x'), ['{"x":"foo 42"}']);
  assert.deepEqual(moduleBindings('package test\n\na := input.a\n\np := $"v {a with input as {"a": 1} with input as {"a": 2}}"\n',
    'data.test.p = x'), ['{"x":"v 2"}']);
  assert.deepEqual(moduleBindings('package test\n\na := input.a\n\np := $"v {a with input as {"a": 42}} {input.b}"\n',
    'data.test.p = x', '{"b": "x"}'), ['{"x":"v 42 x"}']);
  assert.deepEqual(moduleBindings('package test\n\na := input.a\n\np := $"v {a with input as input.zzz}"\n',
    'data.test.p = x'), ['{"x":"v <undefined>"}']);
});

test('with outside the template string', () => {
  assert.deepEqual(moduleBindings('package test\n\na := input.a\nb := input.b\n\np := x if {\n  x := $"foo {a} {b}"\n    with input.a as 42\n    with input.b as "bar"\n}\n', 'data.test.p = x'), ['{"x":"foo 42 bar"}']);
  assert.deepEqual(moduleBindings('package test\n\na := input.a\nb := input.b\n\np := x if {\n  x := $"foo {a} {b}"\n    with input as {"a": 42}\n    with input as {"b": "bar"}\n}\n', 'data.test.p = x'), ['{"x":"foo <undefined> bar"}']);
});

test('a template as a function argument pattern', () => {
  assert.deepEqual(moduleBindings('package test\n\np := f("foo bar")\n\nf($"{x} {input.y}") := 42 if {\n  x = "foo"\n}\n',
    'data.test.p = x', '{"y":"bar"}'), ['{"x":42}']);
  assert.deepEqual(moduleBindings('package test\n\np := f("foo bar")\n\nf($`{x} {input.y}`) := 42 if {\n  x = "foo"\n}\n',
    'data.test.p = x', '{"y":"bar"}'), ['{"x":42}']);
  assert.deepEqual(moduleBindings('package test\n\np := f("other")\n\nf($"{x} {input.y}") := 42 if {\n  x = "foo"\n}\n',
    'data.test.p = x', '{"y":"bar"}'), []);
});

test('templates in queries and comparisons', () => {
  assert.deepEqual(bindings('x = $""'), ['{"x":""}']);
  assert.deepEqual(bindings('x = $"foo"'), ['{"x":"foo"}']);
  assert.deepEqual(bindings('x = $"{true} {null} {42} {1.2} {"foo"} {[1, 2]} {{1}} {{"a": 1}}"'),
    ['{"x":"true null 42 1.2 foo [1, 2] {1} {\\"a\\": 1}"}']);
  assert.deepEqual(moduleBindings('package test\n\np if {\n  true\n}\n',
    'x = 42; y = $"{x} {data.test.p} {data.a} {input.b}"', '{"b":"bar"}', '{"a":"foo"}'),
    ['{"x":42,"y":"42 true foo bar"}']);
  assert.deepEqual(bindings('x = $"a{1}"; x == "a1"'), ['{"x":"a1"}']);
  assert.deepEqual(bindings('x = $"a{1}"; x < "a2"'), ['{"x":"a1"}']);
});

test('templates with collections, functions and rules', () => {
  assert.deepEqual(moduleBindings('package test\n\nf(x) := $"got {x}"\n\np := f("hi")\n', 'data.test.p = x'),
    ['{"x":"got hi"}']);
  assert.deepEqual(moduleBindings('package test\n\np := [$"a{1}", $"b{2}"]\n', 'data.test.p = x'),
    ['{"x":["a1","b2"]}']);
  assert.deepEqual(moduleBindings('package test\n\np contains $"item-{x}" if { x := input.n }\n',
    'data.test.p = x', '{"n": 5}'), ['{"x":["item-5"]}']);
  assert.deepEqual(moduleBindings('package test\n\np[$"k-{input.n}"] := $"v{input.n}"\n',
    'data.test.p = x', '{"n": 5}'), ['{"x":{"k-5":"v5"}}']);
});

test('internal.template_string', () => {
  assert.deepEqual(bindings('x = internal.template_string(["a", 42, true])'), ['{"x":"a42true"}']);
  assert.deepEqual(bindings('x = internal.template_string([])'), ['{"x":""}']);
  assert.deepEqual(bindings('x = internal.template_string([{"a": 1}])'), ['{"x":"{\\"a\\": 1}"}']);
});

test('template parse errors', () => {
  parseError('x = $"foo');
  parseError('x = $"foo {42"');
  parseError('x = $"{}"');
  parseError('x = $"a\\}b"');
  parseError('x = $x');
  parseError('x = $"a\nb"');
});
