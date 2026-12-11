// L036-interpolation, the evaluation: rendering a Template node's parts as a string, and matching a Template node
// as a pattern (DESIGN.md "Evaluation" and "The AST"). A `with` inside a template expression is a Call to
// internal.template_with (built by src/lang/interpolation.js); this file intercepts it and never lets the generic
// call evaluator run it.

import { CODES, regoError } from '../../core/errors.js';
import { evaluate, setAtPath } from '../../core/eval.js';
import { textOf } from '../../core/text.js';

const isTemplateWith = (term) => term.kind === 'Call'
  && term.target?.kind === 'builtin' && term.target.name === 'internal.template_with';

// The Rego text of a value as a template part renders it: a string as itself, anything else as OPA's text of it
// (a number its text, an array `[1, "a"]`, an object `{"a": 1}`, a set `{1, 2}` and the empty set `set()`).
export const renderValue = (v) => (typeof v === 'string' ? v : textOf(v));

// The [ctx, env] pairs of the `with` modifiers applied one after another (src/core/eval.js evalWith, but every
// modifier, not only the first): each modifier's value is read under the env so far, then set at its target's path
// in the input or the data document, later modifiers winning for the same path. A modifier whose value is
// undefined, or whose target has a non-scalar segment, yields no pair, so the part it modifies is undefined.
function* applyMods(mods, ctx, env) {
  let states = [[ctx, env]];
  for (const { target, value } of mods) {
    const next = [];
    for (const [c, e] of states) {
      for (const [v, e2] of evaluate(value, e)) {
        const path = target.path.map((s) => (s.kind === 'Scalar' ? s.value : undefined));
        if (path.includes(undefined)) continue;
        let derived;
        if (target.head.name === 'input') derived = c.derive({ input: setAtPath(c.input, path, v) });
        else if (target.head.name === 'data') derived = c.derive({ data: setAtPath(c.data, path, v) });
        else continue;
        next.push([derived, e2]);
      }
    }
    states = next;
    if (states.length === 0) return;
  }
  yield* states;
}

// The strings a Template node with a `with` part takes: the inner term under the modifiers' input/data, then back
// under the enclosing context for the parts after it, the whole part `<undefined>` when a modifier's value or the
// inner term is undefined.
function* renderWithPart(call, parts, index, acc, env) {
  const [inner, modsArray] = call.args;
  const mods = modsArray.items.map((pair) => ({ target: pair.items[0], value: pair.items[1] }));
  let any = false;
  for (const [ctx, e] of applyMods(mods, env.ctx, env)) {
    for (const [v, e2] of evaluate(inner, e.withContext(ctx))) {
      any = true;
      yield* renderParts(parts, index + 1, acc + renderValue(v), e2.withContext(env.ctx));
    }
  }
  if (!any) yield* renderParts(parts, index + 1, acc + '<undefined>', env);
}

// The strings a Template node's parts take from the `index`-th on, `acc` the text so far: a string part as itself;
// a term part once per value it takes, and once as `<undefined>` when it takes none (the template still yields a
// string), the env threaded as a collection's items are, so a variable a part binds is visible to the parts after it.
function* renderParts(parts, index, acc, env) {
  if (index === parts.length) {
    yield [acc, env];
    return;
  }
  const part = parts[index];
  if (typeof part === 'string') {
    yield* renderParts(parts, index + 1, acc + part, env);
    return;
  }
  if (isTemplateWith(part)) {
    yield* renderWithPart(part, parts, index, acc, env);
    return;
  }
  let any = false;
  for (const [v, e] of evaluate(part, env)) {
    any = true;
    yield* renderParts(parts, index + 1, acc + renderValue(v), e);
  }
  if (!any) yield* renderParts(parts, index + 1, acc + '<undefined>', env);
}

/** The Template node's evaluator. */
export function* evaluateTemplate(term, env) {
  yield* renderParts(term.parts, 0, '', env);
}

// A template part against the string `piece` it must render as: a variable takes the piece as its value (a string),
// or, when already bound, must render as the piece; any other term must evaluate to a value rendering as the piece.
// A `with` part reads its inner term under the modifiers' input/data, as when the template is evaluated.
function* matchPartText(part, piece, env) {
  if (part.kind === 'Var') {
    const bound = env.lookup(part.name);
    if (bound !== undefined) {
      if (renderValue(bound) === piece) yield env;
    } else {
      yield env.bind(part.name, piece);
    }
    return;
  }
  if (isTemplateWith(part)) {
    const [inner, modsArray] = part.args;
    const mods = modsArray.items.map((pair) => ({ target: pair.items[0], value: pair.items[1] }));
    for (const [ctx, e] of applyMods(mods, env.ctx, env)) {
      for (const [v, e2] of evaluate(inner, e.withContext(ctx))) {
        if (renderValue(v) === piece) yield e2.withContext(env.ctx);
      }
    }
    return;
  }
  for (const [v, e] of evaluate(part, env)) {
    if (renderValue(v) === piece) yield e;
  }
}

// The envs under which a Template node's parts, from the `index`-th on, render as the string `rest`: a string part
// must open it; an expression part takes a prefix of it, the prefix ending where the literal part after it begins
// (or the whole of it when it is the last part), every prefix tried when another expression follows, so adjacent
// expressions split the text between them every way.
function* matchParts(parts, index, rest, env) {
  if (index === parts.length) {
    if (rest === '') yield env;
    return;
  }
  const part = parts[index];
  if (typeof part === 'string') {
    if (!rest.startsWith(part)) return;
    yield* matchParts(parts, index + 1, rest.slice(part.length), env);
    return;
  }
  const next = parts[index + 1];
  for (let len = 0; len <= rest.length; len++) {
    if (next === undefined && len !== rest.length) continue;
    if (typeof next === 'string' && !rest.slice(len).startsWith(next)) continue;
    const piece = rest.slice(0, len);
    for (const e of matchPartText(part, piece, env)) {
      yield* matchParts(parts, index + 1, rest.slice(len), e);
    }
  }
}

// A template as a pattern (a function argument, a rule head): it matches only a string, by taking the string apart
// along its literal parts and matching each expression part against the text between them.
/** The Template node's matcher. */
export function* matchTemplate(term, value, env) {
  if (typeof value !== 'string') return;
  yield* matchParts(term.parts, 0, value, env);
}

/** internal.template_string: the same rendering of an already-built array of parts. */
export const templateString = (vals) => {
  const parts = vals[0];
  if (!Array.isArray(parts)) throw regoError(CODES.evalBuiltin, 'internal.template_string: expected array[any]');
  let out = '';
  for (const v of parts) out += renderValue(v);
  return out;
};
