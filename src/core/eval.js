// The evaluator's calling convention (DESIGN.md "Evaluation"), the one place it lives:
//
//   evaluate(term, env)          the values `term` takes under `env`: an iterable of [value, env] pairs, produced
//                                lazily, each env binding whatever unbound variables the term bound to give it (a ref
//                                with an unbound variable, `data.users[i]`, yields once per key). Undefined is no pair.
//   match(term, value, env)      the envs under which `term` equals the known `value`: a variable binds, a pattern
//                                destructures, anything else is evaluated and compared
//   evalLiteral(literal, env)    the envs under which a body literal holds (each `with` and `not` applied first)
//   evalBody(body, env)          the envs under which every literal holds, left to right (a conjunction)
//
// A term's or a literal's evaluator is the registry's `node` entry for its kind; an evaluator is normally a generator,
// and a consumer may stop early, so never rely on running to the end. An error OPA reports is a thrown RegoError.
// Collection terms are evaluated here, in the core, as the values they build are core values.

import { InternalError } from './errors.js';
import { num } from './number.js';
import { matchOf, nodeOf } from './registry.js';
import { arrayOf, equal, isArray, isObject, isSet, objectOf, setOf } from './value.js';

function evaluatorOf(kind) {
  const run = nodeOf(kind);
  if (run === undefined) throw new InternalError(`no evaluator for ${kind}`);
  return run;
}

function* evalItems(items, env, index, acc) {
  if (index === items.length) {
    yield [acc, env];
    return;
  }
  for (const [val, e] of evaluate(items[index], env)) {
    yield* evalItems(items, e, index + 1, [...acc, val]);
  }
}

function* evalEntries(entries, env, index, acc) {
  if (index === entries.length) {
    yield [acc, env];
    return;
  }
  const [keyTerm, valTerm] = entries[index];
  for (const [k, e1] of evaluate(keyTerm, env)) {
    for (const [v, e2] of evaluate(valTerm, e1)) {
      yield* evalEntries(entries, e2, index + 1, [...acc, [k, v]]);
    }
  }
}

function* evalCollection(term, env) {
  if (term.kind === 'ObjectTerm') {
    for (const [pairs, e] of evalEntries(term.entries, env, 0, [])) yield [objectOf(pairs), e];
  } else if (term.kind === 'SetTerm') {
    for (const [vals, e] of evalItems(term.items, env, 0, [])) {
      if (vals.some((v) => isArray(v) || isObject(v) || isSet(v))) continue;
      yield [setOf(vals), e];
    }
  } else {
    for (const [vals, e] of evalItems(term.items, env, 0, [])) yield [arrayOf(vals), e];
  }
}

const COLLECTIONS = new Set(['ArrayTerm', 'ObjectTerm', 'SetTerm']);

// Interception. A leaf that lands over this core takes the evaluation of a node kind over without touching the
// files that hold it: intercept(table, kind, run) puts `run` in front of what evaluate ('node'), match ('match') or
// evalLiteral ('literal': a literal's kind, 'With' for one with modifiers, 'Not' for a negated one) does for nodes
// of `kind`. `run` gets the same arguments and, last, `next`: a function of no argument that gives what the
// evaluation before it gives. Several registrations of one kind chain, the latest asked first.
const intercepts = new Map();

/** Registers `run(node, env, next)` (`run(term, value, env, next)` for 'match') in front of the evaluation of `kind`. */
export function intercept(table, kind, run) {
  const key = `${table}:${kind}`;
  intercepts.set(key, [...(intercepts.get(key) ?? []), run]);
}

function intercepted(table, kind, base, args) {
  const chain = intercepts.get(`${table}:${kind}`);
  if (chain === undefined) return base(...args);
  const from = (i) => (i < 0 ? base(...args) : chain[i](...args, () => from(i - 1)));
  return from(chain.length - 1);
}

function evaluateNode(term, env) {
  if (COLLECTIONS.has(term.kind)) return evalCollection(term, env);
  return evaluatorOf(term.kind)(term, env);
}

/** The [value, env] pairs of `term` under `env`. */
export function evaluate(term, env) {
  return intercepted('node', term.kind, evaluateNode, [term, env]);
}

function* matchItems(items, values, env, index) {
  if (index === items.length) {
    yield env;
    return;
  }
  for (const e of match(items[index], values[index], env)) {
    yield* matchItems(items, values, e, index + 1);
  }
}

function* matchObject(term, value, env, index) {
  if (index === term.entries.length) {
    yield env;
    return;
  }
  const [keyTerm, valTerm] = term.entries[index];
  for (const [k, e1] of evaluate(keyTerm, env)) {
    const v = value.get(k);
    if (v === undefined) continue;
    for (const e2 of match(valTerm, v, e1)) yield* matchObject(term, value, e2, index + 1);
  }
}

/** The envs under which `term` equals `value`. */
export function match(term, value, env) {
  return intercepted('match', term.kind, matchTerm, [term, value, env]);
}

function* matchTerm(term, value, env) {
  if (term.kind === 'ArrayTerm') {
    if (isArray(value) && value.length === term.items.length) {
      yield* matchItems(term.items, value, env, 0);
    }
    return;
  }
  if (term.kind === 'ObjectTerm') {
    if (isObject(value) && value.size === term.entries.length) {
      yield* matchObject(term, value, env, 0);
    }
    return;
  }
  const m = matchOf(term.kind);
  if (m !== undefined) {
    yield* m(term, value, env);
    return;
  }
  for (const [v, e] of evaluate(term, env)) if (equal(v, value)) yield e;
}

function domainPairs(domain) {
  if (isArray(domain)) return domain.map((v, i) => [num(BigInt(i)), v]);
  if (isObject(domain)) return domain.entries();
  if (isSet(domain)) return domain.values().map((v) => [v, v]);
  return null;
}

function* evalSomeIn(literal, env) {
  for (const [domain, e] of evaluate(literal.domain, env)) {
    const pairs = domainPairs(domain);
    if (pairs === null) continue;
    if (literal.key && isObject(domain)) continue;
    for (const [k, v] of pairs) {
      const keyEnvs = literal.key ? match(literal.key, k, e) : [e];
      for (const e1 of keyEnvs) yield* match(literal.value, v, e1);
    }
  }
}

function* evalEvery(literal, env) {
  for (const [domain, e] of evaluate(literal.domain, env)) {
    const pairs = domainPairs(domain);
    if (pairs === null) continue;
    if (literal.key && isObject(domain)) continue;
    let holds = true;
    for (const [k, v] of pairs) {
      let pairHolds = false;
      const keyEnvs = literal.key ? match(literal.key, k, e) : [e];
      for (const e1 of keyEnvs) {
        for (const e2 of match(literal.value, v, e1)) {
          const it = evalBody(literal.body, e2)[Symbol.iterator]();
          if (!it.next().done) pairHolds = true;
          it.return?.();
          if (pairHolds) break;
        }
        if (pairHolds) break;
      }
      if (!pairHolds) {
        holds = false;
        break;
      }
    }
    if (holds) yield e;
  }
}

function* evalNot(literal, env) {
  if (literal.kind === 'Expr' && (literal.term?.kind === 'Call'
    || (literal.term?.kind === 'Scalar' && literal.term.value === false))) return;
  const inner = { ...literal, negated: false };
  const it = evalLiteral(inner, env)[Symbol.iterator]();
  const any = !it.next().done;
  it.return?.();
  if (!any) yield env;
}

/** `doc` with `value` at `path`, the object at each step rebuilt without the key being set. */
export function setAtPath(doc, path, value) {
  if (path.length === 0) return value;
  const [head, ...rest] = path;
  const pairs = isObject(doc) ? doc.entries().filter(([k]) => !equal(k, head)) : [];
  const child = isObject(doc) ? doc.get(head) : undefined;
  pairs.push([head, setAtPath(child, rest, value)]);
  return objectOf(pairs);
}

function* evalWith(literal, env) {
  const mods = literal.with;
  function* apply(index, ctx, e) {
    if (index === mods.length) {
      const inner = { ...literal, with: [] };
      for (const e2 of evalLiteral(inner, e.withContext(ctx))) yield e2.withContext(env.ctx);
      return;
    }
    const { target, value } = mods[index];
    for (const [v, e2] of evaluate(value, e)) {
      const path = target.path.map((s) => (s.kind === 'Scalar' ? s.value : undefined));
      if (path.includes(undefined)) continue;
      let next;
      if (target.head.name === 'input') next = ctx.derive({ input: setAtPath(ctx.input, path, v) });
      else if (target.head.name === 'data') next = ctx.derive({ data: setAtPath(ctx.data, path, v) });
      else continue;
      yield* apply(index + 1, next, e2);
    }
  }
  yield* apply(0, env.ctx, env);
}

/** The envs under which the body literal `literal` holds. */
export function evalLiteral(literal, env) {
  const kind = literal.with.length > 0 ? 'With' : literal.negated ? 'Not' : literal.kind;
  return intercepted('literal', kind, evalLiteralNode, [literal, env]);
}

function evalLiteralNode(literal, env) {
  if (literal.with.length > 0) return evalWith(literal, env);
  if (literal.negated) return evalNot(literal, env);
  if (literal.kind === 'Some') return [env];
  if (literal.kind === 'SomeIn') return evalSomeIn(literal, env);
  if (literal.kind === 'Every') return evalEvery(literal, env);
  if (literal.kind === 'And') return evalBody([...literal.left, ...literal.right], env);
  if (literal.kind === 'Or') {
    return (function* () {
      yield* evalBody(literal.left, env);
    })();
  }
  return evaluatorOf(literal.kind)(literal, env);
}

/** The envs under which every literal of `body` from the `from`-th on holds. */
export function* evalBody(body, env, from = 0) {
  if (from === body.length) {
    yield env;
    return;
  }
  for (const e of evalLiteral(body[from], env)) yield* evalBody(body, e, from + 1);
}

/** The first [value, env] pair of `term` under `env`, or undefined when the term is undefined. */
export function first(term, env) {
  const it = evaluate(term, env)[Symbol.iterator]();
  const step = it.next();
  if (step.done) return undefined;
  it.return?.();
  return step.value;
}
