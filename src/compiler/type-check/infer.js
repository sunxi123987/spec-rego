// Term types and unification for L035-type-check: OPA v1.23.0's TypeEnv.GetByValue/GetByRef (env.go) and the
// unify1/unify2 of its check.go. A null type is unknown: never an error on its own, only a reason to skip a
// check. Comprehension bodies are typed where the body checker visits them (check.js caches the body scope per
// comprehension node); typeOfTerm reads that cache, falling back to the enclosing scope when unvisited.

import { catalogueEntry } from '../../core/catalogue.js';
import { compare } from '../../core/value.js';
import { segKey } from '../modules/safety.js';
import { extentType, nodeAt } from './env.js';
import {
  ANY, functionType, isNilType, orType, scalarType, selectStatic, unifies, valuesOf,
} from './types.js';

/** The body scope a comprehension node was checked in, or undefined. Set by check.js. */
const comprEnvs = new WeakMap();
export function setComprEnv(node, env) { comprEnvs.set(node, env); }

/** The function type of the call `term`, or null when the callee is unknown: a builtin's declared type, or a user function's type from the rule tree. */
export function calleeType(term, env) {
  const { target } = term;
  if (target === undefined || target === null) return null;
  if (target.kind === 'builtin') {
    const entry = catalogueEntry(target.name);
    return entry === undefined ? null : functionType(entry.decl.args, entry.decl.result);
  }
  const tpe = nodeAt(env, target.path)?.type ?? null;
  return tpe !== null && tpe.kind === 'function' ? tpe : null;
}

/** The type of the call `term`: its operator's result type, or null when the operator is unknown. */
export function callResultType(term, env) {
  const fn = calleeType(term, env);
  return fn === null ? null : fn.result;
}

/** The type of an object literal: static fields for scalar keys, a dynamic part for the rest. A later field with the same key replaces the earlier one. */
function typeOfObject(term, env) {
  const fields = [];
  let dynamic = null;
  for (const [k, v] of term.entries) {
    if (k.kind === 'Scalar') {
      const at = fields.findIndex((f) => compare(f.key, k.value) === 0);
      if (at >= 0) fields[at] = { key: k.value, value: typeOfTerm(v, env) };
      else fields.push({ key: k.value, value: typeOfTerm(v, env) });
    } else {
      dynamic = { key: typeOfTerm(k, env), value: typeOfTerm(v, env) };
    }
  }
  return { kind: 'object', static: fields, dynamic };
}

/** The type of a comprehension: its term's type in the checked body's env, as a collection. */
function typeOfCompr(term, env) {
  const scope = comprEnvs.get(term) ?? env;
  if (term.kind === 'ArrayCompr') return { kind: 'array', static: null, dynamic: typeOfTerm(term.term, scope) };
  if (term.kind === 'SetCompr') return { kind: 'set', of: typeOfTerm(term.term, scope) };
  return { kind: 'object', static: null, dynamic: { key: typeOfTerm(term.key, scope), value: typeOfTerm(term.value, scope) } };
}

/** The type of the term `term` in `env`: OPA's GetByValue. */
export function typeOfTerm(term, env) {
  if (term === null || term === undefined) return null;
  switch (term.kind) {
    case 'Scalar':
      return scalarType(term.value);
    case 'Var':
      return env.vars.get(term.name) ?? null;
    case 'Ref':
      return refType(term, env);
    case 'Call':
      return callResultType(term, env);
    case 'ArrayTerm':
      return { kind: 'array', static: term.items.map((item) => typeOfTerm(item, env)), dynamic: null };
    case 'ObjectTerm':
      return typeOfObject(term, env);
    case 'SetTerm': {
      let of = null;
      for (const item of term.items) of = orType(of, typeOfTerm(item, env));
      return { kind: 'set', of };
    }
    case 'ArrayCompr':
    case 'SetCompr':
    case 'ObjectCompr':
      return typeOfCompr(term, env);
    case 'Template':
      return { kind: 'string' };
    default:
      return null;
  }
}

/** The type of the value selected by `segments` from type `t`: OPA's selectRef. A variable, ref or composite
 * segment takes the values of the collection (an empty collection yields any); a constant segment selects the
 * static field or element, or null when there is none. */
export function selectRefFromType(t, segments) {
  if (t === null || segments.length === 0) return t;
  const [head, ...tail] = segments;
  if (head.kind === 'Var' || head.kind === 'Ref' || head.kind === 'Call'
    || head.kind === 'ArrayTerm' || head.kind === 'ObjectTerm' || head.kind === 'SetTerm') {
    if (t.kind === 'array' && (t.static === null || t.static.length === 0) && t.dynamic === null) return ANY;
    if (t.kind === 'object' && (t.static === null || t.static.length === 0) && t.dynamic === null) return ANY;
    if (t.kind === 'set' && t.of === null) return ANY;
    return selectRefFromType(valuesOf(t), tail);
  }
  if (head.kind !== 'Scalar') return null;
  return selectRefFromType(selectStatic(t, head.value), tail);
}

/** The type of the ref `ref` in `env`: OPA's GetByRef. A missing rule is unknown (null), never an error; `input` and anything under it is any. */
export function refType(ref, env) {
  const { head } = ref;
  if (head.kind === 'Var' && head.name === 'data') {
    let node = env.root;
    let i = 0;
    while (i < ref.path.length) {
      const seg = ref.path[i];
      if (node.type !== null) {
        if (seg.kind === 'Scalar') {
          const child = node.children.get(segKey(seg.value));
          if (child !== undefined) {
            node = child;
            i += 1;
            continue;
          }
        }
        return selectRefFromType(node.type, ref.path.slice(i));
      }
      if (seg.kind !== 'Scalar') return selectRefFromType(extentType(node), ref.path.slice(i));
      const child = node.children.get(segKey(seg.value));
      // A child that is not a rule is base data, not a missing rule: OPA's getRefFallback returns the
      // empty any for a ref under a root document, so the ref is any, never null.
      if (child === undefined) return ANY;
      node = child;
      i += 1;
    }
    return extentType(node);
  }
  if (head.kind === 'Var' && head.name === 'input') return ANY;
  if (head.kind === 'Var') {
    const tpe = env.vars.get(head.name) ?? null;
    if (tpe === null) return null;
    return selectRefFromType(tpe, ref.path);
  }
  const tpe = typeOfTerm(head, env);
  if (tpe === null) return null;
  return selectRefFromType(tpe, ref.path);
}

/** The term `term` against a membered or empty `any` `want`: an empty `any` binds every part of the term to any; a membered one tries each member in turn. `parts` are the term's bound parts. */
function unify1Any(env, term, want, parts) {
  if (want.of.length === 0) {
    for (const part of parts) unify1(env, part, ANY, true);
    return true;
  }
  let ok = false;
  for (const m of want.of) ok = unify1(env, term, m, true) || ok;
  return ok;
}

/** A composite term against `want`: a matching collection kind goes pairwise, an `any` goes through the member helper, anything else cannot unify. */
function unify1Composite(env, term, want, union) {
  switch (term.kind) {
    case 'ArrayTerm': {
      if (want !== null && want.kind === 'array') return unify1Array(env, term, want, union);
      if (want !== null && want.kind === 'any') return unify1Any(env, term, want, term.items);
      return false;
    }
    case 'ObjectTerm': {
      if (want !== null && want.kind === 'object') return unify1Object(env, term, want, union);
      if (want !== null && want.kind === 'any') {
        return unify1Any(env, term, want, term.entries.flatMap(([k, v]) => [k, v]));
      }
      return false;
    }
    case 'SetTerm': {
      if (want !== null && want.kind === 'set') {
        const of = valuesOf(want);
        for (const item of term.items) if (!unify1(env, item, of, union)) return false;
        return true;
      }
      if (want !== null && want.kind === 'any') return unify1Any(env, term, want, term.items);
      return false;
    }
    default:
      return false;
  }
}

/** Whether `term` unifies with `want`, binding variables as it goes: OPA's unify1 (`union` unions a var's type instead of replacing it; a call unifies by its result type). */
export function unify1(env, term, want, union) {
  if (term === null || term === undefined) return false;
  if (term.kind === 'ArrayTerm' || term.kind === 'ObjectTerm' || term.kind === 'SetTerm') {
    return unify1Composite(env, term, want, union);
  }
  switch (term.kind) {
    case 'Ref':
    case 'ArrayCompr':
    case 'SetCompr':
    case 'ObjectCompr':
    case 'Call':
    case 'Template':
    case 'Scalar':
      return unifies(typeOfTerm(term, env), want);
    case 'Var': {
      if (!union) {
        const exist = env.vars.get(term.name) ?? null;
        if (exist !== null) return unifies(exist, want);
        if (want !== null) env.vars.set(term.name, want);
        return true;
      }
      env.vars.set(term.name, orType(env.vars.get(term.name) ?? null, want));
      return true;
    }
    default:
      return false;
  }
}

/** The array term `term` against the array type `want`: lengths must match unless the type has a dynamic part, then each element against the type at its position. */
function unify1Array(env, term, want, union) {
  if (term.items.length !== (want.static === null ? 0 : want.static.length) && want.dynamic === null) return false;
  for (let i = 0; i < term.items.length; i++) {
    const at = want.static !== null && i < want.static.length ? want.static[i] : want.dynamic;
    if (!unify1(env, term.items[i], at, union)) return false;
  }
  return true;
}

/** The object term `term` against the object type `want`: lengths must match unless the type has a dynamic part; a constant key unifies against its static field, a variable key types its value as any. */
function unify1Object(env, term, want, union) {
  if (term.entries.length !== (want.static === null ? 0 : want.static.length) && want.dynamic === null) return false;
  for (const [k, v] of term.entries) {
    if (k.kind === 'Scalar') {
      const child = selectStatic(want, k.value);
      if (child !== null) {
        if (!unify1(env, v, child, union)) return false;
      } else {
        return false;
      }
    } else {
      unify1(env, v, ANY, union);
    }
  }
  return true;
}

/** Whether the terms `a` and `b`, of the precomputed types `typeA` and `typeB`, unify: OPA's unify2. One unknown side takes the other's type; two known sides must unify; two unknown sides unify structurally. */
export function unify2(env, a, typeA, b, typeB) {
  const nilA = isNilType(typeA);
  const nilB = isNilType(typeB);
  if (nilA && !nilB) return unify1(env, a, typeB, false);
  if (nilB && !nilA) return unify1(env, b, typeA, false);
  if (!nilA && !nilB) return unifies(typeA, typeB);
  if (a.kind === 'ArrayTerm') return unify2Array(env, a, b);
  if (a.kind === 'ObjectTerm') return unify2Object(env, a, b);
  if (a.kind === 'Var') {
    if (b.kind === 'Var') return unify2Var(env, a, b);
    if (b.kind === 'ArrayTerm') return unify2Array(env, b, a);
    if (b.kind === 'ObjectTerm') return unify2Object(env, b, a);
    if (b.kind === 'Ref') return unify1(env, a, ANY, false);
  }
  if (a.kind === 'Ref' && b.kind === 'Var') return unify1(env, b, ANY, false);
  return false;
}

/** The array term `a` against the term `b`: pairwise against another array of the same length, or the array against a variable, which takes the array's type. */
function unify2Array(env, a, b) {
  if (b.kind === 'ArrayTerm') {
    if (a.items.length !== b.items.length) return false;
    for (let i = 0; i < a.items.length; i++) {
      if (!unify2(env, a.items[i], typeOfTerm(a.items[i], env), b.items[i], typeOfTerm(b.items[i], env))) return false;
    }
    return true;
  }
  if (b.kind === 'Var') return unify2Var(env, a, b);
  return false;
}

/** The object term `a` against the term `b`: pairwise on the keys both hold, when the key sets agree, or the object against a variable, which takes the object's type. */
function unify2Object(env, a, b) {
  if (b.kind === 'ObjectTerm') {
    const keysA = a.entries.map(([k]) => k);
    const keysB = b.entries.map(([k]) => k);
    if (keysA.length !== keysB.length) return false;
    for (const [k, v] of a.entries) {
      const other = b.entries.find(([bk]) => bk.kind === 'Scalar' && k.kind === 'Scalar' && compare(bk.value, k.value) === 0);
      if (other === undefined) return false;
      if (!unify2(env, v, typeOfTerm(v, env), other[1], typeOfTerm(other[1], env))) return false;
    }
    return true;
  }
  if (b.kind === 'Var') return unify2Var(env, a, b);
  return false;
}

/** A composite term `a` against a variable `b`: the variable takes the term's type, and the term takes any. */
function unify2Var(env, a, b) {
  return unify1(env, a, ANY, false) && unify1(env, b, typeOfTerm(a, env), false);
}
