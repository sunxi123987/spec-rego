// The type algebra of L035-type-check: OPA v1.23.0's types package and the merge/unify rules of its check.go,
// over core/types.js type objects, plus {kind: 'function', args, result} for a user function's type. A null type
// is OPA's nil: unknown, never an error on its own. `any` with no members is every value; with members it is one
// of them. A type object is never mutated once built: orType and mergeTypes always return a fresh one.

import { compare, isNumber, typeName } from '../../core/value.js';

/** Every value: OPA's types.A, shared and frozen, never mutated. */
export const ANY = Object.freeze({ kind: 'any', of: [] });

/** The scalar type of the Rego value `v` (null, boolean, RegoNumber, string); a plain JS number is a number. */
export function scalarType(v) {
  if (typeof v === 'number') return { kind: 'number' };
  return { kind: typeName(v) };
}

/** The function type of the argument types `args` and result type `result`. */
export function functionType(args, result) {
  return { kind: 'function', args, result };
}

/** Whether `t` is `any` with no members (every value). */
export const isAny = (t) => t !== null && t.kind === 'any' && t.of.length === 0;

/** Whether `t` is a function type. */
export const isFunction = (t) => t !== null && t.kind === 'function';

/** Deep equality of two types; null only equals null. */
export function sameType(a, b) {
  if (a === null || b === null) return a === b;
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case 'any':
      return a.of.length === b.of.length && a.of.every((m, i) => sameType(m, b.of[i]));
    case 'array':
      return sameArray(a, b);
    case 'set':
      return sameType(a.of, b.of);
    case 'object':
      return sameObject(a, b);
    case 'function':
      return a.args.length === b.args.length && a.args.every((x, i) => sameType(x, b.args[i])) && sameType(a.result, b.result);
    default:
      return true;
  }
}

/** Deep equality of two array types: the same dynamic part and the same static elements. */
function sameArray(a, b) {
  return sameType(a.dynamic, b.dynamic) && (a.static === null) === (b.static === null)
    && (a.static === null || (a.static.length === b.static.length && a.static.every((s, i) => sameType(s, b.static[i]))));
}

/** Deep equality of two object types: the same dynamic part and the same static fields. */
function sameObject(a, b) {
  if ((a.dynamic === null) !== (b.dynamic === null)) return false;
  if (a.dynamic !== null && (!sameType(a.dynamic.key, b.dynamic.key) || !sameType(a.dynamic.value, b.dynamic.value))) return false;
  if ((a.static === null) !== (b.static === null)) return false;
  if (a.static === null) return true;
  return a.static.length === b.static.length && a.static.every((f) => b.static.some((g) => compare(g.key, f.key) === 0 && sameType(g.value, f.value)));
}

/** The union of `a` and `b`: OPA's types.Or. Two functions merge into one (see unionFn); a function and a non-function cannot be one value, so the union is unknown (null). */
export function orType(a, b) {
  if (a === null) return b;
  if (b === null) return a;
  if (isFunction(a) && isFunction(b)) return unionFn(a, b);
  if (isFunction(a) || isFunction(b)) return null;
  if (a.kind === 'any' || b.kind === 'any') {
    const members = [...(a.kind === 'any' ? a.of : [a]), ...(b.kind === 'any' ? b.of : [b])];
    const out = [];
    for (const m of members) if (!out.some((x) => sameType(x, m))) out.push(m);
    return { kind: 'any', of: out };
  }
  if (sameType(a, b)) return a;
  return { kind: 'any', of: [a, b] };
}

/** The union of two function types: arguments and result unioned pairwise (OPA's Function.Union). Arity differs only across rule sets the conflicts stage already refused; the shorter side keeps its shape. */
export function unionFn(a, b) {
  const n = Math.min(a.args.length, b.args.length);
  const args = [];
  for (let i = 0; i < n; i++) args.push(orType(a.args[i], b.args[i]));
  return functionType(args, orType(a.result, b.result));
}

/** Whether `t` is an object type with no static properties: its dynamic part is all it can hold. */
const isBareObject = (t) => t.kind === 'object' && (t.static === null || t.static.length === 0);

/** The merge of two bare-object types (no static properties on either side): their dynamic properties unioned. */
function mergeBareObjects(a, b) {
  if (a.dynamic === null) return b;
  if (b.dynamic === null) return a;
  return { kind: 'object', static: null, dynamic: { key: orType(a.dynamic.key, b.dynamic.key), value: mergeTypes(a.dynamic.value, b.dynamic.value) } };
}

/** The merged type of two definitions of one rule: OPA's mergeTypes. Sets merge element types; objects with no static properties merge their dynamic properties; an empty object adds nothing; anything else is orType. */
export function mergeTypes(a, b) {
  if (a === null) return b;
  if (b === null) return a;
  if (a.kind === 'set' && b.kind === 'set') return { kind: 'set', of: orType(a.of, b.of) };
  if (isBareObject(a) && isBareObject(b)) return mergeBareObjects(a, b);
  if (isBareObject(a) && a.dynamic === null) return b;
  if (isBareObject(b) && b.dynamic === null) return a;
  if (a.kind === 'object' && b.kind === 'any' && b.of.length > 0) {
    const member = b.of.find((m) => isBareObject(m));
    if (member === undefined) return orType(a, b);
    const merged = mergeTypes(a, member);
    return { kind: 'any', of: b.of.map((m) => (m === member ? merged : m)) };
  }
  if (b.kind === 'object' && a.kind === 'any' && a.of.length > 0) return mergeTypes(b, a);
  return orType(a, b);
}

/** The `any` sides of `unifies`: true when a member unifies, false when neither side can, null when neither side is an `any` and the decision is left to the kinds. */
function unifiesAnySide(a, b) {
  if (a.kind === 'any' && unifiesAny(a, b)) return true;
  if (b.kind === 'any' && unifiesAny(b, a)) return true;
  if (a.kind === 'any' || b.kind === 'any') return false;
  return null;
}

/** Whether two function types unify: OPA returns true whenever the arities differ, and otherwise checks the arguments pairwise. */
function unifiesFunction(a, b) {
  if (b.kind !== 'function' || a.args.length !== b.args.length) return true;
  return a.args.every((x, i) => unifies(x, b.args[i]));
}

/** Whether `a` unifies with `b` when `a` is a set type: the other side must be a set, and an empty set unifies with any set. */
function unifiesSet(a, b) {
  if (b.kind !== 'set') return false;
  return a.of === null || b.of === null ? true : unifies(a.of, b.of);
}

/** Whether two array types unify: pairwise both ways over the static elements, plus their dynamic parts. */
function unifiesArray(a, b) {
  if (b.kind !== 'array') return false;
  return unifiesArraysStatic(a, b) && unifiesArraysStatic(b, a)
    && (a.dynamic === null || b.dynamic === null || unifies(a.dynamic, b.dynamic));
}

/** Whether two object types unify: pairwise both ways over the shared static fields, plus their dynamic parts. */
function unifiesObject(a, b) {
  if (b.kind !== 'object') return false;
  return unifiesObjectsStatic(a, b) && unifiesObjectsStatic(b, a)
    && (a.dynamic === null || b.dynamic === null || unifies(a.dynamic.value, b.dynamic.value));
}

/** Whether a value of type `a` can be a value of type `b`: OPA's unifies. A null on either side unifies with nothing. An empty `any` unifies with everything except a function; a membered `any` unifies if any member does. Arrays unify pairwise both ways plus their dynamic parts; objects likewise over shared static keys; sets by element type, an empty set unifying with any set. A function unifies with a function of the same arity whose arguments unify, and with anything else by OPA's quirk of returning true when the arities differ. */
export function unifies(a, b) {
  if (a === null || b === null) return false;
  const anyResult = unifiesAnySide(a, b);
  if (anyResult !== null) return anyResult;
  switch (a.kind) {
    case 'null':
    case 'boolean':
    case 'number':
    case 'string':
      return a.kind === b.kind;
    case 'array':
      return unifiesArray(a, b);
    case 'object':
      return unifiesObject(a, b);
    case 'set':
      return unifiesSet(a, b);
    case 'function':
      return unifiesFunction(a, b);
    default:
      return false;
  }
}

/** Whether any member of the union `a` unifies with `b`; an empty union unifies with everything but a function. */
function unifiesAny(a, b) {
  if (isFunction(b)) return false;
  for (const m of a.of) if (unifies(m, b)) return true;
  return a.of.length === 0;
}

/** Whether every static element of `a` unifies with the element at the same position of `b`. */
function unifiesArraysStatic(a, b) {
  if (a.static === null) return true;
  for (let i = 0; i < a.static.length; i++) if (!unifies(a.static[i], selectArray(b, i))) return false;
  return true;
}

/** Whether every static field of `a` unifies with the field of the same key of `b`, unless either side has a dynamic part that could hold the key. */
function unifiesObjectsStatic(a, b) {
  if (a.static === null) return true;
  for (const f of a.static) {
    const other = selectObject(b, f.key);
    if (other === null && a.dynamic === null && b.dynamic === null) return false;
    if (other === null) continue;
    if (!unifies(f.value, other)) return false;
  }
  return true;
}

/** The element type at position `i` of the array type `t`: the static element, the dynamic part, or null. */
export function selectArray(t, i) {
  if (t === null || t.kind !== 'array') return null;
  if (t.static !== null && i >= 0 && i < t.static.length) return t.static[i];
  return t.dynamic;
}

/** The field type of key `key` of the object type `t`: the static field, the dynamic value when the key type allows it, or null. */
export function selectObject(t, key) {
  if (t === null || t.kind !== 'object') return null;
  const field = t.static?.find((f) => compare(f.key, key) === 0);
  if (field !== undefined) return field.value;
  if (t.dynamic !== null && unifies(scalarType(key), t.dynamic.key)) return t.dynamic.value;
  return null;
}

/** The type of a value selected by the constant key `key` from type `t`: OPA's types.Select. An empty `any` selects to itself; a membered one to the union of its members' selections. */
export function selectStatic(t, key) {
  if (t === null) return null;
  if (t.kind === 'array') {
    const n = isNumber(key) ? Number(key.text) : key;
    if (typeof n !== 'number' || !Number.isInteger(n)) return null;
    return selectArray(t, n);
  }
  if (t.kind === 'object') return selectObject(t, key);
  if (t.kind === 'set') {
    if (sameType(t.of, scalarType(key))) return t.of;
    if (t.of !== null && t.of.kind === 'any' && (isAny(t.of) || t.of.of.some((m) => sameType(m, scalarType(key))))) return scalarType(key);
    return null;
  }
  if (t.kind === 'any') {
    return orMembers(t, (m) => selectStatic(m, key));
  }
  return null;
}

/** The union of `fn` over the members of the union `t`: the empty union maps to any. */
function orMembers(t, fn) {
  if (t.of.length === 0) return ANY;
  let out = null;
  for (const m of t.of) out = orType(out, fn(m));
  return out;
}

/** The type of the values of type `t`: OPA's types.Values. An array's static elements unioned with its dynamic part; an object's static values unioned with its dynamic value; a set's element type. */
export function valuesOf(t) {
  if (t === null) return null;
  if (t.kind === 'array') {
    let out = null;
    if (t.static !== null) for (const s of t.static) out = orType(out, s);
    return orType(out, t.dynamic);
  }
  if (t.kind === 'object') {
    let out = null;
    if (t.static !== null) for (const f of t.static) out = orType(out, f.value);
    return orType(out, t.dynamic === null ? null : t.dynamic.value);
  }
  if (t.kind === 'set') return t.of;
  if (t.kind === 'any') return orMembers(t, valuesOf);
  return null;
}

/** The type of the keys of type `t`: OPA's types.Keys. Arrays are keyed by number, objects by their static keys unioned with the dynamic key, sets by their element type. */
export function keysOf(t) {
  if (t === null) return null;
  if (t.kind === 'array') return { kind: 'number' };
  if (t.kind === 'object') {
    let out = null;
    if (t.static !== null) for (const f of t.static) out = orType(out, scalarType(f.key));
    return orType(out, t.dynamic === null ? null : t.dynamic.key);
  }
  if (t.kind === 'set') return t.of;
  if (t.kind === 'any') return orMembers(t, keysOf);
  return null;
}

/** Whether `t` is unknown in OPA's deep sense (types.Nil): null itself, or a composite holding a null part (an array with an untyped element, an object with an untyped value, a set of an unknown element, a function with an unknown argument or result). A union is never nil. */
export function isNilType(t) {
  if (t === null) return true;
  switch (t.kind) {
    case 'array':
      return (t.static !== null && t.static.some(isNilType)) || (t.dynamic !== null && isNilType(t.dynamic));
    case 'object':
      return (t.static !== null && t.static.some((f) => isNilType(f.value))) || (t.dynamic !== null && (isNilType(t.dynamic.key) || isNilType(t.dynamic.value)));
    case 'set':
      return t.of !== null && isNilType(t.of);
    case 'function':
      return t.args.some(isNilType) || isNilType(t.result);
    default:
      return false;
  }
}

/** Whether `t` is a collection that can hold nothing: an empty array, an object with no properties, or a set with no element type. For a union, every member must be an empty collection. */
export function isEmptyCollection(t) {
  if (t === null) return false;
  if (t.kind === 'array') return (t.static === null || t.static.length === 0) && t.dynamic === null;
  if (t.kind === 'object') return (t.static === null || t.static.length === 0) && t.dynamic === null;
  if (t.kind === 'set') return t.of === null;
  if (t.kind === 'any') return t.of.length > 0 && t.of.every((m) => isEmptyCollection(m));
  return false;
}
