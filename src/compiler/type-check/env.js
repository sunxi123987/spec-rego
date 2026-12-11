// The type environment of L035-type-check: OPA v1.23.0's TypeEnv, over the program's own rule tree. A body scope
// holds its variables in `vars` (keyed by the locals stage's renamed name); the rule types live in `root`, a tree
// of nodes keyed like the program's tree (segKey), each node holding the merged type of the rule set at that path
// and its children. A node with children and no type is a package: its extent type is the object of its children's
// extent types with a dynamic string-to-any part, as OPA's getRefRecExtent builds it. A child scope copies the
// vars (bindings inside never leak out) and shares the rule tree.

import { segKey } from '../modules/safety.js';
import { ANY, mergeTypes, orType, scalarType } from './types.js';

/** The object type `o` with the value type `tpe` inserted at the key types `keys`: OPA's insertIntoObject. The
 * key joins the dynamic key type, the value joins the dynamic value type; static properties are kept. */
function insertIntoObject(o, keys, tpe) {
  if (keys.length === 0) return o;
  const [key, ...rest] = keys;
  if (rest.length === 0) {
    const dynamic = o.dynamic === null
      ? { key, value: tpe }
      : { key: orType(o.dynamic.key, key), value: orType(o.dynamic.value, tpe) };
    return { kind: 'object', static: o.static, dynamic };
  }
  const child = insertIntoObject({ kind: 'object', static: null, dynamic: null }, rest, tpe);
  const dynamic = o.dynamic === null
    ? { key, value: child }
    : { key: orType(o.dynamic.key, key), value: orType(o.dynamic.value, child) };
  return { kind: 'object', static: o.static, dynamic };
}

/** Every leaf below `node`: {path, type}, the path as key types from the node down. */
function leafs(node, path = []) {
  const out = [];
  for (const child of node.children.values()) {
    const seg = child.key === null || child.key === undefined ? ANY : scalarType(child.key);
    const here = [...path, seg];
    if (child.type !== null) out.push({ path: here, type: child.type });
    out.push(...leafs(child, here));
  }
  return out;
}

function newNode(key = null) {
  return { key, type: null, children: new Map() };
}

/** A fresh environment: no variables, an empty rule tree. */
export function newEnv() {
  return { vars: new Map(), root: newNode() };
}

/** A child scope of `env`: the same rule tree, a copy of the variables. */
export function childEnv(env) {
  return { vars: new Map(env.vars), root: env.root };
}

/** The node at `path` (an array of Rego values), or undefined when a segment is missing. */
export function nodeAt(env, path) {
  let node = env.root;
  for (const seg of path) {
    node = node.children.get(segKey(seg));
    if (node === undefined) return undefined;
  }
  return node;
}

/** The node at `path`, creating nodes as needed. */
function nodeOrCreate(env, path) {
  let node = env.root;
  for (const seg of path) {
    const key = segKey(seg);
    let child = node.children.get(key);
    if (child === undefined) {
      child = newNode(seg);
      node.children.set(key, child);
    }
    node = child;
  }
  return node;
}

/** The type at `path`, merged with `type`: OPA's tree Insert, used when a rule lands its type. An intermediate
 * node that already holds an object takes the new value into that object (a static partial-object key joins the
 * dynamic keys, so `p[k]` and `p["foo"]` land in one object type); an object landing on a node with children
 * takes those children's leaf types into itself the same way. */
export function envInsert(env, path, type) {
  let node = env.root;
  for (let i = 0; i < path.length; i++) {
    const key = segKey(path[i]);
    let child = node.children.get(key);
    if (child === undefined) {
      child = newNode(path[i]);
      node.children.set(key, child);
    } else if (child.type !== null && child.type.kind === 'object' && i + 1 < path.length) {
      const rest = path.slice(i + 1).map((s) => scalarType(s));
      child.type = insertIntoObject(child.type, rest, type);
    }
    node = child;
  }
  node.type = mergeTypes(node.type, type);
  if (type !== null && type.kind === 'object' && node.children.size > 0 && node.type !== null && node.type.kind === 'object') {
    let merged = node.type;
    for (const leaf of leafs(node)) merged = insertIntoObject(merged, leaf.path, leaf.type);
    node.type = merged;
  }
}

/** The type at `path`, replacing whatever was there: OPA's tree Put, used when a rule's body failed and the rule
 * is any so dependents see no spurious error. */
export function envPut(env, path, type) {
  nodeOrCreate(env, path).type = type;
}

/** The extent type of `node`: its own type when it has one, else the object of its children's extent types with
 * a dynamic string-to-any part. */
export function extentType(node) {
  if (node === null || node === undefined) return null;
  if (node.type !== null) return node.type;
  if (node.children.size === 0) return null;
  const fields = [];
  for (const child of node.children.values()) {
    const tpe = extentType(child);
    if (tpe === null) continue;
    fields.push({ key: child.key, value: tpe });
  }
  return { kind: 'object', static: fields, dynamic: { key: { kind: 'string' }, value: ANY } };
}
