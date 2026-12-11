// The ref checker of L035-type-check: OPA v1.23.0's refChecker (check.go), over this design's AST. Every ref
// error is `undefined ref: <ref>` except a ref that resolves to a function, which is
// `function <ref> used as reference, not called`. A missing rule or package is never an error; a var segment
// under a package binds to the keys of the package extent and stops the walk; a var segment under a rule binds
// to the keys of the rule's type and the walk continues with its values. A bare rule ref is rendered with its
// package, as OPA rewrites it to a data ref before checking. A local var head never errors: its path is
// checked against any, and only the value it selects is typed, by the expr checker. OPA drops a trailing
// __local<N>__ segment from the function name; this design renders such a segment by its source name, so the
// drop never applies here.

import { extentType, nodeAt } from './env.js';
import { refType, selectRefFromType, typeOfTerm, unify1 } from './infer.js';
import { refText } from './render.js';
import { ANY, isEmptyCollection, keysOf, selectStatic, unifies, valuesOf } from './types.js';
import { segKey } from '../modules/safety.js';

/** A checker for one unit's refs. `pkg` is the module's package as values, or null for the query, where a bare
 * ref is a variable. */
export function makeRefChecker(pkg) {
  /** The ref with a bare rule ref rewritten to its data ref, for messages. */
  function qualifiedRef(ref, env) {
    const head = ref.head;
    if (head.kind !== 'Var' || head.name === 'data' || head.name === 'input' || env.vars.has(head.name) || pkg === null) return ref;
    if (nodeAt(env, [...pkg, head.name]) === undefined) return ref;
    const scalar = (v) => ({ kind: 'Scalar', value: v });
    return { kind: 'Ref', head: { kind: 'Var', name: 'data', text: 'data' }, path: [...pkg.map(scalar), scalar(head.name), ...ref.path] };
  }

  const refMessage = (ref, env) => refText(qualifiedRef(ref, env));

  /** The type of the whole ref, for the used-as-reference check. */
  function wholeRefType(ref, env) {
    const head = ref.head;
    if (head.kind === 'Var' && head.name !== 'data' && head.name !== 'input' && !env.vars.has(head.name)) {
      if (pkg === null) return null;
      const node = nodeAt(env, [...pkg, head.name]);
      if (node === undefined) return null;
      const t = node.type ?? extentType(node);
      return t === null ? null : selectRefFromType(t, ref.path);
    }
    return refType(ref, env);
  }

  /** The head of a ref against an empty collection's keys: only a scalar head is an error, and a var head
   * binds to any when it is not already bound. True when an error was made. */
  function checkRefLeafEmpty(ref, head, tpe, env, push) {
    if (head.kind === 'Scalar') {
      push(`undefined ref: ${refMessage(ref, env)}`);
      return true;
    }
    if (head.kind === 'Var') {
      const exist = env.vars.get(head.name) ?? null;
      if (exist === null) {
        env.vars.set(head.name, ANY);
      } else {
        const keys = keysOf(tpe);
        if (keys !== null && !unifies(exist, keys)) {
          push(`undefined ref: ${refMessage(ref, env)}`);
          return true;
        }
      }
    }
    return false;
  }

  /** The head of a ref against the keys type `keys`: a var head checks or binds, a ref head checks, a composite
   * head unifies, anything else is an error. True when an error was made. */
  function checkRefLeafHead(ref, head, keys, env, push) {
    if (head.kind === 'Var') {
      const exist = env.vars.get(head.name) ?? null;
      if (exist !== null && !unifies(exist, keys)) {
        push(`undefined ref: ${refMessage(ref, env)}`);
        return true;
      }
      if (exist === null) env.vars.set(head.name, keys);
      return false;
    }
    if (head.kind === 'Ref') {
      const exist = refType(head, env);
      if (exist !== null && !unifies(exist, keys)) {
        push(`undefined ref: ${refMessage(ref, env)}`);
        return true;
      }
      return false;
    }
    if (head.kind === 'ArrayTerm' || head.kind === 'ObjectTerm' || head.kind === 'SetTerm') {
      if (!unify1(env, head, keys, false)) {
        push(`undefined ref: ${refMessage(ref, env)}`);
        return true;
      }
      return false;
    }
    push(`undefined ref: ${refMessage(ref, env)}`);
    return true;
  }

  /** The remaining segments of `ref` against the type `tpe`: OPA's checkRefLeaf. True when an error was made. */
  function checkRefLeaf(ref, segments, tpe, env, push) {
    if (segments.length === 0) return false;
    const [head, ...tail] = segments;
    if (isEmptyCollection(tpe)) return checkRefLeafEmpty(ref, head, tpe, env, push);
    const keys = keysOf(tpe);
    if (keys === null) {
      if (tpe !== null && tpe.kind === 'function') {
        push(`function ${refMessage(ref, env)} used as reference, not called`);
      } else {
        push(`undefined ref: ${refMessage(ref, env)}`);
      }
      return true;
    }
    if (head.kind === 'Scalar') {
      const child = selectStatic(tpe, head.value);
      if (child === null) {
        push(`undefined ref: ${refMessage(ref, env)}`);
        return true;
      }
      return checkRefLeaf(ref, tail, child, env, push);
    }
    if (checkRefLeafHead(ref, head, keys, env, push)) return true;
    return checkRefLeaf(ref, tail, valuesOf(tpe), env, push);
  }

  /** The data ref `ref` walked down the rule tree: OPA's checkRef. True when an error was made. The first two
   * segments (package, rule name) must be a var or a string — but only when the walk reaches them through a
   * node that exists: OPA builds its tree a rule at a time, in dependency order, so a ref in the first rule
   * of a package never reaches the check (the tree is still empty), while the same ref in a later rule does.
   * A missing child always bails with no error: the ref is to base data, or to a rule not yet typed. */
  function checkDataRef(ref, env, push) {
    let node = env.root;
    const path = ref.path;
    for (let i = 0; i < path.length; i++) {
      const seg = path[i];
      if (i <= 1 && seg.kind !== 'Var' && !(seg.kind === 'Scalar' && typeof seg.value === 'string')) {
        // The check only runs when this level was reached through an existing node: at the first segment,
        // that means the tree holds at least one typed rule (OPA's `data` child exists); deeper, the loop
        // only continues past a child that exists.
        if (i === 0 && node.children.size === 0) return false;
        push(`undefined ref: ${refMessage(ref, env)}`);
        return true;
      }
      if (seg.kind === 'Var') {
        const keys = keysOf(extentType(node));
        const exist = env.vars.get(seg.name) ?? null;
        if (exist !== null && keys !== null && !unifies(exist, keys)) {
          push(`undefined ref: ${refMessage(ref, env)}`);
          return true;
        }
        if (exist === null) env.vars.set(seg.name, keys ?? ANY);
        return false;
      }
      if (seg.kind !== 'Scalar') {
        push(`undefined ref: ${refMessage(ref, env)}`);
        return true;
      }
      const child = node.children.get(segKey(seg.value));
      if (child === undefined) return false;
      if (child.type !== null) return checkRefLeaf(ref, path.slice(i + 1), child.type, env, push);
      node = child;
    }
    return false;
  }

  /** The ref `ref` checked: the used-as-reference check first, then the walk. True when an error was made. */
  function checkOneRef(ref, env, push) {
    const whole = wholeRefType(ref, env);
    if (whole !== null && whole.kind === 'function') {
      push(`function ${refMessage(ref, env)} used as reference, not called`);
      return true;
    }
    const head = ref.head;
    if (head.kind === 'Var') {
      if (head.name === 'input') return false;
      if (head.name === 'data') return checkDataRef(ref, env, push);
      // A bound local var: its path is checked against its own type. In OPA the wrapped scope keeps
      // variables in the same tree as the rules, so a var head is a leaf of that tree and its type is what
      // the rest of the ref is selected from.
      if (env.vars.has(head.name)) return checkRefLeaf(ref, ref.path, env.vars.get(head.name), env, push);
      if (pkg !== null) {
        const node = nodeAt(env, [...pkg, head.name]);
        if (node !== undefined) {
          const nt = node.type ?? extentType(node);
          if (nt === null) return false;
          return checkRefLeaf(ref, ref.path, nt, env, push);
        }
      }
      env.vars.set(head.name, ANY);
      return false;
    }
    const t = typeOfTerm(head, env);
    if (t === null) return false;
    return checkRefLeaf(ref, ref.path, t, env, push);
  }

  return { checkOneRef };
}
