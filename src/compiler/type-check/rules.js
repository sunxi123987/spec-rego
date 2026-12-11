// The rule typing of L035-type-check: OPA v1.23.0's CheckTypes/checkRule (check.go), over this design's AST.
// Rules are typed in dependency order — a rule after the rules it reads, so their types are in the tree when it
// is checked — and their errors are reported in source order, the head before the body, the query last. A rule
// whose body or head fails is any, so its dependents see no spurious error; a rule that passes lands its type,
// merged with any other definition of the same rule. A function rule's unreferred arg patterns are any.

import { groundPrefix, nodeAt as treeNodeAt, ruleSetsInOrder } from '../modules/safety.js';
import { collectBodyLocals } from '../modules/resolve.js';
import { childEnv, envInsert, envPut } from './env.js';
import { typeOfTerm } from './infer.js';
import { ANY, functionType, mergeTypes } from './types.js';
import { expandBody, expandHeadTerm } from './dynamics.js';
import { makeGen } from './expand.js';
import { makeChecker } from './check.js';

const pathKey = (path) => JSON.stringify(path);

/** Every rule of a set, defaults first: a default lives in `node.rules.defaults`, not `node.rules.rules`,
 * so iterating only `rules` never types it and its type never reaches its readers. */
function setRules(set) {
  return [...(set.node.rules.defaults ?? []), ...set.node.rules.rules];
}

/** Every rule-set path under the tree node `node`, as value arrays. */
function setsUnder(node, out) {
  if (node === undefined || node === null) return out;
  if (node.rules !== null && node.rules !== undefined) out.push(node.path);
  for (const child of node.children.values()) setsUnder(child, out);
  return out;
}

/** The ref `term`'s rule reads, added to `ctx`: a `data` ref by its ground prefix, a bare rule name under the
 * package, each only when the head is not a bound local. */
function depWalkRef(term, ctx) {
  const head = term.head;
  if (head.kind === 'Var' && head.name === 'data') {
    ctx.addPath(groundPrefix(term));
  } else if (head.kind === 'Var' && head.name !== 'input' && !ctx.bound.has(head.name)) {
    ctx.addPath([...ctx.pkg, head.name, ...groundPrefix(term)]);
  }
  depWalk(head, ctx);
  for (const s of term.path) depWalk(s, ctx);
}

/** A call's rule reads, added to `ctx`: the target path for a user function, and the fn when the call is
 * unresolved (a resolved call's fn is the operator, not a read). */
function depWalkCall(term, ctx) {
  if (term.target?.kind === 'function') ctx.addPath(term.target.path);
  if (term.target === null || term.target === undefined) depWalk(term.fn, ctx);
  for (const a of term.args) depWalk(a, ctx);
}

/** A comprehension's rule reads, added to `ctx`: its term and its body. */
function depWalkCompr(term, ctx) {
  if (term.kind === 'ObjectCompr') {
    depWalk(term.key, ctx);
    depWalk(term.value, ctx);
  } else {
    depWalk(term.term, ctx);
  }
  depWalkBody(term.body, ctx);
}

/** The term `term`'s rule reads, added to `ctx`: a user-function call by its target path, a data ref by its
 * ground prefix. A call's fn is the operator, not a read, unless the call is unresolved. */
function depWalk(term, ctx) {
  if (term === null || term === undefined || typeof term !== 'object') return;
  switch (term.kind) {
    case 'Call':
      depWalkCall(term, ctx);
      break;
    case 'Ref':
      depWalkRef(term, ctx);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      for (const item of term.items) depWalk(item, ctx);
      break;
    case 'ObjectTerm':
      for (const [k, v] of term.entries) {
        depWalk(k, ctx);
        depWalk(v, ctx);
      }
      break;
    case 'ArrayCompr':
    case 'SetCompr':
    case 'ObjectCompr':
      depWalkCompr(term, ctx);
      break;
    case 'Template':
      for (const part of term.parts) if (typeof part !== 'string') depWalk(part, ctx);
      break;
    default:
      break;
  }
}

/** The body `body`'s rule reads, added to `ctx`: each literal's terms, and an Every's body too. */
function depWalkBody(body, ctx) {
  for (const lit of body ?? []) {
    for (const m of lit.with ?? []) depWalk(m.value, ctx);
    switch (lit.kind) {
      case 'Expr':
        depWalk(lit.term, ctx);
        break;
      case 'SomeIn':
      case 'Every':
        depWalk(lit.domain, ctx);
        if (lit.kind === 'Every') depWalkBody(lit.body, ctx);
        break;
      case 'And':
      case 'Or':
        depWalkBody(lit.left, ctx);
        depWalkBody(lit.right, ctx);
        break;
      default:
        break;
    }
  }
}

/** The rule-set paths the rule `rule` reads: data refs and user-function calls, by their longest static
 * prefix that is a rule set, or every set under a package it reads. */
function ruleDeps(rule, pkg, setsByPath, tree) {
  const deps = new Set();
  const bound = new Set();
  collectBodyLocals(rule.body, bound);
  const addPath = (path) => {
    for (let i = path.length; i > 0; i--) {
      const prefix = path.slice(0, i);
      if (setsByPath.has(pathKey(prefix))) {
        deps.add(pathKey(prefix));
        return;
      }
    }
    for (let i = path.length; i > 0; i--) {
      const node = treeNodeAt(tree, path.slice(0, i));
      if (node !== undefined && node.children.size > 0) {
        for (const p of setsUnder(node, [])) deps.add(pathKey(p));
        return;
      }
    }
  };
  const ctx = { pkg, bound, addPath };
  for (const s of rule.ref.path) depWalk(s, ctx);
  for (const a of rule.args ?? []) depWalk(a, ctx);
  if (rule.key) depWalk(rule.key, ctx);
  if (rule.value) depWalk(rule.value, ctx);
  depWalkBody(rule.body, ctx);
  if (rule.else) {
    for (const s of rule.else.ref.path) depWalk(s, ctx);
    if (rule.else.value) depWalk(rule.else.value, ctx);
    depWalkBody(rule.else.body, ctx);
  }
  return deps;
}

/** The sets in dependency order: a set after the sets it reads, ties by source order, cycles broken by source
 * order. */
function sortSets(sets, program) {
  const setsByPath = new Map(sets.map((s) => [pathKey(s.path), s]));
  const depsOf = new Map();
  for (const set of sets) {
    const deps = new Set();
    for (const rule of setRules(set)) {
      const pkg = program.modules[rule.module].package.path.map((s) => s.value);
      for (const d of ruleDeps(rule, pkg, setsByPath, program.tree)) deps.add(d);
    }
    deps.delete(pathKey(set.path));
    depsOf.set(set, deps);
  }
  const done = new Set();
  const out = [];
  const remaining = [...sets];
  while (remaining.length > 0) {
    const at = remaining.findIndex((s) => [...depsOf.get(s)].every((d) => done.has(d)));
    const next = at === -1 ? remaining[0] : remaining[at];
    remaining.splice(remaining.indexOf(next), 1);
    done.add(pathKey(next.path));
    out.push(next);
  }
  return out;
}

/** The unbound variables of the pattern `term` bound to any. */
function bindPatternVars(term, env) {
  if (term === null || term === undefined) return;
  if (term.kind === 'Var') {
    if (!env.vars.has(term.name)) env.vars.set(term.name, ANY);
    return;
  }
  if (term.kind === 'Ref' && term.head.kind === 'Var' && term.path.length === 0) {
    if (!env.vars.has(term.head.name)) env.vars.set(term.head.name, ANY);
    return;
  }
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    for (const item of term.items) bindPatternVars(item, env);
  } else if (term.kind === 'ObjectTerm') {
    for (const [k, v] of term.entries) {
      bindPatternVars(k, env);
      bindPatternVars(v, env);
    }
  }
}

/** The rule `rule`'s type, with the ground prefix of its ref path: {type, ground}. The value of a rule with
 * no value is true; a contains rule is a set of its key's type. */
function deriveRuleType(rule, bodyEnv) {
  const isContains = rule.key !== null && rule.value === null && rule.args === null && rule.kind !== 'object';
  let base;
  if (rule.kind === 'function') {
    for (const a of rule.args ?? []) bindPatternVars(a, bodyEnv);
    const args = (rule.args ?? []).map((a) => typeOfTerm(a, bodyEnv) ?? ANY);
    const result = rule.value === null ? { kind: 'boolean' } : (typeOfTerm(rule.value, bodyEnv) ?? ANY);
    base = functionType(args, result);
  } else if (isContains) {
    base = { kind: 'set', of: typeOfTerm(rule.key, bodyEnv) ?? ANY };
  } else {
    base = rule.value === null ? { kind: 'boolean' } : (typeOfTerm(rule.value, bodyEnv) ?? ANY);
  }
  const segs = rule.ref.path;
  let i = 0;
  while (i < segs.length && segs[i].kind === 'Scalar') i++;
  let type = base;
  for (let j = segs.length - 1; j >= i; j--) {
    const seg = segs[j];
    if (seg.kind === 'Scalar') {
      type = { kind: 'object', static: [{ key: seg.value, value: type }], dynamic: null };
    } else {
      type = { kind: 'object', static: null, dynamic: { key: typeOfTerm(seg, bodyEnv) ?? ANY, value: type } };
    }
  }
  return { type, ground: segs.slice(0, i).map((s) => s.value) };
}

/** The rule `rule` typed: its body checked, its head terms checked with the body's scope. Returns
 * {errors, type, path}: the errors, head before body, the rule's type, and the path it lands at. An else rule
 * shares its base rule's ref, args and key, so only its own value is checked as a head term. */
function typeRule(rule, pkg, env, checker, isElse = false) {
  const gen = makeGen();
  const bodyEnv = childEnv(env);
  const body = expandBody(rule.body, gen);
  const headParts = [];
  if (!isElse) {
    for (const s of rule.ref.path) headParts.push(expandHeadTerm(s, gen));
    for (const a of rule.args ?? []) headParts.push(expandHeadTerm(a, gen));
    if (rule.key) headParts.push(expandHeadTerm(rule.key, gen));
  }
  if (rule.value) headParts.push(expandHeadTerm(rule.value, gen));
  const bodyErrors = checker.checkBody(body, bodyEnv);
  const headErrors = [];
  for (const part of headParts) {
    const supportErrors = checker.checkBody(part.support, bodyEnv);
    const termErrors = checker.checkTerm(part.term, bodyEnv);
    headErrors.push(...termErrors, ...supportErrors);
  }
  const errors = [...headErrors, ...bodyErrors];
  const { type, ground } = deriveRuleType(rule, bodyEnv);
  const path = [...pkg, rule.ref.head.name, ...ground];
  if (rule.else) {
    const elseResult = typeRule(rule.else, pkg, env, checker, true);
    errors.push(...elseResult.errors);
    return { errors, type: mergeTypes(type, elseResult.type), path };
  }
  return { errors, type, path };
}

/** Every rule in `program` typed, in dependency order, with the errors returned in source order. */
export function checkRules(program, env) {
  const sets = ruleSetsInOrder(program.modules, program.tree);
  const ordered = sortSets(sets, program);
  const errorsByRule = new Map();
  for (const set of ordered) {
    for (const rule of setRules(set)) {
      const pkg = program.modules[rule.module].package.path.map((s) => s.value);
      const checker = makeChecker(pkg);
      const { errors, type, path } = typeRule(rule, pkg, env, checker);
      if (errors.length > 0) envPut(env, path, ANY);
      else envInsert(env, path, type);
      errorsByRule.set(rule, errors);
    }
  }
  const errors = [];
  for (const set of sets) {
    for (const rule of setRules(set)) errors.push(...(errorsByRule.get(rule) ?? []));
  }
  return errors;
}

/** The query checked with the full rule tree, in `env`. */
export function checkQuery(program, env) {
  const gen = makeGen();
  const bodyEnv = childEnv(env);
  const body = expandBody(program.query, gen);
  return makeChecker(null).checkBody(body, bodyEnv);
}
