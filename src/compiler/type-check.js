// L035-type-check: The type checker: arguments against builtin declarations, rule and function result types,
// undefined functions, rego_type_error. Two stages: `functions` (every call of an undefined function, and every call
// whose arity does not fit, in source order) and `types` (every rule typed in dependency order, every body checked,
// the query last). The modules stage already reports most of these; the functions stage is the backstop that reports
// what it missed — notably calls in rule arg patterns — the way OPA does, with `1 argument` in the singular.

import { catalogueEntry } from '../core/catalogue.js';
import { onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineStage, specialOf } from '../core/registry.js';
import { refPathText } from '../core/text.js';
import { collectBodyLocals, collectBoundNames, dottedNameOf } from './modules/resolve.js';
import { groundPrefix, segKey } from './modules/safety.js';
import { newEnv } from './type-check/env.js';
import { checkQuery, checkRules } from './type-check/rules.js';

const LEAF = 'L035-type-check';

/** The rule tree node at `path`, or undefined: a loop, so the tree walk is visible. */
function nodeAtPath(tree, path) {
  let node = tree;
  for (const seg of path) {
    node = node?.children.get(segKey(seg));
    if (node === undefined) return undefined;
  }
  return node;
}

function checkBuiltinCall(node, errors, allowOut) {
  const { target } = node;
  const entry = catalogueEntry(target.name);
  if (entry === undefined || specialOf(target.name) !== undefined) return;
  if (node.args.length < entry.arity || node.args.length > entry.arity + (allowOut ? 1 : 0)) {
    errors.push({ code: CODES.type, message: `${target.name}: arity mismatch` });
  }
}

/** The arity error for a call of the function at `path` with arity `arity`, given `n` arguments: OPA's
 * singular `1 argument`, and in a query the bare `arity mismatch` form. */
function arityMessage(path, arity, n, inQuery) {
  return inQuery
    ? `${path}: arity mismatch`
    : `function ${path} has arity ${arity}, got ${n} argument${n === 1 ? '' : 's'}`;
}

function checkUserCall(node, tree, errors, inQuery, allowOut) {
  const { target } = node;
  const rs = nodeAtPath(tree, target.path)?.rules;
  if (rs === undefined || rs === null) return;
  const fnArity = rs.rules[0]?.args?.length ?? rs.default?.args?.length ?? 0;
  const n = node.args.length;
  if (n < fnArity || n > fnArity + (allowOut ? 1 : 0)) {
    errors.push({ code: CODES.type, message: arityMessage(refPathText(target.path), fnArity, n, inQuery) });
  }
}

function checkOneCall(node, locals, tree, errors, inQuery, allowOut) {
  const { target } = node;
  if (target === null) {
    if (node.fn.kind === 'Ref' && node.fn.head.kind === 'Var' && locals.has(node.fn.head.name)) return;
    // A call of a rule that exists but is not a function: OPA reports an arity of 0 for it, not
    // "undefined function" — GetArity is 0 for a non-function rule.
    if (node.fn.kind === 'Ref' && node.fn.head.kind === 'Var' && node.fn.head.name === 'data'
      && groundPrefix(node.fn).length === node.fn.path.length) {
      // The tree holds rule paths without the `data` root; refPathText renders it with it.
      const segs = groundPrefix(node.fn);
      const rs = nodeAtPath(tree, segs)?.rules;
      if (rs !== undefined && rs !== null && rs.rules[0]?.kind !== 'function' && rs.default?.kind !== 'function') {
        const n = node.args.length;
        errors.push({ code: CODES.type, message: arityMessage(refPathText(segs), 0, n, inQuery) });
        return;
      }
    }
    const name = dottedNameOf(node.fn);
    if (name !== null) errors.push({ code: CODES.type, message: `undefined function ${name}` });
    return;
  }
  if (target.kind === 'builtin') checkBuiltinCall(node, errors, allowOut);
  else checkUserCall(node, tree, errors, inQuery, allowOut);
}

function checkCallsInTerm(node, locals, tree, errors, inQuery, top = false) {
  if (!node || typeof node !== 'object') return;
  switch (node.kind) {
    case 'Call':
      for (const a of node.args) checkCallsInTerm(a, locals, tree, errors, inQuery);
      checkCallsInTerm(node.fn, locals, tree, errors, inQuery);
      checkOneCall(node, locals, tree, errors, inQuery, top);
      break;
    case 'Ref':
      checkCallsInTerm(node.head, locals, tree, errors, inQuery);
      for (const s of node.path) checkCallsInTerm(s, locals, tree, errors, inQuery);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      for (const item of node.items) checkCallsInTerm(item, locals, tree, errors, inQuery);
      break;
    case 'ObjectTerm':
      for (const t of node.entries.flat()) checkCallsInTerm(t, locals, tree, errors, inQuery);
      break;
    case 'ArrayCompr':
    case 'SetCompr':
      checkCallsInTerm(node.term, locals, tree, errors, inQuery);
      checkCallsInBody(node.body, locals, tree, errors, inQuery);
      break;
    case 'ObjectCompr':
      checkCallsInTerm(node.key, locals, tree, errors, inQuery);
      checkCallsInTerm(node.value, locals, tree, errors, inQuery);
      checkCallsInBody(node.body, locals, tree, errors, inQuery);
      break;
    case 'Template':
      for (const part of node.parts) if (typeof part !== 'string') checkCallsInTerm(part, locals, tree, errors, inQuery);
      break;
    default:
      break;
  }
}

function checkCallsInLiteral(lit, locals, tree, errors, inQuery) {
  switch (lit.kind) {
    case 'Expr':
      checkCallsInTerm(lit.term, locals, tree, errors, inQuery, true);
      break;
    case 'SomeIn':
      checkCallsInTerm(lit.domain, locals, tree, errors, inQuery);
      break;
    case 'Every':
      checkCallsInTerm(lit.domain, locals, tree, errors, inQuery);
      checkCallsInBody(lit.body, locals, tree, errors, inQuery);
      break;
    case 'And':
    case 'Or':
      checkCallsInBody(lit.left, locals, tree, errors, inQuery);
      checkCallsInBody(lit.right, locals, tree, errors, inQuery);
      break;
    default:
      break;
  }
  for (const m of lit.with ?? []) checkCallsInTerm(m.value, locals, tree, errors, inQuery);
}

function checkCallsInBody(body, locals, tree, errors, inQuery) {
  for (const lit of body) checkCallsInLiteral(lit, locals, tree, errors, inQuery);
}

// checkFunctions(program): the `functions` stage: every call of an undefined function, and every call whose arity does not fit, in source order, rules first and the query last.
export function checkFunctions(program) {
  const errors = [];
  const visitRule = (rule) => {
    const locals = new Set();
    if (rule.args) for (const a of rule.args) collectBoundNames(a, locals);
    collectBodyLocals(rule.body, locals);
    for (const s of rule.ref.path) checkCallsInTerm(s, locals, program.tree, errors, false);
    for (const a of rule.args ?? []) checkCallsInTerm(a, locals, program.tree, errors, false);
    if (rule.key) checkCallsInTerm(rule.key, locals, program.tree, errors, false);
    if (rule.value) checkCallsInTerm(rule.value, locals, program.tree, errors, false);
    checkCallsInBody(rule.body, locals, program.tree, errors, false);
    if (rule.else) visitRule(rule.else);
  };
  for (const mod of program.modules) for (const rule of mod.rules) visitRule(rule);
  const queryLocals = new Set();
  collectBodyLocals(program.query, queryLocals);
  checkCallsInBody(program.query, queryLocals, program.tree, errors, true);
  if (errors.length > 0) throw compileErrors(errors);
}

// checkTypes(program): the `types` stage: every rule typed in dependency order, every body checked, the query last, the first error reported.
export function checkTypes(program) {
  const env = newEnv();
  const errors = [...checkRules(program, env), ...checkQuery(program, env)];
  if (errors.length > 0) throw compileErrors(errors);
}

defineStage('functions', checkFunctions);
defineStage('types', checkTypes);

/** A call node seen by the every-call scan: note it when it is the builtin looked for, clear the flag when it sits outside an Every body, and scan its arguments and operator. */
function walkEveryCall(node, state, inEvery) {
  if (node.target?.kind === 'builtin' && node.target.name === state.name) {
    state.found = true;
    if (!inEvery) state.allInEvery = false;
  }
  for (const a of node.args) walkEveryTerm(a, state, inEvery);
  walkEveryTerm(node.fn, state, inEvery);
}

/** A comprehension node seen by the every-call scan: its term and body are scanned with the Every flag reset, since a call inside one is checked even in an Every body. */
function walkEveryCompr(node, state) {
  if (node.kind === 'ObjectCompr') {
    walkEveryTerm(node.key, state, false);
    walkEveryTerm(node.value, state, false);
  } else {
    walkEveryTerm(node.term, state, false);
  }
  walkEveryBody(node.body, state, false);
}

/** The term `node` scanned for calls of the builtin in `state`: a comprehension resets the Every flag, since a call inside one is checked even in an Every body. */
function walkEveryTerm(node, state, inEvery) {
  if (node === null || node === undefined || typeof node !== 'object') return;
  switch (node.kind) {
    case 'Call':
      walkEveryCall(node, state, inEvery);
      break;
    case 'Ref':
      walkEveryTerm(node.head, state, inEvery);
      for (const s of node.path) walkEveryTerm(s, state, inEvery);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      for (const item of node.items) walkEveryTerm(item, state, inEvery);
      break;
    case 'ObjectTerm':
      for (const t of node.entries.flat()) walkEveryTerm(t, state, inEvery);
      break;
    case 'ArrayCompr':
    case 'SetCompr':
    case 'ObjectCompr':
      walkEveryCompr(node, state);
      break;
    case 'Template':
      for (const part of node.parts) if (typeof part !== 'string') walkEveryTerm(part, state, inEvery);
      break;
    default:
      break;
  }
}

/** The body `body` scanned for calls of the builtin in `state`: an Every body sets the flag for its literals. */
function walkEveryBody(body, state, inEvery) {
  for (const lit of body ?? []) {
    for (const m of lit.with ?? []) walkEveryTerm(m.value, state, inEvery);
    switch (lit.kind) {
      case 'Expr':
        walkEveryTerm(lit.term, state, inEvery);
        break;
      case 'SomeIn':
        walkEveryTerm(lit.domain, state, inEvery);
        break;
      case 'Every':
        walkEveryTerm(lit.domain, state, inEvery);
        walkEveryBody(lit.body, state, true);
        break;
      case 'And':
      case 'Or':
        walkEveryBody(lit.left, state, inEvery);
        walkEveryBody(lit.right, state, inEvery);
        break;
      default:
        break;
    }
  }
}

/** Whether every call of the builtin `name` in `program` sits inside an Every body (and at least one exists): OPA never expr-checks an Every body, so a shallow arg-kind error about such a call is one OPA never reports. A call inside a comprehension is checked even in an Every body, so entering one resets the flag. */
function everyCallInEveryBody(program, name) {
  // The scan state: the builtin looked for, whether one was found, and whether every call found so far sits
  // inside an Every body.
  const state = { name, found: false, allInEvery: true };
  for (const mod of program.modules) {
    for (const rule of mod.rules) {
      for (const s of rule.ref.path) walkEveryTerm(s, state, false);
      for (const a of rule.args ?? []) walkEveryTerm(a, state, false);
      if (rule.key) walkEveryTerm(rule.key, state, false);
      if (rule.value) walkEveryTerm(rule.value, state, false);
      walkEveryBody(rule.body, state, false);
      if (rule.else) {
        if (rule.else.value) walkEveryTerm(rule.else.value, state, false);
        walkEveryBody(rule.else.body, state, false);
      }
    }
  }
  walkEveryBody(program.query, state, false);
  return state.found && state.allInEvery;
}

// The modules stage's shallow checks disagree with OPA in three narrow ways, and this leaf's later stages are the ones
// that report them right — so a modules-stage refusal of one of those kinds is vetoed and the compiler goes on.
// Anything else stands: each veto fires only on a message this leaf re-reports (or, for an Every-body call, one OPA never reports and the types stage does not check).
onStageError((stage, error, program) => {
  if (stage !== 'modules' || error?.code !== CODES.type) return false;
  const msg = error.errors?.[0]?.message;
  if (typeof msg !== 'string') return false;
  // The modules stage always says "got 1 arguments"; OPA says "got 1 argument". The functions stage
  // re-reports it in the singular.
  if (/^function .* has arity \d+, got 1 arguments$/.test(msg)) return true;
  // A call of an existing non-function rule: the modules stage says "undefined function", OPA an arity of 0.
  const undef = /^undefined function (data(?:\.[A-Za-z_][A-Za-z0-9_]*)+)$/.exec(msg);
  if (undef !== null) {
    // The tree holds rule paths without the `data` root.
    const rs = nodeAtPath(program.tree, undef[1].split('.').slice(1))?.rules;
    if (rs !== undefined && rs !== null && rs.rules[0]?.kind !== 'function' && rs.default?.kind !== 'function') return true;
  }
  // A shallow arg-kind error about a builtin whose every call sits inside an Every body.
  const kinds = /^(.+): invalid argument\(s\)$/.exec(msg);
  if (kinds !== null && everyCallInEveryBody(program, kinds[1])) return true;
  return false;
});

export { LEAF };
