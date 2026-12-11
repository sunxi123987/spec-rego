// The body checker of L035-type-check: OPA v1.23.0's CheckBody/checkExpr/checkClosures (check.go), over this
// design's AST, after the expansion of expand.js and dynamics.js. Each literal is checked in order: its refs
// and its outermost comprehensions are walked in source order (a failing comprehension body stops later
// closures in the same literal, never later refs), then its own expr check runs, and that error is dropped when
// the literal already has a ref or closure error and the error is nil-caused — a bad ref makes the value it
// selects unknown, and an error about that unknown value is the same error twice. A comprehension body is
// checked in a child scope, its term with that scope, and the term's errors come first.

import { CODES } from '../../core/errors.js';
import { refPathText } from '../../core/text.js';
import { childEnv } from './env.js';
import { calleeType, setComprEnv, typeOfTerm, unify1, unify2 } from './infer.js';
import { ANY, isNilType, keysOf, unifies, valuesOf } from './types.js';
import { makeRefChecker } from './refcheck.js';

/** A checker for one unit's bodies. `pkg` is the module's package as values, or null for the query. */
export function makeChecker(pkg) {
  const { checkOneRef } = makeRefChecker(pkg);
  const push = (state, message) => state.errors.push({ code: CODES.type, message });

  /** The term `term` walked in source order: refs checked, outermost comprehensions checked. */
  function walkTerm(term, env, state) {
    if (term === null || term === undefined) return;
    switch (term.kind) {
      case 'Call':
        for (const a of term.args) walkTerm(a, env, state);
        break;
      case 'Ref':
        checkOneRef(term, env, (m) => push(state, m));
        walkTerm(term.head, env, state);
        for (const s of term.path) walkTerm(s, env, state);
        break;
      case 'ArrayTerm':
      case 'SetTerm':
        for (const item of term.items) walkTerm(item, env, state);
        break;
      case 'ObjectTerm':
        for (const [k, v] of term.entries) {
          walkTerm(k, env, state);
          walkTerm(v, env, state);
        }
        break;
      case 'ArrayCompr':
      case 'SetCompr':
      case 'ObjectCompr':
        checkClosure(term, env, state);
        break;
      case 'Template':
        for (const part of term.parts) if (typeof part !== 'string') walkTerm(part, env, state);
        break;
      default:
        break;
    }
  }

  /** The comprehension `compr` checked: its body in a child scope, its term with that scope, the term's
   * errors first. A body that fails stops later closures in the same literal. */
  function checkClosure(compr, env, state) {
    if (state.stopClosures) return;
    const child = childEnv(env);
    const bodyErrors = checkBody(compr.body, child);
    setComprEnv(compr, child);
    const termState = { stopClosures: state.stopClosures, errors: [] };
    if (compr.kind === 'ObjectCompr') {
      walkTerm(compr.key, child, termState);
      walkTerm(compr.value, child, termState);
    } else {
      walkTerm(compr.term, child, termState);
    }
    state.stopClosures = termState.stopClosures || bodyErrors.length > 0;
    state.errors.push(...termState.errors, ...bodyErrors);
  }

  /** The literal `lit`'s own terms walked: its `with` values, then its operands. An Every body is walked here
   * for its refs only — OPA's CheckBody never descends into an Every body for expr checks (its WalkExprs
   * callback returns true), while its ref checker does descend, with the every vars unbound. */
  function walkLiteralTerms(lit, env, state) {
    for (const m of lit.with ?? []) walkTerm(m.value, env, state);
    switch (lit.kind) {
      case 'Expr':
        walkTerm(lit.term, env, state);
        break;
      case 'SomeIn':
      case 'Every':
        if (lit.key) walkTerm(lit.key, env, state);
        if (lit.value) walkTerm(lit.value, env, state);
        walkTerm(lit.domain, env, state);
        if (lit.kind === 'Every') walkBodyTerms(lit.body, env, state);
        break;
      default:
        break;
    }
  }

  /** The body `body` walked for its refs only: no expr check, no bindings. Nested Every, And and Or bodies
   * are walked the same way, so a ref deep in an Every body is still found. */
  function walkBodyTerms(body, env, state) {
    for (const lit of body ?? []) {
      walkLiteralTerms(lit, env, state);
      if (lit.kind === 'And' || lit.kind === 'Or') {
        walkBodyTerms(lit.left, env, state);
        walkBodyTerms(lit.right, env, state);
      }
    }
  }

  /** The callee's name for an argument error: the builtin name, or the function's data path. */
  function calleeName(call) {
    const { target } = call;
    if (target === undefined || target === null) return call.fn.text ?? '';
    if (target.kind === 'builtin') return target.name;
    return refPathText(target.path);
  }

  /** The call `call` checked against its declared args and result: OPA's checkExprBuiltin. The args are
   * checked in order, operands then output, and the first failure is the error. Null when it passes. */
  function checkExprBuiltin(call, env) {
    const callee = calleeType(call, env);
    if (callee === null || callee.kind !== 'function') return null;
    const want = [...callee.args, callee.result];
    const args = call.args;
    if (args.length > want.length || args.length < callee.args.length) return null;
    const pre = args.map((a) => typeOfTerm(a, env));
    for (let i = 0; i < args.length; i++) {
      if (pre[i] !== null && !isNilType(pre[i]) && !unifies(pre[i], want[i])) {
        return { message: `${calleeName(call)}: invalid argument(s)`, nilCaused: pre.some(isNilType) };
      }
      if (!unify1(env, args[i], want[i], false)) {
        const post = args.map((a) => typeOfTerm(a, env));
        return { message: `${calleeName(call)}: invalid argument(s)`, nilCaused: post.some(isNilType) };
      }
    }
    return null;
  }

  /** The `=` or `:=` call `call` checked: OPA's checkExprEq. Null when it unifies. */
  function checkExprEq(call, env) {
    if (call.args.length !== 2) return null;
    const [a, b] = call.args;
    const typeA = typeOfTerm(a, env);
    const typeB = typeOfTerm(b, env);
    if (!unify2(env, a, typeA, b, typeB)) {
      return { message: 'match error', nilCaused: isNilType(typeA) || isNilType(typeB) };
    }
    return null;
  }

  /** One operand of an `in` against the type it must occur in: OPA's checkExprMemberOperand. */
  function memberOperand(term, tpe, env) {
    if (tpe === null || isNilType(tpe)) return null;
    const have = typeOfTerm(term, env);
    if ((!isNilType(have) && !unifies(have, tpe)) || !unify1(env, term, tpe, false)) {
      return { message: 'match error', nilCaused: isNilType(have) || isNilType(tpe) };
    }
    return null;
  }

  /** The `in` call `call` checked: OPA's checkExprMember. The value must occur in the collection, and with a
   * key, the key must occur among its keys. */
  function checkExprMember(call, env) {
    const args = call.args;
    const withKey = call.target?.name === 'internal.member_3';
    const arity = withKey ? 3 : 2;
    if (args.length < arity) return null;
    const values = valuesOf(typeOfTerm(args[arity - 1], env));
    if (values === null) return null;
    if (withKey) {
      const err = memberOperand(args[0], keysOf(typeOfTerm(args[arity - 1], env)), env);
      if (err !== null) return err;
    }
    return memberOperand(args[arity - 2], values, env);
  }

  /** The Expr literal `lit`'s own check: equality, membership, or a builtin call. Null when it passes. */
  function checkExpr(lit, env) {
    const { term } = lit;
    if (term.kind !== 'Call') return null;
    const { target } = term;
    const isEq = term.infix === '=' || term.infix === ':='
      || (target?.kind === 'builtin' && (target.name === 'eq' || target.name === 'assign'));
    if (isEq) return checkExprEq(term, env);
    if (target?.kind === 'builtin' && (target.name === 'internal.member_2' || target.name === 'internal.member_3')) {
      return checkExprMember(term, env);
    }
    return checkExprBuiltin(term, env);
  }

  /** The key and value of a SomeIn bound from the domain's type. */
  function bindInVars(lit, env) {
    const domainType = typeOfTerm(lit.domain, env);
    if (lit.key) env.vars.set(lit.key.name, keysOf(domainType) ?? ANY);
    if (lit.value) env.vars.set(lit.value.name, valuesOf(domainType) ?? ANY);
  }

  /** The literal `lit`'s own step after its terms were walked: its expr error, or its nested bodies. */
  function checkLiteralExpr(lit, env, hasRefErrors) {
    switch (lit.kind) {
      case 'Expr': {
        const err = checkExpr(lit, env);
        if (err === null) return [];
        if (hasRefErrors && err.nilCaused) return [];
        return [{ code: CODES.type, message: err.message }];
      }
      case 'Some':
        for (const v of lit.vars ?? []) env.vars.set(v.name ?? v, ANY);
        return [];
      case 'SomeIn':
        bindInVars(lit, env);
        return [];
      case 'Every':
        // An Every body is ref-only (see walkLiteralTerms): no expr check, and its key and value stay
        // unbound — OPA never binds them in the type env, so a ref on one is any.
        return [];
      case 'And':
      case 'Or':
        return [...checkBody(lit.left, env), ...checkBody(lit.right, env)];
      default:
        return [];
    }
  }

  /** The literal `lit` checked: its terms walked, then its own step. */
  function checkLiteral(lit, env) {
    const state = { stopClosures: false, errors: [] };
    walkLiteralTerms(lit, env, state);
    return [...state.errors, ...checkLiteralExpr(lit, env, state.errors.length > 0)];
  }

  /** The body `body` checked in order, in `env`. */
  function checkBody(body, env) {
    const errors = [];
    for (const lit of body ?? []) errors.push(...checkLiteral(lit, env));
    return errors;
  }

  /** A head term checked: its refs and comprehensions, with no expr of its own. */
  function checkTerm(term, env) {
    const state = { stopClosures: false, errors: [] };
    walkTerm(term, env, state);
    return state.errors;
  }

  return { checkBody, checkTerm };
}
