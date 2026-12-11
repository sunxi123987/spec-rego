// The expansion of L035-type-check: OPA v1.23.0's RewriteExprTerms, over this design's AST, run on a copy of a
// rule or query so the program itself is untouched. A nested call becomes a generated call expr before the expr
// that holds it, a composite ref head is hoisted into a generated equality, and a comprehension's term is
// expanded into its body. After it every literal is flat: its operands hold no call and no comprehension, so one
// literal is one check, and a ref's error lives in the generated expr that holds the ref — which is what makes
// OPA's "skip a nil-caused error when the same expr already has a ref error" come out right. Generated variables
// are __tc<N>__, a name the locals stage never makes, and keep the term they stand in for as their text, so a
// message renders the original term.

import { termText } from './render.js';

/** A generator of fresh variable names for one rule or query. */
export function makeGen() {
  let n = 0;
  return {
    next: (term) => {
      const name = `__tc${n++}__`;
      return { kind: 'Var', name, text: term?.text ?? (term === undefined ? name : termText(term)) };
    },
  };
}

export const varOf = (name, text) => ({ kind: 'Var', name, text: text ?? name });
const builtinRef = (name) => ({ kind: 'Ref', text: name, head: varOf(name), path: [] });
export const eqCall = (left, right) => ({
  kind: 'Call', text: '', fn: builtinRef('eq'), args: [left, right], target: { kind: 'builtin', name: 'eq' }, infix: '=',
});
export const exprOf = (term) => ({ kind: 'Expr', text: term.text ?? '', term, negated: false, with: [] });
export const eqExpr = (left, right) => exprOf(eqCall(left, right));

/** The term `term` with each child rewritten by `fn` (which returns {support, term} per child), the support
 * collected: the shared skeleton of both rewrites (this file's call-hoisting and dynamics.js's ref-hoisting).
 * Only the composite kinds are shared; Call, Ref and comprehensions rewrite differently per pass. */
export function mapChildren(term, fn) {
  switch (term.kind) {
    case 'ArrayTerm':
    case 'SetTerm': {
      const support = [];
      const items = term.items.map((item) => {
        const r = fn(item);
        support.push(...r.support);
        return r.term;
      });
      return { support, term: { ...term, items } };
    }
    case 'ObjectTerm': {
      const support = [];
      const entries = term.entries.map(([k, v]) => {
        const rk = fn(k);
        const rv = fn(v);
        support.push(...rk.support, ...rv.support);
        return [rk.term, rv.term];
      });
      return { support, term: { ...term, entries } };
    }
    case 'Template': {
      const support = [];
      const parts = term.parts.map((part) => {
        if (typeof part === 'string') return part;
        const r = fn(part);
        support.push(...r.support);
        return r.term;
      });
      return { support, term: { ...term, parts } };
    }
    default:
      return { support: [], term };
  }
}

/** Whether `term` is the parser's fallback for a comprehension: a single `or` call, `[t | body]` or `{t | body}`,
 * which OPA parses as a comprehension and this design's parser leaves as an infix `or` because the comprehension
 * leaves are not landed. A parenthesised union `[(a | b)]` looks the same and is misread here; it is rare, and a
 * comprehension is what `[a | b]` means in OPA. */
function isComprOr(term) {
  return term !== null && term !== undefined && term.kind === 'Call' && term.infix === '|'
    && term.target?.kind === 'builtin' && term.target.name === 'or' && term.args.length === 2;
}

/** The composite `term` (one `or` element) as the comprehension OPA parses it: the `or` call's first operand is
 * the term, its second the body, a single expr; the term's support exprs join the body. */
function expandComprFromOr(term, gen) {
  const call = term.items[0];
  const rt = expandTermA(call.args[0], gen);
  const body = expandBodyA([exprOf(call.args[1]), ...rt.support], gen);
  const kind = term.kind === 'ArrayTerm' ? 'ArrayCompr' : 'SetCompr';
  return { support: [], term: { kind, text: term.text, term: rt.term, body } };
}

/** The term `term` with its nested calls hoisted: {support, term}. */
export function expandTermA(term, gen) {
  if (term === null || term === undefined) return { support: [], term };
  switch (term.kind) {
    case 'Call': {
      const support = [];
      const args = term.args.map((a) => {
        const r = expandTermA(a, gen);
        support.push(...r.support);
        return r.term;
      });
      const out = gen.next(term);
      support.push(exprOf({ ...term, args: [...args, out] }));
      return { support, term: out };
    }
    case 'Ref':
      return expandRefA(term, gen);
    case 'ArrayTerm':
    case 'SetTerm': {
      if (term.items.length === 1 && isComprOr(term.items[0])) return expandComprFromOr(term, gen);
      return mapChildren(term, (t) => expandTermA(t, gen));
    }
    case 'ObjectTerm':
    case 'Template':
      return mapChildren(term, (t) => expandTermA(t, gen));
    case 'ArrayCompr':
    case 'SetCompr': {
      const r = expandTermA(term.term, gen);
      return { support: [], term: { ...term, term: r.term, body: expandBodyA([...term.body, ...r.support], gen) } };
    }
    case 'ObjectCompr': {
      const rk = expandTermA(term.key, gen);
      const rv = expandTermA(term.value, gen);
      const support = [...rk.support, ...rv.support];
      return { support: [], term: { ...term, key: rk.term, value: rv.term, body: expandBodyA([...term.body, ...support], gen) } };
    }
    default:
      return { support: [], term };
  }
}

/** The ref `term` with its segments expanded and a composite, call or comprehension head hoisted into an
 * equality before it. */
function expandRefA(term, gen) {
  const support = [];
  const path = term.path.map((s) => {
    const r = expandTermA(s, gen);
    support.push(...r.support);
    return r.term;
  });
  let head = term.head;
  if (head.kind === 'ArrayTerm' || head.kind === 'ObjectTerm' || head.kind === 'SetTerm'
    || head.kind === 'Call' || head.kind === 'ArrayCompr' || head.kind === 'SetCompr' || head.kind === 'ObjectCompr') {
    const out = gen.next(head);
    support.push(eqExpr(out, head));
    head = out;
  }
  return { support, term: { ...term, head, path } };
}

/** The `with` values of a literal, expanded: {support, lit}. */
function expandWith(lit, gen) {
  const support = [];
  const withList = (lit.with ?? []).map((m) => {
    const r = expandTermA(m.value, gen);
    support.push(...r.support);
    return { ...m, value: r.term };
  });
  return { support, lit: { ...lit, with: withList } };
}

/** The literal `lit` with its nested calls hoisted before it. The last element is the literal itself. */
function expandLiteralA(lit, gen) {
  const { support: withSupport, lit: wl } = expandWith(lit, gen);
  switch (wl.kind) {
    case 'Expr': {
      if (wl.term.kind === 'Call') {
        const support = [...withSupport];
        const args = wl.term.args.map((a) => {
          const r = expandTermA(a, gen);
          support.push(...r.support);
          return r.term;
        });
        return [...support, { ...wl, term: { ...wl.term, args } }];
      }
      const r = expandTermA(wl.term, gen);
      return [...withSupport, ...r.support, { ...wl, term: r.term }];
    }
    case 'SomeIn': {
      const r = expandTermA(wl.domain, gen);
      return [...withSupport, ...r.support, { ...wl, domain: r.term }];
    }
    case 'Every': {
      const out = gen.next(wl.domain);
      const head = expandLiteralA(eqExpr(out, wl.domain), gen);
      // The domain is expanded (its calls are checked), the body is not: OPA's expansion never descends
      // into an Every body, so a call there is never hoisted and never expr-checked.
      return [...withSupport, ...head, { ...wl, domain: out, body: wl.body }];
    }
    case 'And':
    case 'Or':
      return [{ ...wl, left: expandBodyA(wl.left, gen), right: expandBodyA(wl.right, gen) }];
    default:
      return [wl];
  }
}

/** The body `body` with every nested call hoisted before the literal that holds it. A generated support
 * literal may itself hold a nested call (a ref head hoisted whole), so support literals get one more pass. */
export function expandBodyA(body, gen) {
  const out = [];
  for (const lit of body) {
    const expanded = expandLiteralA(lit, gen);
    for (let i = 0; i < expanded.length; i++) {
      out.push(...(i < expanded.length - 1 ? expandBodyA([expanded[i]], gen) : [expanded[i]]));
    }
  }
  return out;
}
