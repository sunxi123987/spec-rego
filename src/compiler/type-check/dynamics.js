// The second expansion of L035-type-check: OPA v1.23.0's RewriteDynamicTerms, over this design's AST. A ref in
// an operand position of a call expr is hoisted into a generated equality before the expr, so the call itself
// only ever sees a variable; a ref that is a direct operand of `=` is left where it is, while a ref that is a
// direct operand of `:=` is hoisted — in OPA `:=` is a call and `=` is an equality, and the two behave
// differently. A comprehension is hoisted whole once its body has been rewritten. A ref inside a composite or
// a ref segment is hoisted the same way. Refs that stay are checked where they sit, which is what keeps a
// `match error` beside a bad ref in the same expr skippable.

import { eqExpr, expandBodyA, mapChildren } from './expand.js';

const isEqCall = (term) => term.kind === 'Call' && (term.target?.name === 'eq' || term.infix === '=');

/** The ref `term`'s segments and head expanded: {support, head, path}. Shared by the two ref cases: one
 * hoists the whole ref into an equality, the other leaves it where it is. */
function dynRefParts(term, gen) {
  const support = [];
  const path = term.path.map((s) => {
    const r = dynTerm(s, gen);
    support.push(...r.support);
    return r.term;
  });
  const rh = dynInTerm(term.head, gen);
  support.push(...rh.support);
  return { support, head: rh.term, path };
}

/** The term `term` with refs in operand positions hoisted: {support, term}. A top-level ref is hoisted. */
export function dynTerm(term, gen) {
  if (term === null || term === undefined) return { support: [], term };
  switch (term.kind) {
    case 'Ref': {
      const { support, head, path } = dynRefParts(term, gen);
      const out = gen.next(term);
      support.push(eqExpr(out, { ...term, head, path }));
      return { support, term: out };
    }
    case 'ArrayTerm':
    case 'SetTerm':
    case 'ObjectTerm':
    case 'Template':
      return mapChildren(term, (t) => dynTerm(t, gen));
    case 'ArrayCompr':
    case 'SetCompr':
    case 'ObjectCompr': {
      const body = dynBody(term.body, gen);
      const out = gen.next(term);
      return { support: [eqExpr(out, { ...term, body })], term: out };
    }
    default:
      return { support: [], term };
  }
}

/** The term `term` with refs inside it hoisted, but a top-level ref left where it is. */
export function dynInTerm(term, gen) {
  if (term === null || term === undefined) return { support: [], term };
  if (term.kind === 'Ref') {
    const { support, head, path } = dynRefParts(term, gen);
    return { support, term: { ...term, head, path } };
  }
  if (term.kind === 'ArrayCompr' || term.kind === 'SetCompr' || term.kind === 'ObjectCompr') {
    return { support: [], term: { ...term, body: dynBody(term.body, gen) } };
  }
  return dynTerm(term, gen);
}

/** The literal `lit` with refs in operand positions hoisted before it. The last element is the literal. */
function dynLiteral(lit, gen) {
  const withSupport = [];
  const withList = (lit.with ?? []).map((m) => {
    const r = dynTerm(m.value, gen);
    withSupport.push(...r.support);
    return { ...m, value: r.term };
  });
  const wl = { ...lit, with: withList };
  switch (wl.kind) {
    case 'Expr': {
      if (wl.term.kind === 'Call') {
        const support = [...withSupport];
        const expand = isEqCall(wl.term) ? dynInTerm : dynTerm;
        const args = wl.term.args.map((a) => {
          const r = expand(a, gen);
          support.push(...r.support);
          return r.term;
        });
        return [...support, { ...wl, term: { ...wl.term, args } }];
      }
      const r = dynInTerm(wl.term, gen);
      return [...withSupport, ...r.support, { ...wl, term: r.term }];
    }
    case 'SomeIn': {
      const r = dynTerm(wl.domain, gen);
      return [...withSupport, ...r.support, { ...wl, domain: r.term }];
    }
    case 'Every': {
      const r = dynTerm(wl.domain, gen);
      return [...withSupport, ...r.support, { ...wl, domain: r.term, body: wl.body }];
    }
    case 'And':
    case 'Or':
      return [{ ...wl, left: dynBody(wl.left, gen), right: dynBody(wl.right, gen) }];
    default:
      return [wl];
  }
}

/** The body `body` with refs in operand positions hoisted before the literal that holds them. */
export function dynBody(body, gen) {
  const out = [];
  for (const lit of body) {
    const expanded = dynLiteral(lit, gen);
    for (let i = 0; i < expanded.length; i++) {
      out.push(...(i < expanded.length - 1 ? dynBody([expanded[i]], gen) : [expanded[i]]));
    }
  }
  return out;
}

/** Both passes over a body: nested calls out, then refs in operand positions hoisted. */
export function expandBody(body, gen) {
  return dynBody(expandBodyA(body, gen), gen);
}

/** A head term expanded through a synthetic equality: {support, term}. The equality makes a call head hoist
 * into a generated call expr before it, as OPA's head expansion does, so the call is checked with the body;
 * a ref head stays as the term itself, checked where it sits. */
export function expandHeadTerm(term, gen) {
  const head = gen.next(term);
  const expanded = expandBody([eqExpr(head, term)], gen);
  const last = expanded[expanded.length - 1];
  return { support: expanded.slice(0, -1), term: last.term.args[1] };
}
