// L036-interpolation: template strings `$"…{expr}…"` and `` $`…` `` (DESIGN.md "Tokens", "The parser", "The AST"
// and "Evaluation"). The lexeme scans a template into its parts (src/lang/interpolation/scan.js); the `template`
// term function parses each `{expr}` into a term; the Template node renders the parts and matches as a pattern
// (src/lang/interpolation/render.js). A part that is undefined renders as the literal text `<undefined>` while the
// template still yields a string.
//
// A `{expr}` is parsed by tokenizing its source text and running the parser core's parseTermImpl over it, with a
// small Parser-shaped object whose tokens are re-offset to the module's coordinates, so the terms it builds carry
// the module's own source text and positions. A `with` after the expr (`{a with input as {...}}`) cannot live on a
// term — the core only puts `with` on literals — so the part is wrapped in a Call to internal.template_with, a
// catalogue entry with no implementation of its own: the modules stage resolves its target and recurses into its
// args (the inner term and the modifiers) exactly as for any call, and the Template evaluator intercepts the call
// and evaluates the inner term under the input/data the modifiers replace, OPA's rule that a `with` on one part
// leaves the other parts alone. The evaluator applies every modifier (later ones win for the same path), where the
// core's evalWith applies only the first.

import { CODES, regoError } from '../core/errors.js';
import { defineBuiltin, defineLexeme, defineMatch, defineNode, defineSyntax } from '../core/registry.js';
import { tokenize } from '../lexer/lexer.js';
import { parseBodyImpl, parseLiteralImpl } from '../parser/body.js';
import { makeBuiltinRef, parseRefSuffixes, parseTermImpl, tryCommaIn } from '../parser/expr.js';
import { evaluateTemplate, matchTemplate, templateString } from './interpolation/render.js';
import { templateLexeme } from './interpolation/scan.js';

// A Parser-shaped object over the tokens of one `{expr}`'s source text (src/parser/parser.js), its tokens re-offset
// from the expression's coordinates to the module's, so the terms it builds read as if parsed in place. Wildcards
// are drawn from the enclosing parser, so a `_` inside a template never collides with one outside it.
function subParser(parent, exprSource, start, line, col) {
  const { tokens } = tokenize(exprSource);
  for (const tok of tokens) {
    tok.start += start;
    tok.end += start;
    if (tok.line === 1) tok.col += col - 1;
    tok.line += line - 1;
  }
  return {
    source: parent.source,
    tokens,
    comments: [],
    pos: 0,
    wildcardCount: parent.wildcardCount,
    logic: parent.logic,
    validating: parent.validating,
    peek(n = 0) {
      const idx = this.pos + n;
      return idx < this.tokens.length ? this.tokens[idx] : this.tokens[this.tokens.length - 1];
    },
    next() {
      const tok = this.peek();
      if (this.pos < this.tokens.length - 1) this.pos += 1;
      return tok;
    },
    at(key) {
      const tok = this.peek();
      return tok.type === 'punct' || tok.type === 'keyword' ? tok.value === key : tok.type === key;
    },
    adjacent() {
      const prev = this.pos > 0 ? this.tokens[this.pos - 1] : null;
      return prev !== null && this.peek().start === prev.end;
    },
    accept(key) {
      return this.at(key) ? this.next() : null;
    },
    expect(key) {
      if (this.at(key)) return this.next();
      this.fail(`expected ${JSON.stringify(key)}, got ${JSON.stringify(this.peek().text || this.peek().type)}`);
    },
    fail(message) {
      throw regoError(CODES.parse, message);
    },
    mark() {
      return { pos: this.pos, wildcardCount: this.wildcardCount };
    },
    reset(m) {
      this.pos = m.pos;
      this.wildcardCount = m.wildcardCount;
    },
    text(fromToken) {
      const prev = this.pos > 0 ? this.tokens[this.pos - 1] : null;
      if (prev === null || prev.end < fromToken.start) return '';
      return this.source.slice(fromToken.start, prev.end);
    },
    freshWildcard() {
      const n = this.wildcardCount;
      this.wildcardCount += 1;
      return `_$${n}`;
    },
    parseTerm(minPower = 0) {
      return parseTermImpl(this, minPower);
    },
    parseLiteral() {
      return parseLiteralImpl(this);
    },
    parseBody(close) {
      return parseBodyImpl(this, close);
    },
    parseRef(head) {
      const startTok = this.pos > 0 ? this.tokens[this.pos - 1] : this.peek();
      return parseRefSuffixes(this, head, startTok, false);
    },
  };
}

// The `with` modifiers after a template expression's term, if any. The target is read as a term and must be a ref
// into `input` or `data`; anything else is a parse error, as OPA reports it.
function parseTemplateWith(p) {
  const mods = [];
  while (p.accept('with')) {
    const target = parseTermImpl(p, 0);
    if (target.kind !== 'Ref' || target.head.kind !== 'Var'
      || (target.head.name !== 'input' && target.head.name !== 'data')) {
      p.fail('expected ref after "with"');
    }
    p.expect('as');
    mods.push({ target, value: parseTermImpl(p, 0) });
  }
  return mods;
}

// A template expression's term with its `with` modifiers, as a Call to internal.template_with: the inner term, then
// one array of [target, value] pairs per modifier, so the modules stage sees the inner term and every modifier
// value as call arguments. The Call's target resolves through the catalogue entry (which has no implementation);
// the Template evaluator intercepts the call and never lets the generic call evaluator run it.
function wrapWith(term, mods, text) {
  return {
    kind: 'Call',
    text,
    fn: makeBuiltinRef('internal.template_with'),
    args: [
      term,
      {
        kind: 'ArrayTerm',
        text: '',
        items: mods.map(({ target, value }) => ({ kind: 'ArrayTerm', text: '', items: [target, value] })),
      },
    ],
    target: null,
    infix: null,
  };
}

function parseTemplate(p, token) {
  const { parts, multiline } = token.value;
  const terms = [];
  for (const part of parts) {
    if (typeof part === 'string') {
      terms.push(part);
      continue;
    }
    const sp = subParser(p, part.expr, part.start, part.line, part.col);
    const startTok = sp.peek();
    let term = tryCommaIn(sp, parseTermImpl(sp, 0));
    const mods = parseTemplateWith(sp);
    if (mods.length > 0) term = wrapWith(term, mods, sp.text(startTok));
    if (!sp.at('eof')) sp.fail(`unexpected ${JSON.stringify(sp.peek().text || sp.peek().type)} token`);
    p.wildcardCount = sp.wildcardCount;
    terms.push(term);
  }
  return { kind: 'Template', text: token.text, parts: terms, multiline };
}

defineLexeme('$', templateLexeme);
defineSyntax('term', 'template', parseTemplate);
defineNode('Template', evaluateTemplate);
defineMatch('Template', matchTemplate);
defineBuiltin('internal.template_string', { fn: templateString });
