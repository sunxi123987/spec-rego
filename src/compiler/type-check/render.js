// The text of a term or ref as OPA's messages write it (OPA v1.23.0's ast Ref and Value String()): a string
// segment that is a plain identifier and not a keyword is dotted, every other segment is bracketed with its value
// text; an object literal sorts its keys, a set its elements, as compare() orders them. A Var shows its source
// name (text), never the locals stage's renamed name.

import { KEYWORDS } from '../../core/syntax.js';
import { textOf } from '../../core/text.js';
import { compare } from '../../core/value.js';

const IDENT_SEG = /^[a-zA-Z_][a-zA-Z0-9_]*$/;
const KEYWORD_SET = new Set(KEYWORDS);

/** The text of the term `term` as OPA writes a value: scalars by textOf, composites by their elements. */
export function termText(term) {
  if (term === null || term === undefined) return '';
  switch (term.kind) {
    case 'Scalar':
      return textOf(term.value);
    case 'Var':
      return term.text;
    case 'ArrayTerm':
      return `[${term.items.map(termText).join(', ')}]`;
    case 'SetTerm': {
      if (term.items.length === 0) return 'set()';
      const items = [...term.items].sort((a, b) => (a.kind === 'Scalar' && b.kind === 'Scalar' ? compare(a.value, b.value) : 0));
      return `{${items.map(termText).join(', ')}}`;
    }
    case 'ObjectTerm': {
      const entries = [...term.entries].sort((a, b) => (a[0].kind === 'Scalar' && b[0].kind === 'Scalar' ? compare(a[0].value, b[0].value) : 0));
      return `{${entries.map(([k, v]) => `${termText(k)}: ${termText(v)}`).join(', ')}}`;
    }
    case 'Call':
      return `${refText(term.fn)}(${term.args.map(termText).join(', ')})`;
    case 'Ref':
      return refText(term);
    case 'Template':
      return term.text;
    default:
      return term.text ?? '';
  }
}

/** The text of the ref `ref` as OPA writes it. */
export function refText(ref) {
  let text = refHeadText(ref.head);
  for (const seg of ref.path) text += refSegmentText(seg);
  return text;
}

/** The head of a ref: a variable by its source name, any other term by its text. */
function refHeadText(head) {
  if (head.kind === 'Var') return head.text;
  return termText(head);
}

/** One ref segment: a plain-identifier string is dotted, everything else is bracketed. */
function refSegmentText(seg) {
  if (seg.kind === 'Scalar' && typeof seg.value === 'string' && IDENT_SEG.test(seg.value) && !KEYWORD_SET.has(seg.value)) {
    return `.${seg.value}`;
  }
  if (seg.kind === 'Var') return `[${seg.text}]`;
  return `[${termText(seg)}]`;
}
