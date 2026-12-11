// L036-interpolation, the lexeme: scanning a template string into its parts (DESIGN.md "Tokens"). A part is a
// string of literal text, or {expr, start, line, col} for a `{expr}`, the expression's source text and its position
// in the module. The scanner is the lexeme the lexer core calls for `$` (src/lexer/lexer.js nextToken).

// The escapes a `$"..."` template shares with a string (src/lexer/scan.js): `\{` is the template's own, a literal
// `{` that does not open an expression.
const ESCAPES = { '"': '"', '\\': '\\', '/': '/', b: '\b', f: '\f', n: '\n', r: '\r', t: '\t' };
const HEX4 = /^[0-9a-fA-F]{4}$/;

function readEscape(s) {
  if (s.eof()) s.fail('unterminated string');
  const ch = s.advance();
  if (ESCAPES[ch] !== undefined) return ESCAPES[ch];
  if (ch !== 'u') s.fail(`invalid escape \\${ch}`);
  const hex = s.source.slice(s.pos, s.pos + 4);
  if (!HEX4.test(hex)) s.fail('invalid \\u escape');
  for (let i = 0; i < 4; i++) s.advance();
  return String.fromCharCode(parseInt(hex, 16));
}

// The `"` string the scanner is at the opening quote of, the scanner left just past its closing quote.
function skipString(s) {
  s.advance();
  while (!s.eof()) {
    const c = s.peek();
    if (c === '"') { s.advance(); return; }
    if (c === '\\') { s.advance(); if (!s.eof()) s.advance(); continue; }
    if (c === '\n') s.fail('invalid newline in string');
    s.advance();
  }
}

// The `` ` `` raw string the scanner is at the opening backtick of, the scanner left just past its closing backtick.
function skipRawString(s) {
  s.advance();
  while (!s.eof() && s.peek() !== '`') s.advance();
  if (!s.eof()) s.advance();
}

// The index of the `}` that closes the `{expr}` the scanner has just entered (the scanner is just past the `{`),
// the scanner left just past it. Strings, raw strings, nested templates and `#` comments are skipped whole, and
// `{`/`}` in code nest, so the `}` found is the expression's own.
function scanExprEnd(s) {
  let depth = 1;
  while (!s.eof()) {
    const ch = s.peek();
    if (ch === '"') { skipString(s); continue; }
    if (ch === '`') { skipRawString(s); continue; }
    if (ch === '$' && (s.peek(1) === '"' || s.peek(1) === '`')) { scanTemplate(s); continue; }
    if (ch === '#') {
      while (!s.eof() && s.peek() !== '\n' && s.peek() !== '\r') s.advance();
      continue;
    }
    if (ch === '{') { depth += 1; s.advance(); continue; }
    if (ch === '}') {
      depth -= 1;
      if (depth === 0) {
        const end = s.pos;
        s.advance();
        return end;
      }
      s.advance();
      continue;
    }
    s.advance();
  }
  s.fail('unterminated string');
}

// The template the scanner is at the `$` of: {parts, multiline}. The scanner is left just past the closing quote.
// A `$"..."` template takes the string escapes (plus `\{`); a `` $`...` `` one is raw, newlines allowed, a
// backslash literal except for `\{`.
function scanTemplate(s) {
  s.advance(); // '$'
  const raw = s.peek() === '`';
  const close = raw ? '`' : '"';
  s.advance(); // '"' or '`'
  const parts = [];
  let text = '';
  const flush = () => { if (text.length > 0) { parts.push(text); text = ''; } };
  while (!s.eof()) {
    const ch = s.peek();
    if (ch === close) {
      s.advance();
      flush();
      return { parts, multiline: raw };
    }
    if (!raw && ch === '\n') s.fail('invalid newline in string');
    if (!raw && ch.charCodeAt(0) < 0x20 && ch !== '\r' && ch !== '\t') s.fail('invalid control character in string');
    if (ch === '\\') {
      if (s.peek(1) === '{') {
        s.advance();
        s.advance();
        text += '{';
        continue;
      }
      if (raw) {
        text += s.advance();
        continue;
      }
      s.advance();
      text += readEscape(s);
      continue;
    }
    if (ch === '{') {
      const exprStart = s.pos + 1;
      const exprLine = s.line;
      const exprCol = s.col + 1;
      s.advance(); // '{'
      const end = scanExprEnd(s);
      flush();
      parts.push({ expr: s.source.slice(exprStart, end), start: exprStart, line: exprLine, col: exprCol });
      continue;
    }
    text += s.advance();
  }
  s.fail('unterminated string');
}

/** The lexeme for `$`: the template token of the template the scanner is at. */
export function templateLexeme(s, nl) {
  const { pos: start, line, col } = s;
  const { parts, multiline } = scanTemplate(s);
  return { type: 'template', value: { parts, multiline }, text: s.source.slice(start, s.pos), start, end: s.pos, line, col, nl };
}
