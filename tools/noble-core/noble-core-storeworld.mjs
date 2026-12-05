/**
 * Noble Core -> StoreWorld `.nssa` Compiler (`Track 4`: High-Level Structured Core to T1 x86-64 PCC)
 *
 * Pure zero-dependency ESM module (Bun 1.3.10 compatible).
 *
 * Compiles high-level structured Noble Core (`.ncore`):
 *   - `const NAME = <expr>;`
 *   - `enum Name { Variant = <int>, ... }` (signed 64-bit / negative error codes supported)
 *   - `struct Name { field: u64 | u32 | u16 | u8 | i64 | [T; N] | NestedStruct, ... }`
 *     (exact deterministic packed field byte offsets and total stride; non-POD pointers forbidden)
 *   - `@pre writable_const | readable_const | arg_bounds | readable_slice | writable_table | has_world_token`
 *   - `fn name(buf %p: StructType, buf %io: IoType, %op: i64, %arg: i64) -> i64 { ... }`
 *   - Typed field loads & stores: `%p.field`, `%p[idx].field`, `%p.arr[idx].field`, big-endian `@be ...`
 *   - `let mut x = expr;`, `let x = expr;`, `x = expr;`, `x += expr;`, `x -= expr;`
 *   - Full infix arithmetic, bitwise, shift, comparison, and boolean expressions:
 *     `+`, `-`, `*`, `&`, `|`, `^`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `!`, `~`, unary `-`
 *   - Structured `if (cond) { ... } else if (...) { ... } else { ... }`, `for i in 0..N { ... }`, `return expr;`
 *
 * Emits canonical, well-indented, deterministic `StoreWorld` `.nssa` accepted directly by:
 *   - `noble-lower compile-store-world` -> x86-64 ELF64 `.so` (0 Clang/LLVM)
 *   - `noble-pcc verify-store-world-pcc --independent-kernel` -> Lean 4.35 + `nanoda_bin` (8 MiB stack)
 *     + `leanchecker-paranoid --fresh` (`checkStoreWorldSafe_sound` + `validateStoreWorldLinked_sound`)!
 */

import { blake3Hex, domainBlake3Hex } from "../noble-spec-dossier/blake3.mjs";

export { blake3Hex, domainBlake3Hex };

const MASK64 = (1n << 64n) - 1n;

const PRIMITIVE_TYPES = Object.freeze({
  u8:  { kind: "prim", name: "u8",  width: "u8",  size: 1 },
  u16: { kind: "prim", name: "u16", width: "u16", size: 2 },
  u32: { kind: "prim", name: "u32", width: "u32", size: 4 },
  u64: { kind: "prim", name: "u64", width: "u64", size: 8 },
  i64: { kind: "prim", name: "i64", width: "u64", size: 8 },
});

const FORBIDDEN_NON_POD = new Set([
  "ptr", "raw_ptr", "mut_ptr", "ref", "box", "gc_ref", "closure", "dyn",
]);

const KEYWORDS = new Set([
  "const", "enum", "struct", "pod", "fn", "buf", "let", "mut",
  "if", "else", "for", "in", "return", "sizeof", "offsetof",
  "while", "loop", "true", "false",
]);

export class NobleCoreStoreWorldError extends Error {
  constructor(code, stage, message, details = {}) {
    super(`[${code}] (${stage}): ${message}`);
    this.name = "NobleCoreStoreWorldError";
    this.code = code;
    this.stage = stage;
    this.details = details;
  }
}

function isPowerOfTwo(n) {
  return Number.isInteger(n) && n > 0 && (n & (n - 1)) === 0;
}

function log2Exact(n) {
  let k = 0;
  let v = n;
  while (v > 1) {
    v >>>= 1;
    k++;
  }
  return k;
}

function nextPow2(n) {
  let p = 1;
  while (p < n) p <<= 1;
  return p;
}

function toU64(v) {
  return BigInt(v) & MASK64;
}

function formatNssaImm(v) {
  const bv = BigInt(v);
  if (bv < 0n && bv >= -1000000000n) {
    return bv.toString(10);
  }
  const u = toU64(bv);
  if (u <= 0xFFFFn) {
    return u.toString(10);
  }
  if (bv < 0n) {
    return `0x${u.toString(16).toUpperCase()}`;
  }
  return `0x${u.toString(16).toUpperCase()}`;
}

/* =========================================================================
 * 1. Tokenizer
 * ========================================================================= */

function tokenize(source) {
  const tokens = [];
  let i = 0;
  let line = 1;
  const n = source.length;

  while (i < n) {
    const ch = source[i];
    if (ch === " " || ch === "\t" || ch === "\r") {
      i++;
      continue;
    }
    if (ch === "\n") {
      line++;
      i++;
      continue;
    }
    if (ch === "/" && source[i + 1] === "/") {
      i += 2;
      while (i < n && source[i] !== "\n") i++;
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      i += 2;
      while (i + 1 < n && !(source[i] === "*" && source[i + 1] === "/")) {
        if (source[i] === "\n") line++;
        i++;
      }
      if (i + 1 >= n) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_LEX", "lexer", `Unterminated block comment at line ${line}`, { line });
      }
      i += 2;
      continue;
    }

    // Directives / annotations: @pre, @be
    if (ch === "@") {
      let j = i + 1;
      while (j < n && /[a-zA-Z0-9_]/.test(source[j])) j++;
      const word = source.slice(i, j);
      if (word.length <= 1) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_LEX", "lexer", `Expected directive name after '@' at line ${line}`, { line });
      }
      tokens.push({ kind: "at", value: word, line });
      i = j;
      continue;
    }

    // Two-character operators
    const two = source.slice(i, i + 2);
    if (
      two === "->" || two === "::" || two === ".." ||
      two === "==" || two === "!=" || two === "<=" || two === ">=" ||
      two === "<<" || two === ">>" || two === "&&" || two === "||" ||
      two === "+=" || two === "-="
    ) {
      tokens.push({ kind: "op", value: two, line });
      i += 2;
      continue;
    }

    // Single-character punctuation / operators
    if ("{}()[],:;.+-*&|^<>=!~".includes(ch)) {
      tokens.push({ kind: "punc", value: ch, line });
      i++;
      continue;
    }

    // Numeric literals (hex or decimal, with optional `_` separators)
    if (/[0-9]/.test(ch)) {
      let j = i;
      if (ch === "0" && (source[i + 1] === "x" || source[i + 1] === "X")) {
        j += 2;
        while (j < n && /[0-9a-fA-F_]/.test(source[j])) j++;
        const raw = source.slice(i, j);
        const clean = raw.replace(/_/g, "");
        if (clean.length <= 2) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_LEX", "lexer", `Invalid hex literal '${raw}' at line ${line}`, { line });
        }
        tokens.push({ kind: "num", value: BigInt(clean), raw, line });
      } else {
        while (j < n && /[0-9_]/.test(source[j])) j++;
        const raw = source.slice(i, j);
        const clean = raw.replace(/_/g, "");
        tokens.push({ kind: "num", value: BigInt(clean), raw, line });
      }
      i = j;
      continue;
    }

    // %var SSA-style identifier
    if (ch === "%") {
      let j = i + 1;
      while (j < n && /[a-zA-Z0-9_]/.test(source[j])) j++;
      if (j === i + 1) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_LEX", "lexer", `Expected identifier after '%' at line ${line}`, { line });
      }
      const word = source.slice(i + 1, j);
      tokens.push({ kind: "ident", value: word, prefixed: true, line });
      i = j;
      continue;
    }

    // Standard identifier / keyword
    if (/[a-zA-Z_]/.test(ch)) {
      let j = i;
      while (j < n && /[a-zA-Z0-9_]/.test(source[j])) j++;
      const word = source.slice(i, j);
      tokens.push({ kind: KEYWORDS.has(word) ? "kw" : "ident", value: word, prefixed: false, line });
      i = j;
      continue;
    }

    throw new NobleCoreStoreWorldError(
      "E_CORE_SW_LEX",
      "lexer",
      `Unexpected character '${ch}' at line ${line}`,
      { line, ch }
    );
  }

  tokens.push({ kind: "eof", value: "", line });
  return tokens;
}

/* =========================================================================
 * 2. Parser & Packed Struct Layout Resolver
 * ========================================================================= */

export function parseNobleCoreStoreWorld(source) {
  if (typeof source !== "string" || source.trim().length === 0) {
    throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", "Empty Noble Core source");
  }
  const tokens = tokenize(source);
  let pos = 0;

  const peek = (k = 0) => tokens[Math.min(pos + k, tokens.length - 1)];
  const next = () => tokens[pos++];

  function expect(val, kind = null) {
    const t = next();
    if (t.value !== val || (kind && t.kind !== kind)) {
      throw new NobleCoreStoreWorldError(
        "E_CORE_SW_PARSE",
        "parser",
        `Expected '${val}' at line ${t.line}, got '${t.value}' (${t.kind})`,
        { line: t.line, expected: val, got: t.value }
      );
    }
    return t;
  }

  function expectIdent(allowKw = false) {
    const t = next();
    if (t.kind !== "ident" && !(allowKw && t.kind === "kw")) {
      throw new NobleCoreStoreWorldError(
        "E_CORE_SW_PARSE",
        "parser",
        `Expected identifier at line ${t.line}, got '${t.value}' (${t.kind})`,
        { line: t.line, got: t.value }
      );
    }
    return t.value;
  }

  const consts = {};
  const enums = {};
  const bareEnumVariants = {}; // variant -> { enumName, value } or "AMBIGUOUS"
  const structs = {};
  const layoutHashes = {};
  let pendingPres = [];
  const functions = [];

  function resolveConstSymbol(name, line) {
    if (Object.prototype.hasOwnProperty.call(consts, name)) {
      return consts[name];
    }
    if (Object.prototype.hasOwnProperty.call(bareEnumVariants, name)) {
      const entry = bareEnumVariants[name];
      if (entry === "AMBIGUOUS") {
        throw new NobleCoreStoreWorldError(
          "E_CORE_SW_PARSE",
          "resolver",
          `Ambiguous enum variant '${name}' at line ${line}; qualify as EnumName::${name}`,
          { line, name }
        );
      }
      return entry.value;
    }
    return null;
  }

  function parseConstExpr() {
    return parseConstBitOr();
  }

  function parseConstBitOr() {
    let left = parseConstBitXor();
    while (peek().value === "|") {
      next();
      left = left | parseConstBitXor();
    }
    return left;
  }

  function parseConstBitXor() {
    let left = parseConstBitAnd();
    while (peek().value === "^") {
      next();
      left = left ^ parseConstBitAnd();
    }
    return left;
  }

  function parseConstBitAnd() {
    let left = parseConstShift();
    while (peek().value === "&") {
      next();
      left = left & parseConstShift();
    }
    return left;
  }

  function parseConstShift() {
    let left = parseConstAdd();
    while (peek().value === "<<" || peek().value === ">>") {
      const op = next().value;
      const right = parseConstAdd();
      left = op === "<<" ? (left << right) : (left >> right);
    }
    return left;
  }

  function parseConstAdd() {
    let left = parseConstMul();
    while (peek().value === "+" || peek().value === "-") {
      const op = next().value;
      const right = parseConstMul();
      left = op === "+" ? (left + right) : (left - right);
    }
    return left;
  }

  function parseConstMul() {
    let left = parseConstUnary();
    while (peek().value === "*") {
      next();
      left = left * parseConstUnary();
    }
    return left;
  }

  function parseConstUnary() {
    if (peek().value === "-") {
      next();
      return -parseConstUnary();
    }
    if (peek().value === "~") {
      next();
      return (~parseConstUnary()) & MASK64;
    }
    if (peek().value === "(") {
      next();
      const v = parseConstExpr();
      expect(")");
      return v;
    }
    if (peek().value === "sizeof") {
      const t = next();
      expect("(");
      const tyName = expectIdent();
      expect(")");
      if (PRIMITIVE_TYPES[tyName]) return BigInt(PRIMITIVE_TYPES[tyName].size);
      if (structs[tyName]) return BigInt(structs[tyName].size);
      throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "resolver", `Unknown type '${tyName}' in sizeof() at line ${t.line}`, { line: t.line });
    }
    if (peek().value === "offsetof") {
      const t = next();
      expect("(");
      const stName = expectIdent();
      expect(",");
      const fName = expectIdent();
      expect(")");
      const st = structs[stName];
      if (!st || !st.fieldMap[fName]) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "resolver", `Unknown struct/field '${stName}.${fName}' in offsetof() at line ${t.line}`, { line: t.line });
      }
      return BigInt(st.fieldMap[fName].offset);
    }
    if (peek().kind === "num") {
      return next().value;
    }
    if (peek().kind === "ident") {
      const t = next();
      if (peek().value === "::") {
        next();
        const variant = expectIdent();
        const en = enums[t.value];
        if (!en || !Object.prototype.hasOwnProperty.call(en.variants, variant)) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "resolver", `Unknown enum variant '${t.value}::${variant}' at line ${t.line}`, { line: t.line });
        }
        return en.variants[variant];
      }
      const val = resolveConstSymbol(t.value, t.line);
      if (val === null) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "resolver", `Unknown constant '${t.value}' at line ${t.line}`, { line: t.line });
      }
      return val;
    }
    const bad = peek();
    throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected constant expression at line ${bad.line}, got '${bad.value}'`, { line: bad.line });
  }

  function parseFieldType(structName, fieldName) {
    const t = peek();
    if (t.value === "*" || t.value === "&") {
      throw new NobleCoreStoreWorldError(
        "E_CORE_NON_POD_FIELD",
        "pod_layout",
        `Struct '${structName}' field '${fieldName}' uses forbidden pointer/reference type at line ${t.line}`,
        { line: t.line, structName, fieldName }
      );
    }
    if (t.value === "[") {
      next();
      const elemType = parseFieldType(structName, fieldName);
      expect(";");
      const countBig = parseConstExpr();
      expect("]");
      const count = Number(countBig);
      if (!Number.isInteger(count) || count <= 0 || count > 65536) {
        throw new NobleCoreStoreWorldError(
          "E_CORE_SW_PARSE",
          "pod_layout",
          `Invalid array count ${countBig} in '${structName}.${fieldName}' at line ${t.line}`,
          { line: t.line }
        );
      }
      return {
        kind: "array",
        elem: elemType,
        count,
        stride: elemType.size,
        size: elemType.size * count,
        typeText: `[${elemType.typeText}; ${count}]`,
      };
    }
    const tyName = expectIdent();
    if (FORBIDDEN_NON_POD.has(tyName)) {
      throw new NobleCoreStoreWorldError(
        "E_CORE_NON_POD_FIELD",
        "pod_layout",
        `Struct '${structName}' field '${fieldName}' uses non-POD type '${tyName}' at line ${t.line}`,
        { line: t.line, structName, fieldName, tyName }
      );
    }
    if (PRIMITIVE_TYPES[tyName]) {
      return { ...PRIMITIVE_TYPES[tyName], typeText: tyName };
    }
    if (structs[tyName]) {
      return {
        kind: "struct",
        name: tyName,
        structDef: structs[tyName],
        size: structs[tyName].size,
        typeText: tyName,
      };
    }
    throw new NobleCoreStoreWorldError(
      "E_CORE_SW_PARSE",
      "pod_layout",
      `Unknown field type '${tyName}' in '${structName}.${fieldName}' at line ${t.line}`,
      { line: t.line, tyName }
    );
  }

  function parsePreDirective() {
    const atTok = expect("@pre", "at");
    const kind = expectIdent();
    const parseArgRef = () => {
      if (peek().kind === "num") {
        return { kind: "index", index: Number(next().value) };
      }
      return { kind: "name", name: expectIdent() };
    };
    if (kind === "writable_const" || kind === "readable_const") {
      const arg = parseArgRef();
      const bytes = Number(parseConstExpr());
      return { kind, arg, bytes, line: atTok.line };
    }
    if (kind === "arg_bounds") {
      const arg = parseArgRef();
      const lo = parseConstExpr();
      const hi = parseConstExpr();
      return { kind, arg, lo, hi, line: atTok.line };
    }
    if (kind === "readable_slice") {
      const ptrArg = parseArgRef();
      const lenArg = parseArgRef();
      const maxLen = Number(parseConstExpr());
      return { kind, ptrArg, lenArg, maxLen, line: atTok.line };
    }
    if (kind === "writable_table") {
      const ptrArg = parseArgRef();
      const capArg = parseArgRef();
      const stride = Number(parseConstExpr());
      const maxCap = Number(parseConstExpr());
      return { kind, ptrArg, capArg, stride, maxCap, line: atTok.line };
    }
    if (kind === "has_world_token") {
      const tok = next();
      if (tok.value !== "true" && tok.value !== "false") {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected true/false after @pre has_world_token at line ${tok.line}`, { line: tok.line });
      }
      return { kind, value: tok.value === "true", line: atTok.line };
    }
    throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Unsupported @pre directive '${kind}' at line ${atTok.line}`, { line: atTok.line });
  }

  // Expression parser (precedence climbing)
  function parseExpr() {
    return parseLogOr();
  }

  function parseLogOr() {
    let left = parseLogAnd();
    while (peek().value === "||") {
      next();
      left = { kind: "binop", op: "||", left, right: parseLogAnd() };
    }
    return left;
  }

  function parseLogAnd() {
    let left = parseBitOr();
    while (peek().value === "&&") {
      next();
      left = { kind: "binop", op: "&&", left, right: parseBitOr() };
    }
    return left;
  }

  function parseBitOr() {
    let left = parseBitXor();
    while (peek().value === "|") {
      next();
      left = { kind: "binop", op: "|", left, right: parseBitXor() };
    }
    return left;
  }

  function parseBitXor() {
    let left = parseBitAnd();
    while (peek().value === "^") {
      next();
      left = { kind: "binop", op: "^", left, right: parseBitAnd() };
    }
    return left;
  }

  function parseBitAnd() {
    let left = parseEq();
    while (peek().value === "&") {
      next();
      left = { kind: "binop", op: "&", left, right: parseEq() };
    }
    return left;
  }

  function parseEq() {
    let left = parseRel();
    while (peek().value === "==" || peek().value === "!=") {
      const op = next().value;
      left = { kind: "binop", op, left, right: parseRel() };
    }
    return left;
  }

  function parseRel() {
    let left = parseShift();
    while (peek().value === "<" || peek().value === "<=" || peek().value === ">" || peek().value === ">=") {
      const op = next().value;
      left = { kind: "binop", op, left, right: parseShift() };
    }
    return left;
  }

  function parseShift() {
    let left = parseAdd();
    while (peek().value === "<<" || peek().value === ">>") {
      const op = next().value;
      left = { kind: "binop", op, left, right: parseAdd() };
    }
    return left;
  }

  function parseAdd() {
    let left = parseMul();
    while (peek().value === "+" || peek().value === "-") {
      const op = next().value;
      left = { kind: "binop", op, left, right: parseMul() };
    }
    return left;
  }

  function parseMul() {
    let left = parseUnary();
    while (peek().value === "*") {
      next();
      left = { kind: "binop", op: "*", left, right: parseUnary() };
    }
    return left;
  }

  function parseAccessChain(baseName, isBe, line) {
    const steps = [];
    while (peek().value === "." || peek().value === "[") {
      if (peek().value === ".") {
        next();
        const field = expectIdent();
        steps.push({ kind: "field", field });
      } else {
        next();
        const indexExpr = parseExpr();
        expect("]");
        steps.push({ kind: "index", index: indexExpr });
      }
    }
    return { kind: "mem", base: baseName, steps, isBe, line };
  }

  function parseUnary() {
    const t = peek();
    if (t.value === "-" || t.value === "~" || t.value === "!") {
      next();
      const inner = parseUnary();
      if (t.value === "-" && inner.kind === "num") {
        return { kind: "num", value: -inner.value, line: t.line };
      }
      return { kind: "unary", op: t.value, expr: inner, line: t.line };
    }
    if (t.kind === "at" && t.value === "@be") {
      next();
      const baseTok = next();
      if (baseTok.kind !== "ident") {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected buffer identifier after '@be' at line ${baseTok.line}`, { line: baseTok.line });
      }
      const mem = parseAccessChain(baseTok.value, true, t.line);
      if (mem.steps.length === 0) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected field/index access after '@be ${baseTok.value}' at line ${t.line}`, { line: t.line });
      }
      return mem;
    }
    return parsePrimary();
  }

  function parsePrimary() {
    const t = peek();
    if (t.value === "(") {
      next();
      const inner = parseExpr();
      expect(")");
      return inner;
    }
    if (t.kind === "num") {
      next();
      return { kind: "num", value: t.value, line: t.line };
    }
    if (t.value === "sizeof") {
      next();
      expect("(");
      const tyName = expectIdent();
      expect(")");
      if (PRIMITIVE_TYPES[tyName]) return { kind: "num", value: BigInt(PRIMITIVE_TYPES[tyName].size), line: t.line };
      if (structs[tyName]) return { kind: "num", value: BigInt(structs[tyName].size), line: t.line };
      throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "resolver", `Unknown type '${tyName}' in sizeof() at line ${t.line}`, { line: t.line });
    }
    if (t.value === "offsetof") {
      next();
      expect("(");
      const stName = expectIdent();
      expect(",");
      const fName = expectIdent();
      expect(")");
      const st = structs[stName];
      if (!st || !st.fieldMap[fName]) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "resolver", `Unknown '${stName}.${fName}' in offsetof() at line ${t.line}`, { line: t.line });
      }
      return { kind: "num", value: BigInt(st.fieldMap[fName].offset), line: t.line };
    }
    if (t.kind === "ident") {
      next();
      // Enum::Variant
      if (peek().value === "::") {
        next();
        const variant = expectIdent();
        const en = enums[t.value];
        if (!en || !Object.prototype.hasOwnProperty.call(en.variants, variant)) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "resolver", `Unknown enum variant '${t.value}::${variant}' at line ${t.line}`, { line: t.line });
        }
        return { kind: "num", value: en.variants[variant], line: t.line };
      }
      // Memory field / index chain
      if (peek().value === "." || peek().value === "[") {
        return parseAccessChain(t.value, false, t.line);
      }
      return { kind: "ident", name: t.value, prefixed: t.prefixed, line: t.line };
    }
    throw new NobleCoreStoreWorldError(
      "E_CORE_SW_PARSE",
      "parser",
      `Unexpected token '${t.value}' (${t.kind}) in expression at line ${t.line}`,
      { line: t.line }
    );
  }

  function parseBlock() {
    expect("{");
    const stmts = [];
    while (peek().value !== "}" && peek().kind !== "eof") {
      stmts.push(parseStmt());
    }
    expect("}");
    return stmts;
  }

  function parseStmt() {
    const t = peek();
    if (t.value === "while" || t.value === "loop") {
      throw new NobleCoreStoreWorldError(
        "E_CORE_UNBOUNDED_LOOP",
        "totality_check",
        `Unbounded '${t.value}' loop at line ${t.line} is forbidden in Noble Core StoreWorld; use bounded 'for i in 0..N { ... }'`,
        { line: t.line }
      );
    }

    if (t.value === "let") {
      next();
      let isMut = false;
      if (peek().value === "mut") {
        next();
        isMut = true;
      }
      const name = expectIdent();
      // Optional type annotation `: i64` or `: u64`
      if (peek().value === ":") {
        next();
        expectIdent();
      }
      expect("=");
      const init = parseExpr();
      expect(";");
      return { kind: "let", name, isMut, init, line: t.line };
    }

    if (t.value === "if") {
      next();
      let cond;
      if (peek().value === "(") {
        next();
        cond = parseExpr();
        expect(")");
      } else {
        cond = parseExpr();
      }
      const thenStmts = parseBlock();
      let elseStmts = [];
      if (peek().value === "else") {
        next();
        if (peek().value === "if") {
          elseStmts = [parseStmt()];
        } else {
          elseStmts = parseBlock();
        }
      }
      return { kind: "if", cond, thenStmts, elseStmts, line: t.line };
    }

    if (t.value === "for") {
      next();
      const iterName = expectIdent();
      expect("in");
      const startExpr = parseConstExpr();
      if (startExpr !== 0n) {
        throw new NobleCoreStoreWorldError(
          "E_CORE_SW_PARSE",
          "parser",
          `StoreWorld 'for' loops must start at 0 (got ${startExpr}) at line ${t.line}`,
          { line: t.line }
        );
      }
      expect("..");
      const countExpr = parseExpr();
      const body = parseBlock();
      return { kind: "for", iterName, countExpr, body, line: t.line };
    }

    if (t.value === "return") {
      next();
      const expr = parseExpr();
      expect(";");
      return { kind: "return", expr, line: t.line };
    }

    // Big-endian field store: `@be %p.field = expr;`
    if (t.kind === "at" && t.value === "@be") {
      next();
      const baseTok = next();
      if (baseTok.kind !== "ident") {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected buffer identifier after '@be' at line ${baseTok.line}`, { line: baseTok.line });
      }
      const target = parseAccessChain(baseTok.value, true, t.line);
      if (target.steps.length === 0) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected field/index target after '@be ${baseTok.value}' at line ${t.line}`, { line: t.line });
      }
      expect("=");
      const value = parseExpr();
      expect(";");
      return { kind: "store", target, value, line: t.line };
    }

    // Variable assignment or field store
    if (t.kind === "ident") {
      const idTok = next();
      if (peek().value === "." || peek().value === "[") {
        const target = parseAccessChain(idTok.value, false, idTok.line);
        const opTok = next();
        if (opTok.value === "=") {
          const value = parseExpr();
          expect(";");
          return { kind: "store", target, value, line: idTok.line };
        }
        if (opTok.value === "+=" || opTok.value === "-=") {
          const rhs = parseExpr();
          expect(";");
          return {
            kind: "store",
            target,
            value: { kind: "binop", op: opTok.value[0], left: target, right: rhs },
            line: idTok.line,
          };
        }
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected '=', '+=', or '-=' at line ${opTok.line}, got '${opTok.value}'`, { line: opTok.line });
      }
      const opTok = next();
      if (opTok.value === "=") {
        const value = parseExpr();
        expect(";");
        return { kind: "assign", name: idTok.value, value, line: idTok.line };
      }
      if (opTok.value === "+=" || opTok.value === "-=") {
        const rhs = parseExpr();
        expect(";");
        return {
          kind: "assign",
          name: idTok.value,
          value: { kind: "binop", op: opTok.value[0], left: { kind: "ident", name: idTok.value, prefixed: idTok.prefixed, line: idTok.line }, right: rhs },
          line: idTok.line,
        };
      }
      throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Expected '=', '+=', or '-=' after '${idTok.value}' at line ${opTok.line}`, { line: opTok.line });
    }

    throw new NobleCoreStoreWorldError(
      "E_CORE_SW_PARSE",
      "parser",
      `Unexpected statement token '${t.value}' at line ${t.line}`,
      { line: t.line }
    );
  }

  // Top-level loop
  while (peek().kind !== "eof") {
    const t = peek();
    if (t.value === "const") {
      next();
      const name = expectIdent();
      if (peek().value === ":") {
        next();
        expectIdent();
      }
      expect("=");
      const val = parseConstExpr();
      expect(";");
      consts[name] = val;
      continue;
    }

    if (t.value === "pod") {
      next();
      // Optional 'pod' prefix before struct or enum
      continue;
    }

    if (t.value === "enum") {
      next();
      const name = expectIdent();
      expect("{");
      const variants = {};
      const variantList = [];
      let nextVal = 0n;
      while (peek().value !== "}" && peek().kind !== "eof") {
        const vname = expectIdent();
        let val = nextVal;
        if (peek().value === "=") {
          next();
          val = parseConstExpr();
        }
        variants[vname] = val;
        variantList.push({ name: vname, value: val });
        if (Object.prototype.hasOwnProperty.call(bareEnumVariants, vname)) {
          bareEnumVariants[vname] = "AMBIGUOUS";
        } else {
          bareEnumVariants[vname] = { enumName: name, value: val };
        }
        nextVal = val + 1n;
        if (peek().value === ",") next();
      }
      expect("}");
      if (peek().value === ";") next();
      enums[name] = { name, variants, variantList };
      continue;
    }

    if (t.value === "struct") {
      next();
      const name = expectIdent();
      expect("{");
      const fields = [];
      const fieldMap = {};
      let offset = 0;
      while (peek().value !== "}" && peek().kind !== "eof") {
        const fname = expectIdent();
        expect(":");
        const ftype = parseFieldType(name, fname);
        const entry = {
          name: fname,
          offset,
          size: ftype.size,
          type: ftype,
          typeText: ftype.typeText,
        };
        fields.push(entry);
        fieldMap[fname] = entry;
        offset += ftype.size;
        if (peek().value === ",") next();
      }
      expect("}");
      if (peek().value === ";") next();
      const layoutHash = domainBlake3Hex("noble-core-sw/struct-layout/v1", {
        size: offset,
        fields: fields.map((f) => [f.offset, f.size, f.typeText]),
      });
      structs[name] = {
        name,
        size: offset,
        stride: offset,
        packed: true,
        fields,
        fieldMap,
        layoutHash,
      };
      layoutHashes[name] = layoutHash;
      continue;
    }

    if (t.kind === "at" && t.value === "@pre") {
      pendingPres.push(parsePreDirective());
      continue;
    }

    if (t.value === "fn") {
      next();
      const name = expectIdent();
      expect("(");
      const params = [];
      const seenParams = new Set();
      while (peek().value !== ")" && peek().kind !== "eof") {
        let isBuf = false;
        if (peek().value === "buf") {
          next();
          isBuf = true;
          if (peek().value === ".") {
            next();
            expectIdent(); // buf.u8
          }
        }
        const pname = expectIdent();
        if (seenParams.has(pname)) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Duplicate parameter '${pname}' in fn '${name}'`, { fn: name, param: pname });
        }
        seenParams.add(pname);
        let paramType = isBuf ? { kind: "raw_buf", typeText: "u8" } : { ...PRIMITIVE_TYPES.i64, typeText: "i64" };
        if (peek().value === ":") {
          next();
          if (peek().value === "[") {
            paramType = parseFieldType(name, pname);
          } else {
            const tyName = expectIdent();
            if (isBuf) {
              if (structs[tyName]) {
                paramType = { kind: "struct", name: tyName, structDef: structs[tyName], size: structs[tyName].size, typeText: tyName };
              } else if (PRIMITIVE_TYPES[tyName]) {
                paramType = { ...PRIMITIVE_TYPES[tyName], typeText: tyName };
              } else {
                throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `Unknown buffer type '${tyName}' for param '${pname}'`, { tyName });
              }
            } else {
              if (tyName !== "i64" && tyName !== "u64") {
                throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `StoreWorld scalar param '${pname}' must be i64/u64, got '${tyName}'`, { tyName });
              }
              paramType = { ...PRIMITIVE_TYPES[tyName], typeText: tyName };
            }
          }
        }
        params.push({ name: pname, isBuf, type: paramType, index: params.length });
        if (peek().value === ",") next();
      }
      expect(")");
      expect("->");
      const retTy = expectIdent();
      if (retTy !== "i64") {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `StoreWorld fn '${name}' must return i64, got '${retTy}'`, { retTy });
      }
      if (params.length < 1 || params.length > 4) {
        throw new NobleCoreStoreWorldError("E_CORE_SW_PARSE", "parser", `StoreWorld fn '${name}' must have 1..4 parameters (got ${params.length})`, { arity: params.length });
      }
      const body = parseBlock();
      functions.push({
        name,
        params,
        retType: retTy,
        pres: pendingPres,
        body,
      });
      pendingPres = [];
      continue;
    }

    throw new NobleCoreStoreWorldError(
      "E_CORE_SW_PARSE",
      "parser",
      `Unexpected top-level token '${t.value}' at line ${t.line}`,
      { line: t.line }
    );
  }

  if (functions.length !== 1) {
    throw new NobleCoreStoreWorldError(
      "E_CORE_SW_PARSE",
      "parser",
      `StoreWorld Noble Core module must contain exactly 1 function (found ${functions.length})`
    );
  }

  return {
    consts,
    enums,
    bareEnumVariants,
    structs,
    layoutHashes,
    fn: functions[0],
  };
}

/* =========================================================================
 * 3. Alpha-Normalized BLAKE3 Identity (Invariant Under Variable Renaming & Whitespace)
 * ========================================================================= */

function resolvePreArgIndex(argRef, fn) {
  if (argRef.kind === "index") {
    if (argRef.index < 0 || argRef.index >= fn.params.length) {
      throw new NobleCoreStoreWorldError("E_CORE_SW_PRE", "pre", `@pre arg index ${argRef.index} out of bounds for ${fn.params.length} params`);
    }
    return argRef.index;
  }
  const p = fn.params.find((x) => x.name === argRef.name);
  if (!p) {
    throw new NobleCoreStoreWorldError("E_CORE_SW_PRE", "pre", `@pre references unknown parameter '${argRef.name}'`);
  }
  return p.index;
}

function buildAlphaCanonical(parsed) {
  const { fn, consts, bareEnumVariants, structs } = parsed;
  const env = new Map();
  let nextSlot = 0;

  for (const p of fn.params) {
    env.set(p.name, `p${p.index}`);
  }

  function normExpr(e, scope) {
    switch (e.kind) {
      case "num":
        return ["num", toU64(e.value).toString(16)];
      case "ident": {
        if (scope.has(e.name)) return ["var", scope.get(e.name)];
        if (Object.prototype.hasOwnProperty.call(consts, e.name)) {
          return ["num", toU64(consts[e.name]).toString(16)];
        }
        if (Object.prototype.hasOwnProperty.call(bareEnumVariants, e.name) && bareEnumVariants[e.name] !== "AMBIGUOUS") {
          return ["num", toU64(bareEnumVariants[e.name].value).toString(16)];
        }
        return ["ident", e.name];
      }
      case "unary":
        return ["unary", e.op, normExpr(e.expr, scope)];
      case "binop":
        return ["binop", e.op, normExpr(e.left, scope), normExpr(e.right, scope)];
      case "mem":
        return [
          "mem",
          e.isBe ? "be" : "le",
          scope.get(e.base) || e.base,
          e.steps.map((s) => (s.kind === "field" ? ["f", s.field] : ["i", normExpr(s.index, scope)])),
        ];
      default:
        return ["unknown"];
    }
  }

  function normStmts(stmts, parentScope) {
    const scope = new Map(parentScope);
    return stmts.map((s) => {
      switch (s.kind) {
        case "let": {
          const init = normExpr(s.init, scope);
          const id = `l${nextSlot++}`;
          scope.set(s.name, id);
          return ["let", s.isMut ? 1 : 0, id, init];
        }
        case "assign":
          return ["assign", scope.get(s.name) || s.name, normExpr(s.value, scope)];
        case "store":
          return ["store", normExpr(s.target, scope), normExpr(s.value, scope)];
        case "if":
          return ["if", normExpr(s.cond, scope), normStmts(s.thenStmts, scope), normStmts(s.elseStmts, scope)];
        case "for": {
          const count = normExpr(s.countExpr, scope);
          const loopScope = new Map(scope);
          const id = `l${nextSlot++}`;
          loopScope.set(s.iterName, id);
          return ["for", id, count, normStmts(s.body, loopScope)];
        }
        case "return":
          return ["return", normExpr(s.expr, scope)];
        default:
          return ["nop"];
      }
    });
  }

  const canonicalPres = fn.pres.map((p) => {
    if (p.kind === "writable_const" || p.kind === "readable_const") {
      return [p.kind, resolvePreArgIndex(p.arg, fn), p.bytes];
    }
    if (p.kind === "arg_bounds") {
      return [p.kind, resolvePreArgIndex(p.arg, fn), toU64(p.lo).toString(16), toU64(p.hi).toString(16)];
    }
    if (p.kind === "readable_slice") {
      return [p.kind, resolvePreArgIndex(p.ptrArg, fn), resolvePreArgIndex(p.lenArg, fn), p.maxLen];
    }
    if (p.kind === "writable_table") {
      return [p.kind, resolvePreArgIndex(p.ptrArg, fn), resolvePreArgIndex(p.capArg, fn), p.stride, p.maxCap];
    }
    return [p.kind, p.value];
  });

  const structLayouts = Object.keys(structs)
    .sort()
    .map((k) => [k, structs[k].size, structs[k].layoutHash]);

  return {
    arity: fn.params.length,
    paramTypes: fn.params.map((p) => [p.isBuf ? "buf" : "i64", p.type.typeText]),
    retType: fn.retType,
    pres: canonicalPres,
    structLayouts,
    body: normStmts(fn.body, env),
  };
}

export function computeRawSourceBlake3(source) {
  return blake3Hex(source);
}

export function computeCoreSourceBlake3(source) {
  const parsed = parseNobleCoreStoreWorld(source);
  const canonical = buildAlphaCanonical(parsed);
  return domainBlake3Hex("noble-core-storeworld/v1", canonical);
}

/* =========================================================================
 * 4. StoreWorld `.nssa` Lowering Engine
 * ========================================================================= */

function hasNestedReturn(stmts) {
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (s.kind === "return" && i !== stmts.length - 1) return true;
    if (s.kind === "if") {
      if (containsAnyReturn(s.thenStmts) || containsAnyReturn(s.elseStmts)) return true;
    }
    if (s.kind === "for") {
      if (containsAnyReturn(s.body)) return true;
    }
  }
  return false;
}

function containsAnyReturn(stmts) {
  for (const s of stmts) {
    if (s.kind === "return") return true;
    if (s.kind === "if" && (containsAnyReturn(s.thenStmts) || containsAnyReturn(s.elseStmts))) return true;
    if (s.kind === "for" && containsAnyReturn(s.body)) return true;
  }
  return false;
}

function isBooleanExpr(expr, scope = null) {
  if (expr.kind === "binop") {
    return ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].includes(expr.op);
  }
  if (expr.kind === "unary" && expr.op === "!") return true;
  if (expr.kind === "ident" && scope && scope.has(expr.name)) {
    return Boolean(scope.get(expr.name).isBool);
  }
  return false;
}

export function compileNobleCoreToStoreWorld(source) {
  const parsed = parseNobleCoreStoreWorld(source);
  const { fn, consts, enums, bareEnumVariants, structs, layoutHashes } = parsed;

  // Resolve @pre directives & declared buffer byte extents
  const preDirectives = [];
  const paramExtentBytes = new Map(); // paramIndex -> declared bytes
  for (const p of fn.pres) {
    if (p.kind === "writable_const" || p.kind === "readable_const") {
      const idx = resolvePreArgIndex(p.arg, fn);
      preDirectives.push(`@pre ${p.kind} ${idx} ${p.bytes}`);
      const prev = paramExtentBytes.get(idx) || 0;
      if (p.bytes > prev) paramExtentBytes.set(idx, p.bytes);
    } else if (p.kind === "arg_bounds") {
      const idx = resolvePreArgIndex(p.arg, fn);
      preDirectives.push(`@pre arg_bounds ${idx} ${formatNssaImm(p.lo)} ${formatNssaImm(p.hi)}`);
    } else if (p.kind === "readable_slice") {
      const pIdx = resolvePreArgIndex(p.ptrArg, fn);
      const lIdx = resolvePreArgIndex(p.lenArg, fn);
      preDirectives.push(`@pre readable_slice ${pIdx} ${lIdx} ${p.maxLen}`);
    } else if (p.kind === "writable_table") {
      const pIdx = resolvePreArgIndex(p.ptrArg, fn);
      const cIdx = resolvePreArgIndex(p.capArg, fn);
      preDirectives.push(`@pre writable_table ${pIdx} ${cIdx} ${p.stride} ${p.maxCap}`);
    } else if (p.kind === "has_world_token") {
      preDirectives.push(`@pre has_world_token ${p.value ? "true" : "false"}`);
    }
  }

  // Hoisted constant pool (normalized by 64-bit value -> %cN)
  const constMap = new Map(); // key (hex u64) -> { name, immText }
  const constOrder = [];
  let constCounter = 0;

  function internConst(val) {
    const bv = BigInt(val);
    const key = toU64(bv).toString(16);
    if (constMap.has(key)) {
      return constMap.get(key).name;
    }
    const name = `%c${constCounter++}`;
    const immText = formatNssaImm(bv);
    const entry = { name, immText, value: bv };
    constMap.set(key, entry);
    constOrder.push(entry);
    return name;
  }

  let tempCounter = 0;
  function freshTemp() {
    return `%t${tempCounter++}`;
  }

  let localCounter = 0;
  const paramMap = new Map();
  const rootScope = new Map();
  for (const p of fn.params) {
    const ssaName = `%${p.name}`;
    paramMap.set(p.name, { ...p, ssaName });
    rootScope.set(p.name, { ssaName, isParam: true, isMut: false });
  }

  // Resolve a memory access chain (`%p.field`, `%p[idx].field`, `%p.arr[idx].field`, ...)
  // into `{ baseSsa, width, isBe, staticOffset, dynamicIndex? }`.
  function resolveMemAccess(memNode) {
    const p = paramMap.get(memNode.base);
    if (!p || !p.isBuf) {
      throw new NobleCoreStoreWorldError(
        "E_CORE_SW_LOWER",
        "lowering",
        `Memory access base '${memNode.base}' at line ${memNode.line} is not a 'buf' parameter`,
        { line: memNode.line, base: memNode.base }
      );
    }

    let curType = p.type;
    let staticOffset = 0;
    let dynAccess = null; // { indexExpr, stride, count }

    for (let si = 0; si < memNode.steps.length; si++) {
      const step = memNode.steps[si];
      if (step.kind === "index") {
        let elemType;
        let count;
        if (curType.kind === "array") {
          elemType = curType.elem;
          count = curType.count;
        } else if (curType.kind === "struct") {
          // Direct `%p[idx].field` over a buffer of structs bounded by @pre extent
          elemType = curType;
          const declaredBytes = paramExtentBytes.get(p.index) || 0;
          if (declaredBytes < curType.size) {
            throw new NobleCoreStoreWorldError(
              "E_CORE_SW_LOWER",
              "lowering",
              `Indexed struct parameter '%${p.name}' requires @pre writable_const/readable_const >= ${curType.size} bytes`,
              { line: memNode.line, param: p.name }
            );
          }
          const maxElems = Math.floor((declaredBytes - staticOffset) / curType.size);
          count = isPowerOfTwo(maxElems) ? maxElems : (1 << log2Exact(maxElems));
        } else if (curType.kind === "prim") {
          elemType = curType;
          const declaredBytes = paramExtentBytes.get(p.index) || 0;
          const maxElems = Math.floor((declaredBytes - staticOffset) / curType.size);
          count = isPowerOfTwo(maxElems) ? maxElems : (1 << log2Exact(maxElems));
        } else {
          throw new NobleCoreStoreWorldError(
            "E_CORE_SW_LOWER",
            "lowering",
            `Cannot index into type '${curType.typeText}' at line ${memNode.line}`,
            { line: memNode.line }
          );
        }

        // Compile-time constant index folding!
        if (step.index.kind === "num") {
          const idxVal = Number(step.index.value);
          if (idxVal < 0 || idxVal >= count) {
            throw new NobleCoreStoreWorldError(
              "E_CORE_SW_BOUNDS",
              "lowering",
              `Constant index ${idxVal} out of bounds 0..${count} at line ${memNode.line}`,
              { line: memNode.line }
            );
          }
          staticOffset += idxVal * elemType.size;
        } else {
          if (dynAccess !== null) {
            throw new NobleCoreStoreWorldError(
              "E_CORE_SW_LOWER",
              "lowering",
              `Nested dynamic array indexing is not supported in StoreWorld lowering at line ${memNode.line}`,
              { line: memNode.line }
            );
          }
          dynAccess = { indexExpr: step.index, stride: elemType.size, count };
        }
        curType = elemType;
      } else if (step.kind === "field") {
        if (curType.kind !== "struct") {
          throw new NobleCoreStoreWorldError(
            "E_CORE_SW_LOWER",
            "lowering",
            `Cannot access field '.${step.field}' on non-struct type '${curType.typeText}' at line ${memNode.line}`,
            { line: memNode.line }
          );
        }
        const f = curType.structDef.fieldMap[step.field];
        if (!f) {
          throw new NobleCoreStoreWorldError(
            "E_CORE_SW_LOWER",
            "lowering",
            `Struct '${curType.name}' has no field '${step.field}' at line ${memNode.line}`,
            { line: memNode.line, struct: curType.name, field: step.field }
          );
        }
        staticOffset += f.offset;
        curType = f.type;
      }
    }

    if (curType.kind !== "prim") {
      throw new NobleCoreStoreWorldError(
        "E_CORE_SW_LOWER",
        "lowering",
        `Memory access at line ${memNode.line} must resolve to a primitive field (u8/u16/u32/u64/i64), got '${curType.typeText}'`,
        { line: memNode.line }
      );
    }

    return {
      baseSsa: p.ssaName,
      paramIndex: p.index,
      width: curType.width,
      byteWidth: curType.size,
      isBe: memNode.isBe,
      staticOffset,
      dynAccess,
      line: memNode.line,
    };
  }

  // Hoisted base+const pointers (`%p0 = i64.add %buf, %cK`) for dynamic array field accesses.
  // Eliminates per-access offset additions while remaining 100% `.ptrPlusConst` safe in Lean!
  const ptrBaseMap = new Map(); // `${baseSsa}|${staticOffset}` -> { name, baseSsa, offConst }
  const ptrBaseOrder = [];
  let ptrBaseCounter = 0;

  function internPtrBase(baseSsa, staticOffset) {
    if (staticOffset === 0) return baseSsa;
    const key = `${baseSsa}|${staticOffset}`;
    if (ptrBaseMap.has(key)) return ptrBaseMap.get(key).name;
    const name = `%p${ptrBaseCounter++}`;
    const offConst = internConst(staticOffset);
    const entry = { name, baseSsa, offConst };
    ptrBaseMap.set(key, entry);
    ptrBaseOrder.push(entry);
    return name;
  }

  function emitMemBaseAndIdx(access, scope, offsetCache, out, indent) {
    if (!access.dynAccess) {
      return { baseSlot: access.baseSsa, idxSlot: internConst(access.staticOffset) };
    }
    const { indexExpr, stride, count } = access.dynAccess;
    const idxSlot = lowerExpr(indexExpr, scope, offsetCache, out, indent);

    // Compute masked element byte offset with block-local CSE (keeps StoreWorld .text compact!)
    const cacheKey = `${idxSlot}|${stride}|${count}`;
    let elemOffSlot = offsetCache.get(cacheKey);
    if (!elemOffSlot) {
      if (isPowerOfTwo(stride) && isPowerOfTwo(count)) {
        const sh = log2Exact(stride);
        const mask = (count - 1) * stride;
        if (sh === 0) {
          elemOffSlot = freshTemp();
          out.push(`${indent}${elemOffSlot} = i64.and ${idxSlot}, ${internConst(mask)}`);
        } else {
          const shTmp = freshTemp();
          out.push(`${indent}${shTmp} = i64.shl ${idxSlot}, ${internConst(sh)}`);
          elemOffSlot = freshTemp();
          out.push(`${indent}${elemOffSlot} = i64.and ${shTmp}, ${internConst(mask)}`);
        }
      } else {
        const maxOff = (count - 1) * stride;
        const mask = nextPow2(maxOff + 1) - 1;
        const mulTmp = freshTemp();
        out.push(`${indent}${mulTmp} = i64.mul ${idxSlot}, ${internConst(stride)}`);
        elemOffSlot = freshTemp();
        out.push(`${indent}${elemOffSlot} = i64.and ${mulTmp}, ${internConst(mask)}`);
      }
      offsetCache.set(cacheKey, elemOffSlot);
    }

    const baseSlot = internPtrBase(access.baseSsa, access.staticOffset);
    return { baseSlot, idxSlot: elemOffSlot };
  }

  function invalidateCacheForSlot(offsetCache, ssaName) {
    for (const k of Array.from(offsetCache.keys())) {
      if (k.startsWith(`${ssaName}|`)) {
        offsetCache.delete(k);
      }
    }
  }

  function lowerExpr(expr, scope, offsetCache, out, indent) {
    switch (expr.kind) {
      case "num":
        return internConst(expr.value);

      case "ident": {
        if (scope.has(expr.name)) {
          return scope.get(expr.name).ssaName;
        }
        if (Object.prototype.hasOwnProperty.call(consts, expr.name)) {
          return internConst(consts[expr.name]);
        }
        if (Object.prototype.hasOwnProperty.call(bareEnumVariants, expr.name)) {
          const ev = bareEnumVariants[expr.name];
          if (ev === "AMBIGUOUS") {
            throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "resolver", `Ambiguous enum variant '${expr.name}' at line ${expr.line}`, { line: expr.line });
          }
          return internConst(ev.value);
        }
        throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "resolver", `Unbound identifier '${expr.name}' at line ${expr.line}`, { line: expr.line });
      }

      case "unary": {
        const inner = lowerExpr(expr.expr, scope, offsetCache, out, indent);
        const dst = freshTemp();
        if (expr.op === "-") {
          out.push(`${indent}${dst} = i64.sub ${internConst(0)}, ${inner}`);
          return dst;
        }
        if (expr.op === "~") {
          out.push(`${indent}${dst} = i64.xor ${inner}, ${internConst(-1)}`);
          return dst;
        }
        if (expr.op === "!") {
          out.push(`${indent}${dst} = i64.eq ${inner}, ${internConst(0)}`);
          return dst;
        }
        throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "lowering", `Unsupported unary op '${expr.op}'`);
      }

      case "binop": {
        let lhs = lowerExpr(expr.left, scope, offsetCache, out, indent);
        let rhs = lowerExpr(expr.right, scope, offsetCache, out, indent);
        if (expr.op === "&&" || expr.op === "||") {
          if (!isBooleanExpr(expr.left, scope)) {
            const bL = freshTemp();
            out.push(`${indent}${bL} = i64.ne ${lhs}, ${internConst(0)}`);
            lhs = bL;
          }
          if (!isBooleanExpr(expr.right, scope)) {
            const bR = freshTemp();
            out.push(`${indent}${bR} = i64.ne ${rhs}, ${internConst(0)}`);
            rhs = bR;
          }
          const dst = freshTemp();
          out.push(`${indent}${dst} = i64.${expr.op === "&&" ? "and" : "or"} ${lhs}, ${rhs}`);
          return dst;
        }
        const opMap = {
          "+": "add",
          "-": "sub",
          "*": "mul",
          "&": "and",
          "|": "or",
          "^": "xor",
          "<<": "shl",
          ">>": "shr",
          "==": "eq",
          "!=": "ne",
          "<": "ult",
          "<=": "ule",
          ">": "ugt",
          ">=": "uge",
        };
        const swOp = opMap[expr.op];
        if (!swOp) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "lowering", `Unsupported binary op '${expr.op}'`);
        }
        const dst = freshTemp();
        out.push(`${indent}${dst} = i64.${swOp} ${lhs}, ${rhs}`);
        return dst;
      }

      case "mem": {
        const access = resolveMemAccess(expr);
        const { baseSlot, idxSlot } = emitMemBaseAndIdx(access, scope, offsetCache, out, indent);
        const dst = freshTemp();
        const op = access.isBe ? `buf.load_be.${access.width}` : `buf.load.${access.width}`;
        out.push(`${indent}${dst} = ${op} ${baseSlot}, ${idxSlot}`);
        return dst;
      }

      default:
        throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "lowering", `Unknown expression kind '${expr.kind}'`);
    }
  }

  const useEarlyReturn = hasNestedReturn(fn.body);
  const bodyLines = [];
  let retVarName = null;

  if (useEarlyReturn) {
    bodyLines.push(`  let mut %__ret_val = 0`);
    bodyLines.push(`  let mut %__has_ret = 0`);
  }

  function lowerBlock(stmts, parentScope, parentCache, out, indent, isTopLevel) {
    const scope = new Map(parentScope);
    const cache = new Map(parentCache);

    for (let i = 0; i < stmts.length; i++) {
      const s = stmts[i];

      if (useEarlyReturn && !isTopLevel && i > 0 && containsAnyReturn(stmts.slice(0, i))) {
        // Guard remaining statements in this block when an earlier statement may have returned
        const runCond = freshTemp();
        out.push(`${indent}${runCond} = i64.eq %__has_ret, ${internConst(0)}`);
        out.push(`${indent}if ${runCond} {`);
        lowerBlock(stmts.slice(i), scope, new Map(cache), out, indent + "  ", false);
        out.push(`${indent}}`);
        return;
      }

      if (s.kind === "let") {
        const isBool = isBooleanExpr(s.init, scope);
        if (!s.isMut) {
          // Immutable binding: alias SSA value slot directly (zero redundant copy!)
          const valSlot = lowerExpr(s.init, scope, cache, out, indent);
          scope.set(s.name, { ssaName: valSlot, isParam: false, isMut: false, isBool });
          continue;
        }
        const ssaName = `%v_${s.name}_${localCounter++}`;
        if (s.init.kind === "num") {
          out.push(`${indent}let mut ${ssaName} = ${formatNssaImm(s.init.value)}`);
        } else {
          const valSlot = lowerExpr(s.init, scope, cache, out, indent);
          out.push(`${indent}let mut ${ssaName} = copy ${valSlot}`);
        }
        scope.set(s.name, { ssaName, isParam: false, isMut: true, isBool: false });
        continue;
      }

      if (s.kind === "assign") {
        const entry = scope.get(s.name);
        if (!entry) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "resolver", `Assignment to undeclared variable '${s.name}' at line ${s.line}`, { line: s.line });
        }
        if (entry.isParam) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "lowering", `Cannot reassign parameter '${s.name}' at line ${s.line}`, { line: s.line });
        }
        if (!entry.isMut) {
          throw new NobleCoreStoreWorldError("E_CORE_SW_LOWER", "lowering", `Cannot reassign immutable variable '${s.name}' at line ${s.line}; declare with 'let mut'`, { line: s.line });
        }
        if (s.value.kind === "num") {
          out.push(`${indent}${entry.ssaName} = const ${formatNssaImm(s.value.value)}`);
        } else {
          const valSlot = lowerExpr(s.value, scope, cache, out, indent);
          out.push(`${indent}${entry.ssaName} = copy ${valSlot}`);
        }
        invalidateCacheForSlot(cache, entry.ssaName);
        continue;
      }

      if (s.kind === "store") {
        const access = resolveMemAccess(s.target);
        const { baseSlot, idxSlot } = emitMemBaseAndIdx(access, scope, cache, out, indent);
        const valSlot = lowerExpr(s.value, scope, cache, out, indent);
        const op = access.isBe ? `buf.store_be.${access.width}` : `buf.store.${access.width}`;
        out.push(`${indent}${op} ${baseSlot}, ${idxSlot}, ${valSlot}`);
        continue;
      }

      if (s.kind === "if") {
        const condSlot = lowerExpr(s.cond, scope, cache, out, indent);
        out.push(`${indent}if ${condSlot} {`);
        lowerBlock(s.thenStmts, scope, new Map(cache), out, indent + "  ", false);
        if (s.elseStmts.length > 0) {
          out.push(`${indent}} else {`);
          lowerBlock(s.elseStmts, scope, new Map(cache), out, indent + "  ", false);
        }
        out.push(`${indent}}`);
        continue;
      }

      if (s.kind === "for") {
        const countSlot = lowerExpr(s.countExpr, scope, cache, out, indent);
        const iterSsa = `%v_${s.iterName}_${localCounter++}`;
        const loopScope = new Map(scope);
        loopScope.set(s.iterName, { ssaName: iterSsa, isParam: false, isMut: false });
        out.push(`${indent}for ${iterSsa} in 0..${countSlot} {`);
        lowerBlock(s.body, loopScope, new Map(cache), out, indent + "  ", false);
        out.push(`${indent}}`);
        continue;
      }

      if (s.kind === "return") {
        const valSlot = lowerExpr(s.expr, scope, cache, out, indent);
        if (useEarlyReturn) {
          out.push(`${indent}%__ret_val = copy ${valSlot}`);
          out.push(`${indent}%__has_ret = const 1`);
        } else {
          retVarName = valSlot;
        }
        continue;
      }
    }
  }

  lowerBlock(fn.body, rootScope, new Map(), bodyLines, "  ", true);

  if (!useEarlyReturn && retVarName === null) {
    throw new NobleCoreStoreWorldError(
      "E_CORE_SW_LOWER",
      "lowering",
      `Function '${fn.name}' is missing a terminal 'return <expr>;'`
    );
  }

  // Build final canonical StoreWorld `.nssa` output
  const paramHeader = fn.params
    .map((p) => (p.isBuf ? `buf.u8 %${p.name}` : `%${p.name}: i64`))
    .join(", ");

  const lines = [
    `// Generated deterministically by tools/noble-core/noble-core-storeworld.mjs`,
    `// Source function: ${fn.name} (${Object.keys(structs).length} packed structs, ${Object.keys(enums).length} enums, ${Object.keys(consts).length} consts)`,
    ...preDirectives,
    `fn ${fn.name}(${paramHeader}) -> i64 {`,
    ...constOrder.map((c) => `  ${c.name} = const ${c.immText}`),
    ...ptrBaseOrder.map((p) => `  ${p.name} = i64.add ${p.baseSsa}, ${p.offConst}`),
    ...bodyLines,
    `  ret ${useEarlyReturn ? "%__ret_val" : retVarName}`,
    `}`,
    ``,
  ];

  const nssa = lines.join("\n");
  const coreSourceBlake3 = blake3Hex(source);
  const coreAlphaBlake3 = domainBlake3Hex("noble-core-storeworld/v1", buildAlphaCanonical(parsed));
  const nssaBlake3 = blake3Hex(nssa);

  // Convert BigInt maps to serializable numbers/strings for inspection
  const constSummary = {};
  for (const [k, v] of Object.entries(consts)) {
    constSummary[k] = Number.isSafeInteger(Number(v)) ? Number(v) : v.toString();
  }
  const enumSummary = {};
  for (const [ename, edef] of Object.entries(enums)) {
    const vars = {};
    for (const [vk, vv] of Object.entries(edef.variants)) {
      vars[vk] = Number.isSafeInteger(Number(vv)) ? Number(vv) : vv.toString();
    }
    enumSummary[ename] = { name: ename, variants: vars };
  }
  const structSummary = {};
  for (const [sname, sdef] of Object.entries(structs)) {
    structSummary[sname] = {
      name: sname,
      size: sdef.size,
      stride: sdef.stride,
      packed: sdef.packed,
      layoutHash: sdef.layoutHash,
      fields: sdef.fields.map((f) => ({
        name: f.name,
        type: f.typeText,
        offset: f.offset,
        size: f.size,
      })),
    };
  }

  return {
    nssa,
    fnName: fn.name,
    consts: constSummary,
    enums: enumSummary,
    structs: structSummary,
    layoutHashes,
    preDirectives,
    coreSourceBlake3,
    coreAlphaBlake3,
    nssaBlake3,
    stats: {
      structCount: Object.keys(structs).length,
      enumCount: Object.keys(enums).length,
      constCount: Object.keys(consts).length,
      hoistedConstCount: constOrder.length,
      tempCount: tempCounter,
      localCount: localCounter,
      lineCount: lines.length - 1,
    },
  };
}
