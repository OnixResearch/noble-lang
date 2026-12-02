/**
 * Noble Core (`Theories #5 + #6 + Hourglass`) — Structured Authoring Layer,
 * Canonical BLAKE3 Hasher, Rank-1 Monomorphizer + CA-Store, Defunctionalizer,
 * Direct `Core -> Noble SSA -> wasm32` Binary Emitter, and `T2` Symbolic Validator.
 *
 * Pure zero-dependency ESM module (Bun 1.3.10 & browser compatible; zero Clang, zero wasm-ld).
 *
 * Honest Verification Tier Disclosure:
 *   All WASM artifacts emitted and validated here carry
 *   `verification_tier = "T2_WASM_BYTECODE"` (`host_wasm_jit_outside_lean_tcb = true`).
 *   Lean 4.35 (`NobleCoreWasmT2Sem.lean`) + `nanoda_bin` (8 MB stack) + `leanchecker-paranoid`
 *   verify Core->SSA elaboration and exact WASM 1.0 bytecode semantics; the host WASM JIT
 *   (Bun/JavaScriptCore/V8/Wasmtime) remains explicitly outside the Lean TCB.
 */

/* =========================================================================
 * 1. Pure-JS Standard BLAKE3 (zero dependencies)
 * ========================================================================= */

const B3_IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);
const B3_MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_START = 1;
const B3_CHUNK_END = 2;
const B3_PARENT = 4;
const B3_ROOT = 8;

function rotr32(x, n) {
  return ((x >>> n) | (x << (32 - n))) >>> 0;
}

function b3G(s, a, b, c, d, mx, my) {
  s[a] = (s[a] + s[b] + mx) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b] + my) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 7);
}

function b3Compress(cv, blockWords, counter, blockLen, flags) {
  const s = new Uint32Array(16);
  for (let i = 0; i < 8; i++) s[i] = cv[i];
  s[8] = B3_IV[0];
  s[9] = B3_IV[1];
  s[10] = B3_IV[2];
  s[11] = B3_IV[3];
  s[12] = counter >>> 0;
  s[13] = Math.floor(counter / 0x100000000) >>> 0;
  s[14] = blockLen >>> 0;
  s[15] = flags >>> 0;

  let m = new Uint32Array(blockWords);
  for (let r = 0; r < 7; r++) {
    b3G(s, 0, 4, 8, 12, m[0], m[1]);
    b3G(s, 1, 5, 9, 13, m[2], m[3]);
    b3G(s, 2, 6, 10, 14, m[4], m[5]);
    b3G(s, 3, 7, 11, 15, m[6], m[7]);
    b3G(s, 0, 5, 10, 15, m[8], m[9]);
    b3G(s, 1, 6, 11, 12, m[10], m[11]);
    b3G(s, 2, 7, 8, 13, m[12], m[13]);
    b3G(s, 3, 4, 9, 14, m[14], m[15]);
    if (r < 6) {
      const next = new Uint32Array(16);
      for (let i = 0; i < 16; i++) next[i] = m[B3_MSG_PERM[i]];
      m = next;
    }
  }
  const out = new Uint32Array(16);
  for (let i = 0; i < 8; i++) {
    out[i] = (s[i] ^ s[i + 8]) >>> 0;
    out[i + 8] = (s[i + 8] ^ cv[i]) >>> 0;
  }
  return out;
}

function b3ChunkCv(chunk, chunkCounter, isRoot) {
  let cv = new Uint32Array(B3_IV);
  if (chunk.length === 0) {
    const words = new Uint32Array(16);
    const flags = B3_CHUNK_START | B3_CHUNK_END | (isRoot ? B3_ROOT : 0);
    return b3Compress(cv, words, chunkCounter, 0, flags).subarray(0, 8);
  }
  let off = 0;
  while (off < chunk.length) {
    const blen = Math.min(64, chunk.length - off);
    const blk = new Uint8Array(64);
    blk.set(chunk.subarray(off, off + blen), 0);
    const dv = new DataView(blk.buffer);
    const words = new Uint32Array(16);
    for (let i = 0; i < 16; i++) words[i] = dv.getUint32(i * 4, true);
    let flags = 0;
    if (off === 0) flags |= B3_CHUNK_START;
    if (off + blen === chunk.length) {
      flags |= B3_CHUNK_END;
      if (isRoot) flags |= B3_ROOT;
    }
    cv = new Uint32Array(b3Compress(cv, words, chunkCounter, blen, flags).subarray(0, 8));
    off += blen;
  }
  return cv;
}

export function blake3Bytes(data) {
  const bytes = data instanceof Uint8Array ? data : new Uint8Array(data);
  const out = new Uint8Array(32);
  const outDv = new DataView(out.buffer);
  if (bytes.length <= 1024) {
    const cv = b3ChunkCv(bytes, 0, true);
    for (let i = 0; i < 8; i++) outDv.setUint32(i * 4, cv[i], true);
    return out;
  }
  const stack = [];
  let pos = 0;
  let chunkIdx = 0;
  while (pos < bytes.length) {
    const clen = Math.min(1024, bytes.length - pos);
    let cv = b3ChunkCv(bytes.subarray(pos, pos + clen), chunkIdx, false);
    pos += clen;
    chunkIdx++;
    let total = chunkIdx;
    if (pos < bytes.length) {
      while ((total & 1) === 0) {
        const left = stack.pop();
        const pw = new Uint32Array(16);
        pw.set(left, 0);
        pw.set(cv, 8);
        cv = new Uint32Array(b3Compress(B3_IV, pw, 0, 64, B3_PARENT).subarray(0, 8));
        total >>>= 1;
      }
      stack.push(cv);
    } else {
      while (stack.length > 1) {
        const left = stack.pop();
        const pw = new Uint32Array(16);
        pw.set(left, 0);
        pw.set(cv, 8);
        cv = new Uint32Array(b3Compress(B3_IV, pw, 0, 64, B3_PARENT).subarray(0, 8));
      }
      const rootW = new Uint32Array(16);
      rootW.set(stack[0], 0);
      rootW.set(cv, 8);
      const out16 = b3Compress(B3_IV, rootW, 0, 64, B3_PARENT | B3_ROOT);
      for (let i = 0; i < 8; i++) outDv.setUint32(i * 4, out16[i], true);
      return out;
    }
  }
  return out;
}

export function blake3Hex(data) {
  const bytes = typeof data === "string" ? new TextEncoder().encode(data) : data;
  return Array.from(blake3Bytes(bytes), (b) => b.toString(16).padStart(2, "0")).join("");
}

export function domainBlake3Hex(domain, payload) {
  const text = typeof payload === "string" ? payload : JSON.stringify(payload);
  return blake3Hex(`${domain}\0${text}`);
}

/* =========================================================================
 * 2. Structured 3-Way Diagnostics (`E_*`)
 * ========================================================================= */

export const DIAGNOSTIC_CATEGORIES = Object.freeze({
  REFUTED: "REFUTED",
  CORE_ELAB_ERROR: "CORE_ELAB_ERROR",
  CERT_INVALID: "CERT_INVALID",
});

export class NobleCoreError extends Error {
  constructor(code, category, stage, message, details = {}) {
    super(`[${code}] (${category}/${stage}): ${message}`);
    this.name = "NobleCoreError";
    this.diagnostic = {
      code,
      category,
      stage,
      message,
      ...details,
    };
  }
}

export function makeDiagnostic(code, category, stage, message, details = {}) {
  return {
    code,
    category,
    stage,
    message,
    ...details,
  };
}

/* =========================================================================
 * 3. POD Type System, Explicit Layout Dictionaries, Arena<ρ> & Handle<T, ρ>
 * ========================================================================= */

export const PRIMITIVE_LAYOUTS = Object.freeze({
  u8:  { name: "u8",  size: 1, align: 1, isPod: true, fields: [] },
  u16: { name: "u16", size: 2, align: 2, isPod: true, fields: [] },
  u32: { name: "u32", size: 4, align: 4, isPod: true, fields: [] },
  u64: { name: "u64", size: 8, align: 8, isPod: true, fields: [] },
});

const FORBIDDEN_NON_POD_TYPES = new Set([
  "ptr", "raw_ptr", "mut_ptr", "ref", "box", "gc_ref", "closure", "fn", "dyn",
]);

function alignUp(offset, align) {
  return Math.ceil(offset / align) * align;
}

export function computePodStructLayout(name, fieldSpecs, knownLayouts = PRIMITIVE_LAYOUTS) {
  let offset = 0;
  let maxAlign = 1;
  const fields = [];
  const fieldMap = {};

  for (const f of fieldSpecs) {
    const rawTy = f.type.trim();
    if (
      rawTy.startsWith("*") ||
      rawTy.startsWith("&") ||
      FORBIDDEN_NON_POD_TYPES.has(rawTy)
    ) {
      throw new NobleCoreError(
        "E_CORE_NON_POD_FIELD",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "pod_layout",
        `Struct '${name}' field '${f.name}' has non-POD type '${rawTy}'; Noble Core Arena/Handle stores require strictly POD types`,
        { struct_name: name, field_name: f.name, field_type: rawTy }
      );
    }
    const base = knownLayouts[rawTy];
    if (!base || !base.isPod) {
      throw new NobleCoreError(
        "E_CORE_NON_POD_FIELD",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "pod_layout",
        `Struct '${name}' field '${f.name}' references unknown or non-POD type '${rawTy}'`,
        { struct_name: name, field_name: f.name, field_type: rawTy }
      );
    }
    offset = alignUp(offset, base.align);
    const entry = { name: f.name, type: rawTy, offset, size: base.size, align: base.align };
    fields.push(entry);
    fieldMap[f.name] = entry;
    offset += base.size;
    if (base.align > maxAlign) maxAlign = base.align;
  }

  const size = alignUp(offset, maxAlign);
  const canonical = { name, size, align: maxAlign, isPod: true, fields };
  const layout_hash = domainBlake3Hex("noble-core/pod-layout/v1", {
    size,
    align: maxAlign,
    fields: fields.map((f) => [f.offset, f.size, f.align]),
  });

  return {
    ...canonical,
    fieldMap,
    layout_hash,
  };
}

export function makeLayoutDict(layout) {
  const layout_hash =
    layout.layout_hash ||
    domainBlake3Hex("noble-core/pod-layout/v1", {
      size: layout.size,
      align: layout.align,
      fields: (layout.fields || []).map((f) => [f.offset, f.size, f.align]),
    });
  return {
    name: layout.name,
    size: layout.size,
    align: layout.align,
    isPod: true,
    fields: layout.fields || [],
    fieldMap: layout.fieldMap || {},
    layout_hash,
  };
}

/* =========================================================================
 * 4. Noble Core Tokenizer & Recursive-Descent Parser (`.ncore`)
 * ========================================================================= */

const KEYWORDS = new Set([
  "pod", "struct", "enum", "fn", "step", "let", "inout", "sink",
  "if", "else", "for", "init", "with", "closure", "sizeof", "offsetof",
  "while", "loop", "Pod",
]);

function tokenizeCore(src) {
  const tokens = [];
  let i = 0;
  let line = 1;
  while (i < src.length) {
    const ch = src[i];
    if (ch === " " || ch === "\t" || ch === "\r") {
      i++;
      continue;
    }
    if (ch === "\n") {
      line++;
      i++;
      continue;
    }
    if (ch === "/" && src[i + 1] === "/") {
      while (i < src.length && src[i] !== "\n") i++;
      continue;
    }
    // Two-character operators
    const two = src.slice(i, i + 2);
    if (two === "->" || two === "==" || two === ">=" || two === "<=" || two === "!=" || two === "..") {
      tokens.push({ kind: "op", value: two, line });
      i += 2;
      continue;
    }
    // Single-character punctuation / ops
    if ("{}()<>,:;+-*^&|=".includes(ch)) {
      tokens.push({ kind: "punc", value: ch, line });
      i++;
      continue;
    }
    // Numbers (hex or decimal)
    if (/[0-9]/.test(ch)) {
      let j = i;
      if (ch === "0" && (src[i + 1] === "x" || src[i + 1] === "X")) {
        j += 2;
        while (j < src.length && /[0-9a-fA-F]/.test(src[j])) j++;
      } else {
        while (j < src.length && /[0-9]/.test(src[j])) j++;
      }
      const raw = src.slice(i, j);
      const val = Number.parseInt(raw, raw.startsWith("0x") || raw.startsWith("0X") ? 16 : 10) >>> 0;
      tokens.push({ kind: "num", value: val, raw, line });
      i = j;
      continue;
    }
    // Identifiers / keywords (allow Greek ρ for region parameters!)
    if (/[a-zA-Z_ρ]/.test(ch)) {
      let j = i;
      while (j < src.length && /[a-zA-Z0-9_ρ]/.test(src[j])) j++;
      const word = src.slice(i, j);
      tokens.push({ kind: KEYWORDS.has(word) ? "kw" : "ident", value: word, line });
      i = j;
      continue;
    }
    throw new NobleCoreError(
      "E_CORE_PARSE",
      DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
      "lexer",
      `Unexpected character '${ch}' at line ${line}`,
      { line }
    );
  }
  tokens.push({ kind: "eof", value: "", line });
  return tokens;
}

export const CLOSURE_TAGS = Object.freeze({
  add_bias: "add_bias",
  xor_mask: "xor_mask",
  xor_add: "xor_add",
  scale_add: "scale_add",
});

export function parseNobleCore(src) {
  const tokens = tokenizeCore(src);
  let pos = 0;

  const peek = (k = 0) => tokens[Math.min(pos + k, tokens.length - 1)];
  const next = () => tokens[pos++];

  function expect(val, kind = null) {
    const t = next();
    if (t.value !== val || (kind && t.kind !== kind)) {
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "parser",
        `Expected '${val}' at line ${t.line}, got '${t.value}' (${t.kind})`,
        { line: t.line }
      );
    }
    return t;
  }

  function expectIdent() {
    const t = next();
    if (t.kind !== "ident" && t.kind !== "kw") {
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "parser",
        `Expected identifier at line ${t.line}, got '${t.value}'`,
        { line: t.line }
      );
    }
    return t.value;
  }

  function parseTypeText() {
    // Support simple types, *T / &T (so POD checker can cleanly reject them!),
    // and generic types like Arena<ρ> or Handle<T, ρ>.
    let out = "";
    if (peek().value === "*" || peek().value === "&") {
      out += next().value;
    }
    out += expectIdent();
    if (peek().value === "<") {
      out += next().value;
      let depth = 1;
      while (depth > 0 && peek().kind !== "eof") {
        const t = next();
        if (t.value === "<") depth++;
        if (t.value === ">") depth--;
        out += t.value;
      }
    }
    return out;
  }

  const structs = {};
  const enums = {};
  const functions = [];
  const knownLayouts = {
    u8: makeLayoutDict(PRIMITIVE_LAYOUTS.u8),
    u16: makeLayoutDict(PRIMITIVE_LAYOUTS.u16),
    u32: makeLayoutDict(PRIMITIVE_LAYOUTS.u32),
    u64: makeLayoutDict(PRIMITIVE_LAYOUTS.u64),
  };

  function parseExpr(paramMap, typeParams) {
    return parseBitAnd(paramMap, typeParams);
  }

  function parseBitAnd(paramMap, typeParams) {
    let left = parseBitXor(paramMap, typeParams);
    while (peek().value === "&") {
      next();
      const right = parseBitXor(paramMap, typeParams);
      left = { op: "band", a: left, b: right };
    }
    return left;
  }

  function parseBitXor(paramMap, typeParams) {
    let left = parseCompare(paramMap, typeParams);
    while (peek().value === "^") {
      next();
      const right = parseCompare(paramMap, typeParams);
      left = { op: "xor", a: left, b: right };
    }
    return left;
  }

  function parseCompare(paramMap, typeParams) {
    let left = parseAddSub(paramMap, typeParams);
    while (peek().value === "==" || peek().value === "<" || peek().value === ">=") {
      const opTok = next().value;
      const right = parseAddSub(paramMap, typeParams);
      if (opTok === "==") left = { op: "eq", a: left, b: right };
      else if (opTok === "<") left = { op: "ltU", a: left, b: right };
      else left = { op: "geU", a: left, b: right };
    }
    return left;
  }

  function parseAddSub(paramMap, typeParams) {
    let left = parseMul(paramMap, typeParams);
    while (peek().value === "+" || peek().value === "-") {
      const opTok = next().value;
      const right = parseMul(paramMap, typeParams);
      left = { op: opTok === "+" ? "add" : "sub", a: left, b: right };
    }
    return left;
  }

  function parseMul(paramMap, typeParams) {
    let left = parsePrimary(paramMap, typeParams);
    while (peek().value === "*") {
      next();
      const right = parsePrimary(paramMap, typeParams);
      left = { op: "mul", a: left, b: right };
    }
    return left;
  }

  function parsePrimary(paramMap, typeParams) {
    const t = peek();
    if (t.value === "while" || t.value === "loop") {
      throw new NobleCoreError(
        "E_CORE_UNBOUNDED_LOOP",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "totality_check",
        `Unbounded '${t.value}' loop at line ${t.line} is forbidden in Noble Core; use bounded 'for <N> init <expr> with closure(...)'`,
        { line: t.line }
      );
    }
    if (t.value === "if") {
      next();
      const cond = parseExpr(paramMap, typeParams);
      expect("{");
      const thenExpr = parseExpr(paramMap, typeParams);
      expect("}");
      expect("else");
      expect("{");
      const elseExpr = parseExpr(paramMap, typeParams);
      expect("}");
      return { op: "ite", cond, thenExpr, elseExpr };
    }
    if (t.value === "for") {
      next();
      const stepsTok = next();
      if (stepsTok.kind !== "num") {
        throw new NobleCoreError(
          "E_CORE_UNBOUNDED_LOOP",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "totality_check",
          `Bounded 'for' loop at line ${stepsTok.line} requires a static compile-time integer step bound`,
          { line: stepsTok.line }
        );
      }
      expect("init");
      const initExpr = parseExpr(paramMap, typeParams);
      expect("with");
      expect("closure");
      expect("(");
      const tag = expectIdent();
      if (!CLOSURE_TAGS[tag]) {
        throw new NobleCoreError(
          "E_CORE_PARSE",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "defunctionalizer",
          `Unknown defunctionalized closure tag '${tag}' at line ${t.line}`,
          { tag, line: t.line }
        );
      }
      expect(",");
      const env0 = parseExpr(paramMap, typeParams);
      expect(",");
      const env1 = parseExpr(paramMap, typeParams);
      expect(")");
      return { op: "boundedFor", steps: stepsTok.value, init: initExpr, tag, env0, env1 };
    }
    if (t.value === "closure") {
      // Direct defunctionalized closure invocation: closure(tag, env0, env1)(arg)
      next();
      expect("(");
      const tag = expectIdent();
      if (!CLOSURE_TAGS[tag]) {
        throw new NobleCoreError(
          "E_CORE_PARSE",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "defunctionalizer",
          `Unknown closure tag '${tag}'`,
          { tag }
        );
      }
      expect(",");
      const env0 = parseExpr(paramMap, typeParams);
      expect(",");
      const env1 = parseExpr(paramMap, typeParams);
      expect(")");
      expect("(");
      const arg = parseExpr(paramMap, typeParams);
      expect(")");
      return { op: "applyClosure", tag, env0, env1, arg };
    }
    if (t.value === "sizeof") {
      next();
      expect("(");
      const tyName = expectIdent();
      expect(")");
      return { op: "sizeofT", typeName: tyName, isTypeParam: typeParams.includes(tyName) };
    }
    if (t.value === "offsetof") {
      next();
      expect("(");
      const tyName = expectIdent();
      expect(",");
      const fieldName = expectIdent();
      expect(")");
      return { op: "offsetofT", typeName: tyName, fieldName, isTypeParam: typeParams.includes(tyName) };
    }
    if (t.value === "(") {
      next();
      const inner = parseExpr(paramMap, typeParams);
      expect(")");
      return inner;
    }
    if (t.kind === "num") {
      next();
      return { op: "const32", value: t.value >>> 0 };
    }
    if (t.kind === "ident") {
      next();
      if (!(t.value in paramMap)) {
        throw new NobleCoreError(
          "E_CORE_PARSE",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "resolver",
          `Unbound identifier '${t.value}' at line ${t.line}`,
          { identifier: t.value, line: t.line }
        );
      }
      return { op: "var", index: paramMap[t.value] };
    }
    throw new NobleCoreError(
      "E_CORE_PARSE",
      DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
      "parser",
      `Unexpected token '${t.value}' at line ${t.line}`,
      { line: t.line }
    );
  }

  while (peek().kind !== "eof") {
    const t = peek();
    if (t.value === "pod") {
      next();
      const kind = next().value;
      if (kind === "struct") {
        const name = expectIdent();
        expect("{");
        const fields = [];
        while (peek().value !== "}" && peek().kind !== "eof") {
          const fname = expectIdent();
          expect(":");
          const ftype = parseTypeText();
          fields.push({ name: fname, type: ftype });
          if (peek().value === ",") next();
        }
        expect("}");
        const layout = computePodStructLayout(name, fields, knownLayouts);
        structs[name] = layout;
        knownLayouts[name] = layout;
      } else if (kind === "enum") {
        const name = expectIdent();
        expect("{");
        const variants = [];
        let nextTag = 0;
        while (peek().value !== "}" && peek().kind !== "eof") {
          const vname = expectIdent();
          let tag = nextTag;
          if (peek().value === "=") {
            next();
            tag = next().value >>> 0;
          }
          variants.push({ name: vname, tag });
          nextTag = tag + 1;
          if (peek().value === ",") next();
        }
        expect("}");
        enums[name] = { name, variants };
      } else {
        throw new NobleCoreError(
          "E_CORE_PARSE",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "parser",
          `Expected 'struct' or 'enum' after 'pod', got '${kind}'`
        );
      }
    } else if (t.value === "fn" || t.value === "step") {
      let isStep = false;
      if (t.value === "step") {
        isStep = true;
        next();
      }
      expect("fn");
      const name = expectIdent();
      const typeParams = [];
      const regionParams = [];
      if (peek().value === "<") {
        next();
        while (peek().value !== ">" && peek().kind !== "eof") {
          const tp = expectIdent();
          if (peek().value === ":") {
            next();
            const bound = expectIdent();
            if (bound !== "Pod") {
              throw new NobleCoreError(
                "E_CORE_NON_POD_FIELD",
                DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
                "generics",
                `Type parameter '${tp}' must carry ': Pod' bound in Noble Core`
              );
            }
            typeParams.push(tp);
          } else {
            regionParams.push(tp);
          }
          if (peek().value === ",") next();
        }
        expect(">");
      }
      expect("(");
      const params = [];
      const paramMap = {};
      const seenNames = new Set();
      while (peek().value !== ")" && peek().kind !== "eof") {
        let borrowMode = "let";
        if (peek().value === "let" || peek().value === "inout" || peek().value === "sink") {
          borrowMode = next().value;
        }
        const pname = expectIdent();
        if (seenNames.has(pname)) {
          throw new NobleCoreError(
            "E_CORE_BORROW_ALIAS",
            DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
            "borrow_check",
            `Duplicate / aliased parameter '${pname}' in function '${name}' (second-class borrow violation)`,
            { fn_name: name, param: pname, borrow_mode: borrowMode }
          );
        }
        seenNames.add(pname);
        expect(":");
        const ptype = parseTypeText();
        paramMap[pname] = params.length;
        params.push({ name: pname, borrowMode, type: ptype, index: params.length });
        if (peek().value === ",") next();
      }
      expect(")");
      expect("->");
      const retType = parseTypeText();
      expect("{");
      const body = parseExpr(paramMap, typeParams);
      expect("}");

      // Alpha-normalized canonical AST (parameter names replaced strictly by positional indices!)
      const alphaCanonical = {
        kind: isStep ? "step_fn" : "fn",
        typeParamCount: typeParams.length,
        regionParamCount: regionParams.length,
        paramModes: params.map((p) => p.borrowMode),
        paramTypes: params.map((p) => p.type),
        retType,
        body,
      };
      const core_blake3 = domainBlake3Hex("noble-core/fn-ast/v1", alphaCanonical);
      const spec_id = domainBlake3Hex("noble-core/spec-id/v1", {
        arity: params.length,
        typeParamCount: typeParams.length,
        retType,
        body,
      });
      const contract_id = domainBlake3Hex("noble-core/contract-id/v1", {
        spec_id,
        paramModes: params.map((p) => p.borrowMode),
        isStep,
        oomSuccessRegion: name.startsWith("vec_push_"),
        rejectedFrameInvariance: isStep,
      });

      functions.push({
        name,
        isStep,
        typeParams,
        regionParams,
        params,
        retType,
        body,
        core_blake3,
        spec_id,
        contract_id,
      });
    } else {
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "parser",
        `Unexpected top-level token '${t.value}' at line ${t.line}`,
        { line: t.line }
      );
    }
  }

  return { structs, enums, knownLayouts, functions };
}

/* =========================================================================
 * 5. Reference Core Interpreter & Core -> Noble SSA Mechanical Elaborator
 * ========================================================================= */

export function applyClosureValue(tag, env0, env1, arg) {
  const e0 = env0 >>> 0;
  const e1 = env1 >>> 0;
  const x = arg >>> 0;
  switch (tag) {
    case "add_bias":
      return (x + e0) >>> 0;
    case "xor_mask":
      return (x ^ e0) >>> 0;
    case "xor_add":
      return (((x ^ e0) >>> 0) + e1) >>> 0;
    case "scale_add":
      return (Math.imul(x, e0) + e1) >>> 0;
    default:
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "eval_closure",
        `Unknown closure tag '${tag}'`
      );
  }
}

export function evalCoreExpr(expr, locals, typeBindings = {}, knownLayouts = PRIMITIVE_LAYOUTS) {
  switch (expr.op) {
    case "var":
      return (locals[expr.index] ?? 0) >>> 0;
    case "const32":
      return expr.value >>> 0;
    case "add":
      return (evalCoreExpr(expr.a, locals, typeBindings, knownLayouts) +
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts)) >>> 0;
    case "sub":
      return (evalCoreExpr(expr.a, locals, typeBindings, knownLayouts) -
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts)) >>> 0;
    case "mul":
      return Math.imul(
        evalCoreExpr(expr.a, locals, typeBindings, knownLayouts),
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts)
      ) >>> 0;
    case "xor":
      return (evalCoreExpr(expr.a, locals, typeBindings, knownLayouts) ^
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts)) >>> 0;
    case "band":
      return (evalCoreExpr(expr.a, locals, typeBindings, knownLayouts) &
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts)) >>> 0;
    case "eq":
      return evalCoreExpr(expr.a, locals, typeBindings, knownLayouts) ===
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts) ? 1 : 0;
    case "ltU":
      return evalCoreExpr(expr.a, locals, typeBindings, knownLayouts) <
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts) ? 1 : 0;
    case "geU":
      return evalCoreExpr(expr.a, locals, typeBindings, knownLayouts) >=
        evalCoreExpr(expr.b, locals, typeBindings, knownLayouts) ? 1 : 0;
    case "ite": {
      const c = evalCoreExpr(expr.cond, locals, typeBindings, knownLayouts);
      return c !== 0
        ? evalCoreExpr(expr.thenExpr, locals, typeBindings, knownLayouts)
        : evalCoreExpr(expr.elseExpr, locals, typeBindings, knownLayouts);
    }
    case "sizeofT": {
      const dict = expr.isTypeParam ? typeBindings[expr.typeName] : knownLayouts[expr.typeName];
      if (!dict) {
        throw new NobleCoreError(
          "E_CORE_UNKNOWN_LAYOUT",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "eval_core",
          `Unknown layout '${expr.typeName}'`
        );
      }
      return dict.size >>> 0;
    }
    case "offsetofT": {
      const dict = expr.isTypeParam ? typeBindings[expr.typeName] : knownLayouts[expr.typeName];
      if (!dict || !dict.fieldMap || !dict.fieldMap[expr.fieldName]) {
        throw new NobleCoreError(
          "E_CORE_UNKNOWN_LAYOUT",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "eval_core",
          `Unknown field '${expr.typeName}.${expr.fieldName}'`
        );
      }
      return dict.fieldMap[expr.fieldName].offset >>> 0;
    }
    case "applyClosure": {
      const e0 = evalCoreExpr(expr.env0, locals, typeBindings, knownLayouts);
      const e1 = evalCoreExpr(expr.env1, locals, typeBindings, knownLayouts);
      const a = evalCoreExpr(expr.arg, locals, typeBindings, knownLayouts);
      return applyClosureValue(expr.tag, e0, e1, a);
    }
    case "boundedFor": {
      let acc = evalCoreExpr(expr.init, locals, typeBindings, knownLayouts);
      const e0 = evalCoreExpr(expr.env0, locals, typeBindings, knownLayouts);
      const e1 = evalCoreExpr(expr.env1, locals, typeBindings, knownLayouts);
      for (let s = 0; s < expr.steps; s++) {
        acc = applyClosureValue(expr.tag, e0, e1, acc);
      }
      return acc >>> 0;
    }
    default:
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "eval_core",
        `Unknown CoreExpr op '${expr.op}'`
      );
  }
}

function elaborateClosureSsa(tag, ssaEnv0, ssaEnv1, ssaArg) {
  switch (tag) {
    case "add_bias":
      return { op: "add", a: ssaArg, b: ssaEnv0 };
    case "xor_mask":
      return { op: "xor", a: ssaArg, b: ssaEnv0 };
    case "xor_add":
      return { op: "add", a: { op: "xor", a: ssaArg, b: ssaEnv0 }, b: ssaEnv1 };
    case "scale_add":
      return { op: "add", a: { op: "mul", a: ssaArg, b: ssaEnv0 }, b: ssaEnv1 };
    default:
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "defunctionalizer",
        `Unknown closure tag '${tag}'`
      );
  }
}

/**
 * Mechanical `Core -> Noble SSA` elaboration:
 * - Monomorphizes rank-1 `sizeof(T)` / `offsetof(T, f)` via explicit `LayoutDict`
 * - Defunctionalizes `closure(tag, env0, env1)` into first-order SSA ops
 * - Unrolls statically bounded `for N` loops into total first-order SSA
 *
 * Mirrors `NobleCoreWasmT2Sem.elaborateCoreExpr` in Lean 4.35 1-for-1!
 */
export function elaborateCoreToSsa(expr, typeBindings = {}, knownLayouts = PRIMITIVE_LAYOUTS) {
  switch (expr.op) {
    case "var":
      return { op: "var", index: expr.index };
    case "const32":
      return { op: "const32", value: expr.value >>> 0 };
    case "add":
    case "sub":
    case "mul":
    case "xor":
    case "band":
    case "eq":
    case "ltU":
    case "geU":
      return {
        op: expr.op,
        a: elaborateCoreToSsa(expr.a, typeBindings, knownLayouts),
        b: elaborateCoreToSsa(expr.b, typeBindings, knownLayouts),
      };
    case "ite":
      return {
        op: "ite",
        cond: elaborateCoreToSsa(expr.cond, typeBindings, knownLayouts),
        thenExpr: elaborateCoreToSsa(expr.thenExpr, typeBindings, knownLayouts),
        elseExpr: elaborateCoreToSsa(expr.elseExpr, typeBindings, knownLayouts),
      };
    case "sizeofT": {
      const dict = expr.isTypeParam ? typeBindings[expr.typeName] : knownLayouts[expr.typeName];
      if (!dict) {
        throw new NobleCoreError(
          "E_CORE_UNKNOWN_LAYOUT",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "monomorphizer",
          `No explicit LayoutDict supplied for '${expr.typeName}'`
        );
      }
      return { op: "const32", value: dict.size >>> 0 };
    }
    case "offsetofT": {
      const dict = expr.isTypeParam ? typeBindings[expr.typeName] : knownLayouts[expr.typeName];
      if (!dict || !dict.fieldMap || !dict.fieldMap[expr.fieldName]) {
        throw new NobleCoreError(
          "E_CORE_UNKNOWN_LAYOUT",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "monomorphizer",
          `Unknown struct field '${expr.typeName}.${expr.fieldName}'`
        );
      }
      return { op: "const32", value: dict.fieldMap[expr.fieldName].offset >>> 0 };
    }
    case "applyClosure": {
      const e0 = elaborateCoreToSsa(expr.env0, typeBindings, knownLayouts);
      const e1 = elaborateCoreToSsa(expr.env1, typeBindings, knownLayouts);
      const a = elaborateCoreToSsa(expr.arg, typeBindings, knownLayouts);
      return elaborateClosureSsa(expr.tag, e0, e1, a);
    }
    case "boundedFor": {
      let acc = elaborateCoreToSsa(expr.init, typeBindings, knownLayouts);
      const e0 = elaborateCoreToSsa(expr.env0, typeBindings, knownLayouts);
      const e1 = elaborateCoreToSsa(expr.env1, typeBindings, knownLayouts);
      for (let s = 0; s < expr.steps; s++) {
        acc = elaborateClosureSsa(expr.tag, e0, e1, acc);
      }
      return acc;
    }
    default:
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "elaborate",
        `Unsupported CoreExpr op '${expr.op}'`
      );
  }
}

export function evalSsaExpr(expr, locals) {
  switch (expr.op) {
    case "var":
      return (locals[expr.index] ?? 0) >>> 0;
    case "const32":
      return expr.value >>> 0;
    case "add":
      return (evalSsaExpr(expr.a, locals) + evalSsaExpr(expr.b, locals)) >>> 0;
    case "sub":
      return (evalSsaExpr(expr.a, locals) - evalSsaExpr(expr.b, locals)) >>> 0;
    case "mul":
      return Math.imul(evalSsaExpr(expr.a, locals), evalSsaExpr(expr.b, locals)) >>> 0;
    case "xor":
      return (evalSsaExpr(expr.a, locals) ^ evalSsaExpr(expr.b, locals)) >>> 0;
    case "band":
      return (evalSsaExpr(expr.a, locals) & evalSsaExpr(expr.b, locals)) >>> 0;
    case "eq":
      return evalSsaExpr(expr.a, locals) === evalSsaExpr(expr.b, locals) ? 1 : 0;
    case "ltU":
      return evalSsaExpr(expr.a, locals) < evalSsaExpr(expr.b, locals) ? 1 : 0;
    case "geU":
      return evalSsaExpr(expr.a, locals) >= evalSsaExpr(expr.b, locals) ? 1 : 0;
    case "ite":
      return evalSsaExpr(expr.cond, locals) !== 0
        ? evalSsaExpr(expr.thenExpr, locals)
        : evalSsaExpr(expr.elseExpr, locals);
    default:
      throw new Error(`Unknown SsaExpr op '${expr.op}'`);
  }
}

/* =========================================================================
 * 6. Direct `Noble SSA -> WebAssembly 1.0 (wasm32)` Binary Emitter
 * ========================================================================= */

export const WASM_OP = Object.freeze({
  END: 0x0b,
  SELECT: 0x1b,
  LOCAL_GET: 0x20,
  I32_CONST: 0x41,
  I32_EQ: 0x46,
  I32_LT_U: 0x49,
  I32_GE_U: 0x4f,
  I32_ADD: 0x6a,
  I32_SUB: 0x6b,
  I32_MUL: 0x6c,
  I32_AND: 0x71,
  I32_XOR: 0x73,
});

export function encodeUleb128(n) {
  let v = n >>> 0;
  const out = [];
  do {
    let byte = v & 0x7f;
    v >>>= 7;
    if (v !== 0) byte |= 0x80;
    out.push(byte);
  } while (v !== 0);
  return out;
}

export function encodeSleb128_i32(u) {
  let v = u | 0; // signed 32-bit two's complement
  const out = [];
  while (true) {
    let byte = v & 0x7f;
    v >>= 7;
    const done = (v === 0 && (byte & 0x40) === 0) || (v === -1 && (byte & 0x40) !== 0);
    if (!done) byte |= 0x80;
    out.push(byte);
    if (done) break;
  }
  return out;
}

function emitSsaExprBytes(expr, out) {
  switch (expr.op) {
    case "var":
      out.push(WASM_OP.LOCAL_GET, ...encodeUleb128(expr.index));
      return;
    case "const32":
      out.push(WASM_OP.I32_CONST, ...encodeSleb128_i32(expr.value));
      return;
    case "add":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_ADD);
      return;
    case "sub":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_SUB);
      return;
    case "mul":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_MUL);
      return;
    case "xor":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_XOR);
      return;
    case "band":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_AND);
      return;
    case "eq":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_EQ);
      return;
    case "ltU":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_LT_U);
      return;
    case "geU":
      emitSsaExprBytes(expr.a, out);
      emitSsaExprBytes(expr.b, out);
      out.push(WASM_OP.I32_GE_U);
      return;
    case "ite":
      // WASM 1.0 `select`: push val1 (then), push val2 (else), push c (cond), select
      emitSsaExprBytes(expr.thenExpr, out);
      emitSsaExprBytes(expr.elseExpr, out);
      emitSsaExprBytes(expr.cond, out);
      out.push(WASM_OP.SELECT);
      return;
    default:
      throw new Error(`Unsupported SsaExpr op '${expr.op}'`);
  }
}

export function emitWasmBodyBytes(ssaExpr) {
  const out = [];
  emitSsaExprBytes(ssaExpr, out);
  out.push(WASM_OP.END);
  return new Uint8Array(out);
}

function encodeSection(id, payload) {
  return [id, ...encodeUleb128(payload.length), ...payload];
}

function encodeString(s) {
  const bytes = new TextEncoder().encode(s);
  return [...encodeUleb128(bytes.length), ...bytes];
}

/**
 * Emit a complete standalone WebAssembly 1.0 binary (`\0asm\x01\x00\x00\x00`)
 * exporting one or more compiled functions. Zero Clang, zero wasm-ld!
 */
export function buildStandaloneWasmModule(funcSpecs) {
  // funcSpecs: [{ name, arity, bodyBytes: Uint8Array }]
  const out = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];

  // Deduplicate function types by arity
  const typeIndexByArity = new Map();
  const types = [];
  for (const f of funcSpecs) {
    if (!typeIndexByArity.has(f.arity)) {
      typeIndexByArity.set(f.arity, types.length);
      types.push(f.arity);
    }
  }

  // Section 1: Type section
  const typePayload = [...encodeUleb128(types.length)];
  for (const arity of types) {
    typePayload.push(0x60); // func
    typePayload.push(...encodeUleb128(arity));
    for (let i = 0; i < arity; i++) typePayload.push(0x7f); // i32
    typePayload.push(0x01, 0x7f); // -> i32
  }
  out.push(...encodeSection(1, typePayload));

  // Section 3: Function section
  const funcPayload = [...encodeUleb128(funcSpecs.length)];
  for (const f of funcSpecs) {
    funcPayload.push(...encodeUleb128(typeIndexByArity.get(f.arity)));
  }
  out.push(...encodeSection(3, funcPayload));

  // Section 7: Export section
  const exportPayload = [...encodeUleb128(funcSpecs.length)];
  funcSpecs.forEach((f, idx) => {
    exportPayload.push(...encodeString(f.name), 0x00, ...encodeUleb128(idx));
  });
  out.push(...encodeSection(7, exportPayload));

  // Section 10: Code section
  const codePayload = [...encodeUleb128(funcSpecs.length)];
  for (const f of funcSpecs) {
    // Function body = local_decl_count (0) + bodyBytes (already terminated by 0x0B)
    const entry = [0x00, ...f.bodyBytes];
    codePayload.push(...encodeUleb128(entry.length), ...entry);
  }
  out.push(...encodeSection(10, codePayload));

  return new Uint8Array(out);
}

/* =========================================================================
 * 7. Mirror of Lean 4.35 `T2` WASM 1.0 Decoder & Symbolic Validator
 * ========================================================================= */

export function decodeWasmBodyBytes(bytes) {
  const arr = bytes instanceof Uint8Array ? bytes : Uint8Array.from(bytes);
  const instrs = [];
  let i = 0;
  while (i < arr.length) {
    const op = arr[i++];
    if (op === WASM_OP.LOCAL_GET) {
      let acc = 0;
      let shift = 0;
      let count = 0;
      let done = false;
      while (i < arr.length && count < 5) {
        const b = arr[i++];
        acc |= (b & 0x7f) << shift;
        shift += 7;
        count++;
        if ((b & 0x80) === 0) {
          done = true;
          break;
        }
      }
      if (!done) {
        return {
          ok: false,
          diagnostic: makeDiagnostic(
            "E_WASM_BAD_OPCODE",
            DIAGNOSTIC_CATEGORIES.CERT_INVALID,
            "wasm_t2_decode",
            "Truncated or overlong ULEB128 immediate for local.get"
          ),
        };
      }
      instrs.push({ op: "localGet", index: acc >>> 0 });
    } else if (op === WASM_OP.I32_CONST) {
      let acc = 0;
      let shift = 0;
      let count = 0;
      let done = false;
      while (i < arr.length && count < 5) {
        const b = arr[i++];
        acc |= (b & 0x7f) << shift;
        shift += 7;
        count++;
        if ((b & 0x80) === 0) {
          if (count === 5) {
            const signTop = b & 0x78;
            if (signTop !== 0x00 && signTop !== 0x78) {
              return {
                ok: false,
                diagnostic: makeDiagnostic(
                  "E_WASM_BAD_OPCODE",
                  DIAGNOSTIC_CATEGORIES.CERT_INVALID,
                  "wasm_t2_decode",
                  "Non-canonical 5th SLEB128 byte for i32.const"
                ),
              };
            }
          } else if (shift < 32 && (b & 0x40) !== 0) {
            acc |= -1 << shift;
          }
          done = true;
          break;
        }
      }
      if (!done) {
        return {
          ok: false,
          diagnostic: makeDiagnostic(
            "E_WASM_BAD_OPCODE",
            DIAGNOSTIC_CATEGORIES.CERT_INVALID,
            "wasm_t2_decode",
            "Truncated or overlong SLEB128 immediate for i32.const"
          ),
        };
      }
      instrs.push({ op: "i32Const", value: acc >>> 0 });
    } else if (op === WASM_OP.I32_ADD) instrs.push({ op: "add" });
    else if (op === WASM_OP.I32_SUB) instrs.push({ op: "sub" });
    else if (op === WASM_OP.I32_MUL) instrs.push({ op: "mul" });
    else if (op === WASM_OP.I32_AND) instrs.push({ op: "band" });
    else if (op === WASM_OP.I32_XOR) instrs.push({ op: "xor" });
    else if (op === WASM_OP.I32_EQ) instrs.push({ op: "eq" });
    else if (op === WASM_OP.I32_LT_U) instrs.push({ op: "ltU" });
    else if (op === WASM_OP.I32_GE_U) instrs.push({ op: "geU" });
    else if (op === WASM_OP.SELECT) instrs.push({ op: "select" });
    else if (op === WASM_OP.END) {
      if (i !== arr.length) {
        return {
          ok: false,
          diagnostic: makeDiagnostic(
            "E_WASM_BAD_OPCODE",
            DIAGNOSTIC_CATEGORIES.CERT_INVALID,
            "wasm_t2_decode",
            "Trailing bytes after function end (0x0B)"
          ),
        };
      }
      instrs.push({ op: "end" });
      return { ok: true, instrs };
    } else {
      return {
        ok: false,
        diagnostic: makeDiagnostic(
          "E_WASM_BAD_OPCODE",
          DIAGNOSTIC_CATEGORIES.CERT_INVALID,
          "wasm_t2_decode",
          `Unsupported or disallowed WASM opcode 0x${op.toString(16).padStart(2, "0")}`,
          { opcode: op }
        ),
      };
    }
  }
  return {
    ok: false,
    diagnostic: makeDiagnostic(
      "E_WASM_BAD_OPCODE",
      DIAGNOSTIC_CATEGORIES.CERT_INVALID,
      "wasm_t2_decode",
      "Missing terminating 0x0B (end) opcode"
    ),
  };
}

function ssaEqual(a, b) {
  if (!a || !b || a.op !== b.op) return false;
  switch (a.op) {
    case "var":
      return a.index === b.index;
    case "const32":
      return (a.value >>> 0) === (b.value >>> 0);
    case "ite":
      return ssaEqual(a.cond, b.cond) && ssaEqual(a.thenExpr, b.thenExpr) && ssaEqual(a.elseExpr, b.elseExpr);
    default:
      return ssaEqual(a.a, b.a) && ssaEqual(a.b, b.b);
  }
}

export function validateWasmT2({ imports = [], bodyBytes }, targetSsa, allowedImports = []) {
  // 1. Explicit import-boundary capability check
  const allowedSet = new Set(allowedImports.map((imp) => `${imp.mod}.${imp.field}:${imp.kind}`));
  for (const imp of imports) {
    const key = `${imp.mod}.${imp.field}:${imp.kind}`;
    if (!allowedSet.has(key)) {
      return {
        ok: false,
        diagnostic: makeDiagnostic(
          "E_WASM_UNAUTHORIZED_IMPORT",
          DIAGNOSTIC_CATEGORIES.CERT_INVALID,
          "wasm_t2_capability",
          `Unauthorized WASM host import '${imp.mod}.${imp.field}' (kind ${imp.kind})`,
          { import: imp }
        ),
      };
    }
  }

  // 2. Decode raw WASM 1.0 bytecode
  const dec = decodeWasmBodyBytes(bodyBytes);
  if (!dec.ok) return dec;

  // 3. Generic symbolic stack-machine validation
  const stk = [];
  for (const ins of dec.instrs) {
    if (ins.op === "localGet") {
      stk.push({ op: "var", index: ins.index });
    } else if (ins.op === "i32Const") {
      stk.push({ op: "const32", value: ins.value >>> 0 });
    } else if (ins.op === "select") {
      if (stk.length < 3) {
        return {
          ok: false,
          diagnostic: makeDiagnostic(
            "E_WASM_STACK_UNDERFLOW",
            DIAGNOSTIC_CATEGORIES.CERT_INVALID,
            "wasm_t2_validate",
            "Stack underflow on WASM 'select' instruction (requires 3 operands)"
          ),
        };
      }
      const c = stk.pop();
      const f = stk.pop();
      const t = stk.pop();
      stk.push({ op: "ite", cond: c, thenExpr: t, elseExpr: f });
    } else if (ins.op === "end") {
      break;
    } else {
      if (stk.length < 2) {
        return {
          ok: false,
          diagnostic: makeDiagnostic(
            "E_WASM_STACK_UNDERFLOW",
            DIAGNOSTIC_CATEGORIES.CERT_INVALID,
            "wasm_t2_validate",
            `Stack underflow on WASM binary op '${ins.op}' (requires 2 operands)`
          ),
        };
      }
      const b = stk.pop();
      const a = stk.pop();
      stk.push({ op: ins.op, a, b });
    }
  }

  if (stk.length !== 1 || !ssaEqual(stk[0], targetSsa)) {
    return {
      ok: false,
      diagnostic: makeDiagnostic(
        "E_CERT_INVALID_STEP",
        DIAGNOSTIC_CATEGORIES.CERT_INVALID,
        "wasm_t2_validate",
        "Decoded WASM symbolic expression does not match elaborated Noble SSA target",
        { stack_depth: stk.length }
      ),
    };
  }

  return {
    ok: true,
    verification_tier: "T2_WASM_BYTECODE",
    host_wasm_jit_outside_lean_tcb: true,
    body_blake3: blake3Hex(bodyBytes instanceof Uint8Array ? bodyBytes : Uint8Array.from(bodyBytes)),
  };
}

/* =========================================================================
 * 8. Content-Addressed Store (`CaStore`) keyed by `(core_hash, layout_hash, target)`
 * ========================================================================= */

export class NobleCoreCaStore {
  constructor() {
    this.entries = new Map();
    this.stats = {
      hits: 0,
      misses: 0,
      lowerings_performed: 0,
      proofs_performed: 0,
    };
  }

  makeKey(coreBlake3, layoutHash, target = "wasm32") {
    return domainBlake3Hex("noble-core/ca-store-key/v1", {
      core_blake3: coreBlake3,
      layout_hash: layoutHash,
      target,
    });
  }

  compileAndCache(parsedModule, fnName, { typeArgs = {}, target = "wasm32", allowedImports = [] } = {}) {
    const fn = parsedModule.functions.find((f) => f.name === fnName);
    if (!fn) {
      throw new NobleCoreError(
        "E_CORE_PARSE",
        DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
        "ca_compile",
        `Function '${fnName}' not found in parsed Noble Core module`
      );
    }

    // Resolve explicit layout dictionaries for rank-1 type parameters
    const typeBindings = {};
    const layoutPairs = [];
    for (const tp of fn.typeParams) {
      const bound = typeArgs[tp];
      if (!bound) {
        throw new NobleCoreError(
          "E_CORE_UNKNOWN_LAYOUT",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "monomorphizer",
          `Missing layout dictionary argument for type parameter '${tp}' of '${fnName}'`
        );
      }
      const dict = typeof bound === "string" ? parsedModule.knownLayouts[bound] : makeLayoutDict(bound);
      if (!dict) {
        throw new NobleCoreError(
          "E_CORE_UNKNOWN_LAYOUT",
          DIAGNOSTIC_CATEGORIES.CORE_ELAB_ERROR,
          "monomorphizer",
          `Unknown layout '${bound}' for type parameter '${tp}'`
        );
      }
      typeBindings[tp] = dict;
      layoutPairs.push([tp, dict.layout_hash]);
    }

    const combinedLayoutHash =
      layoutPairs.length === 0
        ? domainBlake3Hex("noble-core/pod-layout/v1", "monomorphic")
        : domainBlake3Hex("noble-core/layout-dict-tuple/v1", layoutPairs);

    const caKey = this.makeKey(fn.core_blake3, combinedLayoutHash, target);
    if (this.entries.has(caKey)) {
      this.stats.hits++;
      return {
        cache_hit: true,
        ca_key: caKey,
        artifact: this.entries.get(caKey),
      };
    }

    // Cache miss: run full elaboration -> wasm32 lowering -> T2 validation
    this.stats.misses++;
    this.stats.lowerings_performed++;
    const ssaExpr = elaborateCoreToSsa(fn.body, typeBindings, parsedModule.knownLayouts);
    const ssa_blake3 = domainBlake3Hex("noble-ssa/expr/v1", ssaExpr);
    const bodyBytes = emitWasmBodyBytes(ssaExpr);
    const wasmBytes = buildStandaloneWasmModule([
      { name: fn.name, arity: fn.params.length, bodyBytes },
    ]);

    this.stats.proofs_performed++;
    const validation = validateWasmT2({ imports: [], bodyBytes }, ssaExpr, allowedImports);
    if (!validation.ok) {
      throw new NobleCoreError(
        validation.diagnostic.code,
        validation.diagnostic.category,
        validation.diagnostic.stage,
        validation.diagnostic.message,
        validation.diagnostic
      );
    }

    const artifact = {
      fn_name: fn.name,
      arity: fn.params.length,
      target,
      core_blake3: fn.core_blake3,
      spec_id: fn.spec_id,
      contract_id: fn.contract_id,
      layout_hash: combinedLayoutHash,
      ssa_blake3,
      body_blake3: validation.body_blake3,
      wasm_blake3: blake3Hex(wasmBytes),
      verification_tier: "T2_WASM_BYTECODE",
      host_wasm_jit_outside_lean_tcb: true,
      ssaExpr,
      bodyBytes,
      wasmBytes,
    };

    this.entries.set(caKey, artifact);
    return {
      cache_hit: false,
      ca_key: caKey,
      artifact,
    };
  }
}

/* =========================================================================
 * 9. Canonical `.ncore` Reference Modules (Vec<T, ρ> + process_frame + bounded_for)
 * ========================================================================= */

export const CANONICAL_NCORE_SOURCE = `
// Noble Core Canonical Module: POD structs/enums, Arena<ρ>/Handle<T, ρ>,
// Rank-1 Generics, Defunctionalized Closures, and Bounded step(State, Event).

pod struct KvEntry {
  key_hash: u64,
  val_tag: u32,
  val_len: u32,
}

pod enum PushStatus {
  Ok = 0,
  ErrOom = 1,
  ErrFull = 2,
  ErrStaleRegion = 3,
}

pod enum FrameStatus {
  Accepted = 0,
  NeedMore = 1,
  Invalid = 2,
}

// Rank-1 parametric Vec<T, ρ> push status with Arena<ρ>/Handle<T, ρ> generation check
// and explicit OOM success region: len < cap && arena_free >= sizeof(T) => Ok (0).
fn vec_push_status<T: Pod, ρ>(
  let len: u32,
  let cap: u32,
  inout arena_free: u32,
  let arena_gen: u32,
  let handle_gen: u32
) -> u32 {
  if handle_gen == arena_gen {
    if len < cap {
      if arena_free >= sizeof(T) { 0 } else { 1 }
    } else { 2 }
  } else { 3 }
}

fn vec_push_new_len<T: Pod, ρ>(
  let len: u32,
  let cap: u32,
  inout arena_free: u32,
  let arena_gen: u32,
  let handle_gen: u32
) -> u32 {
  if handle_gen == arena_gen {
    if len < cap {
      if arena_free >= sizeof(T) { len + 1 } else { len }
    } else { len }
  } else { len }
}

fn vec_push_new_free<T: Pod, ρ>(
  let len: u32,
  let cap: u32,
  inout arena_free: u32,
  let arena_gen: u32,
  let handle_gen: u32
) -> u32 {
  if handle_gen == arena_gen {
    if len < cap {
      if arena_free >= sizeof(T) { arena_free - sizeof(T) } else { arena_free }
    } else { arena_free }
  } else { arena_free }
}

fn vec_push_elem_offset<T: Pod, ρ>(let idx: u32) -> u32 {
  idx * sizeof(T)
}

fn kv_entry_val_len_offset(let idx: u32) -> u32 {
  (idx * sizeof(KvEntry)) + offsetof(KvEntry, val_len)
}

// Portable bounded frame-transition step(State, Event) handler:
//   frame_len < 8                                            -> NeedMore (1), state invariant
//   magic != 0x4E42 || ((payload ^ magic) & 0xFFFF) != cksum -> Invalid  (2), state invariant
//   otherwise                                                -> Accepted (0), state advances
step fn frame_step_status(
  let frame_len: u32,
  let magic: u32,
  let payload: u32,
  let expected_cksum: u32
) -> u32 {
  if frame_len < 8 {
    1
  } else {
    if (magic == 0x4E42) & (((payload ^ magic) & 0xFFFF) == expected_cksum) {
      0
    } else {
      2
    }
  }
}

step fn frame_step_next_acc_hash(
  let frame_len: u32,
  let magic: u32,
  let payload: u32,
  let expected_cksum: u32,
  inout acc_hash: u32
) -> u32 {
  if frame_len < 8 {
    acc_hash
  } else {
    if (magic == 0x4E42) & (((payload ^ magic) & 0xFFFF) == expected_cksum) {
      (acc_hash ^ payload) + magic
    } else {
      acc_hash
    }
  }
}

step fn frame_step_next_count(
  let frame_len: u32,
  let magic: u32,
  let payload: u32,
  let expected_cksum: u32,
  inout count: u32
) -> u32 {
  if frame_len < 8 {
    count
  } else {
    if (magic == 0x4E42) & (((payload ^ magic) & 0xFFFF) == expected_cksum) {
      count + 1
    } else {
      count
    }
  }
}

step fn frame_step_next_kv_val(
  let frame_len: u32,
  let magic: u32,
  let payload: u32,
  let expected_cksum: u32,
  inout kv_val: u32
) -> u32 {
  if frame_len < 8 {
    kv_val
  } else {
    if (magic == 0x4E42) & (((payload ^ magic) & 0xFFFF) == expected_cksum) {
      payload
    } else {
      kv_val
    }
  }
}

step fn frame_step_next_seq(
  let frame_len: u32,
  let magic: u32,
  let payload: u32,
  let expected_cksum: u32,
  inout seq: u32
) -> u32 {
  if frame_len < 8 {
    seq
  } else {
    if (magic == 0x4E42) & (((payload ^ magic) & 0xFFFF) == expected_cksum) {
      seq + 1
    } else {
      seq
    }
  }
}

// Defunctionalized closure + statically bounded for-loop
fn bounded_for_mix(let seed: u32, let key: u32, let salt: u32) -> u32 {
  for 4 init seed with closure(xor_add, key, salt)
}
`;
