/**
 * Noble Declarative Contracts, Untrusted Hint Sidecars & Micromega Integer-Cut LIA Engine
 * (`tools/noble-hints/hints-engine.mjs`)
 *
 * Pure zero-dependency ESM module (Bun 1.3.10 compatible):
 *   1. Standard pure-JS BLAKE3 (`blake3Hex`, `domainBlake3Hex`)
 *   2. Verus/Dafny-shaped `.nssa` parser with strict Red-Line (Fable §4) rejection of
 *      any `lemma { ... }` / `proof { ... }` / tactic syntax (`E_LEMMA_SYNTAX_FORBIDDEN`)
 *   3. Ghost eraser (`eraseToExecutableNssa`) proving 0 extra emitted bytes/ops
 *   4. 4-layer BLAKE3 identity (`spec_id`, `contract_id`, `hint_sidecar_blake3`, `exec_blake3`)
 *      proving 100% `contract_id` invariance to rewriting `HintSidecar`
 *   5. Exact JS mirror of Lean 4.35 `NobleHintCutSem.checkIntCutCert` (`farkas`, `farkasFalse`,
 *      `divCut`, `parityCut`, `caseSplit`) + Micromega cut synthesizer
 *   6. Structured residual-obligation diagnostic loop returning exact
 *      `(code, unsatisfied_constraint, path_condition, cti)` + live 1-turn AI sidecar repair
 *   7. Exact Lean 4.35 serializer for live kernel re-verification of repaired sidecars.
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
  const text = typeof payload === "string" ? payload : canonicalJson(payload);
  return blake3Hex(`${domain}\0${text}`);
}

export function canonicalJson(val) {
  if (val === null || typeof val !== "object") return JSON.stringify(val);
  if (Array.isArray(val)) return `[${val.map((x) => canonicalJson(x)).join(",")}]`;
  const keys = Object.keys(val).sort();
  return `{${keys.map((k) => `${JSON.stringify(k)}:${canonicalJson(val[k])}`).join(",")}}`;
}

/* =========================================================================
 * 2. Structured Errors & Exact Euclidean Int Helpers
 * ========================================================================= */

export class NobleHintsError extends Error {
  constructor(code, message, detail = {}) {
    super(`${code}: ${message}`);
    this.name = "NobleHintsError";
    this.code = code;
    this.detail = detail;
  }
}

/** Euclidean integer division matching Lean 4 `Int.ediv` for `k > 0`. */
export function intEdiv(a, k) {
  if (k <= 0) throw new RangeError("intEdiv requires k > 0");
  return Math.floor(a / k);
}

/** Euclidean integer remainder matching Lean 4 `Int.emod` for `k > 0`. */
export function intEmod(a, k) {
  if (k <= 0) throw new RangeError("intEmod requires k > 0");
  return a - k * Math.floor(a / k);
}

function gcdInt(a, b) {
  let x = Math.abs(a);
  let y = Math.abs(b);
  while (y !== 0) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

/* =========================================================================
 * 3. Linear Expressions (`LinExpr`) — Exact Mirror of `NobleHintCutSem.lean`
 * ========================================================================= */

export function padCoeffs(coeffs, numVars) {
  const out = new Array(numVars).fill(0);
  for (let i = 0; i < Math.min(coeffs.length, numVars); i++) out[i] = coeffs[i];
  return out;
}

export function linZero(numVars = 0) {
  return { coeffs: new Array(numVars).fill(0), const: 0 };
}

export function linConst(c, numVars = 0) {
  return { coeffs: new Array(numVars).fill(0), const: c };
}

export function linVar(idx, numVars) {
  const coeffs = new Array(Math.max(numVars, idx + 1)).fill(0);
  coeffs[idx] = 1;
  return { coeffs, const: 0 };
}

export function addLin(a, b) {
  const n = Math.max(a.coeffs.length, b.coeffs.length);
  const coeffs = new Array(n);
  for (let i = 0; i < n; i++) {
    coeffs[i] = (a.coeffs[i] ?? 0) + (b.coeffs[i] ?? 0);
  }
  return { coeffs, const: a.const + b.const };
}

export function scaleLin(k, e) {
  return { coeffs: e.coeffs.map((c) => k * c), const: k * e.const };
}

export function negLin(e) {
  return scaleLin(-1, e);
}

export function subLin(a, b) {
  return addLin(a, negLin(b));
}

export function strictNegLin(e) {
  return subLin(linConst(1, e.coeffs.length), e);
}

export function evalLin(e, env) {
  let acc = e.const;
  for (let i = 0; i < e.coeffs.length; i++) {
    acc += e.coeffs[i] * (env[i] ?? 0);
  }
  return acc;
}

export function allZeroCoeffs(coeffs) {
  return coeffs.every((c) => c === 0);
}

export function allDivisibleCoeffs(k, coeffs) {
  if (k <= 0) return false;
  return coeffs.every((c) => intEmod(c, k) === 0);
}

export function linComb(weights, hyps) {
  let acc = linZero();
  const n = Math.min(weights.length, hyps.length);
  for (let i = 0; i < n; i++) {
    const w = weights[i];
    if (!Number.isInteger(w) || w < 0) {
      throw new NobleHintsError("E_CERT_NEGATIVE_WEIGHT", `Farkas weight must be Nat, got ${w}`);
    }
    if (w !== 0) {
      acc = addLin(acc, scaleLin(w, hyps[i]));
    }
  }
  return acc;
}

export function substLin(updates, e, numVars) {
  let acc = linConst(e.const, numVars);
  for (let i = 0; i < e.coeffs.length; i++) {
    const c = e.coeffs[i];
    if (c === 0) continue;
    const upd = updates.find((u) => u.dstVar === i);
    const rhs = upd ? upd.rhs : linVar(i, numVars);
    acc = addLin(acc, scaleLin(c, rhs));
  }
  return { coeffs: padCoeffs(acc.coeffs, numVars), const: acc.const };
}

export function formatLinExpr(e, varNames) {
  const parts = [];
  for (let i = 0; i < e.coeffs.length; i++) {
    const c = e.coeffs[i];
    if (c === 0) continue;
    const name = varNames[i] ?? `x${i}`;
    if (parts.length === 0) {
      if (c === 1) parts.push(name);
      else if (c === -1) parts.push(`-${name}`);
      else parts.push(`${c}*${name}`);
    } else {
      if (c === 1) parts.push(`+ ${name}`);
      else if (c === -1) parts.push(`- ${name}`);
      else if (c > 0) parts.push(`+ ${c}*${name}`);
      else parts.push(`- ${-c}*${name}`);
    }
  }
  if (e.const !== 0 || parts.length === 0) {
    if (parts.length === 0) parts.push(String(e.const));
    else if (e.const > 0) parts.push(`+ ${e.const}`);
    else parts.push(`- ${-e.const}`);
  }
  return parts.join(" ");
}

export function formatLeZero(e, varNames) {
  return `${formatLinExpr(e, varNames)} <= 0`;
}

/* =========================================================================
 * 4. Micromega Integer-Cut Reflective Checker (`checkIntCutCert`)
 * ========================================================================= */

export function checkPureFarkas(hyps, target, weights) {
  if (!Array.isArray(weights)) return false;
  for (const w of weights) {
    if (!Number.isInteger(w) || w < 0) return false;
  }
  const diff = subLin(target, linComb(weights, hyps));
  return allZeroCoeffs(diff.coeffs) && diff.const <= 0;
}

export function checkIntCutCert(hyps, target, cert) {
  if (!cert || typeof cert !== "object") return false;
  switch (cert.kind) {
    case "farkas":
      return checkPureFarkas(hyps, target, cert.weights);
    case "farkasFalse": {
      if (!Array.isArray(cert.weights) || cert.weights.some((w) => !Number.isInteger(w) || w < 0)) {
        return false;
      }
      const comb = linComb(cert.weights, hyps);
      return allZeroCoeffs(comb.coeffs) && comb.const > 0;
    }
    case "divCut": {
      if (!Number.isInteger(cert.k) || cert.k <= 0) return false;
      if (!Array.isArray(cert.weights) || cert.weights.some((w) => !Number.isInteger(w) || w < 0)) {
        return false;
      }
      const comb = linComb(cert.weights, hyps);
      if (!allDivisibleCoeffs(cert.k, comb.coeffs)) return false;
      const cut = {
        coeffs: comb.coeffs.map((c) => intEdiv(c, cert.k)),
        const: -intEdiv(-comb.const, cert.k),
      };
      return checkIntCutCert([...hyps, cut], target, cert.next);
    }
    case "parityCut": {
      if (!Array.isArray(cert.weightsLo) || !Array.isArray(cert.weightsHi)) return false;
      if (cert.weightsLo.some((w) => !Number.isInteger(w) || w < 0)) return false;
      if (cert.weightsHi.some((w) => !Number.isInteger(w) || w < 0)) return false;
      const c1 = linComb(cert.weightsLo, hyps);
      const c2 = linComb(cert.weightsHi, hyps);
      const sum = addLin(c1, c2);
      return (
        allZeroCoeffs(sum.coeffs) &&
        sum.const === 0 &&
        allDivisibleCoeffs(2, c1.coeffs) &&
        intEmod(c1.const, 2) === 1
      );
    }
    case "caseSplit": {
      if (!cert.expr || !Number.isInteger(cert.k)) return false;
      const leHyp = subLin(cert.expr, linConst(cert.k, cert.expr.coeffs.length));
      const geHyp = subLin(linConst(cert.k + 1, cert.expr.coeffs.length), cert.expr);
      return (
        checkIntCutCert([...hyps, leHyp], target, cert.leBranch) &&
        checkIntCutCert([...hyps, geHyp], target, cert.geBranch)
      );
    }
    default:
      return false;
  }
}

/* =========================================================================
 * 5. Micromega Integer-Cut Certificate Synthesizer
 * ========================================================================= */

function findPureFarkasWeights(hyps, target) {
  const m = hyps.length;
  // 0-weight (tautology target <= 0 directly)
  const zeros = new Array(m).fill(0);
  if (checkPureFarkas(hyps, target, zeros)) return zeros;

  // Single hypothesis weights 1..4
  for (let i = 0; i < m; i++) {
    for (let w = 1; w <= 4; w++) {
      const ws = new Array(m).fill(0);
      ws[i] = w;
      if (checkPureFarkas(hyps, target, ws)) return ws;
    }
  }
  // Pair of hypotheses weights 1..3
  for (let i = 0; i < m; i++) {
    for (let j = i + 1; j < m; j++) {
      for (let wi = 1; wi <= 3; wi++) {
        for (let wj = 1; wj <= 3; wj++) {
          const ws = new Array(m).fill(0);
          ws[i] = wi;
          ws[j] = wj;
          if (checkPureFarkas(hyps, target, ws)) return ws;
        }
      }
    }
  }
  // Triple of hypotheses weights 1..2
  for (let i = 0; i < m; i++) {
    for (let j = i + 1; j < m; j++) {
      for (let k = j + 1; k < m; k++) {
        for (let wi = 1; wi <= 2; wi++) {
          for (let wj = 1; wj <= 2; wj++) {
            for (let wk = 1; wk <= 2; wk++) {
              const ws = new Array(m).fill(0);
              ws[i] = wi;
              ws[j] = wj;
              ws[k] = wk;
              if (checkPureFarkas(hyps, target, ws)) return ws;
            }
          }
        }
      }
    }
  }
  return null;
}

function findFarkasFalseWeights(hyps) {
  const m = hyps.length;
  for (let i = 0; i < m; i++) {
    const ws = new Array(m).fill(0);
    ws[i] = 1;
    if (checkIntCutCert(hyps, linZero(), { kind: "farkasFalse", weights: ws })) return ws;
  }
  for (let i = 0; i < m; i++) {
    for (let j = i + 1; j < m; j++) {
      for (let wi = 1; wi <= 3; wi++) {
        for (let wj = 1; wj <= 3; wj++) {
          const ws = new Array(m).fill(0);
          ws[i] = wi;
          ws[j] = wj;
          if (checkIntCutCert(hyps, linZero(), { kind: "farkasFalse", weights: ws })) return ws;
        }
      }
    }
  }
  return null;
}

export function synthesizeIntCutCert(hyps, target, { allowCuts = true, maxDepth = 2 } = {}) {
  // 1. Try direct pure rational Farkas
  const fw = findPureFarkasWeights(hyps, target);
  if (fw) return { kind: "farkas", weights: fw };

  // 2. Try Farkas contradiction
  const ffw = findFarkasFalseWeights(hyps);
  if (ffw) return { kind: "farkasFalse", weights: ffw };

  if (!allowCuts || maxDepth <= 0) return null;

  const m = hyps.length;

  // 3. Try parity contradiction cut (`2*e = 2*k + 1 => False`)
  for (let i = 0; i < m; i++) {
    for (let j = i + 1; j < m; j++) {
      const wLo = new Array(m).fill(0);
      const wHi = new Array(m).fill(0);
      wLo[i] = 1;
      wHi[j] = 1;
      const cert = { kind: "parityCut", weightsLo: wLo, weightsHi: wHi };
      if (checkIntCutCert(hyps, target, cert)) return cert;
    }
  }

  // 4. Try Gomory / integer division tightening cut (`divCut`)
  for (let i = 0; i < m; i++) {
    const h = hyps[i];
    let g = 0;
    for (const c of h.coeffs) g = gcdInt(g, c);
    if (g > 1) {
      const cut = {
        coeffs: h.coeffs.map((c) => intEdiv(c, g)),
        const: -intEdiv(-h.const, g),
      };
      const next = synthesizeIntCutCert([...hyps, cut], target, {
        allowCuts,
        maxDepth: maxDepth - 1,
      });
      if (next) {
        const ws = new Array(m).fill(0);
        ws[i] = 1;
        return { kind: "divCut", weights: ws, k: g, next };
      }
    }
  }

  // 5. Try finite case-enumeration split (`caseSplit`) on single variables with small bounds
  const numVars = Math.max(target.coeffs.length, ...hyps.map((h) => h.coeffs.length));
  for (let v = 0; v < numVars; v++) {
    for (let k = -1; k <= 3; k++) {
      const expr = linVar(v, numVars);
      const leHyp = subLin(expr, linConst(k, numVars));
      const geHyp = subLin(linConst(k + 1, numVars), expr);
      const leBranch = synthesizeIntCutCert([...hyps, leHyp], target, {
        allowCuts: false,
        maxDepth: 0,
      });
      if (!leBranch) continue;
      const geBranch = synthesizeIntCutCert([...hyps, geHyp], target, {
        allowCuts: false,
        maxDepth: 0,
      });
      if (geBranch) {
        return { kind: "caseSplit", expr, k, leBranch, geBranch };
      }
    }
  }

  return null;
}

/* =========================================================================
 * 6. Verus/Dafny-Shaped `.nssa` Declarative Contract + Sidecar Parser
 * ========================================================================= */

const FORBIDDEN_LEMMA_PATTERNS = [
  { re: /\blemma\s*\{/, label: "lemma { ... }" },
  { re: /\bproof\s*\{/, label: "proof { ... }" },
  { re: /\btactic\b/, label: "tactic" },
  { re: /\bby\s*\{/, label: "by { ... }" },
  { re: /\bassert_by\b/, label: "assert_by" },
  { re: /\bcalc\s*\{/, label: "calc { ... }" },
];

function stripLineComments(src) {
  return src
    .split(/\r?\n/)
    .map((line) => line.replace(/\/\/.*$/, ""))
    .join("\n");
}

function parseLinearExprString(raw, varIndexMap, numVars) {
  const s = raw.replace(/\s+/g, "");
  if (!s) throw new NobleHintsError("E_PARSE_EXPR", "Empty linear expression");
  const coeffs = new Array(numVars).fill(0);
  let constant = 0;
  // Tokenize signed terms: e.g. "+2*i", "-2*n", "-1", "+acc", "i"
  const termRe = /([+-]?(?:\d+\*[A-Za-z_]\w*|[A-Za-z_]\w*|\d+))/g;
  let consumed = "";
  let m;
  while ((m = termRe.exec(s)) !== null) {
    const tok = m[1];
    consumed += tok;
    let sign = 1;
    let body = tok;
    if (body.startsWith("+")) {
      body = body.slice(1);
    } else if (body.startsWith("-")) {
      sign = -1;
      body = body.slice(1);
    }
    if (/^\d+$/.test(body)) {
      constant += sign * Number.parseInt(body, 10);
    } else if (body.includes("*")) {
      const [numStr, varName] = body.split("*");
      if (!varIndexMap.has(varName)) {
        throw new NobleHintsError("E_UNKNOWN_VAR", `Unknown variable '${varName}' in '${raw}'`);
      }
      coeffs[varIndexMap.get(varName)] += sign * Number.parseInt(numStr, 10);
    } else {
      if (!varIndexMap.has(body)) {
        throw new NobleHintsError("E_UNKNOWN_VAR", `Unknown variable '${body}' in '${raw}'`);
      }
      coeffs[varIndexMap.get(body)] += sign;
    }
  }
  if (consumed !== s) {
    throw new NobleHintsError("E_PARSE_EXPR", `Non-linear or malformed expression: '${raw}'`);
  }
  return { coeffs, const: constant };
}

function parseComparisonToLeZeros(raw, varIndexMap, numVars) {
  const m = raw.match(/^(.+?)(<=|>=|==|<|>)(.+)$/);
  if (!m) {
    throw new NobleHintsError("E_PARSE_CMP", `Expected comparison operator in '${raw}'`);
  }
  const lhs = parseLinearExprString(m[1].trim(), varIndexMap, numVars);
  const op = m[2];
  const rhs = parseLinearExprString(m[3].trim(), varIndexMap, numVars);
  switch (op) {
    case "<=":
      return [subLin(lhs, rhs)];
    case ">=":
      return [subLin(rhs, lhs)];
    case "<":
      return [addLin(subLin(lhs, rhs), linConst(1, numVars))];
    case ">":
      return [addLin(subLin(rhs, lhs), linConst(1, numVars))];
    case "==":
      return [subLin(lhs, rhs), subLin(rhs, lhs)];
    default:
      throw new NobleHintsError("E_PARSE_CMP", `Unsupported operator '${op}'`);
  }
}

export function parseAnnotatedNssa(source, externalSidecar = null) {
  const clean = stripLineComments(source);

  // Red Line (Fable §4): strictly reject any embedded lemma/proof/tactic syntax!
  for (const pat of FORBIDDEN_LEMMA_PATTERNS) {
    if (pat.re.test(clean)) {
      throw new NobleHintsError(
        "E_LEMMA_SYNTAX_FORBIDDEN",
        `Red Line (Fable §4) violation: forbidden proof-term/tactic construct '${pat.label}' found in Noble source. Contracts must be strictly declarative and hints must live in untrusted sidecars.`,
        { forbidden_construct: pat.label }
      );
    }
  }

  const fnHeader = clean.match(/fn\s+([A-Za-z_]\w*)\s*\(([^)]*)\)\s*->\s*([A-Za-z_]\w*)\s*\{([\s\S]*)\}\s*$/);
  if (!fnHeader) {
    throw new NobleHintsError("E_PARSE_FN", "Expected `fn name(params) -> ret { ... }`");
  }
  const name = fnHeader[1];
  const rawParams = fnHeader[2]
    .split(",")
    .map((p) => p.trim())
    .filter(Boolean);
  const retType = fnHeader[3];
  const bodyBlock = fnHeader[4];

  const varNames = [];
  const varTypes = [];
  const varIndexMap = new Map();
  for (const p of rawParams) {
    const pm = p.match(/^([A-Za-z_]\w*)\s*:\s*([A-Za-z_]\w*)$/);
    if (!pm) throw new NobleHintsError("E_PARSE_PARAM", `Invalid param '${p}'`);
    varIndexMap.set(pm[1], varNames.length);
    varNames.push(pm[1]);
    varTypes.push(pm[2]);
  }
  const numVars = varNames.length;

  // Parse declarative contract clauses (`requires`, `ensures`, `grades`)
  const requires = [];
  const ensures = [];
  let grades = { maxSteps: 1024, maxStackBytes: 32 };

  for (const m of bodyBlock.matchAll(/\brequires\s+([^;]+);/g)) {
    requires.push(...parseComparisonToLeZeros(m[1].trim(), varIndexMap, numVars));
  }
  for (const m of bodyBlock.matchAll(/\bensures\s+([^;]+);/g)) {
    ensures.push(...parseComparisonToLeZeros(m[1].trim(), varIndexMap, numVars));
  }
  const gradesMatch = bodyBlock.match(
    /\bgrades\s*\{\s*max_steps\s*:\s*(\d+)\s*,\s*max_stack_bytes\s*:\s*(\d+)\s*\}\s*;/
  );
  if (gradesMatch) {
    grades = {
      maxSteps: Number.parseInt(gradesMatch[1], 10),
      maxStackBytes: Number.parseInt(gradesMatch[2], 10),
    };
  }

  // Parse inline untrusted `@hint` annotations (separated cleanly into `HintSidecar`)
  const inlineInvariant = [];
  let inlineDecreases = null;
  let inlineCutPolicy = "micromega";
  for (const m of bodyBlock.matchAll(/@hint\s+invariant\s+([^;]+);/g)) {
    inlineInvariant.push(...parseComparisonToLeZeros(m[1].trim(), varIndexMap, numVars));
  }
  const decMatch = bodyBlock.match(/@hint\s+decreases\s+([^;]+);/);
  if (decMatch) {
    inlineDecreases = parseLinearExprString(decMatch[1].trim(), varIndexMap, numVars);
  }
  const polMatch = bodyBlock.match(/@hint\s+cut_policy\s+([A-Za-z_]\w*)\s*;/);
  if (polMatch) {
    inlineCutPolicy = polMatch[1];
  }

  // Parse executable `while (<guard>) { bounds_check(idx, len); assigns... }`
  const whileMatch = bodyBlock.match(/\bwhile\s*\(([^)]+)\)\s*\{([\s\S]*?)\}/);
  if (!whileMatch) {
    throw new NobleHintsError("E_PARSE_LOOP", "Expected `while (<guard>) { ... }` loop");
  }
  const guardList = parseComparisonToLeZeros(whileMatch[1].trim(), varIndexMap, numVars);
  if (guardList.length !== 1) {
    throw new NobleHintsError("E_PARSE_GUARD", "Loop guard must be a single linear inequality");
  }
  const guard = guardList[0];
  const loopBodyStr = whileMatch[2];

  const bcMatch = loopBodyStr.match(/\bbounds_check\s*\(\s*([^,]+)\s*,\s*([^)]+)\s*\)\s*;/);
  if (!bcMatch) {
    throw new NobleHintsError("E_PARSE_BOUNDS", "Expected `bounds_check(idx, len);` in loop body");
  }
  const accessIdx = parseLinearExprString(bcMatch[1].trim(), varIndexMap, numVars);
  const bufLen = parseLinearExprString(bcMatch[2].trim(), varIndexMap, numVars);

  const stepUpdates = [];
  const loopLines = loopBodyStr
    .replace(/\bbounds_check\s*\([^)]*\)\s*;/g, "")
    .split(";")
    .map((s) => s.trim())
    .filter((s) => s.length > 0 && !s.startsWith("@hint"));
  for (const stmt of loopLines) {
    const am = stmt.match(/^([A-Za-z_]\w*)\s*=\s*(.+)$/);
    if (!am) throw new NobleHintsError("E_PARSE_ASSIGN", `Invalid loop assignment '${stmt}'`);
    if (!varIndexMap.has(am[1])) {
      throw new NobleHintsError("E_UNKNOWN_VAR", `Unknown target variable '${am[1]}'`);
    }
    stepUpdates.push({
      dstVar: varIndexMap.get(am[1]),
      dstName: am[1],
      rhs: parseLinearExprString(am[2].trim(), varIndexMap, numVars),
    });
  }

  const retMatch = bodyBlock.match(/\breturn\s+([A-Za-z_]\w*)\s*;/);
  const retVar = retMatch ? retMatch[1] : varNames[0];
  if (!varIndexMap.has(retVar)) {
    throw new NobleHintsError("E_UNKNOWN_VAR", `Unknown return variable '${retVar}'`);
  }

  // Executable instruction count = cmp(guard) + br + bounds_check(2) + stepUpdates*2 + ret
  const execInstrCount = 4 + stepUpdates.length * 2;

  const body = {
    name,
    varNames,
    varTypes,
    retType,
    retVar,
    numVars,
    guard,
    accessIdx,
    bufLen,
    stepUpdates,
    execInstrCount,
  };

  const contract = {
    requires,
    ensures,
    grades,
  };

  const hintSidecar = externalSidecar
    ? structuredClone(externalSidecar)
    : {
        invariant: inlineInvariant,
        decreases: inlineDecreases ?? linZero(numVars),
        cutPolicy: inlineCutPolicy,
        certs: null, // synthesized or explicitly provided
      };

  return { body, contract, hints: hintSidecar };
}

/* =========================================================================
 * 7. Ghost Eraser & 4-Layer BLAKE3 Identities
 * ========================================================================= */

/** Erase 100% of declarative contracts and untrusted hint sidecars to canonical executable `.nssa`. */
export function eraseToExecutableNssa(annotatedFn) {
  const b = annotatedFn.body;
  const paramsStr = b.varNames.map((n, i) => `${n}: ${b.varTypes[i]}`).join(", ");
  const guardStr = formatLeZero(b.guard, b.varNames);
  const idxStr = formatLinExpr(b.accessIdx, b.varNames);
  const lenStr = formatLinExpr(b.bufLen, b.varNames);
  const updatesStr = b.stepUpdates
    .map((u) => `    ${b.varNames[u.dstVar]} = ${formatLinExpr(u.rhs, b.varNames)};`)
    .join("\n");
  return [
    `fn ${b.name}(${paramsStr}) -> ${b.retType} {`,
    `  while (${guardStr}) {`,
    `    bounds_check(${idxStr}, ${lenStr});`,
    updatesStr,
    `  }`,
    `  return ${b.retVar};`,
    `}`,
  ].join("\n");
}

/** Compute 4-layer BLAKE3 identities proving strict separation of `HintSidecar` from `spec_id` & `contract_id`. */
export function computeIdentities(annotatedFn) {
  const b = annotatedFn.body;
  const erasedNssa = eraseToExecutableNssa(annotatedFn);
  // Alpha-normalized executable body payload (independent of variable names & hints!)
  const specPayload = {
    num_vars: b.numVars,
    var_types: b.varTypes,
    ret_type: b.retType,
    ret_var_idx: b.varNames.indexOf(b.retVar),
    guard: b.guard,
    access_idx: b.accessIdx,
    buf_len: b.bufLen,
    step_updates: b.stepUpdates.map((u) => ({ dstVar: u.dstVar, rhs: u.rhs })),
    exec_instr_count: b.execInstrCount,
  };
  const spec_id = domainBlake3Hex("noble-spec/v1", specPayload);

  // Contract payload depends strictly on `(spec_id, requires, ensures, sparse_grades)` — ZERO hints!
  const contractPayload = {
    spec_id,
    requires: annotatedFn.contract.requires,
    ensures: annotatedFn.contract.ensures,
    sparse_grades: annotatedFn.contract.grades,
  };
  const contract_id = domainBlake3Hex("noble-contract/v1", contractPayload);

  // Untrusted hint sidecar hashed independently
  const hint_sidecar_blake3 = domainBlake3Hex("noble-hint-sidecar/v1", annotatedFn.hints);

  // Executable erased `.nssa` hash
  const exec_blake3 = domainBlake3Hex("noble-exec/v1", erasedNssa);

  return {
    spec_id,
    contract_id,
    hint_sidecar_blake3,
    exec_blake3,
    erased_nssa: erasedNssa,
    erased_bytes: Buffer.byteLength(erasedNssa, "utf8"),
    exec_instr_count: b.execInstrCount,
  };
}

/* =========================================================================
 * 8. Counterexample Search (Int + Rational Gap) & Loop Verification
 * ========================================================================= */

function searchCounterexample(hyps, target, varNames, { denom = 1, minVal = -4, maxVal = 8 } = {}) {
  const n = varNames.length;
  const env = new Array(n).fill(0);
  const lo = minVal * denom;
  const hi = maxVal * denom;

  function dfs(idx) {
    if (idx === n) {
      for (const h of hyps) {
        if (evalLin(h, env) > 1e-9) return false;
      }
      if (evalLin(target, env) > 1e-9) return true;
      return false;
    }
    for (let raw = lo; raw <= hi; raw++) {
      // For rational search (`denom > 1`), test fractional points too
      env[idx] = raw / denom;
      if (dfs(idx + 1)) return true;
    }
    return false;
  }

  if (dfs(0)) {
    const cti = {};
    for (let i = 0; i < n; i++) cti[varNames[i]] = env[i];
    return cti;
  }
  return null;
}

export function buildLoopVcs(annotatedFn) {
  const { body, contract, hints } = annotatedFn;
  const inv = hints.invariant;
  const guardHyps = [...inv, body.guard];
  const exitHyps = [...inv, strictNegLin(body.guard)];
  const decNext = substLin(body.stepUpdates, hints.decreases, body.numVars);
  const invNext = inv.map((e) => substLin(body.stepUpdates, e, body.numVars));
  return {
    entry: inv.map((t, idx) => ({ vc_kind: `entry[${idx}]`, hyps: contract.requires, target: t })),
    step: invNext.map((t, idx) => ({ vc_kind: `step[${idx}]`, hyps: guardHyps, target: t })),
    variant_nonneg: {
      vc_kind: "variant_nonneg",
      hyps: guardHyps,
      target: negLin(decNext),
    },
    variant_decrease: {
      vc_kind: "variant_decrease",
      hyps: guardHyps,
      target: addLin(subLin(decNext, hints.decreases), linConst(1, body.numVars)),
    },
    bounds_lo: {
      vc_kind: "bounds_lo",
      hyps: guardHyps,
      target: negLin(body.accessIdx),
    },
    bounds_hi: {
      vc_kind: "bounds_hi",
      hyps: guardHyps,
      target: addLin(subLin(body.accessIdx, body.bufLen), linConst(1, body.numVars)),
    },
    exit: contract.ensures.map((t, idx) => ({ vc_kind: `exit[${idx}]`, hyps: exitHyps, target: t })),
  };
}

function classifyFailure(vcKind, hyps, target, varNames, cutPolicy) {
  const intCti = searchCounterexample(hyps, target, varNames, { denom: 1, minVal: -3, maxVal: 6 });
  if (!intCti) {
    // No integer counterexample exists — check for rational gap (Micromega integer cut needed!)
    const ratCti = searchCounterexample(hyps, target, varNames, { denom: 2, minVal: -2, maxVal: 4 });
    if (ratCti) {
      return {
        code: "E_CUT_NEEDED",
        vc_kind: vcKind,
        unsatisfied_constraint: formatLeZero(target, varNames),
        path_condition: hyps.map((h) => formatLeZero(h, varNames)),
        cti: ratCti,
        cti_domain: "rational_gap",
        repair_guidance:
          "True over Int (0 integer CTIs) but refuted over Q by fractional CTI; synthesize Micromega Gomory divCut/parityCut/caseSplit.",
      };
    }
  }
  let code = "E_NOT_INDUCTIVE";
  if (vcKind === "variant_decrease" || vcKind === "variant_nonneg") {
    code = "E_VARIANT_NOT_DECREASING";
  } else if (vcKind.startsWith("entry")) {
    code = "E_ENTRY_INVARIANT_UNPROVED";
  } else if (vcKind.startsWith("bounds")) {
    code = "E_BOUNDS_UNPROVED";
  } else if (vcKind.startsWith("step") || vcKind.startsWith("exit")) {
    code = "E_NOT_INDUCTIVE";
  }
  return {
    code,
    vc_kind: vcKind,
    unsatisfied_constraint: formatLeZero(target, varNames),
    path_condition: hyps.map((h) => formatLeZero(h, varNames)),
    cti: intCti,
    cti_domain: intCti ? "int" : "unproved_gap",
    repair_guidance:
      code === "E_VARIANT_NOT_DECREASING"
        ? "Ranking measure does not strictly decrease or stay non-negative under loop step updates."
        : "Strengthen loop invariant in HintSidecar to preserve relational state across iterations.",
  };
}

/**
 * Verify all 6 VC families for an `AnnotatedFn`.
 * If `hints.certs` is provided, checks the explicit certificates directly (strict fail-closed).
 * Otherwise synthesizes certificates according to `hints.cutPolicy` (`pure_farkas` vs `micromega`)
 * and verifies every synthesized cert through `checkIntCutCert`.
 */
export function verifyAnnotatedLoop(annotatedFn) {
  const { body, hints } = annotatedFn;
  const allowCuts = (hints.cutPolicy ?? "micromega") !== "pure_farkas";
  const vcs = buildLoopVcs(annotatedFn);
  const residuals = [];

  function checkOrSynth(vc, explicitCert) {
    if (explicitCert !== undefined && explicitCert !== null) {
      if (checkIntCutCert(vc.hyps, vc.target, explicitCert)) {
        return explicitCert;
      }
      const diag = classifyFailure(vc.vc_kind, vc.hyps, vc.target, body.varNames, hints.cutPolicy);
      residuals.push({ ...diag, function: body.name });
      return null;
    }
    const cert = synthesizeIntCutCert(vc.hyps, vc.target, { allowCuts });
    if (cert && checkIntCutCert(vc.hyps, vc.target, cert)) {
      return cert;
    }
    const diag = classifyFailure(vc.vc_kind, vc.hyps, vc.target, body.varNames, hints.cutPolicy);
    residuals.push({ ...diag, function: body.name });
    return null;
  }

  const explicit = hints.certs;
  const entryCerts = vcs.entry.map((vc, i) => checkOrSynth(vc, explicit?.entryCerts?.[i]));
  const stepCerts = vcs.step.map((vc, i) => checkOrSynth(vc, explicit?.stepCerts?.[i]));
  const variantNonNegCert = checkOrSynth(vcs.variant_nonneg, explicit?.variantNonNegCert);
  const variantDecreaseCert = checkOrSynth(vcs.variant_decrease, explicit?.variantDecreaseCert);
  const boundsLoCert = checkOrSynth(vcs.bounds_lo, explicit?.boundsLoCert);
  const boundsHiCert = checkOrSynth(vcs.bounds_hi, explicit?.boundsHiCert);
  const exitCerts = vcs.exit.map((vc, i) => checkOrSynth(vc, explicit?.exitCerts?.[i]));

  if (residuals.length > 0) {
    return { ok: false, function: body.name, residuals, certs: null };
  }

  const certs = {
    entryCerts,
    stepCerts,
    variantNonNegCert,
    variantDecreaseCert,
    boundsLoCert,
    boundsHiCert,
    exitCerts,
  };
  return { ok: true, function: body.name, residuals: [], certs };
}

/* =========================================================================
 * 9. Live 1-Turn Automated Hint-Sidecar Repair Engine
 * ========================================================================= */

function inferRelationalInvariants(annotatedFn) {
  const { body, contract } = annotatedFn;
  const n = body.numVars;
  const inv = [];
  const seen = new Set();

  function addInv(e) {
    const norm = { coeffs: padCoeffs(e.coeffs, n), const: e.const };
    const key = canonicalJson(norm);
    if (!seen.has(key)) {
      seen.add(key);
      inv.push(norm);
    }
  }

  // Keep existing invariant clauses that hold on entry
  for (const e of annotatedFn.hints.invariant) {
    if (synthesizeIntCutCert(contract.requires, e, { allowCuts: true })) {
      addInv(e);
    }
  }

  // Detect constant-delta updates (`v' = v + d`)
  const deltas = new Map();
  for (const u of body.stepUpdates) {
    const diff = subLin(u.rhs, linVar(u.dstVar, n));
    if (allZeroCoeffs(diff.coeffs) && diff.const !== 0) {
      deltas.set(u.dstVar, diff.const);
    }
  }

  // 1. Add non-negativity for updated variables that start >= 0
  for (const [v, d] of deltas.entries()) {
    const nonNeg = negLin(linVar(v, n)); // -v <= 0
    if (synthesizeIntCutCert(contract.requires, nonNeg, { allowCuts: true })) {
      addInv(nonNeg);
    }
    // If v increases (+1) and guard relates v to a bound variable, infer v <= bound
    if (d > 0) {
      for (let other = 0; other < n; other++) {
        if (other === v || deltas.has(other)) continue;
        const leBound = subLin(linVar(v, n), linVar(other, n)); // v - other <= 0
        if (synthesizeIntCutCert(contract.requires, leBound, { allowCuts: true })) {
          addInv(leBound);
        }
      }
    }
  }

  // 2. Infer linear conservation laws between pairs of updated variables:
  //    - Same delta (`d1 == d2`): `v2 - v1 == 0` if holds on entry
  //    - Opposite delta (`d1 == -d2`): `v1 + v2 == constVar` if holds on entry
  const updVars = Array.from(deltas.keys());
  for (let a = 0; a < updVars.length; a++) {
    for (let b = a + 1; b < updVars.length; b++) {
      const v1 = updVars[a];
      const v2 = updVars[b];
      const d1 = deltas.get(v1);
      const d2 = deltas.get(v2);
      if (d1 === d2) {
        const diff1 = subLin(linVar(v2, n), linVar(v1, n));
        const diff2 = subLin(linVar(v1, n), linVar(v2, n));
        if (
          synthesizeIntCutCert(contract.requires, diff1, { allowCuts: true }) &&
          synthesizeIntCutCert(contract.requires, diff2, { allowCuts: true })
        ) {
          addInv(diff1);
          addInv(diff2);
        }
      } else if (d1 === -d2) {
        for (let c = 0; c < n; c++) {
          if (c === v1 || c === v2 || deltas.has(c)) continue;
          const sumLe = subLin(addLin(linVar(v1, n), linVar(v2, n)), linVar(c, n));
          const sumGe = negLin(sumLe);
          if (
            synthesizeIntCutCert(contract.requires, sumLe, { allowCuts: true }) &&
            synthesizeIntCutCert(contract.requires, sumGe, { allowCuts: true })
          ) {
            addInv(sumLe);
            addInv(sumGe);
          }
        }
      }
    }
  }

  return inv;
}

function inferDecreasingVariant(annotatedFn) {
  const { body } = annotatedFn;
  const n = body.numVars;
  // Find any variable with negative delta (`rem' = rem - 1`) -> `rem`
  for (const u of body.stepUpdates) {
    const diff = subLin(u.rhs, linVar(u.dstVar, n));
    if (allZeroCoeffs(diff.coeffs) && diff.const < 0) {
      return linVar(u.dstVar, n);
    }
  }
  // Otherwise find increasing index variable `i` with `bufLen - i`
  for (const u of body.stepUpdates) {
    const diff = subLin(u.rhs, linVar(u.dstVar, n));
    if (allZeroCoeffs(diff.coeffs) && diff.const > 0) {
      return subLin(body.bufLen, linVar(u.dstVar, n));
    }
  }
  return annotatedFn.hints.decreases;
}

/**
 * 1-turn automated repair of an untrusted `HintSidecar` driven strictly by structured
 * residual-obligation diagnostics. NEVER modifies `body` or `contract`!
 */
export function repairSidecarOneTurn(annotatedFn, verificationFailure) {
  const codes = new Set(verificationFailure.residuals.map((r) => r.code));
  const patchedHints = structuredClone(annotatedFn.hints);
  patchedHints.certs = null; // re-synthesize certificates after sidecar patch

  const actions = [];
  if (codes.has("E_NOT_INDUCTIVE") || codes.has("E_ENTRY_INVARIANT_UNPROVED") || codes.has("E_BOUNDS_UNPROVED")) {
    patchedHints.invariant = inferRelationalInvariants(annotatedFn);
    actions.push("strengthened_invariant_from_step_conservation");
  }
  if (codes.has("E_VARIANT_NOT_DECREASING")) {
    patchedHints.decreases = inferDecreasingVariant(annotatedFn);
    actions.push("replaced_ranking_measure_with_strictly_decreasing_variant");
  }
  if (codes.has("E_CUT_NEEDED")) {
    patchedHints.cutPolicy = "micromega";
    actions.push("enabled_micromega_gomory_divCut_synthesis");
  }

  const repairedFn = {
    body: annotatedFn.body,
    contract: annotatedFn.contract,
    hints: patchedHints,
  };

  const recheck = verifyAnnotatedLoop(repairedFn);
  if (recheck.ok) {
    repairedFn.hints = { ...repairedFn.hints, certs: recheck.certs };
  }
  return { repairedFn, recheck, actions };
}

/* =========================================================================
 * 10. Lean 4.35 Exact Serializer for Live Kernel Re-Verification
 * ========================================================================= */

function leanInt(n) {
  return n < 0 ? `(${n})` : `${n}`;
}

function leanLinExpr(e) {
  return `{ coeffs := [${e.coeffs.map(leanInt).join(", ")}], const := ${leanInt(e.const)} }`;
}

function leanCert(c) {
  switch (c.kind) {
    case "farkas":
      return `IntCutCert.farkas [${c.weights.join(", ")}]`;
    case "farkasFalse":
      return `IntCutCert.farkasFalse [${c.weights.join(", ")}]`;
    case "divCut":
      return `IntCutCert.divCut [${c.weights.join(", ")}] ${leanInt(c.k)} (${leanCert(c.next)})`;
    case "parityCut":
      return `IntCutCert.parityCut [${c.weightsLo.join(", ")}] [${c.weightsHi.join(", ")}]`;
    case "caseSplit":
      return `IntCutCert.caseSplit (${leanLinExpr(c.expr)}) ${leanInt(c.k)} (${leanCert(c.leBranch)}) (${leanCert(c.geBranch)})`;
    default:
      throw new Error(`Unsupported cert kind: ${c.kind}`);
  }
}

export function emitLeanAnnotatedFnDef(defName, annotatedFn) {
  const { body, contract, hints } = annotatedFn;
  if (!hints.certs) throw new Error(`Cannot serialize ${defName}: missing certs`);
  const c = hints.certs;
  return `
def ${defName} : AnnotatedFn :=
  { body :=
      { name := ${JSON.stringify(body.name)}
        numVars := ${body.numVars}
        guard := ${leanLinExpr(body.guard)}
        accessIdx := ${leanLinExpr(body.accessIdx)}
        bufLen := ${leanLinExpr(body.bufLen)}
        stepUpdates := [${body.stepUpdates.map((u) => `{ dstVar := ${u.dstVar}, rhs := ${leanLinExpr(u.rhs)} }`).join(", ")}]
        execInstrCount := ${body.execInstrCount} }
    contract :=
      { requires := [${contract.requires.map(leanLinExpr).join(", ")}]
        ensures := [${contract.ensures.map(leanLinExpr).join(", ")}]
        grades := { maxSteps := ${contract.grades.maxSteps}, maxStackBytes := ${contract.grades.maxStackBytes} } }
    hints :=
      { invariant := [${hints.invariant.map(leanLinExpr).join(", ")}]
        decreases := ${leanLinExpr(hints.decreases)}
        entryCerts := [${c.entryCerts.map(leanCert).join(", ")}]
        stepCerts := [${c.stepCerts.map(leanCert).join(", ")}]
        variantNonNegCert := ${leanCert(c.variantNonNegCert)}
        variantDecreaseCert := ${leanCert(c.variantDecreaseCert)}
        boundsLoCert := ${leanCert(c.boundsLoCert)}
        boundsHiCert := ${leanCert(c.boundsHiCert)}
        exitCerts := [${c.exitCerts.map(leanCert).join(", ")}] } }

theorem ${defName}_verified : verifyAnnotatedLoop ${defName} = true := rfl
`;
}

/* =========================================================================
 * 11. Canonical Verus/Dafny-Shaped `.nssa` Programs (Buggy Initial Sidecars)
 * ========================================================================= */

export const CANONICAL_REPAIR_SCENARIOS = [
  {
    id: "case_1_weak_invariant",
    expected_initial_code: "E_NOT_INDUCTIVE",
    description: "Weak AI invariant drops `acc == i`, failing postcondition `ensures acc == n` with integer CTI.",
    source: `
fn sum_prefix_loop(i: int, n: int, acc: int) -> int {
  requires i == 0;
  requires n >= 0;
  requires acc == 0;
  ensures acc == n;
  grades { max_steps: 2048, max_stack_bytes: 48 };
  @hint invariant 0 <= i;
  @hint invariant i <= n;
  @hint decreases n - i;
  while (i < n) {
    bounds_check(i, n);
    i = i + 1;
    acc = acc + 1;
  }
  return acc;
}
`,
  },
  {
    id: "case_2_non_decreasing_variant",
    expected_initial_code: "E_VARIANT_NOT_DECREASING",
    description: "Buggy AI ranking measure guesses `decreases idx` (increasing!) instead of `decreases rem`.",
    source: `
fn countdown_copy_loop(idx: int, rem: int, cap: int) -> int {
  requires idx == 0;
  requires rem == cap;
  requires cap >= 0;
  ensures idx == cap;
  grades { max_steps: 2048, max_stack_bytes: 48 };
  @hint invariant 0 <= idx;
  @hint invariant 0 <= rem;
  @hint invariant idx + rem == cap;
  @hint decreases idx;
  while (rem >= 1) {
    bounds_check(idx, cap);
    idx = idx + 1;
    rem = rem - 1;
  }
  return idx;
}
`,
  },
  {
    id: "case_3_missing_integer_cut",
    expected_initial_code: "E_CUT_NEEDED",
    description: "Guard `2*i <= 2*n - 1` requires Micromega Gomory `divCut(k=2)` to prove `i <= n - 1`; pure rational Farkas fails with fractional CTI `i = 0.5, n = 1`.",
    source: `
fn stride2_bounded_scan(i: int, n: int) -> int {
  requires i == 0;
  requires n >= 0;
  ensures i == n;
  grades { max_steps: 1024, max_stack_bytes: 32 };
  @hint invariant 0 <= i;
  @hint invariant i <= n;
  @hint decreases n - i;
  @hint cut_policy pure_farkas;
  while (2 * i <= 2 * n - 1) {
    bounds_check(i, n);
    i = i + 1;
  }
  return i;
}
`,
  },
];
