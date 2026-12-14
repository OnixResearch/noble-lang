/**
 * Noble Website-Owned Pure-JS BLAKE3 & Deterministic Canonical JSON Module
 * (`tools/noble-wasm-unikernel/blake3.mjs`)
 *
 * Pure zero-dependency ESM module — browser & Bun ES2022 compatible.
 * Decoupled from `tools/noble-spec-dossier/` so the website (`noble-lang.org` /
 * WASM Studio / Pure Noble OS browser peer) has a self-contained JS closure.
 * Matches `crates/noble-ssa/src/ir.rs:blake3_domain` and
 * `crates/noble-ssa/src/identity.rs:canonical_json_string` bit-for-bit!
 *
 * Exports:
 *   - `blake3Bytes(data)`         -> 32-byte Uint8Array standard BLAKE3 digest
 *   - `bytesToHex(bytes)`         -> lowercase hex string
 *   - `blake3Hex(data)`           -> 64-char lowercase hex BLAKE3 digest
 *   - `blake3Domain(domain, data)`-> BLAKE3(utf8(domain) || 0x00 || payload_bytes)
 *   - `canonicalizeValue(value)`  -> recursively sorted-key canonical JS value
 *   - `canonicalJson(value)`      -> compact sorted-key canonical JSON string
 *   - `domainBlake3Hex(domain, payload)` -> domain-separated BLAKE3 over string or canonical JSON
 */

const TEXT_ENCODER = new TextEncoder();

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

function toUint8Array(data) {
  if (data instanceof Uint8Array) return data;
  if (typeof data === 'string') return TEXT_ENCODER.encode(data);
  if (data instanceof ArrayBuffer) return new Uint8Array(data);
  if (ArrayBuffer.isView(data)) {
    return new Uint8Array(data.buffer, data.byteOffset, data.byteLength);
  }
  return new Uint8Array(data);
}

export function blake3Bytes(data) {
  const bytes = toUint8Array(data);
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

export function bytesToHex(bytes) {
  let s = '';
  for (let i = 0; i < bytes.length; i++) {
    s += bytes[i].toString(16).padStart(2, '0');
  }
  return s;
}

export function blake3Hex(data) {
  return bytesToHex(blake3Bytes(data));
}

/**
 * Domain-separated BLAKE3 matching `crates/noble-ssa/src/ir.rs:blake3_domain`:
 *   BLAKE3(utf8(domain) || 0x00 || payload_bytes)
 */
export function blake3Domain(domain, data) {
  if (typeof domain !== 'string' || domain.length === 0) {
    throw new Error('blake3Domain requires a non-empty domain string');
  }
  const domBytes = TEXT_ENCODER.encode(domain);
  const payloadBytes = toUint8Array(data);
  const combined = new Uint8Array(domBytes.length + 1 + payloadBytes.length);
  combined.set(domBytes, 0);
  combined[domBytes.length] = 0;
  combined.set(payloadBytes, domBytes.length + 1);
  return bytesToHex(blake3Bytes(combined));
}

export function canonicalizeValue(value) {
  if (value === null) return null;
  if (value === undefined) return undefined;
  const t = typeof value;
  if (t === 'boolean' || t === 'string') return value;
  if (t === 'number') {
    if (!Number.isFinite(value)) {
      throw new Error(`Non-finite number cannot be canonically serialized: ${value}`);
    }
    return Object.is(value, -0) ? 0 : value;
  }
  if (t === 'bigint') {
    return `${value.toString()}n`;
  }
  if (value instanceof Uint8Array) {
    return { __bytes_hex__: bytesToHex(value) };
  }
  if (Array.isArray(value)) {
    return value.map((item) => {
      const c = canonicalizeValue(item);
      return c === undefined ? null : c;
    });
  }
  if (t === 'object') {
    const keys = Object.keys(value).sort();
    const out = {};
    for (const k of keys) {
      const v = canonicalizeValue(value[k]);
      if (v !== undefined) {
        out[k] = v;
      }
    }
    return out;
  }
  throw new Error(`Unsupported value type in canonical encoding: ${t}`);
}

export function canonicalJson(value) {
  return JSON.stringify(canonicalizeValue(value));
}

export function domainBlake3Hex(domain, payload) {
  const bytesOrStr =
    typeof payload === 'string' || payload instanceof Uint8Array
      ? payload
      : canonicalJson(payload);
  return blake3Domain(domain, bytesOrStr);
}
