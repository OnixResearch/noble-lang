#!/usr/bin/env bun
/**
 * build-so.mjs — Deterministic builder for authenticated-byte libnoble_crypto.npkg (default)
 * alongside libnoble_crypto.so + noble-crypto-manifest.json for C/FFI compatibility.
 *
 * Extracts verbatim x86-64 machine-code bytes and static stack bounds
 * from Noble's Lean 4.35 modules in
 * `verification/gpu-lower/proofs/`, emits a minimal, freestanding,
 * zero-DT_NEEDED, zero-PT_INTERP, zero-W+X, PT_DYNAMIC-mapped-byte-equal ELF64
 * shared library (`libnoble_crypto.so`) plus `noble-crypto-manifest.json`, and
 * packs them by default into a single-file 4096-byte page-aligned `.npkg`
 * container (`libnoble_crypto.npkg`) via `noble-pack pack` (opt out with `--no-npkg`).
 *
 * All 14 exported kernels (10 primitives + 4 whole-protocol hash-linked compositions)
 * are packed contiguously inside the single PF_R|PF_X PT_LOAD segment with ZERO
 * inter-symbol padding and ZERO trailing padding. Matching Lean byte literals
 * establishes layout coverage, not refinement. Indices 0..9 form the fixed
 * hash-linked prefix (0..9608 B) whose exact relative `call rel32` displacements
 * are proved in `NobleWholeProtocolCryptoByteProof.lean`; indices 10..13 are 100%
 * PIC leaf kernels (`9608..12967` B).
 * Includes a minimal valid 3-entry section header table (NULL, .text, .shstrtab)
 * inside the non-executable RO page so every .dynsym entry's st_shndx=1 points
 * to a real SHT_PROGBITS SHF_ALLOC|SHF_EXECINSTR .text section.
 *
 * Usage:
 *   bun tools/noble-crypto-so/build-so.mjs --out-dir <DIR> [--witness <FILE>] [--approval <FILE>] [--no-npkg]
 */

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

// ---------------------------------------------------------------------------
// Pure-JS RFC-exact BLAKE3 (32-byte digest, zero external dependencies)
// ---------------------------------------------------------------------------
const IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);
const MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const CHUNK_START = 1;
const CHUNK_END = 2;
const PARENT = 4;
const ROOT = 8;

function rotr32(x, n) {
  return ((x >>> n) | (x << (32 - n))) >>> 0;
}

function g(s, a, b, c, d, mx, my) {
  s[a] = (s[a] + s[b] + mx) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b] + my) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 7);
}

function round(s, m) {
  g(s, 0, 4, 8, 12, m[0], m[1]);
  g(s, 1, 5, 9, 13, m[2], m[3]);
  g(s, 2, 6, 10, 14, m[4], m[5]);
  g(s, 3, 7, 11, 15, m[6], m[7]);
  g(s, 0, 5, 10, 15, m[8], m[9]);
  g(s, 1, 6, 11, 12, m[10], m[11]);
  g(s, 2, 7, 8, 13, m[12], m[13]);
  g(s, 3, 4, 9, 14, m[14], m[15]);
}

function compress(cv, blockWords, counter, blockLen, flags) {
  const s = new Uint32Array([
    cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
    IV[0], IV[1], IV[2], IV[3],
    counter >>> 0, Math.floor(counter / 0x100000000) >>> 0,
    blockLen >>> 0, flags >>> 0,
  ]);
  let m = new Uint32Array(blockWords);
  for (let r = 0; r < 7; r++) {
    round(s, m);
    if (r < 6) {
      const next = new Uint32Array(16);
      for (let i = 0; i < 16; i++) next[i] = m[MSG_PERM[i]];
      m = next;
    }
  }
  for (let i = 0; i < 8; i++) {
    s[i] = (s[i] ^ s[i + 8]) >>> 0;
    s[i + 8] = (s[i + 8] ^ cv[i]) >>> 0;
  }
  return s;
}

function wordsFromLe(bytes) {
  const out = new Uint32Array(16);
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  for (let i = 0; i < 16; i++) {
    out[i] = dv.getUint32(i * 4, true);
  }
  return out;
}

export function blake3Bytes(input) {
  const data = input instanceof Uint8Array ? input : new Uint8Array(input);
  const cvStack = [];
  let chunkCounter = 0;
  let offset = 0;

  function compressChunk(chunkBytes, counter, isRoot) {
    let cv = new Uint32Array(IV);
    let pos = 0;
    let blockIdx = 0;
    const totalBlocks = Math.max(1, Math.ceil(chunkBytes.length / 64));
    while (blockIdx < totalBlocks) {
      const end = Math.min(pos + 64, chunkBytes.length);
      const block = new Uint8Array(64);
      block.set(chunkBytes.subarray(pos, end));
      const blockLen = end - pos;
      let flags = 0;
      if (blockIdx === 0) flags |= CHUNK_START;
      if (blockIdx === totalBlocks - 1) flags |= CHUNK_END;
      if (isRoot && blockIdx === totalBlocks - 1) flags |= ROOT;
      const out = compress(cv, wordsFromLe(block), counter, blockLen, flags);
      cv = out.subarray(0, 8);
      pos = end;
      blockIdx++;
    }
    return cv;
  }

  function parentCv(left, right, isRoot) {
    const blockWords = new Uint32Array(16);
    blockWords.set(left, 0);
    blockWords.set(right, 8);
    const flags = PARENT | (isRoot ? ROOT : 0);
    return compress(IV, blockWords, 0, 64, flags).subarray(0, 8);
  }

  if (data.length <= 1024) {
    const cv = compressChunk(data, 0, true);
    const out = new Uint8Array(32);
    const dv = new DataView(out.buffer);
    for (let i = 0; i < 8; i++) dv.setUint32(i * 4, cv[i], true);
    return out;
  }

  while (offset < data.length) {
    const end = Math.min(offset + 1024, data.length);
    const cv = compressChunk(data.subarray(offset, end), chunkCounter, false);
    chunkCounter++;
    offset = end;
    let totalChunks = chunkCounter;
    let cur = cv;
    while ((totalChunks & 1) === 0 && offset < data.length) {
      const left = cvStack.pop();
      cur = parentCv(left, cur, false);
      totalChunks >>>= 1;
    }
    cvStack.push(cur);
  }

  let right = cvStack.pop();
  while (cvStack.length > 0) {
    const left = cvStack.pop();
    right = parentCv(left, right, cvStack.length === 0);
  }
  const out = new Uint8Array(32);
  const dv = new DataView(out.buffer);
  for (let i = 0; i < 8; i++) dv.setUint32(i * 4, right[i], true);
  return out;
}

export function blake3Hex(input) {
  return Buffer.from(blake3Bytes(input)).toString("hex");
}

export function blake3Domain(domain, parts) {
  const enc = new TextEncoder();
  const chunks = [enc.encode(domain), new Uint8Array([0])];
  for (const p of parts) {
    const b = typeof p === "string" ? enc.encode(p) : p;
    const lenBuf = new Uint8Array(8);
    new DataView(lenBuf.buffer).setBigUint64(0, BigInt(b.length), true);
    chunks.push(lenBuf, b, new Uint8Array([0]));
  }
  const total = chunks.reduce((acc, c) => acc + c.length, 0);
  const buf = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    buf.set(c, off);
    off += c.length;
  }
  return blake3Hex(buf);
}

// ---------------------------------------------------------------------------
// Lean 4.35 Verified Kernel Specifications (All 9 CNSA 2.0 + RFC 8439 Kernels)
// Exact static stack bounds are parsed directly from `swStaticStackBound <prog> [] = N := rfl`
// in each Lean proof file — never hardcoded (closes audit-w11 P1-2).
// ---------------------------------------------------------------------------
const SHA3_SPONGE_ABSORB_PAD_NSSA = `@pre writable_const 0 200
@pre writable_const 1 136
fn sha3_sponge_absorb_pad_exec(buf.u8 %state, buf.u8 %blk, %mode: i64, %pad_pos: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %c17 = const 17
  %c135 = const 135
  %c136 = const 136
  %dom_sha3 = const 0x06
  %dom_shake = const 0x1f
  %pad_end = const 0x80

  %is_sha3 = i64.eq %mode, %c0
  %is_shake = i64.eq %mode, %c1
  %mode_ok = i64.or %is_sha3, %is_shake
  %pos_ok = i64.ule %pad_pos, %c136
  %ok = i64.and %mode_ok, %pos_ok

  let mut %rc = -22
  let mut %dom = 0x06
  if %is_shake {
    %dom = copy %dom_shake
  } else {
  }

  if %ok {
    for %i in 0..%c17 {
      %off = i64.mul %i, %c8
      %s_lane = buf.load.u64 %state, %off
      %b_lane = buf.load.u64 %blk, %off
      %x_lane = i64.xor %s_lane, %b_lane
      buf.store.u64 %state, %off, %x_lane
    }
    %do_pad = i64.ult %pad_pos, %c136
    if %do_pad {
      %sb0 = buf.load.u8 %state, %pad_pos
      %sb1 = i64.xor %sb0, %dom
      buf.store.u8 %state, %pad_pos, %sb1

      %eb0 = buf.load.u8 %state, %c135
      %eb1 = i64.xor %eb0, %pad_end
      buf.store.u8 %state, %c135, %eb1
    } else {
    }
    %rc = copy %c136
  } else {
  }

  ret %rc
}
`;

const AEAD_SEAL_COMPOSED_NSSA = `-- Whole-protocol RFC 8439 §2.8 AEAD ChaCha20-Poly1305 Seal (arbitrary-length streaming, aad_len < 2^61, pt_len < 2^61)
-- Composes call rel32 -> noble_chacha20_block (block-0 OTK + multi-block XOR stream) + radix-2^26 Poly1305 MAC.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean + NobleStreamingLoopSem.lean.
fn noble_aead_chacha20_poly1305_seal(buf.u8 %ctx, buf.u8 %io, %aad_len: i64, %pt_len: i64) -> i64
`;

const AEAD_OPEN_COMPOSED_NSSA = `-- Whole-protocol RFC 8439 §2.8 AEAD ChaCha20-Poly1305 Open (verify-then-decrypt + full-length zero-wipe on tamper)
-- Composes call rel32 -> noble_chacha20_block + noble_rfc8439_ct_verify + radix-2^26 Poly1305 MAC.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean + NobleStreamingLoopSem.lean.
fn noble_aead_chacha20_poly1305_open(buf.u8 %ctx, buf.u8 %io, %aad_len: i64, %ct_len: i64) -> i64
`;

const MLKEM1024_CORE_PIPELINE_NSSA = `-- Whole-protocol NIST FIPS 203 ML-KEM-1024 core pipeline (NTT + MultiplyNTTs + INTT + branchless +e mod 3329 + CT compare + FO select)
-- Composes 4x call rel32 -> noble_mlkem1024_ntt + 1x call rel32 -> noble_mlkem1024_fo_select_verify.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean.
fn noble_mlkem1024_core_pipeline(buf.u8 %ctx, buf.u8 %io, %op: i64, %ct_eq: i64) -> i64
`;

const MLDSA87_VERIFY_PIPELINE_NSSA = `-- Whole-protocol NIST FIPS 204 ML-DSA-87 Alg. 8 verification pipeline (NTT + MultiplyNTT + INTT + branchless -t1_2d mod q + verify gate)
-- Composes 4x call rel32 -> noble_mldsa87_ntt + 1x call rel32 -> noble_mldsa87_verify_gate.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean.
fn noble_mldsa87_verify_pipeline(buf.u8 %ctx, buf.u8 %io, %z_norm: i64, %h_count: i64) -> i64
`;

/**
 * Exact 10-symbol fixed hash-linked prefix (`0..9608` B) whose relative `call rel32`
 * displacements are formally verified in `NobleWholeProtocolCryptoByteProof.lean`.
 * Any alternative layout revision (e.g., Iroh hot-swap `rev2`) MUST preserve this
 * prefix verbatim and only reorder the trailing 100% PIC leaf kernels.
 */
export const LINKED_PREFIX_OFFSETS = [
  { symbol: "noble_rfc8439_ct_verify", offset: 0 },
  { symbol: "noble_chacha20_block", offset: 167 },
  { symbol: "noble_mlkem1024_ntt", offset: 701 },
  { symbol: "noble_mldsa87_ntt", offset: 2547 },
  { symbol: "noble_mlkem1024_fo_select_verify", offset: 4568 },
  { symbol: "noble_mldsa87_verify_gate", offset: 4967 },
  { symbol: "noble_aead_chacha20_poly1305_seal", offset: 5570 },
  { symbol: "noble_aead_chacha20_poly1305_open", offset: 7243 },
  { symbol: "noble_mlkem1024_core_pipeline", offset: 9072 },
  { symbol: "noble_mldsa87_verify_pipeline", offset: 9364 },
];

export const KERNEL_SPECS = [
  // ---- Fixed Hash-Linked Prefix (0..9608 B, indices 0..9) ----
  {
    symbol: "noble_rfc8439_ct_verify",
    nssaPath: "kernels/crypto/rfc8439_ct_verify.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
    defName: "aeadCtVerifyRegAllocChunks",
    progName: "aeadCtVerifyProg",
    planName: "aeadCtVerifyRegAllocPlan",
    isaRequired: "x86_64",
  },
  {
    symbol: "noble_chacha20_block",
    nssaPath: "kernels/crypto/chacha20_block.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean",
    defName: "chacha20SimdChunks",
    progName: "chacha20SimdProg",
    planName: null,
    isaRequired: "x86_64+avx2+avx512f+avx512vl",
  },
  {
    symbol: "noble_mlkem1024_ntt",
    nssaPath: "kernels/crypto/mlkem1024_ntt_fast.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleNttAvx2SimdByteProof.lean",
    defName: "mlkem1024NttAvx2Chunks",
    progName: "mlkem1024NttAvx2StaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
  },
  {
    symbol: "noble_mldsa87_ntt",
    nssaPath: "kernels/crypto/ml_dsa87_ntt_fast.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleNttAvx2SimdByteProof.lean",
    defName: "mlDsa87NttAvx2Chunks",
    progName: "mlDsa87NttAvx2StaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
  },
  {
    symbol: "noble_mlkem1024_fo_select_verify",
    nssaPath: "kernels/crypto/mlkem1024_ct_select.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
    defName: "mlkemCtSelectRegAllocChunks",
    progName: "mlkemCtSelectProg",
    planName: "mlkemCtSelectRegAllocPlan",
    isaRequired: "x86_64",
  },
  {
    symbol: "noble_mldsa87_verify_gate",
    nssaPath: "kernels/crypto/ml_dsa87_verify_gate.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
    defName: "mlDsa87VerifyGateRegAllocChunks",
    progName: "mlDsa87VerifyGateProg",
    planName: "mlDsa87VerifyGateRegAllocPlan",
    isaRequired: "x86_64",
  },
  {
    symbol: "noble_aead_chacha20_poly1305_seal",
    nssaPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#aeadSealComposedInsts",
    nssaInline: AEAD_SEAL_COMPOSED_NSSA,
    leanPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
    defName: "aeadSealComposedChunks",
    progName: "aeadSealComposedStaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2+avx512f+avx512vl",
  },
  {
    symbol: "noble_aead_chacha20_poly1305_open",
    nssaPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#aeadOpenComposedInsts",
    nssaInline: AEAD_OPEN_COMPOSED_NSSA,
    leanPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
    defName: "aeadOpenComposedChunks",
    progName: "aeadOpenComposedStaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2+avx512f+avx512vl",
  },
  {
    symbol: "noble_mlkem1024_core_pipeline",
    nssaPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#mlkemCorePipelineInsts",
    nssaInline: MLKEM1024_CORE_PIPELINE_NSSA,
    leanPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
    defName: "mlkemCorePipelineChunks",
    progName: "mlkemCorePipelineStaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
  },
  {
    symbol: "noble_mldsa87_verify_pipeline",
    nssaPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#mldsaVerifyPipelineInsts",
    nssaInline: MLDSA87_VERIFY_PIPELINE_NSSA,
    leanPath: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
    defName: "mldsaVerifyPipelineChunks",
    progName: "mldsaVerifyPipelineStaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
  },
  // ---- Trailing 100% PIC Leaf Kernels (9608..12967 B, indices 10..13) ----
  {
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
    defName: "poly1305FastChunks",
    progName: "poly1305FastProg",
    planName: null,
    isaRequired: "x86_64",
  },
  {
    symbol: "noble_keccak_f1600",
    nssaPath: "kernels/crypto/keccak_f1600.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean",
    defName: "keccakF1600FastChunks",
    progName: "keccakF1600FastStaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2+bmi1",
  },
  {
    symbol: "noble_sha3_sponge_absorb_pad",
    nssaPath: "verification/gpu-lower/proofs/NobleSha3ShakeE2E.lean#sha3AbsorbPadProg",
    nssaInline: SHA3_SPONGE_ABSORB_PAD_NSSA,
    leanPath: "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean",
    defName: "sha3AbsorbPadFastChunks",
    progName: "sha3AbsorbPadFastStaticStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
  },
  {
    symbol: "noble_blake3_compress",
    nssaPath: "kernels/crypto/blake3_compress.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
    defName: "blake3CompressFastChunks",
    progName: "blake3CompressFastProg",
    planName: null,
    isaRequired: "x86_64+avx2+avx512f+avx512vl",
  },
];

export function stripLeanComments(src) {
  let out = "";
  let i = 0;
  let blockDepth = 0;
  while (i < src.length) {
    if (blockDepth > 0) {
      if (src[i] === "/" && src[i + 1] === "-") {
        blockDepth++;
        i += 2;
      } else if (src[i] === "-" && src[i + 1] === "/") {
        blockDepth--;
        i += 2;
      } else {
        i++;
      }
      continue;
    }
    if (src[i] === "/" && src[i + 1] === "-") {
      blockDepth = 1;
      i += 2;
      continue;
    }
    if (src[i] === "-" && src[i + 1] === "-") {
      while (i < src.length && src[i] !== "\n") i++;
      continue;
    }
    out += src[i++];
  }
  if (blockDepth !== 0) {
    throw new Error("Unterminated Lean block comment inside chunk list");
  }
  return out;
}

function extractLeanChunksFromCleanSource(cleanSrc, defName, sourceLabel, visited) {
  if (visited.has(defName)) {
    throw new Error(`Cyclic List (List UInt8) definition '${defName}' in ${sourceLabel}`);
  }
  visited.add(defName);

  const marker = `def ${defName} : List (List UInt8) :=`;
  const start = cleanSrc.indexOf(marker);
  if (start === -1) {
    throw new Error(`Could not find '${marker}' in ${sourceLabel}`);
  }
  if (cleanSrc.indexOf(marker, start + marker.length) !== -1) {
    throw new Error(`Duplicate definition '${marker}' in ${sourceLabel}`);
  }
  const rest = cleanSrc.slice(start + marker.length).trimStart();
  const openCh = rest[0];

  // Support named concatenation: `def foo : List (List UInt8) := sub0 ++ sub1 ++ ...`
  if (openCh && /[A-Za-z_]/.test(openCh)) {
    const firstLine = rest.split("\n", 1)[0].trim();
    const parts = firstLine.split("++").map((s) => s.trim()).filter(Boolean);
    if (parts.length === 0) {
      throw new Error(`Empty chunk expression for '${defName}' in ${sourceLabel}`);
    }
    const combined = [];
    for (const part of parts) {
      if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(part)) {
        throw new Error(`Unexpected chunk reference '${part}' in '${defName}' (${sourceLabel})`);
      }
      const subBytes = extractLeanChunksFromCleanSource(cleanSrc, part, sourceLabel, visited);
      for (const b of subBytes) combined.push(b);
    }
    if (combined.length === 0) {
      throw new Error(`Zero hex bytes extracted for '${defName}' in ${sourceLabel}`);
    }
    return Uint8Array.from(combined);
  }

  const closeCh = openCh === "(" ? ")" : openCh === "[" ? "]" : null;
  if (!closeCh) {
    throw new Error(`Expected '(' or '[' list start for '${defName}' in ${sourceLabel}, got '${openCh}'`);
  }

  let depth = 0;
  let endIdx = -1;
  for (let i = 0; i < rest.length; i++) {
    const ch = rest[i];
    if (ch === openCh) depth++;
    else if (ch === closeCh) {
      depth--;
      if (depth === 0) {
        endIdx = i;
        break;
      }
    }
  }
  if (endIdx === -1) {
    throw new Error(`Unclosed list for '${defName}' in ${sourceLabel}`);
  }

  const expr = rest.slice(0, endIdx + 1).trim();
  const segments = openCh === "("
    ? expr.slice(1, -1).split("++").map((s) => s.trim())
    : [expr];

  const outBytes = [];
  let chunkCount = 0;
  for (const seg of segments) {
    if (!seg.startsWith("[") || !seg.endsWith("]")) {
      throw new Error(`Malformed outer list segment in '${defName}' (${sourceLabel})`);
    }
    const inner = seg.slice(1, -1).trim();
    let pos = 0;
    while (pos < inner.length) {
      while (pos < inner.length && /[\s,]/.test(inner[pos])) pos++;
      if (pos >= inner.length) break;
      if (inner[pos] !== "[") {
        throw new Error(`Expected inner chunk '[' at offset ${pos} in '${defName}' (${sourceLabel})`);
      }
      const close = inner.indexOf("]", pos + 1);
      if (close === -1) {
        throw new Error(`Unclosed inner chunk '[' at offset ${pos} in '${defName}' (${sourceLabel})`);
      }
      const chunkBody = inner.slice(pos + 1, close).trim();
      if (chunkBody.includes("[")) {
        throw new Error(`Unexpected nested '[' inside chunk ${chunkCount} of '${defName}'`);
      }
      if (chunkBody.length > 0) {
        const tokens = chunkBody.split(",");
        for (const rawTok of tokens) {
          const tok = rawTok.trim();
          if (!/^0x[0-9a-fA-F]{1,2}$/.test(tok)) {
            throw new Error(
              `Malformed UInt8 hex literal '${tok}' in '${defName}' chunk ${chunkCount} (${sourceLabel})`,
            );
          }
          const val = Number.parseInt(tok, 16);
          if (val < 0 || val > 0xff) {
            throw new Error(`Out-of-range UInt8 literal '${tok}' in '${defName}'`);
          }
          outBytes.push(val);
        }
      }
      chunkCount++;
      pos = close + 1;
    }
  }

  if (chunkCount === 0 || outBytes.length === 0) {
    throw new Error(`Zero hex bytes extracted for '${defName}' in ${sourceLabel}`);
  }
  return Uint8Array.from(outBytes);
}

/**
 * Strictly parse `def <defName> : List (List UInt8) := [...]` (or `([... ] ++ [...])`
 * or `sub0 ++ sub1 ++ ...`) from Lean source text. Strips Lean `--` and `/- ... -/`
 * comments and validates EVERY comma-separated token strictly matches
 * `^0x[0-9a-fA-F]{1,2}$` (rejecting 3+ hex digit literals like `0x100` or stray
 * tokens fail-closed; closes audit-w11 P2-2).
 */
export function extractLeanChunksFromSource(src, defName, sourceLabel = "<memory>") {
  const cleanSrc = stripLeanComments(src);
  return extractLeanChunksFromCleanSource(cleanSrc, defName, sourceLabel, new Set());
}

export function extractLeanChunks(leanAbsPath, defName) {
  const src = fs.readFileSync(leanAbsPath, "utf8");
  return extractLeanChunksFromSource(src, defName, leanAbsPath);
}

/**
 * Parse the exact Lean-proved static stack bound from a Lean 4.35 proof module
 * (closes audit-w11 P1-2):
 *  - RegAlloc kernels (`planName != null`):
 *      `raStaticStackBound <planName> <progName> [] = N := rfl`
 *  - StoreWorld kernels:
 *      `swStaticStackBound <progName> [] = N := rfl`
 *  - Direct superopt/AVX2 kernels:
 *      `def <progName> : Nat := N`
 */
export function extractLeanStaticStackBound(leanAbsPath, progName, planName = null) {
  const cleanSrc = stripLeanComments(fs.readFileSync(leanAbsPath, "utf8"));
  let matches;
  let label;
  if (planName) {
    const re = new RegExp(
      `raStaticStackBound\\s+${planName}\\s+${progName}\\s+\\[\\]\\s*=\\s*(\\d+)\\s*:=\\s*rfl`,
      "g",
    );
    matches = [...cleanSrc.matchAll(re)];
    label = `raStaticStackBound ${planName} ${progName} [] = N := rfl`;
  } else {
    const swRe = new RegExp(`swStaticStackBound\\s+${progName}\\s+\\[\\]\\s*=\\s*(\\d+)\\s*:=\\s*rfl`, "g");
    const swMatches = [...cleanSrc.matchAll(swRe)];
    if (swMatches.length > 0) {
      matches = swMatches;
      label = `swStaticStackBound ${progName} [] = N := rfl`;
    } else {
      const defRe = new RegExp(`\\bdef\\s+${progName}\\s*:\\s*Nat\\s*:=\\s*(\\d+)\\b`, "g");
      matches = [...cleanSrc.matchAll(defRe)];
      label = `def ${progName} : Nat := N`;
    }
  }
  if (matches.length !== 1) {
    throw new Error(
      `Expected exactly 1 '${label}' in ${leanAbsPath}, found ${matches.length}`,
    );
  }
  const bound = Number.parseInt(matches[0][1], 10);
  if (!Number.isSafeInteger(bound) || bound <= 0) {
    throw new Error(`Invalid static stack bound '${matches[0][1]}' for '${progName}' in ${leanAbsPath}`);
  }
  return bound;
}

// ---------------------------------------------------------------------------
// Minimal, Freestanding, W^X-Clean ELF64 ET_DYN Shared Library Emitter
// ---------------------------------------------------------------------------
export function elfHash(name) {
  let h = 0;
  for (let i = 0; i < name.length; i++) {
    h = ((h << 4) + name.charCodeAt(i)) >>> 0;
    const gBits = h & 0xf0000000;
    if (gBits !== 0) h = (h ^ (gBits >>> 24)) >>> 0;
    h = (h & ~gBits) >>> 0;
  }
  return h >>> 0;
}

function alignUp(val, align) {
  return (val + (align - 1)) & ~(align - 1);
}

export function buildElf64SharedObject(kernels, options = {}) {
  const eMachine = options.eMachine ?? 62; // EM_X86_64 = 62, EM_AARCH64 = 183
  if (!Array.isArray(kernels) || kernels.length === 0) {
    throw new Error("buildElf64SharedObject requires at least 1 kernel");
  }
  const seenSymbols = new Set();
  for (const k of kernels) {
    if (!k.symbol || typeof k.symbol !== "string") {
      throw new Error("Kernel missing valid symbol name");
    }
    if (seenSymbols.has(k.symbol)) {
      throw new Error(`Duplicate exported symbol '${k.symbol}'`);
    }
    seenSymbols.add(k.symbol);
    if (!(k.bytes instanceof Uint8Array) || k.bytes.length === 0) {
      throw new Error(`Kernel '${k.symbol}' has empty machine bytes`);
    }
  }

  const PAGE_SIZE = 0x1000;
  const EHDR_SIZE = 64;
  const PHENT_SIZE = 56;
  const PHNUM = 4; // PT_LOAD(R), PT_LOAD(RX), PT_DYNAMIC, PT_GNU_STACK(RW)
  const SHENT_SIZE = 64;
  const SHNUM = 3; // [0] SHT_NULL, [1] .text (SHT_PROGBITS), [2] .shstrtab (SHT_STRTAB)

  // Pack kernel bytes contiguously, without inter-symbol or trailing padding.
  const symbolLayout = [];
  let textCursor = 0;
  for (let i = 0; i < kernels.length; i++) {
    symbolLayout.push({
      ...kernels[i],
      textOffset: textCursor,
      vaddr: PAGE_SIZE + textCursor,
    });
    textCursor += kernels[i].bytes.length;
  }
  const textBytes = new Uint8Array(textCursor);
  for (const sym of symbolLayout) {
    textBytes.set(sym.bytes, sym.textOffset);
  }

  // Build .dynstr (NUL + each symbol name + NUL)
  const strParts = [new Uint8Array([0])];
  const strOffsets = [];
  let strCursor = 1;
  for (const sym of symbolLayout) {
    strOffsets.push(strCursor);
    const enc = new TextEncoder().encode(sym.symbol + "\0");
    strParts.push(enc);
    strCursor += enc.length;
  }
  const dynstr = new Uint8Array(strCursor);
  let sPos = 0;
  for (const p of strParts) {
    dynstr.set(p, sPos);
    sPos += p.length;
  }

  // Build .dynsym (1 + N entries, 24 bytes each); st_shndx=1 references valid .text section header
  const nsyms = 1 + symbolLayout.length;
  const dynsym = new Uint8Array(nsyms * 24);
  const symDv = new DataView(dynsym.buffer);
  for (let i = 0; i < symbolLayout.length; i++) {
    const base = (i + 1) * 24;
    const sym = symbolLayout[i];
    symDv.setUint32(base + 0, strOffsets[i], true);      // st_name
    symDv.setUint8(base + 4, (1 << 4) | 2);              // STB_GLOBAL | STT_FUNC
    symDv.setUint8(base + 5, 0);                         // STV_DEFAULT
    symDv.setUint16(base + 6, 1, true);                  // st_shndx = 1 (.text)
    symDv.setBigUint64(base + 8, BigInt(sym.vaddr), true);
    symDv.setBigUint64(base + 16, BigInt(sym.bytes.length), true);
  }

  // Build SysV .hash (nbucket = 17, nchain = nsyms)
  const nbucket = 17;
  const nchain = nsyms;
  const hashBuf = new Uint8Array((2 + nbucket + nchain) * 4);
  const hashDv = new DataView(hashBuf.buffer);
  hashDv.setUint32(0, nbucket, true);
  hashDv.setUint32(4, nchain, true);
  const buckets = new Uint32Array(nbucket);
  const chains = new Uint32Array(nchain);
  for (let i = 0; i < symbolLayout.length; i++) {
    const symIdx = i + 1;
    const b = elfHash(symbolLayout[i].symbol) % nbucket;
    chains[symIdx] = buckets[b];
    buckets[b] = symIdx;
  }
  for (let i = 0; i < nbucket; i++) hashDv.setUint32((2 + i) * 4, buckets[i], true);
  for (let i = 0; i < nchain; i++) hashDv.setUint32((2 + nbucket + i) * 4, chains[i], true);

  // Build minimal .shstrtab ("\0.text\0.shstrtab\0")
  const shstrtab = new TextEncoder().encode("\0.text\0.shstrtab\0");

  // Lay out RO segment (PT_LOAD[0] at offset 0, vaddr 0)
  const phdrOff = EHDR_SIZE;
  const hashOff = alignUp(phdrOff + PHNUM * PHENT_SIZE, 8);
  const dynsymOff = alignUp(hashOff + hashBuf.length, 8);
  const dynstrOff = alignUp(dynsymOff + dynsym.length, 8);
  const dynamicOff = alignUp(dynstrOff + dynstr.length, 8);

  // .dynamic: DT_HASH, DT_STRTAB, DT_SYMTAB, DT_STRSZ, DT_SYMENT, DT_NULL (6 * 16 = 96 B)
  const dynEntries = [
    [4n, BigInt(hashOff)],           // DT_HASH
    [5n, BigInt(dynstrOff)],         // DT_STRTAB
    [6n, BigInt(dynsymOff)],         // DT_SYMTAB
    [10n, BigInt(dynstr.length)],    // DT_STRSZ
    [11n, 24n],                      // DT_SYMENT
    [0n, 0n],                        // DT_NULL
  ];
  const dynamicSize = dynEntries.length * 16;
  const shstrtabOff = alignUp(dynamicOff + dynamicSize, 8);
  const shdrOff = alignUp(shstrtabOff + shstrtab.length, 8);
  const roSize = shdrOff + SHNUM * SHENT_SIZE;
  if (roSize > PAGE_SIZE) {
    throw new Error(`RO metadata (${roSize} B) exceeded 4096 B page`);
  }

  const totalSize = PAGE_SIZE + textBytes.length;
  const elf = new Uint8Array(totalSize);
  const dv = new DataView(elf.buffer);

  // ELF64 Header
  elf.set([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0], 0); // ELF64, LSB, EV_CURRENT, SYSV
  dv.setUint16(16, 3, true);          // e_type = ET_DYN
  dv.setUint16(18, eMachine, true);   // e_machine (default EM_X86_64 = 62)
  dv.setUint32(20, 1, true);          // e_version = EV_CURRENT
  dv.setBigUint64(24, 0n, true);      // e_entry = 0
  dv.setBigUint64(32, BigInt(phdrOff), true);
  dv.setBigUint64(40, BigInt(shdrOff), true);
  dv.setUint32(48, 0, true);          // e_flags
  dv.setUint16(52, EHDR_SIZE, true);  // e_ehsize
  dv.setUint16(54, PHENT_SIZE, true); // e_phentsize
  dv.setUint16(56, PHNUM, true);      // e_phnum
  dv.setUint16(58, SHENT_SIZE, true); // e_shentsize
  dv.setUint16(60, SHNUM, true);      // e_shnum = 3 (NULL, .text, .shstrtab)
  dv.setUint16(62, 2, true);          // e_shstrndx = 2 (.shstrtab)

  function writePhdr(idx, pType, pFlags, pOff, pVaddr, pFilesz, pMemsz, pAlign) {
    const base = phdrOff + idx * PHENT_SIZE;
    dv.setUint32(base + 0, pType, true);
    dv.setUint32(base + 4, pFlags, true);
    dv.setBigUint64(base + 8, BigInt(pOff), true);
    dv.setBigUint64(base + 16, BigInt(pVaddr), true);
    dv.setBigUint64(base + 24, BigInt(pVaddr), true);
    dv.setBigUint64(base + 32, BigInt(pFilesz), true);
    dv.setBigUint64(base + 40, BigInt(pMemsz), true);
    dv.setBigUint64(base + 48, BigInt(pAlign), true);
  }

  function writeShdr(idx, shName, shType, shFlags, shAddr, shOff, shSize, shLink, shInfo, shAlign, shEntsize) {
    const base = shdrOff + idx * SHENT_SIZE;
    dv.setUint32(base + 0, shName, true);
    dv.setUint32(base + 4, shType, true);
    dv.setBigUint64(base + 8, BigInt(shFlags), true);
    dv.setBigUint64(base + 16, BigInt(shAddr), true);
    dv.setBigUint64(base + 24, BigInt(shOff), true);
    dv.setBigUint64(base + 32, BigInt(shSize), true);
    dv.setUint32(base + 40, shLink, true);
    dv.setUint32(base + 44, shInfo, true);
    dv.setBigUint64(base + 48, BigInt(shAlign), true);
    dv.setBigUint64(base + 56, BigInt(shEntsize), true);
  }

  // PT_LOAD[0]: PF_R (0x4)
  writePhdr(0, 1, 0x4, 0, 0, roSize, roSize, PAGE_SIZE);
  // PT_LOAD[1]: PF_R | PF_X (0x5) — W^X clean, no padding
  writePhdr(1, 1, 0x5, PAGE_SIZE, PAGE_SIZE, textBytes.length, textBytes.length, PAGE_SIZE);
  // PT_DYNAMIC: PF_R (0x4) — exact mapped-byte equality with PT_LOAD[0]
  writePhdr(2, 2, 0x4, dynamicOff, dynamicOff, dynamicSize, dynamicSize, 8);
  // PT_GNU_STACK: PF_R | PF_W (0x6) — non-executable stack
  writePhdr(3, 0x6474e551, 0x6, 0, 0, 0, 0, 16);

  // Minimal valid section headers (closes audit-w11 P2-2: st_shndx=1 references real .text)
  writeShdr(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);                                    // [0] SHT_NULL
  writeShdr(1, 1, 1, 0x6, PAGE_SIZE, PAGE_SIZE, textBytes.length, 0, 0, 16, 0);  // [1] .text
  writeShdr(2, 7, 3, 0x0, 0, shstrtabOff, shstrtab.length, 0, 0, 1, 0);          // [2] .shstrtab

  // Copy RO tables
  elf.set(hashBuf, hashOff);
  elf.set(dynsym, dynsymOff);
  elf.set(dynstr, dynstrOff);
  for (let i = 0; i < dynEntries.length; i++) {
    const base = dynamicOff + i * 16;
    dv.setBigInt64(base, dynEntries[i][0], true);
    dv.setBigUint64(base + 8, dynEntries[i][1], true);
  }
  elf.set(shstrtab, shstrtabOff);

  // Copy the exact executable bytes.
  elf.set(textBytes, PAGE_SIZE);

  return { elf, textBytes, symbolLayout };
}

/**
 * Independent ELF64 + SysV DT_HASH + .dynsym + Lean proof byte-for-byte cross-verifier.
 * Parses the emitted ELF64 bytes directly and asserts:
 *  - PT_DYNAMIC file bytes == PT_LOAD[0] mapped bytes (TCB Invariant #9)
 *  - Valid .text section header referenced by st_shndx=1
 *  - Zero STT_GNU_IFUNC (type 10) symbols in .dynsym; all defined symbols are STB_GLOBAL|STT_FUNC
 *  - Single PF_R|PF_X PT_LOAD segment with p_filesz == p_memsz == sum(symbol sizes)
 *  - Zero inter-symbol gap bytes, zero overlaps, zero trailing padding bytes
 *  - Every symbol resolves via SysV DT_HASH and matches freshly extracted Lean proof bytes
 *  - Every manifest stack_bound_bytes equals the Lean-proved swStaticStackBound
 */
export function verifySoMatchesLeanProofs(elf, manifest) {
  const dv = new DataView(elf.buffer, elf.byteOffset, elf.byteLength);
  if (elf[0] !== 0x7f || elf[1] !== 0x45 || elf[2] !== 0x4c || elf[3] !== 0x46) {
    throw new Error("Invalid ELF64 magic");
  }
  const eType = dv.getUint16(16, true);
  const eMachine = dv.getUint16(18, true);
  const phoff = Number(dv.getBigUint64(32, true));
  const shoff = Number(dv.getBigUint64(40, true));
  const phentsize = dv.getUint16(54, true);
  const phnum = dv.getUint16(56, true);
  const shentsize = dv.getUint16(58, true);
  const shnum = dv.getUint16(60, true);
  if (eType !== 3 || eMachine !== 62) {
    throw new Error(`Expected ET_DYN/EM_X86_64, got e_type=${eType} e_machine=${eMachine}`);
  }
  if (shoff === 0 || shentsize !== 64 || shnum < 2) {
    throw new Error(`Expected valid minimal section header table, got shoff=${shoff} shnum=${shnum}`);
  }

  let roSeg = null;
  let rxSeg = null;
  let dynSeg = null;
  let gnuStack = null;
  for (let i = 0; i < phnum; i++) {
    const b = phoff + i * phentsize;
    const pType = dv.getUint32(b, true);
    const pFlags = dv.getUint32(b + 4, true);
    const pOff = Number(dv.getBigUint64(b + 8, true));
    const pVaddr = Number(dv.getBigUint64(b + 16, true));
    const pFilesz = Number(dv.getBigUint64(b + 32, true));
    const pMemsz = Number(dv.getBigUint64(b + 40, true));
    if (pType === 1) {
      if ((pFlags & 0x1) !== 0) {
        if ((pFlags & 0x2) !== 0) throw new Error("W^X violation on PF_X PT_LOAD");
        if (rxSeg) throw new Error("Multiple PF_X PT_LOAD segments");
        rxSeg = { pFlags, pOff, pVaddr, pFilesz, pMemsz };
      } else {
        roSeg = { pFlags, pOff, pVaddr, pFilesz, pMemsz };
      }
    } else if (pType === 2) {
      dynSeg = { pFlags, pOff, pVaddr, pFilesz, pMemsz };
    } else if (pType === 0x6474e551) {
      gnuStack = { pFlags };
    } else {
      throw new Error(`Unexpected program header p_type=0x${pType.toString(16)}`);
    }
  }

  if (!roSeg || !rxSeg || !dynSeg || !gnuStack) {
    throw new Error("Missing required ELF64 program headers");
  }
  if ((gnuStack.pFlags & 0x1) !== 0) throw new Error("PT_GNU_STACK must be non-executable");
  if (rxSeg.pFilesz !== rxSeg.pMemsz) throw new Error("PF_X PT_LOAD p_filesz != p_memsz");
  if (dynSeg.pFilesz !== dynSeg.pMemsz) throw new Error("PT_DYNAMIC p_filesz != p_memsz");

  // Validate section header [1] (.text) matches PF_X PT_LOAD
  const textSh = shoff + 1 * shentsize;
  if (
    dv.getUint32(textSh + 4, true) !== 1 ||
    Number(dv.getBigUint64(textSh + 8, true)) !== 0x6 ||
    Number(dv.getBigUint64(textSh + 16, true)) !== rxSeg.pVaddr ||
    Number(dv.getBigUint64(textSh + 32, true)) !== rxSeg.pFilesz
  ) {
    throw new Error("Section header [1] (.text) disagrees with PF_X PT_LOAD");
  }

  // Invariant #9: PT_DYNAMIC mapped-byte equality
  const dynFileSlice = elf.subarray(dynSeg.pOff, dynSeg.pOff + dynSeg.pFilesz);
  const dynMappedOff = roSeg.pOff + (dynSeg.pVaddr - roSeg.pVaddr);
  const dynMappedSlice = elf.subarray(dynMappedOff, dynMappedOff + dynSeg.pFilesz);
  if (Buffer.compare(dynFileSlice, dynMappedSlice) !== 0) {
    throw new Error("PT_DYNAMIC file slice != PT_LOAD mapped slice");
  }

  // Parse .dynamic
  const dyn = new Map();
  for (let off = 0; off < dynSeg.pFilesz; off += 16) {
    const tag = dv.getBigInt64(dynSeg.pOff + off, true);
    const val = Number(dv.getBigUint64(dynSeg.pOff + off + 8, true));
    if (tag === 0n) break;
    dyn.set(Number(tag), val);
  }
  const hashOff = dyn.get(4);
  const strtabOff = dyn.get(5);
  const symtabOff = dyn.get(6);
  const strsz = dyn.get(10);
  const syment = dyn.get(11);
  if (hashOff == null || strtabOff == null || symtabOff == null || syment !== 24) {
    throw new Error("Missing required DT_HASH/DT_STRTAB/DT_SYMTAB/DT_SYMENT entries");
  }

  const nbucket = dv.getUint32(hashOff, true);
  const nchain = dv.getUint32(hashOff + 4, true);
  if (nchain !== manifest.symbols.length + 1) {
    throw new Error(`DT_HASH nchain (${nchain}) != symbols.length + 1 (${manifest.symbols.length + 1})`);
  }

  // Audit EVERY .dynsym entry: forbid STT_GNU_IFUNC (10), require valid st_shndx and PF_X bounds
  for (let idx = 1; idx < nchain; idx++) {
    const sBase = symtabOff + idx * 24;
    const stInfo = dv.getUint8(sBase + 4);
    const stType = stInfo & 0xf;
    const stBind = stInfo >>> 4;
    const stShndx = dv.getUint16(sBase + 6, true);
    const stValue = Number(dv.getBigUint64(sBase + 8, true));
    const stSize = Number(dv.getBigUint64(sBase + 16, true));
    if (stType === 10) {
      throw new Error(`E_ELF_FORBIDDEN_IFUNC: .dynsym[${idx}] has forbidden STT_GNU_IFUNC type`);
    }
    if (stBind !== 1 || stType !== 2) {
      throw new Error(`E_ELF_BAD_SYMBOL_TYPE: .dynsym[${idx}] expected STB_GLOBAL|STT_FUNC, got 0x${stInfo.toString(16)}`);
    }
    if (stShndx !== 1) {
      throw new Error(`E_ELF_BAD_SHNDX: .dynsym[${idx}] st_shndx=${stShndx} != 1 (.text)`);
    }
    if (stSize === 0 || stValue < rxSeg.pVaddr || stValue + stSize > rxSeg.pVaddr + rxSeg.pFilesz) {
      throw new Error(`E_ELF_SYMBOL_OOB: .dynsym[${idx}] [0x${stValue.toString(16)}, +${stSize}) outside PF_X`);
    }
  }

  const readCString = (off) => {
    let end = off;
    while (end < strtabOff + strsz && elf[end] !== 0) end++;
    return new TextDecoder().decode(elf.subarray(off, end));
  };

  // Resolve each symbol via SysV DT_HASH and verify byte-for-byte identity against .lean
  let coveredEnd = rxSeg.pVaddr;
  const sortedSyms = [...manifest.symbols].sort((a, b) => a.vaddr - b.vaddr);
  for (const sym of sortedSyms) {
    if (sym.vaddr !== coveredEnd) {
      throw new Error(
        `Non-contiguous PF_X layout before '${sym.name}': expected vaddr 0x${coveredEnd.toString(16)}, got 0x${sym.vaddr.toString(16)}`,
      );
    }
    const bucketIdx = elfHash(sym.name) % nbucket;
    let symIdx = dv.getUint32(hashOff + 8 + bucketIdx * 4, true);
    let found = null;
    let hops = 0;
    while (symIdx !== 0 && hops <= nchain) {
      const sBase = symtabOff + symIdx * 24;
      const stName = dv.getUint32(sBase, true);
      const name = readCString(strtabOff + stName);
      if (name === sym.name) {
        found = {
          vaddr: Number(dv.getBigUint64(sBase + 8, true)),
          size: Number(dv.getBigUint64(sBase + 16, true)),
        };
        break;
      }
      symIdx = dv.getUint32(hashOff + 8 + (nbucket + symIdx) * 4, true);
      hops++;
    }
    if (!found) {
      throw new Error(`SysV DT_HASH lookup failed for symbol '${sym.name}'`);
    }
    if (found.vaddr !== sym.vaddr || found.size !== sym.size_bytes) {
      throw new Error(`Symbol '${sym.name}' .dynsym mismatch: got (${found.vaddr}, ${found.size})`);
    }
    const leanAbs = path.join(REPO_ROOT, sym.lean_proof);
    const leanBytes = extractLeanChunks(leanAbs, sym.lean_def);
    if (leanBytes.length !== found.size) {
      throw new Error(
        `Symbol '${sym.name}' size (${found.size}) != Lean proof '${sym.lean_def}' (${leanBytes.length})`,
      );
    }
    const provedStack = extractLeanStaticStackBound(leanAbs, sym.lean_prog, sym.lean_plan ?? null);
    if (sym.stack_bound_bytes < provedStack) {
      throw new Error(
        `Symbol '${sym.name}' stack_bound_bytes (${sym.stack_bound_bytes}) < Lean-proved static stack bound (${provedStack})`,
      );
    }
    const fileOff = rxSeg.pOff + (found.vaddr - rxSeg.pVaddr);
    const elfSymBytes = elf.subarray(fileOff, fileOff + found.size);
    if (Buffer.compare(elfSymBytes, leanBytes) !== 0) {
      throw new Error(`Byte mismatch between ELF '${sym.name}' and Lean '${sym.lean_proof}:${sym.lean_def}'`);
    }
    coveredEnd += found.size;
  }

  const rxEnd = rxSeg.pVaddr + rxSeg.pFilesz;
  if (coveredEnd !== rxEnd) {
    throw new Error(
      `Uncovered RX bytes detected: coveredEnd=0x${coveredEnd.toString(16)} != rxEnd=0x${rxEnd.toString(16)}`,
    );
  }
  // Enforce exact Lean-proved relative offsets across the 10-symbol fixed hash-linked prefix
  for (const req of LINKED_PREFIX_OFFSETS) {
    const sym = sortedSyms.find((s) => s.name === req.symbol);
    if (!sym) {
      throw new Error(`Missing required linked-prefix symbol '${req.symbol}'`);
    }
    const actualOff = sym.vaddr - rxSeg.pVaddr;
    if (actualOff !== req.offset) {
      throw new Error(
        `Linked-prefix offset mismatch for '${req.symbol}': expected ${req.offset}, got ${actualOff}`,
      );
    }
  }
  return {
    matched_symbols: sortedSyms.length,
    matched_rx_bytes: rxSeg.pFilesz,
    uncovered_rx_bytes: 0,
    inter_symbol_padding_bytes: 0,
    trailing_padding_bytes: 0,
  };
}

function currentGitCommit() {
  const res = spawnSync("git", ["rev-parse", "HEAD"], { cwd: REPO_ROOT, encoding: "utf8" });
  return res.status === 0 ? res.stdout.trim() : "unknown";
}

export function findNoblePackBin() {
  if (process.env.NOBLE_PACK_BIN && fs.existsSync(process.env.NOBLE_PACK_BIN)) {
    return process.env.NOBLE_PACK_BIN;
  }
  const home = os.homedir();
  const candidates = [
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "release", "noble-pack"),
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "debug", "noble-pack"),
    path.join(REPO_ROOT, "target", "release", "noble-pack"),
    path.join(REPO_ROOT, "target", "debug", "noble-pack"),
    path.join(REPO_ROOT, "target", "noble-pack", "release", "noble-pack"),
    path.join(REPO_ROOT, "target", "noble-pack", "debug", "noble-pack"),
    path.join(REPO_ROOT, "tools", "noble-pack", "target", "release", "noble-pack"),
    path.join(REPO_ROOT, "tools", "noble-pack", "target", "debug", "noble-pack"),
    path.join(home, ".cargo-target", "release", "noble-pack"),
    path.join(home, ".cargo-target", "debug", "noble-pack"),
  ].filter((c) => Boolean(c) && fs.existsSync(c));
  if (candidates.length > 0) {
    candidates.sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs);
    return candidates[0];
  }
  const builtDir = path.join(REPO_ROOT, "target", "noble-pack");
  const build = spawnSync(
    process.env.NOBLE_CARGO_BIN || "cargo",
    ["build", "--offline", "--manifest-path", "tools/noble-pack/Cargo.toml"],
    { cwd: REPO_ROOT, env: { ...process.env, CARGO_TARGET_DIR: builtDir }, encoding: "utf8" },
  );
  const built = path.join(builtDir, "debug", "noble-pack");
  if (build.status === 0 && fs.existsSync(built)) return built;
  throw new Error(`noble-pack not found and offline build failed: ${build.stderr}`);
}

export function packLibNobleCryptoNpkg({
  soPath,
  manifestPath,
  outPath,
  witnessPath = null,
  approvalPath = null,
  noblePackBin = null,
}) {
  const packBin = noblePackBin || findNoblePackBin();
  const packArgs = [
    "pack",
    "--input", soPath,
    "--metadata", manifestPath,
  ];
  if (witnessPath) {
    packArgs.push("--witness", witnessPath);
  }
  if (approvalPath) {
    packArgs.push("--approval", approvalPath);
  }
  packArgs.push("--output", outPath);

  const run = spawnSync(packBin, packArgs, { encoding: "utf8" });
  if (run.status !== 0) {
    throw new Error(`noble-pack pack failed (exit=${run.status}): ${run.stdout}\n${run.stderr}`);
  }
  const packInfo = JSON.parse(run.stdout);
  const npkgBytes = new Uint8Array(fs.readFileSync(outPath));
  const npkgBlake3 = blake3Hex(npkgBytes);
  if (packInfo.npkg_blake3 && packInfo.npkg_blake3 !== npkgBlake3) {
    throw new Error(`noble-pack npkg_blake3 mismatch: reported ${packInfo.npkg_blake3} != actual ${npkgBlake3}`);
  }
  return { npkgPath: outPath, npkgBytes, npkgBlake3, packInfo };
}

export function buildLibNobleCrypto(outDir, options = {}) {
  fs.mkdirSync(outDir, { recursive: true });
  const specs = options.symbolOrder
    ? options.symbolOrder.map((name) => {
        const found = KERNEL_SPECS.find((s) => s.symbol === name);
        if (!found) throw new Error(`Unknown kernel symbol in symbolOrder: '${name}'`);
        return found;
      })
    : KERNEL_SPECS;

  if (specs.length !== KERNEL_SPECS.length) {
    throw new Error(`symbolOrder must include all ${KERNEL_SPECS.length} kernels`);
  }

  const kernels = specs.map((spec) => {
    const leanAbs = path.join(REPO_ROOT, spec.leanPath);
    const bytes = extractLeanChunks(leanAbs, spec.defName);
    const stackBoundBytes = extractLeanStaticStackBound(leanAbs, spec.progName, spec.planName ?? null);
    const nssaBytes = spec.nssaInline != null
      ? Buffer.from(spec.nssaInline, "utf8")
      : fs.readFileSync(path.join(REPO_ROOT, spec.nssaPath));
    return {
      ...spec,
      stackBoundBytes,
      bytes,
      artifact_blake3: blake3Hex(bytes),
      nssa_blake3: blake3Hex(nssaBytes),
    };
  });

  const { elf, textBytes, symbolLayout } = buildElf64SharedObject(kernels);
  const soBlake3 = blake3Hex(elf);
  const textBlake3 = blake3Hex(textBytes);

  // 4-Layer Content-Addressed Identity is canonical over sorted symbol specs so
  // layout-reordered verified revisions share the exact same spec_id/contract_id/abi_id.
  const canonicalSpecOrder = [...symbolLayout].sort((a, b) => a.symbol.localeCompare(b.symbol));
  const maxStackBytes = Math.max(...symbolLayout.map((s) => s.stackBoundBytes));
  const isaFeatures = new Set();
  for (const s of canonicalSpecOrder) {
    for (const feat of (s.isaRequired || "x86_64").split("+")) {
      if (feat && feat !== "x86_64") isaFeatures.add(feat);
    }
  }
  const orderedIsaFeatures = ["avx2", "bmi1", "avx512f", "avx512vl"].filter((f) => isaFeatures.has(f));
  for (const f of [...isaFeatures].sort()) {
    if (!orderedIsaFeatures.includes(f)) orderedIsaFeatures.push(f);
  }
  const aggregateIsaRequired = orderedIsaFeatures.length > 0
    ? `x86_64+${orderedIsaFeatures.join("+")}`
    : "x86_64";
  const specId = blake3Domain("noble-spec/v1", [
    "libnoble_crypto/v2",
    ...canonicalSpecOrder.map((s) => `${s.symbol}:${s.nssa_blake3}`),
  ]);
  const contractId = blake3Domain("noble-contract/v1", [
    specId,
    "x86_64-storeworld-4arg",
    "wx_clean:true",
    "zero_dt_needed:true",
    // Historical contract hash input: every RX byte belongs to a symbol.
    "zero_unverified_rx_bytes:true",
  ]);
  const abiId = blake3Domain("noble-abi/v1", [
    contractId,
    "x86_64-unknown-linux-gnu",
    "sysv_amd64",
    `isa_required:${aggregateIsaRequired}`,
    `max_stack_bytes:${maxStackBytes}`,
  ]);

  const soFilename = options.soFilename || "libnoble_crypto.so";
  const soPath = path.join(outDir, soFilename);
  fs.writeFileSync(soPath, elf);

  const manifest = {
    schema: "noble-crypto-so-manifest/v1",
    library_name: soFilename,
    git_commit: currentGitCommit(),
    // Shipping payloads authenticate exact bytes; they do not carry consumer-certified proofs.
    verification_tier: "AUTHENTICATED_BYTES",
    evidence_scope: "authenticated_bytes_no_consumer_certification",
    semantic_admission: false,
    isa_required: aggregateIsaRequired,
    kernel_count: symbolLayout.length,
    spec_id: specId,
    contract_id: contractId,
    abi_id: abiId,
    so_blake3: soBlake3,
    so_size_bytes: elf.length,
    text_vaddr: 0x1000,
    text_len_bytes: textBytes.length,
    text_blake3: textBlake3,
    uncovered_rx_bytes: 0,
    inter_symbol_padding_bytes: 0,
    trailing_padding_bytes: 0,
    max_stack_bound_bytes: maxStackBytes,
    elf_security: {
      elf_type: "ET_DYN",
      wx_clean: true,
      pt_load_count: 2,
      exec_pt_load_count: 1,
      dt_needed_count: 0,
      pt_interp_present: false,
      pt_tls_present: false,
      pt_gnu_stack_nx: true,
      pt_dynamic_mapped_equal: true,
      section_headers_present: true,
      ifunc_count: 0,
    },
    symbols: symbolLayout.map((s) => ({
      name: s.symbol,
      vaddr: s.vaddr,
      size_bytes: s.bytes.length,
      artifact_blake3: s.artifact_blake3,
      nssa_source: s.nssaPath,
      nssa_blake3: s.nssa_blake3,
      lean_proof: s.leanPath,
      lean_def: s.defName,
      lean_prog: s.progName,
      lean_plan: s.planName ?? null,
      isa_required: s.isaRequired || "x86_64",
      stack_bound_bytes: s.stackBoundBytes,
      verification_tier: "AUTHENTICATED_BYTES",
      evidence_scope: "authenticated_bytes_no_consumer_certification",
    })),
  };

  // Self-verify byte-for-byte identity & exact stack bounds against .lean proofs
  verifySoMatchesLeanProofs(elf, manifest);

  const manifestFilename = options.manifestFilename || "noble-crypto-manifest.json";
  const manifestPath = path.join(outDir, manifestFilename);
  fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n");

  const emitNpkg = options.emitNpkg !== false;
  let npkgPath = null;
  let npkgBytes = null;
  let npkgBlake3 = null;
  let npkgPackInfo = null;
  if (emitNpkg) {
    const npkgFilename = options.npkgFilename || "libnoble_crypto.npkg";
    const packed = packLibNobleCryptoNpkg({
      soPath,
      manifestPath,
      outPath: path.join(outDir, npkgFilename),
      witnessPath: options.witnessPath ?? null,
      approvalPath: options.approvalPath ?? null,
      noblePackBin: options.noblePackBin ?? null,
    });
    npkgPath = packed.npkgPath;
    npkgBytes = packed.npkgBytes;
    npkgBlake3 = packed.npkgBlake3;
    npkgPackInfo = packed.packInfo;
  }

  return {
    soPath,
    manifestPath,
    manifest,
    elf,
    textBytes,
    npkgPath,
    npkgBytes,
    npkgBlake3,
    npkgPackInfo,
  };
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  let outDir = null;
  let witnessPath = null;
  let approvalPath = null;
  let emitNpkg = true;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--out-dir" && args[i + 1]) {
      outDir = args[++i];
    } else if (args[i] === "--witness" && args[i + 1]) {
      witnessPath = args[++i];
    } else if (args[i] === "--approval" && args[i + 1]) {
      approvalPath = args[++i];
    } else if (args[i] === "--no-npkg") {
      emitNpkg = false;
    }
  }
  if (!outDir) {
    console.error(
      "Usage: bun tools/noble-crypto-so/build-so.mjs --out-dir <DIR> [--witness <FILE>] [--approval <FILE>] [--no-npkg]",
    );
    process.exit(2);
  }
  const { soPath, manifestPath, manifest, npkgPath, npkgBytes, npkgBlake3 } = buildLibNobleCrypto(outDir, {
    emitNpkg,
    witnessPath,
    approvalPath,
  });
  console.log(JSON.stringify({
    npkg_path: npkgPath,
    npkg_blake3: npkgBlake3,
    npkg_size_bytes: npkgBytes ? npkgBytes.length : null,
    so_path: soPath,
    manifest_path: manifestPath,
    git_commit: manifest.git_commit,
    kernel_count: manifest.kernel_count,
    isa_required: manifest.isa_required,
    abi_id: manifest.abi_id,
    so_blake3: manifest.so_blake3,
    so_size_bytes: manifest.so_size_bytes,
    text_len_bytes: manifest.text_len_bytes,
    uncovered_rx_bytes: manifest.uncovered_rx_bytes,
    semantic_admission: manifest.semantic_admission,
    inter_symbol_padding_bytes: manifest.inter_symbol_padding_bytes,
    trailing_padding_bytes: manifest.trailing_padding_bytes,
    max_stack_bound_bytes: manifest.max_stack_bound_bytes,
    symbols: manifest.symbols.map((s) => ({
      name: s.name,
      size_bytes: s.size_bytes,
      vaddr: `0x${s.vaddr.toString(16)}`,
      stack_bound_bytes: s.stack_bound_bytes,
      isa_required: s.isa_required,
    })),
  }, null, 2));
}
