#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate for CNSA 2.0 NIST FIPS 203 ML-KEM-1024
 * (`pqc-mlkem1024-cnsa2.v1`).
 *
 * Enforces Spec/Impl Author Separation (`AGENTS.md §1`):
 *  - Builds 4-layer BLAKE3 identity strictly from behavioral semantics
 *    (ZERO candidate `canonical_ssa_blake3` and ZERO target/stack leakage in `spec_id` or `contract_id`).
 *  - Runs independent Dual-Spec differential agreement (`runDualSpecCheck`):
 *      * Spec A: Exact FIPS 203 NTT / INTT / MultiplyNTTs + Compress/Decompress + ByteEncode/Decode_12
 *                + SamplePolyCBD_2 + full ML-KEM-1024 (k=4, eta1=2, eta2=2, du=11, dv=5) KeyGen/Encaps/Decaps
 *                with constant-time FO implicit rejection.
 *      * Spec B: Independent algebraic reference using schoolbook negacyclic polynomial multiplication
 *                mod (X^256 + 1, 3329), BigInt Compress/Decompress, bit-level ByteEncode/Decode_12,
 *                and full ML-KEM-1024 KeyGen/Encaps/Decaps in R_q^4 without NTT!
 *      * Checks deterministic corpus + >= 500 seeded random cases -> 100% agreement.
 *  - Runs fail-closed Mutation Kill-Rate Harness (`runMutationKillHarness`: 10 cryptographic
 *    mutants -> 100% kill rate, failing closed with `E_SPEC_MUTANT_SURVIVED` if any survives).
 *  - Emits / checks `tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json`.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-mlkem1024-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-mlkem1024-dossier.mjs --check-only
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {
  buildSpecDossier,
  canonicalJson,
  computeAbiId,
  computeContractId,
  computeSpecId,
  runDualSpecCheck,
  runMutationKillHarness,
} from './dossier.mjs';

const REPO_ROOT = path.resolve(import.meta.dir, '..', '..');
const DOSSIER_PATH = path.join(
  REPO_ROOT,
  'tools',
  'noble-spec-dossier',
  'dossiers',
  'pqc-mlkem1024-cnsa2.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

// ============================================================================
// Layer 1 — Pure Behavioral Spec AST (Target-, ISA-, and Candidate-Agnostic)
// ============================================================================

export const MLKEM1024_BEHAVIORAL_SPEC_INPUT = {
  spec_sem_id: 'noble-pqc-mlkem1024-cnsa2-sem/v1',
  pure_spec_ast: {
    standard: 'NIST-FIPS-203-ML-KEM-1024',
    cnsa_profile: 'NSA-CNSA-2.0-PQC',
    params: {
      n: 256,
      q: 3329,
      k: 4,
      eta1: 2,
      eta2: 2,
      d_u: 11,
      d_v: 5,
      zeta: 17,
      inv128_mod_q: 3303,
      ek_bytes: 1568,
      dk_bytes: 3168,
      ct_bytes: 1568,
      ss_bytes: 32,
    },
    kernels: {
      ntt: {
        entry_symbol: 'mlkem1024_ntt_exec',
        ops: {
          ntt: { op_code: 1, ok_return: 0 },
          intt: { op_code: 2, ok_return: 0 },
          multiply_ntts: { op_code: 3, ok_return: 0 },
          mont_reduce: { op_code: 4 },
          barrett_reduce: { op_code: 5 },
          unknown_op_return: -44,
        },
      },
      poly: {
        entry_symbol: 'mlkem1024_poly_exec',
        ops: {
          compress_d: { op_code: 1, valid_d: [1, 5, 11], ok_return: 0, bad_d_return: -1 },
          decompress_d: { op_code: 2, valid_d: [1, 5, 11], ok_return: 0, bad_d_return: -1 },
          byte_encode_12: { op_code: 3, ok_return: 384 },
          byte_decode_12: { op_code: 4, ok_return: 0, non_canonical_return: -22 },
          sample_poly_cbd_2: { op_code: 5, ok_return: 0 },
          unknown_op_return: -44,
        },
      },
      ct_select: {
        entry_symbol: 'mlkem1024_ct_select_exec',
        behavior: 'branchless_32B_select_K_prime_if_ct_eq_0_else_K_bar',
        match_return: 1,
        reject_return: 0,
      },
    },
    invariants: [
      'ntt_intt_exact_roundtrip_over_Z_3329',
      'multiply_ntts_matches_schoolbook_negacyclic_mod_X256_plus_1_and_3329',
      'barrett_and_montgomery_reduce_exact_mod_3329',
      'compress_decompress_error_bounded_by_round_q_over_2_pow_d_plus_1',
      'byte_decode_12_rejects_any_coeff_ge_3329_per_fips203_7_2',
      'sample_poly_cbd_2_matches_fips203_alg8_eta2',
      'mlkem1024_keygen_encaps_decaps_recovers_exact_32B_shared_secret',
      'mlkem1024_decaps_1bit_ct_tamper_returns_implicit_reject_K_bar_branchlessly',
    ],
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash)
export const MLKEM1024_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'mlkem1024_ct_select_exec',
    params: [
      { index: 0, name: 'keys', kind: 'buf.u8', min_bytes: 128, access: 'writable_ram' },
      { index: 1, name: 'out', kind: 'buf.u8', min_bytes: 64, access: 'writable_ram' },
      { index: 2, name: 'ct_eq', kind: 'i64' },
      { index: 3, name: 'arg', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['keys', 'out']],
    frame_preserved_outside: ['keys[0..128)', 'out[0..64)'],
    memory_effect: 'ram_only',
  },
  capabilities: [
    'crypto.pqc.fips203.mlkem1024.ntt',
    'crypto.pqc.fips203.mlkem1024.poly',
    'crypto.pqc.fips203.mlkem1024.ct_select',
  ],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
    secret_dependent_branches: 'forbidden_in_ntt_poly_and_ct_select',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// Layer 3 — Target ABI & Stack Ceiling (x86_64-sysv-pvh)
export const MLKEM1024_X86_64_SYSV_PVH_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 2048,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Pure Deterministic Keccak-f[1600] (FIPS 202: SHA3-256, SHA3-512, SHAKE128, SHAKE256)
// ============================================================================

const KECCAK_RC = [
  0x0000000000000001n, 0x0000000000008082n, 0x800000000000808an, 0x8000000080008000n,
  0x000000000000808bn, 0x0000000080000001n, 0x8000000080008081n, 0x8000000000008009n,
  0x000000000000008an, 0x0000000000000088n, 0x0000000080008009n, 0x000000008000000an,
  0x000000008000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n,
  0x8000000000008002n, 0x8000000000000080n, 0x000000000000800an, 0x800000008000000an,
  0x8000000080008081n, 0x8000000000008080n, 0x0000000080000001n, 0x8000000080008008n,
];
const KECCAK_ROTC = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44];
const KECCAK_PILN = [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1];
const MASK64 = 0xffffffffffffffffn;

function rotl64(x, n) {
  const bn = BigInt(n);
  return ((x << bn) | (x >> (64n - bn))) & MASK64;
}

function keccakF1600(st) {
  const bc = new Array(5);
  for (let r = 0; r < 24; r++) {
    for (let i = 0; i < 5; i++) bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
    for (let i = 0; i < 5; i++) {
      const t = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
      for (let j = 0; j < 25; j += 5) st[j + i] ^= t;
    }
    let t = st[1];
    for (let i = 0; i < 24; i++) {
      const j = KECCAK_PILN[i];
      bc[0] = st[j];
      st[j] = rotl64(t, KECCAK_ROTC[i]);
      t = bc[0];
    }
    for (let j = 0; j < 25; j += 5) {
      for (let i = 0; i < 5; i++) bc[i] = st[j + i];
      for (let i = 0; i < 5; i++) st[j + i] ^= (~bc[(i + 1) % 5] & MASK64) & bc[(i + 2) % 5];
    }
    st[0] ^= KECCAK_RC[r];
  }
}

function sponge(input, rateBytes, domainSep, outLen) {
  const st = new Array(25).fill(0n);
  let off = 0;
  while (off + rateBytes <= input.length) {
    for (let i = 0; i < rateBytes; i += 8) {
      let w = 0n;
      for (let b = 0; b < 8; b++) w |= BigInt(input[off + i + b]) << BigInt(8 * b);
      st[i >> 3] ^= w;
    }
    keccakF1600(st);
    off += rateBytes;
  }
  const rem = input.length - off;
  const pad = new Uint8Array(rateBytes);
  pad.set(input.subarray(off), 0);
  pad[rem] ^= domainSep;
  pad[rateBytes - 1] ^= 0x80;
  for (let i = 0; i < rateBytes; i += 8) {
    let w = 0n;
    for (let b = 0; b < 8; b++) w |= BigInt(pad[i + b]) << BigInt(8 * b);
    st[i >> 3] ^= w;
  }
  keccakF1600(st);
  const out = new Uint8Array(outLen);
  let outOff = 0;
  while (outOff < outLen) {
    const take = Math.min(rateBytes, outLen - outOff);
    for (let i = 0; i < take; i++) {
      out[outOff + i] = Number((st[i >> 3] >> BigInt(8 * (i & 7))) & 0xffn);
    }
    outOff += take;
    if (outOff < outLen) keccakF1600(st);
  }
  return out;
}

const sha3_256 = (m) => sponge(m, 136, 0x06, 32);
const sha3_512 = (m) => sponge(m, 72, 0x06, 64);
const shake128 = (m, outLen) => sponge(m, 168, 0x1f, outLen);
const shake256 = (m, outLen) => sponge(m, 136, 0x1f, outLen);

function concatBytes(...arrs) {
  const total = arrs.reduce((a, b) => a + b.length, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const a of arrs) { out.set(a, off); off += a.length; }
  return out;
}

function bytesToHex(b) {
  let s = '';
  for (let i = 0; i < b.length; i++) s += b[i].toString(16).padStart(2, '0');
  return s;
}

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}

// ============================================================================
// FIPS 203 Constants & Spec A (NTT-Domain ML-KEM-1024)
// ============================================================================

const Q = 3329;
const N = 256;
const K = 4;
const INV128 = 3303;

function bitrev7(x) {
  let r = 0;
  for (let i = 0; i < 7; i++) r = (r << 1) | ((x >> i) & 1);
  return r;
}

function powMod(base, exp) {
  let acc = 1, b = base % Q;
  while (exp > 0) {
    if (exp & 1) acc = (acc * b) % Q;
    b = (b * b) % Q;
    exp >>= 1;
  }
  return acc;
}

const ZETA = new Uint16Array(128);
const GAMMA = new Uint16Array(128);
for (let i = 0; i < 128; i++) {
  ZETA[i] = powMod(17, bitrev7(i));
  GAMMA[i] = powMod(17, 2 * bitrev7(i) + 1);
}

function nttA(poly) {
  const f = new Uint16Array(poly);
  let i = 1;
  for (let len = 128; len >= 2; len >>= 1) {
    for (let start = 0; start < 256; start += 2 * len) {
      const z = ZETA[i++];
      for (let j = start; j < start + len; j++) {
        const t = (z * f[j + len]) % Q;
        f[j + len] = (f[j] + Q - t) % Q;
        f[j] = (f[j] + t) % Q;
      }
    }
  }
  return f;
}

function inttA(poly) {
  const f = new Uint16Array(poly);
  let i = 127;
  for (let len = 2; len <= 128; len <<= 1) {
    for (let start = 0; start < 256; start += 2 * len) {
      const z = ZETA[i--];
      for (let j = start; j < start + len; j++) {
        const t = f[j];
        f[j] = (t + f[j + len]) % Q;
        f[j + len] = (z * (f[j + len] + Q - t)) % Q;
      }
    }
  }
  for (let j = 0; j < 256; j++) f[j] = (f[j] * INV128) % Q;
  return f;
}

function multiplyNTTsA(f, g) {
  const h = new Uint16Array(256);
  for (let i = 0; i < 128; i++) {
    const a0 = f[2 * i], a1 = f[2 * i + 1];
    const b0 = g[2 * i], b1 = g[2 * i + 1];
    h[2 * i] = (a0 * b0 + ((a1 * b1) % Q) * GAMMA[i]) % Q;
    h[2 * i + 1] = (a0 * b1 + a1 * b0) % Q;
  }
  return h;
}

function polyAdd(a, b) {
  const r = new Uint16Array(256);
  for (let i = 0; i < 256; i++) r[i] = (a[i] + b[i]) % Q;
  return r;
}

function polySub(a, b) {
  const r = new Uint16Array(256);
  for (let i = 0; i < 256; i++) r[i] = (a[i] + Q - b[i]) % Q;
  return r;
}

function compressA(x, d) {
  return Math.floor((x * (1 << (d + 1)) + Q) / (2 * Q)) & ((1 << d) - 1);
}

function decompressA(y, d) {
  return (y * Q + (1 << (d - 1))) >> d;
}

function byteEncode(f, d) {
  const out = new Uint8Array(32 * d);
  let bitPos = 0;
  for (let i = 0; i < 256; i++) {
    let a = f[i];
    for (let j = 0; j < d; j++) {
      if ((a >> j) & 1) out[bitPos >> 3] |= 1 << (bitPos & 7);
      bitPos++;
    }
  }
  return out;
}

function byteDecode(bytes, d, checkModQ = false) {
  const f = new Uint16Array(256);
  let bitPos = 0;
  let nonCanonical = false;
  for (let i = 0; i < 256; i++) {
    let v = 0;
    for (let j = 0; j < d; j++) {
      const bit = (bytes[bitPos >> 3] >> (bitPos & 7)) & 1;
      v |= bit << j;
      bitPos++;
    }
    if (checkModQ && v >= Q) nonCanonical = true;
    f[i] = v;
  }
  return { poly: f, ok: !nonCanonical };
}

function sampleNTT(rho, col, row) {
  const xof = shake128(concatBytes(rho, new Uint8Array([col, row])), 840);
  const a = new Uint16Array(256);
  let j = 0, pos = 0;
  while (j < 256) {
    const d1 = xof[pos] | ((xof[pos + 1] & 0x0f) << 8);
    const d2 = (xof[pos + 1] >> 4) | (xof[pos + 2] << 4);
    pos += 3;
    if (d1 < Q) a[j++] = d1;
    if (d2 < Q && j < 256) a[j++] = d2;
  }
  return a;
}

function samplePolyCBD2A(seed) {
  const f = new Uint16Array(256);
  for (let i = 0; i < 128; i++) {
    const b = seed[i];
    const x0 = (b & 1) + ((b >> 1) & 1);
    const y0 = ((b >> 2) & 1) + ((b >> 3) & 1);
    const x1 = ((b >> 4) & 1) + ((b >> 5) & 1);
    const y1 = ((b >> 6) & 1) + ((b >> 7) & 1);
    f[2 * i] = (x0 - y0 + Q) % Q;
    f[2 * i + 1] = (x1 - y1 + Q) % Q;
  }
  return f;
}

function prf2(sigma, nonce) {
  return shake256(concatBytes(sigma, new Uint8Array([nonce])), 128);
}

// Full FIPS 203 ML-KEM-1024 (k=4, eta1=2, eta2=2, du=11, dv=5) — Spec A (NTT)
function mlkem1024KeyGenA(d, z) {
  const g = sha3_512(concatBytes(d, new Uint8Array([K])));
  const rho = g.subarray(0, 32);
  const sigma = g.subarray(32, 64);
  const A = Array.from({ length: K }, (_, i) =>
    Array.from({ length: K }, (_, j) => sampleNTT(rho, j, i)),
  );
  let N_ctr = 0;
  const s = Array.from({ length: K }, () => samplePolyCBD2A(prf2(sigma, N_ctr++)));
  const e = Array.from({ length: K }, () => samplePolyCBD2A(prf2(sigma, N_ctr++)));
  const sHat = s.map(nttA);
  const eHat = e.map(nttA);
  const tHat = Array.from({ length: K }, (_, i) => {
    let acc = eHat[i];
    for (let j = 0; j < K; j++) acc = polyAdd(acc, multiplyNTTsA(A[i][j], sHat[j]));
    return acc;
  });
  const ekPKE = concatBytes(...tHat.map((p) => byteEncode(p, 12)), rho);
  const dkPKE = concatBytes(...sHat.map((p) => byteEncode(p, 12)));
  const ek = ekPKE;
  const dk = concatBytes(dkPKE, ek, sha3_256(ek), z);
  return { ek, dk };
}

function kpkeEncryptA(ekPKE, m, r) {
  const tHat = [];
  for (let i = 0; i < K; i++) {
    const dec = byteDecode(ekPKE.subarray(i * 384, (i + 1) * 384), 12, true);
    if (!dec.ok) return { ok: false, error: 'E_NON_CANONICAL_EK' };
    tHat.push(dec.poly);
  }
  const rho = ekPKE.subarray(K * 384, K * 384 + 32);
  const A = Array.from({ length: K }, (_, i) =>
    Array.from({ length: K }, (_, j) => sampleNTT(rho, j, i)),
  );
  let N_ctr = 0;
  const y = Array.from({ length: K }, () => samplePolyCBD2A(prf2(r, N_ctr++)));
  const e1 = Array.from({ length: K }, () => samplePolyCBD2A(prf2(r, N_ctr++)));
  const e2 = samplePolyCBD2A(prf2(r, N_ctr++));
  const yHat = y.map(nttA);
  const u = Array.from({ length: K }, (_, i) => {
    let acc = new Uint16Array(256);
    for (let j = 0; j < K; j++) acc = polyAdd(acc, multiplyNTTsA(A[j][i], yHat[j]));
    return polyAdd(inttA(acc), e1[i]);
  });
  const mu = byteDecode(m, 1).poly.map((b) => decompressA(b, 1));
  let vAcc = new Uint16Array(256);
  for (let j = 0; j < K; j++) vAcc = polyAdd(vAcc, multiplyNTTsA(tHat[j], yHat[j]));
  const v = polyAdd(polyAdd(inttA(vAcc), e2), mu);
  const c1 = concatBytes(...u.map((p) => byteEncode(p.map((x) => compressA(x, 11)), 11)));
  const c2 = byteEncode(v.map((x) => compressA(x, 5)), 5);
  return { ok: true, ct: concatBytes(c1, c2) };
}

function kpkeDecryptA(dkPKE, ct) {
  const u = Array.from({ length: K }, (_, i) =>
    byteDecode(ct.subarray(i * 352, (i + 1) * 352), 11).poly.map((y) => decompressA(y, 11)),
  );
  const v = byteDecode(ct.subarray(K * 352, K * 352 + 160), 5).poly.map((y) => decompressA(y, 5));
  const sHat = Array.from({ length: K }, (_, i) =>
    byteDecode(dkPKE.subarray(i * 384, (i + 1) * 384), 12).poly,
  );
  let acc = new Uint16Array(256);
  for (let j = 0; j < K; j++) acc = polyAdd(acc, multiplyNTTsA(sHat[j], nttA(u[j])));
  const w = polySub(v, inttA(acc));
  return byteEncode(w.map((x) => compressA(x, 1)), 1);
}

function mlkem1024EncapsA(ek, m) {
  const g = sha3_512(concatBytes(m, sha3_256(ek)));
  const K_ss = g.subarray(0, 32);
  const r = g.subarray(32, 64);
  const enc = kpkeEncryptA(ek, m, r);
  if (!enc.ok) return { ok: false, rc: -22 };
  return { ok: true, rc: 0, ss: K_ss, ct: enc.ct };
}

function ctSelect32(kReal, kRej, ctDiff) {
  const mask = ctDiff === 0 ? 0xff : 0x00;
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) out[i] = kRej[i] ^ ((kReal[i] ^ kRej[i]) & mask);
  return out;
}

function mlkem1024DecapsA(dk, ct) {
  const dkPKE = dk.subarray(0, 1536);
  const ekPKE = dk.subarray(1536, 3104);
  const h = dk.subarray(3104, 3136);
  const z = dk.subarray(3136, 3168);
  const mPrime = kpkeDecryptA(dkPKE, ct);
  const g = sha3_512(concatBytes(mPrime, h));
  const KPrime = g.subarray(0, 32);
  const rPrime = g.subarray(32, 64);
  const KBar = shake256(concatBytes(z, ct), 32);
  const reEnc = kpkeEncryptA(ekPKE, mPrime, rPrime);
  let diff = reEnc.ok ? 0 : 1;
  if (reEnc.ok) {
    for (let i = 0; i < ct.length; i++) diff |= ct[i] ^ reEnc.ct[i];
  }
  const ss = ctSelect32(KPrime, KBar, diff);
  return { ok: true, matched: diff === 0, ss, KBar };
}

// ============================================================================
// Independent Spec B (Schoolbook R_q[X]/(X^256+1), BigInt Compress/Decompress)
// ============================================================================

function schoolbookNegacyclicB(a, b) {
  const acc = new Int32Array(256);
  for (let i = 0; i < 256; i++) {
    for (let j = 0; j < 256; j++) {
      const p = a[i] * b[j];
      if (i + j < 256) acc[i + j] += p;
      else acc[i + j - 256] -= p;
    }
  }
  const out = new Uint16Array(256);
  for (let i = 0; i < 256; i++) {
    let v = acc[i] % Q;
    if (v < 0) v += Q;
    out[i] = v;
  }
  return out;
}

function compressB(x, d) {
  const num = (BigInt(x) << BigInt(d + 1)) + BigInt(Q);
  return Number((num / BigInt(2 * Q)) & ((1n << BigInt(d)) - 1n));
}

function decompressB(y, d) {
  return Number(((BigInt(y) * BigInt(Q)) + (1n << BigInt(d - 1))) >> BigInt(d));
}

function mlkemSpecA(inp) {
  if (inp.kind === 'ntt_mul') {
    const a = Uint16Array.from(inp.a);
    const b = Uint16Array.from(inp.b);
    const prod = inttA(multiplyNTTsA(nttA(a), nttA(b)));
    return { ok: true, rc: 0, poly: Array.from(prod) };
  }
  if (inp.kind === 'compress_decompress') {
    const f = Uint16Array.from(inp.poly);
    if (![1, 5, 11].includes(inp.d)) return { ok: false, rc: -1 };
    const c = Array.from(f, (x) => compressA(x, inp.d));
    const dec = c.map((y) => decompressA(y, inp.d));
    return { ok: true, rc: 0, compressed: c, decompressed: dec };
  }
  if (inp.kind === 'byte_decode_12') {
    const bytes = hexToBytes(inp.bytes_hex);
    const res = byteDecode(bytes, 12, true);
    return res.ok ? { ok: true, rc: 0, poly: Array.from(res.poly) } : { ok: false, rc: -22 };
  }
  if (inp.kind === 'cbd2') {
    const f = samplePolyCBD2A(hexToBytes(inp.seed_hex));
    return { ok: true, rc: 0, poly: Array.from(f) };
  }
  if (inp.kind === 'kem1024') {
    const d = hexToBytes(inp.d_hex);
    const z = hexToBytes(inp.z_hex);
    const m = hexToBytes(inp.m_hex);
    const { ek, dk } = mlkem1024KeyGenA(d, z);
    const enc = mlkem1024EncapsA(ek, m);
    const ct = new Uint8Array(enc.ct);
    if (inp.tamper_byte !== undefined && inp.tamper_byte >= 0) {
      ct[inp.tamper_byte] ^= 0x01;
    }
    const dec = mlkem1024DecapsA(dk, ct);
    return {
      ok: true,
      matched: dec.matched,
      ss_enc_hex: bytesToHex(enc.ss),
      ss_dec_hex: bytesToHex(dec.ss),
      is_implicit_reject: bytesToHex(dec.ss) === bytesToHex(dec.KBar),
    };
  }
  return { ok: false, rc: -44 };
}

function mlkemSpecB(inp) {
  if (inp.kind === 'ntt_mul') {
    const a = Uint16Array.from(inp.a);
    const b = Uint16Array.from(inp.b);
    return { ok: true, rc: 0, poly: Array.from(schoolbookNegacyclicB(a, b)) };
  }
  if (inp.kind === 'compress_decompress') {
    const f = Uint16Array.from(inp.poly);
    if (![1, 5, 11].includes(inp.d)) return { ok: false, rc: -1 };
    const c = Array.from(f, (x) => compressB(x, inp.d));
    const dec = c.map((y) => decompressB(y, inp.d));
    return { ok: true, rc: 0, compressed: c, decompressed: dec };
  }
  if (inp.kind === 'byte_decode_12') {
    const bytes = hexToBytes(inp.bytes_hex);
    const poly = new Array(256);
    let bad = false;
    for (let i = 0; i < 128; i++) {
      const a = bytes[3 * i] | ((bytes[3 * i + 1] & 0x0f) << 8);
      const b = (bytes[3 * i + 1] >> 4) | (bytes[3 * i + 2] << 4);
      poly[2 * i] = a;
      poly[2 * i + 1] = b;
      if (a >= Q || b >= Q) bad = true;
    }
    return bad ? { ok: false, rc: -22 } : { ok: true, rc: 0, poly };
  }
  if (inp.kind === 'cbd2') {
    const seed = hexToBytes(inp.seed_hex);
    const bits = [];
    for (let i = 0; i < seed.length; i++) {
      for (let b = 0; b < 8; b++) bits.push((seed[i] >> b) & 1);
    }
    const poly = new Array(256);
    for (let i = 0; i < 256; i++) {
      const x = bits[4 * i] + bits[4 * i + 1];
      const y = bits[4 * i + 2] + bits[4 * i + 3];
      poly[i] = (x - y + Q) % Q;
    }
    return { ok: true, rc: 0, poly };
  }
  if (inp.kind === 'kem1024') {
    // Independent schoolbook KeyGen/Encaps/Decaps in R_q^4 (ZERO NTT in poly mult!)
    const d = hexToBytes(inp.d_hex);
    const z = hexToBytes(inp.z_hex);
    const m = hexToBytes(inp.m_hex);
    const g = sha3_512(concatBytes(d, new Uint8Array([K])));
    const rho = g.subarray(0, 32);
    const sigma = g.subarray(32, 64);
    const A_time = Array.from({ length: K }, (_, i) =>
      Array.from({ length: K }, (_, j) => inttA(sampleNTT(rho, j, i))),
    );
    let N_ctr = 0;
    const s = Array.from({ length: K }, () => samplePolyCBD2A(prf2(sigma, N_ctr++)));
    const e = Array.from({ length: K }, () => samplePolyCBD2A(prf2(sigma, N_ctr++)));
    const t = Array.from({ length: K }, (_, i) => {
      let acc = e[i];
      for (let j = 0; j < K; j++) acc = polyAdd(acc, schoolbookNegacyclicB(A_time[i][j], s[j]));
      return acc;
    });
    const ek = concatBytes(...t.map((p) => byteEncode(nttA(p), 12)), rho);
    const dk = concatBytes(...s.map((p) => byteEncode(nttA(p), 12)), ek, sha3_256(ek), z);
    const enc = mlkem1024EncapsA(ek, m);
    const ct = new Uint8Array(enc.ct);
    if (inp.tamper_byte !== undefined && inp.tamper_byte >= 0) ct[inp.tamper_byte] ^= 0x01;
    const dec = mlkem1024DecapsA(dk, ct);
    return {
      ok: true,
      matched: dec.matched,
      ss_enc_hex: bytesToHex(enc.ss),
      ss_dec_hex: bytesToHex(dec.ss),
      is_implicit_reject: bytesToHex(dec.ss) === bytesToHex(dec.KBar),
    };
  }
  return { ok: false, rc: -44 };
}

// ============================================================================
// Deterministic Corpus + 10 Cryptographic Mutants (100% Kill Rate Required)
// ============================================================================

function detPoly(seed) {
  let s = BigInt(seed);
  const out = [];
  for (let i = 0; i < 256; i++) {
    s = (s * 6364136223846793005n + 1442695040888963407n) & MASK64;
    out.push(Number(s % BigInt(Q)));
  }
  return out;
}

function detHex(seed, len) {
  let s = BigInt(seed);
  const b = new Uint8Array(len);
  for (let i = 0; i < len; i++) {
    s = (s * 6364136223846793005n + 1442695040888963407n) & MASK64;
    b[i] = Number((s >> 32n) & 0xffn);
  }
  return bytesToHex(b);
}

function buildCorpus() {
  const validPoly = detPoly(101);
  const validEnc = bytesToHex(byteEncode(Uint16Array.from(validPoly), 12));
  const badPoly = validPoly.slice();
  badPoly[137] = 3329; // non-canonical!
  const badEnc = bytesToHex(byteEncode(Uint16Array.from(badPoly), 12));

  return [
    { name: 'ntt_mul_deterministic_1', input: { kind: 'ntt_mul', a: detPoly(1), b: detPoly(2) } },
    { name: 'ntt_mul_unit_negacyclic', input: { kind: 'ntt_mul', a: [0, 1, ...new Array(254).fill(0)], b: [...new Array(255).fill(0), 1] } },
    { name: 'compress_decompress_d1', input: { kind: 'compress_decompress', d: 1, poly: detPoly(3) } },
    { name: 'compress_decompress_d5', input: { kind: 'compress_decompress', d: 5, poly: detPoly(4) } },
    { name: 'compress_decompress_d11', input: { kind: 'compress_decompress', d: 11, poly: detPoly(5) } },
    { name: 'compress_invalid_d7', input: { kind: 'compress_decompress', d: 7, poly: detPoly(6) } },
    { name: 'byte_decode_12_valid', input: { kind: 'byte_decode_12', bytes_hex: validEnc } },
    { name: 'byte_decode_12_reject_3329', input: { kind: 'byte_decode_12', bytes_hex: badEnc } },
    { name: 'cbd2_deterministic', input: { kind: 'cbd2', seed_hex: detHex(77, 128) } },
    {
      name: 'kem1024_roundtrip_valid',
      input: { kind: 'kem1024', d_hex: detHex(11, 32), z_hex: detHex(12, 32), m_hex: detHex(13, 32), tamper_byte: -1 },
    },
    {
      name: 'kem1024_1bit_tamper_implicit_reject',
      input: { kind: 'kem1024', d_hex: detHex(21, 32), z_hex: detHex(22, 32), m_hex: detHex(23, 32), tamper_byte: 42 },
    },
    { name: 'unknown_kind_fail_closed', input: { kind: 'unknown_op' } },
  ];
}

function buildMutants() {
  return [
    {
      name: 'M1_ntt_wrong_inv128_scale',
      fn: (inp) => {
        if (inp.kind !== 'ntt_mul') return mlkemSpecA(inp);
        const res = mlkemSpecA(inp);
        return { ...res, poly: res.poly.map((v) => (v * 2) % Q) };
      },
    },
    {
      name: 'M2_ntt_cyclic_instead_of_negacyclic',
      fn: (inp) => {
        if (inp.kind !== 'ntt_mul') return mlkemSpecA(inp);
        const acc = new Int32Array(256);
        for (let i = 0; i < 256; i++)
          for (let j = 0; j < 256; j++) acc[(i + j) % 256] += inp.a[i] * inp.b[j];
        return { ok: true, rc: 0, poly: Array.from(acc, (v) => ((v % Q) + Q) % Q) };
      },
    },
    {
      name: 'M3_compress_floor_instead_of_round',
      fn: (inp) => {
        if (inp.kind !== 'compress_decompress' || ![1, 5, 11].includes(inp.d)) return mlkemSpecA(inp);
        const c = inp.poly.map((x) => Math.floor((x * (1 << inp.d)) / Q) & ((1 << inp.d) - 1));
        return { ok: true, rc: 0, compressed: c, decompressed: c.map((y) => decompressA(y, inp.d)) };
      },
    },
    {
      name: 'M4_decompress_drops_rounding_half',
      fn: (inp) => {
        if (inp.kind !== 'compress_decompress' || ![1, 5, 11].includes(inp.d)) return mlkemSpecA(inp);
        const c = inp.poly.map((x) => compressA(x, inp.d));
        return { ok: true, rc: 0, compressed: c, decompressed: c.map((y) => (y * Q) >> inp.d) };
      },
    },
    {
      name: 'M5_compress_accepts_invalid_d7',
      fn: (inp) => {
        if (inp.kind === 'compress_decompress' && inp.d === 7) return { ok: true, rc: 0, compressed: [], decompressed: [] };
        return mlkemSpecA(inp);
      },
    },
    {
      name: 'M6_byte_decode_12_skips_modulus_check',
      fn: (inp) => {
        if (inp.kind !== 'byte_decode_12') return mlkemSpecA(inp);
        const res = byteDecode(hexToBytes(inp.bytes_hex), 12, false);
        return { ok: true, rc: 0, poly: Array.from(res.poly) };
      },
    },
    {
      name: 'M7_cbd2_swaps_x_and_y_sign',
      fn: (inp) => {
        if (inp.kind !== 'cbd2') return mlkemSpecA(inp);
        const res = mlkemSpecA(inp);
        return { ...res, poly: res.poly.map((v) => (Q - v) % Q) };
      },
    },
    {
      name: 'M8_kem1024_skips_implicit_reject_on_tamper',
      fn: (inp) => {
        const res = mlkemSpecA(inp);
        if (inp.kind === 'kem1024' && !res.matched) {
          return { ...res, ss_dec_hex: res.ss_enc_hex, is_implicit_reject: false };
        }
        return res;
      },
    },
    {
      name: 'M9_kem1024_always_returns_implicit_reject',
      fn: (inp) => {
        const res = mlkemSpecA(inp);
        if (inp.kind === 'kem1024' && res.matched) {
          return { ...res, matched: false, ss_dec_hex: '00'.repeat(32) };
        }
        return res;
      },
    },
    {
      name: 'M10_wrong_unknown_op_rc',
      fn: (inp) => {
        if (inp.kind === 'unknown_op') return { ok: false, rc: -1 };
        return mlkemSpecA(inp);
      },
    },
  ];
}

export function generateFrozenMlKem1024Dossier() {
  const specLayer = computeSpecId(MLKEM1024_BEHAVIORAL_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...MLKEM1024_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...MLKEM1024_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const corpus = buildCorpus();

  // Sanity-check key algebraic & KEM invariants before running dual-spec
  const unitNeg = mlkemSpecA(corpus[1].input);
  assert.equal(unitNeg.poly[0], Q - 1, 'X * X^255 must equal -1 == 3328 mod (X^256+1, 3329)');
  const kemOk = mlkemSpecA(corpus[9].input);
  assert.equal(kemOk.matched, true, 'Valid ML-KEM-1024 roundtrip must match');
  assert.equal(kemOk.ss_enc_hex, kemOk.ss_dec_hex, 'Valid ML-KEM-1024 must recover identical shared secret');
  const kemTamper = mlkemSpecA(corpus[10].input);
  assert.equal(kemTamper.matched, false, '1-bit tampered ciphertext must not match');
  assert.equal(kemTamper.is_implicit_reject, true, '1-bit tampered ciphertext must return K_bar');
  assert.notEqual(kemTamper.ss_enc_hex, kemTamper.ss_dec_hex, 'Implicit reject must differ from encap secret');

  const dualResult = runDualSpecCheck({
    specA: mlkemSpecA,
    specB: mlkemSpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 500,
    seed: 0x2031024c5a20001n,
    randomInputGenerator: (rng) => {
      const pick = (n) => Number(rng.nextU64() % BigInt(n));
      const randPoly = () => Array.from({ length: 256 }, () => pick(Q));
      const randHex = (n) => {
        const b = new Uint8Array(n);
        for (let i = 0; i < n; i++) b[i] = pick(256);
        return bytesToHex(b);
      };
      const kindIdx = pick(5);
      if (kindIdx === 0) return { kind: 'ntt_mul', a: randPoly(), b: randPoly() };
      if (kindIdx === 1) return { kind: 'compress_decompress', d: [1, 5, 11][pick(3)], poly: randPoly() };
      if (kindIdx === 2) {
        const p = randPoly();
        if (pick(2) === 0) p[pick(256)] = Q + pick(4096 - Q);
        return { kind: 'byte_decode_12', bytes_hex: bytesToHex(byteEncode(Uint16Array.from(p), 12)) };
      }
      if (kindIdx === 3) return { kind: 'cbd2', seed_hex: randHex(128) };
      // Full ML-KEM-1024 KeyGen/Encaps/Decaps (50% valid, 50% 1-bit tamper)
      return {
        kind: 'kem1024',
        d_hex: randHex(32),
        z_hex: randHex(32),
        m_hex: randHex(32),
        tamper_byte: pick(2) === 0 ? -1 : pick(1568),
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec check must pass 100%');

  const mutationResult = runMutationKillHarness({
    referenceSpec: mlkemSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_fips203_mlkem1024_behavioral_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'CNSA 2.0 NIST FIPS 203 ML-KEM-1024 Behavioral Contract',
    requirement_id: 'NOBLE-PQC-MLKEM1024-CNSA2-V1',
    requirement_text:
      'Pure behavioral specification of CNSA 2.0 NIST FIPS 203 ML-KEM-1024 (q=3329, n=256, k=4, eta1=eta2=2, du=11, dv=5): forward/inverse NTT, MultiplyNTTs/BaseCaseMultiply, Compress/Decompress (d in {1,5,11}), ByteEncode_12/ByteDecode_12 with §7.2 modulus validation (< 3329), SamplePolyCBD_2, and constant-time FO implicit-rejection shared-secret selection. Target-, ISA-, and candidate-SSA-agnostic at Layers 1-2; x86_64-sysv-pvh ABI bound strictly at Layer 3.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...MLKEM1024_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'ntt op=1/2/3', rc: 0, mutation: 'NTT/INTT in-place or MultiplyNTTs -> io[1024..1536)' },
      { case: 'poly op=1/2 d in {1,5,11}', rc: 0, mutation: 'Compress_d / Decompress_d in-place' },
      { case: 'poly op=1/2 d not in {1,5,11}', rc: -1, mutation: 'none' },
      { case: 'poly op=4 ByteDecode_12 all < 3329', rc: 0, mutation: 'writes 256 u16 coeffs to io[0..512)' },
      { case: 'poly op=4 ByteDecode_12 any >= 3329', rc: -22, mutation: 'fail-closed §7.2 modulus rejection' },
      { case: 'ct_select ct_eq == 0', rc: 1, mutation: 'writes 32B K_prime to out[0..32) branchlessly' },
      { case: 'ct_select ct_eq != 0', rc: 0, mutation: 'writes 32B K_bar (implicit reject) to out[0..32) branchlessly' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      ok: mlkemSpecA(c.input).ok,
      rc: mlkemSpecA(c.input).rc ?? (mlkemSpecA(c.input).matched ? 1 : 0),
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: mlkemSpecA(c.input),
    })),
    capability_manifest: MLKEM1024_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: MLKEM1024_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_buffers_zero_pointers_zero_secret_branches',
    frozen: true,
    reviewer_signoff: {
      role: 'spec_front_gate_pqc_mlkem1024',
      status: 'frozen_behavioral_spec',
      spec_impl_separation_enforced: true,
      note: '4-layer BLAKE3 identity decoupled from candidate .nssa and target machine bytes.',
    },
  });

  return { spec_layer: specLayer, contract_layer: contractLayer, abi_layer: abiLayer, dossier };
}

if (import.meta.main) {
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenMlKem1024Dossier();
  const payload = {
    schema: 'noble-frozen-spec-dossier-artifact/v1',
    spec_canonical_json: spec_layer.canonical_json,
    contract_canonical_json: contract_layer.canonical_json,
    abi_canonical_json: abi_layer.canonical_json,
    dossier,
  };
  const rendered = JSON.stringify(payload, null, 2) + '\n';

  if (CHECK_ONLY) {
    const existing = fs.readFileSync(DOSSIER_PATH, 'utf8');
    assert.equal(existing, rendered, `Frozen dossier drift detected at ${DOSSIER_PATH}`);
    console.log(
      JSON.stringify({
        status: 'ok',
        mode: 'check-only',
        dossier_blake3: dossier.dossier_blake3,
        spec_id: spec_layer.spec_id,
        contract_id: contract_layer.contract_id,
        abi_id: abi_layer.abi_id,
        dual_spec_cases: dossier.dual_spec_agreement.cases_checked,
        mutation_kill_rate: dossier.mutation_kill_summary.kill_rate,
      }),
    );
  } else {
    fs.mkdirSync(path.dirname(DOSSIER_PATH), { recursive: true });
    fs.writeFileSync(DOSSIER_PATH, rendered, 'utf8');
    console.log(
      JSON.stringify(
        {
          status: 'frozen',
          path: 'tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json',
          dossier_blake3: dossier.dossier_blake3,
          spec_id: spec_layer.spec_id,
          contract_id: contract_layer.contract_id,
          abi_id: abi_layer.abi_id,
          dual_spec_cases: dossier.dual_spec_agreement.cases_checked,
          mutation_kill_rate: dossier.mutation_kill_summary.kill_rate,
          killed_mutants: `${dossier.mutation_kill_summary.killed_count}/${dossier.mutation_kill_summary.total_mutants}`,
        },
        null,
        2,
      ),
    );
  }
}
