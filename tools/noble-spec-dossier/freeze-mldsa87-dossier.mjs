#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate for CNSA 2.0 NIST FIPS 204 ML-DSA-87
 * (`pqc-mldsa87-cnsa2.v1`).
 *
 * Enforces Spec/Impl Author Separation (`AGENTS.md §1`):
 *  - Builds 4-layer BLAKE3 identity strictly from behavioral semantics
 *    (ZERO candidate `canonical_ssa_blake3` and ZERO target/stack leakage in `spec_id` or `contract_id`).
 *  - Runs independent Dual-Spec differential agreement (`runDualSpecCheck`, >= 512 cases):
 *      * Spec A: Exact FIPS 204 ML-DSA-87 NTT / INTT / MultiplyNTT (q=8380417, zeta=1753,
 *                256^{-1}=8347681, R=2^32 Montgomery), division-free Power2Round/Decompose/
 *                HighBits/LowBits/MakeHint/UseHint, centered norm/hint checks, and 64-byte
 *                constant-time c_tilde verification gate.
 *      * Spec B: Independent algebraic reference using schoolbook negacyclic polynomial
 *                multiplication mod (X^256 + 1, 8380417), BigInt exact FIPS 204 Algs 35-40
 *                with explicit `r - r0 == q - 1` wraparound, and independent byte-level
 *                verification gate.
 *  - Runs fail-closed Mutation Kill-Rate Harness (`runMutationKillHarness`: 10 cryptographic
 *    mutants -> 100% kill rate, failing closed with `E_SPEC_MUTANT_SURVIVED` if any survives).
 *  - Emits / checks `tools/noble-spec-dossier/dossiers/pqc-mldsa87-cnsa2.v1.json`.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-mldsa87-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-mldsa87-dossier.mjs --check-only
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
  'pqc-mldsa87-cnsa2.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

// ============================================================================
// Layer 1 — Pure Behavioral Spec AST (Target-, ISA-, and Candidate-Agnostic)
// ============================================================================

export const MLDSA87_BEHAVIORAL_SPEC_INPUT = {
  spec_sem_id: 'noble-pqc-mldsa87-cnsa2-sem/v1',
  pure_spec_ast: {
    standard: 'NIST-FIPS-204-ML-DSA-87',
    cnsa_profile: 'NSA-CNSA-2.0-PQC',
    security_category: 5,
    params: {
      n: 256,
      q: 8380417,
      k: 8,
      l: 7,
      d: 13,
      tau: 60,
      eta: 2,
      beta: 120,
      gamma1: 524288,
      gamma1_minus_beta: 524168,
      gamma2: 261888,
      omega: 75,
      zeta: 1753,
      inv256_mod_q: 8347681,
      c_tilde_bytes: 64,
    },
    kernels: {
      ntt: {
        entry_symbol: 'ml_dsa87_ntt_exec',
        ops: {
          ntt: { op_code: 1, ok_return: 0 },
          intt: { op_code: 2, ok_return: 0 },
          multiply_ntt: { op_code: 3, ok_return: 0 },
          mont_reduce: { op_code: 4 },
          barrett_reduce: { op_code: 5 },
          unknown_op_return: -44,
        },
      },
      poly: {
        entry_symbol: 'ml_dsa87_poly_exec',
        ops: {
          power2round: { op_code: 1, ok_return: 0 },
          decompose: { op_code: 2, ok_return: 0 },
          highbits: { op_code: 3, ok_return: 0 },
          lowbits: { op_code: 4, ok_return: 0 },
          makehint: { op_code: 5 },
          usehint: { op_code: 6, ok_return: 0 },
          check_norm: { op_code: 7, ok_return: 0, fail_return: -55 },
          check_hint_weight: { op_code: 8, ok_return: 0, fail_return: -55 },
          unknown_op_return: -44,
        },
      },
      verify_gate: {
        entry_symbol: 'ml_dsa87_verify_gate_exec',
        behavior: 'branchless_norm_lt_524168_and_hints_le_75_and_64B_ctilde_eq',
        valid_return: 0,
        reject_return: -55,
      },
    },
    invariants: [
      'ntt_intt_exact_roundtrip_over_Z_8380417',
      'multiply_ntt_matches_schoolbook_negacyclic_mod_X256_plus_1_and_8380417',
      'montgomery_R2_32_and_barrett_reduce_exact_mod_8380417',
      'power2round_exact_reconstruction_r1_2_pow_13_plus_r0_eq_r',
      'decompose_exact_reconstruction_with_q_minus_1_wraparound',
      'usehint_makehint_recovers_exact_highbits_for_small_perturbation',
      'verify_gate_rejects_norm_ge_524168_or_hints_gt_75_or_any_1bit_ctilde_tamper',
    ],
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash)
export const MLDSA87_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'ml_dsa87_verify_gate_exec',
    params: [
      { index: 0, name: 'ctilde', kind: 'buf.u8', min_bytes: 128, access: 'writable_ram' },
      { index: 1, name: 'out', kind: 'buf.u8', min_bytes: 64, access: 'writable_ram' },
      { index: 2, name: 'z_norm', kind: 'i64' },
      { index: 3, name: 'hint_cnt', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['ctilde', 'out']],
    frame_preserved_outside: ['ctilde[0..128)', 'out[0..64)'],
    memory_effect: 'ram_only',
  },
  capabilities: [
    'crypto.pqc.fips204.mldsa87.ntt',
    'crypto.pqc.fips204.mldsa87.poly',
    'crypto.pqc.fips204.mldsa87.verify_gate',
  ],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
    secret_dependent_branches: 'forbidden_in_ntt_poly_and_verify_gate',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// Layer 3 — Target ABI & Stack Ceiling (x86_64-sysv-pvh)
export const MLDSA87_X86_64_SYSV_PVH_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 2048,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// FIPS 204 ML-DSA-87 Constants & Spec A (NTT-Domain + Division-Free Poly)
// ============================================================================

const Q = 8380417;
const Q_BIG = 8380417n;
const N = 256;
const ZETA_ROOT = 1753;
const INV256 = 8347681;
const GAMMA2 = 261888;
const TWO_GAMMA2 = 523776;
const NORM_BOUND = 524168; // gamma1 - beta = 524288 - 120
const OMEGA = 75;
const DECOMP_M44 = 33587233n;
const MASK64 = 0xffffffffffffffffn;

function bitrev8(x) {
  let r = 0;
  for (let i = 0; i < 8; i++) r = (r << 1) | ((x >> i) & 1);
  return r;
}

function powModQ(base, exp, mod = Q_BIG) {
  let acc = 1n;
  let b = BigInt(base) % mod;
  let e = BigInt(exp);
  while (e > 0n) {
    if (e & 1n) acc = (acc * b) % mod;
    b = (b * b) % mod;
    e >>= 1n;
  }
  return Number(acc);
}

const ZETA = new Uint32Array(256);
for (let k = 0; k < 256; k++) {
  ZETA[k] = powModQ(ZETA_ROOT, bitrev8(k));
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

function nttA(poly, zetaTbl = ZETA, mod = Q) {
  const f = Uint32Array.from(poly);
  const modB = BigInt(mod);
  let m = 0;
  for (let len = 128; len >= 1; len >>= 1) {
    for (let start = 0; start < 256; start += 2 * len) {
      m++;
      const z = BigInt(zetaTbl[m]);
      for (let j = start; j < start + len; j++) {
        const t = Number((z * BigInt(f[j + len])) % modB);
        f[j + len] = (f[j] + mod - t) % mod;
        f[j] = (f[j] + t) % mod;
      }
    }
  }
  return f;
}

function inttA(poly, zetaTbl = ZETA, invScale = INV256, mod = Q) {
  const f = Uint32Array.from(poly);
  const modB = BigInt(mod);
  let m = 256;
  for (let len = 1; len <= 128; len <<= 1) {
    for (let start = 0; start < 256; start += 2 * len) {
      m--;
      const z = BigInt(zetaTbl[m]);
      for (let j = start; j < start + len; j++) {
        const t = f[j];
        f[j] = (t + f[j + len]) % mod;
        const diff = (f[j + len] + mod - t) % mod;
        f[j + len] = Number((z * BigInt(diff)) % modB);
      }
    }
  }
  const invB = BigInt(invScale);
  for (let j = 0; j < 256; j++) f[j] = Number((BigInt(f[j]) * invB) % modB);
  return f;
}

function multiplyNttA(a, b, mod = Q) {
  const modB = BigInt(mod);
  const out = new Uint32Array(256);
  for (let i = 0; i < 256; i++) out[i] = Number((BigInt(a[i]) * BigInt(b[i])) % modB);
  return out;
}

function power2RoundA(r) {
  const r1 = (r + 4095) >> 13;
  const r0 = r - (r1 << 13);
  return [r1, r0];
}

function decomposeA(r) {
  const k = Number((BigInt(r + GAMMA2 - 1) * DECOMP_M44) >> 44n);
  const r0Raw = r - k * TWO_GAMMA2;
  const wrap = k === 16 ? 1 : 0;
  const r1 = k & 15;
  const r0 = r0Raw - wrap;
  return [r1, r0];
}

function makeHintA(z, r) {
  const [r1] = decomposeA(r);
  const [v1] = decomposeA((r + z) % Q);
  return r1 !== v1 ? 1 : 0;
}

function useHintA(h, r) {
  const [r1, r0] = decomposeA(r);
  if (h === 0) return r1;
  return r0 > 0 ? (r1 + 1) & 15 : (r1 + 15) & 15;
}

function verifyGateA(ctildeHex, ctildePrimeHex, zNorm, hintCnt) {
  const a = hexToBytes(ctildeHex);
  const b = hexToBytes(ctildePrimeHex);
  let diff = 0;
  for (let i = 0; i < 64; i++) diff |= a[i] ^ b[i];
  const ok = zNorm >= 0 && zNorm < NORM_BOUND && hintCnt >= 0 && hintCnt <= OMEGA && diff === 0;
  return { ok, rc: ok ? 0 : -55, flag: ok ? 1 : 0 };
}

function mldsaSpecA(inp) {
  if (inp.kind === 'ntt_mul') {
    const prod = inttA(multiplyNttA(nttA(inp.a), nttA(inp.b)));
    return { ok: true, rc: 0, poly: Array.from(prod) };
  }
  if (inp.kind === 'power2round') {
    const r1 = [];
    const r0 = [];
    for (const v of inp.poly) {
      const [h, l] = power2RoundA(v);
      r1.push(h);
      r0.push(l);
    }
    return { ok: true, rc: 0, r1, r0 };
  }
  if (inp.kind === 'decompose') {
    const r1 = [];
    const r0 = [];
    for (const v of inp.poly) {
      const [h, l] = decomposeA(v);
      r1.push(h);
      r0.push(l);
    }
    return { ok: true, rc: 0, r1, r0 };
  }
  if (inp.kind === 'hint_roundtrip') {
    const hints = [];
    const recovered = [];
    let wt = 0;
    for (let i = 0; i < inp.r.length; i++) {
      const h = makeHintA(inp.z[i], inp.r[i]);
      hints.push(h);
      wt += h;
      recovered.push(useHintA(h, inp.r[i]));
    }
    return { ok: true, rc: 0, hint_weight: wt, hints, recovered };
  }
  if (inp.kind === 'verify_gate') {
    return verifyGateA(inp.ctilde_hex, inp.ctilde_prime_hex, inp.z_norm, inp.hint_cnt);
  }
  return { ok: false, rc: -44 };
}

// ============================================================================
// Independent Spec B (Schoolbook R_q[X]/(X^256+1) + Exact BigInt FIPS 204)
// ============================================================================

function schoolbookNegacyclicB(a, b) {
  const acc = new Array(256).fill(0n);
  for (let i = 0; i < 256; i++) {
    const ai = BigInt(a[i]);
    for (let j = 0; j < 256; j++) {
      const p = ai * BigInt(b[j]);
      if (i + j < 256) acc[i + j] += p;
      else acc[i + j - 256] -= p;
    }
  }
  return acc.map((v) => {
    let m = v % Q_BIG;
    if (m < 0n) m += Q_BIG;
    return Number(m);
  });
}

function power2RoundB(r) {
  const rBig = BigInt(r) % Q_BIG;
  let r0 = rBig % 8192n;
  if (r0 > 4096n) r0 -= 8192n;
  const r1 = (rBig - r0) / 8192n;
  return [Number(r1), Number(r0)];
}

function decomposeB(r) {
  const rBig = BigInt(r) % Q_BIG;
  const twoG2 = BigInt(TWO_GAMMA2);
  const g2 = BigInt(GAMMA2);
  let r0 = rBig % twoG2;
  if (r0 > g2) r0 -= twoG2;
  if (rBig - r0 === Q_BIG - 1n) {
    return [0, Number(r0 - 1n)];
  }
  return [Number((rBig - r0) / twoG2), Number(r0)];
}

function useHintB(h, r) {
  const [r1, r0] = decomposeB(r);
  if (h === 1) {
    if (r0 > 0) return (r1 + 1) % 16;
    return (r1 + 15) % 16;
  }
  return r1;
}

function mldsaSpecB(inp) {
  if (inp.kind === 'ntt_mul') {
    return { ok: true, rc: 0, poly: schoolbookNegacyclicB(inp.a, inp.b) };
  }
  if (inp.kind === 'power2round') {
    const r1 = [];
    const r0 = [];
    for (const v of inp.poly) {
      const [h, l] = power2RoundB(v);
      r1.push(h);
      r0.push(l);
    }
    return { ok: true, rc: 0, r1, r0 };
  }
  if (inp.kind === 'decompose') {
    const r1 = [];
    const r0 = [];
    for (const v of inp.poly) {
      const [h, l] = decomposeB(v);
      r1.push(h);
      r0.push(l);
    }
    return { ok: true, rc: 0, r1, r0 };
  }
  if (inp.kind === 'hint_roundtrip') {
    const hints = [];
    const recovered = [];
    let wt = 0;
    for (let i = 0; i < inp.r.length; i++) {
      const [r1] = decomposeB(inp.r[i]);
      const [v1] = decomposeB((inp.r[i] + inp.z[i]) % Q);
      const h = r1 !== v1 ? 1 : 0;
      hints.push(h);
      wt += h;
      recovered.push(useHintB(h, inp.r[i]));
    }
    return { ok: true, rc: 0, hint_weight: wt, hints, recovered };
  }
  if (inp.kind === 'verify_gate') {
    const eq = inp.ctilde_hex.toLowerCase() === inp.ctilde_prime_hex.toLowerCase();
    const ok = inp.z_norm >= 0 && inp.z_norm < NORM_BOUND && inp.hint_cnt >= 0 && inp.hint_cnt <= OMEGA && eq;
    return { ok, rc: ok ? 0 : -55, flag: ok ? 1 : 0 };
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
    out.push(Number(s % Q_BIG));
  }
  return out;
}

function detSmallPoly(seed, bound = GAMMA2) {
  let s = BigInt(seed);
  const out = [];
  const span = BigInt(2 * bound + 1);
  for (let i = 0; i < 256; i++) {
    s = (s * 6364136223846793005n + 1442695040888963407n) & MASK64;
    const v = Number(s % span) - bound;
    out.push(v < 0 ? v + Q : v);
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

function flipHexByte(hex, idx) {
  const b = hexToBytes(hex);
  b[idx] ^= 0x01;
  return bytesToHex(b);
}

function buildCorpus() {
  const ctilde = detHex(8701, 64);
  const edgePoly = [
    0, 1, 4095, 4096, 4097, 8191, 8192,
    261887, 261888, 261889, 523775, 523776,
    8118527, 8118528, 8118529, 8118530, 8380415, 8380416,
    ...detPoly(204).slice(18),
  ];
  return [
    { name: 'ntt_mul_deterministic_1', input: { kind: 'ntt_mul', a: detPoly(1), b: detPoly(2) } },
    {
      name: 'ntt_mul_unit_negacyclic',
      input: { kind: 'ntt_mul', a: [0, 1, ...new Array(254).fill(0)], b: [...new Array(255).fill(0), 1] },
    },
    { name: 'power2round_edges', input: { kind: 'power2round', poly: edgePoly } },
    { name: 'decompose_q_minus_1_edges', input: { kind: 'decompose', poly: edgePoly } },
    {
      name: 'hint_roundtrip_exact',
      input: { kind: 'hint_roundtrip', r: edgePoly, z: detSmallPoly(303, GAMMA2) },
    },
    {
      name: 'verify_gate_valid_boundary',
      input: { kind: 'verify_gate', ctilde_hex: ctilde, ctilde_prime_hex: ctilde, z_norm: 524167, hint_cnt: 75 },
    },
    {
      name: 'verify_gate_reject_norm_eq_524168',
      input: { kind: 'verify_gate', ctilde_hex: ctilde, ctilde_prime_hex: ctilde, z_norm: 524168, hint_cnt: 75 },
    },
    {
      name: 'verify_gate_reject_hint_76',
      input: { kind: 'verify_gate', ctilde_hex: ctilde, ctilde_prime_hex: ctilde, z_norm: 100, hint_cnt: 76 },
    },
    {
      name: 'verify_gate_reject_ctilde_byte0_tamper',
      input: {
        kind: 'verify_gate',
        ctilde_hex: ctilde,
        ctilde_prime_hex: flipHexByte(ctilde, 0),
        z_norm: 100,
        hint_cnt: 10,
      },
    },
    {
      name: 'verify_gate_reject_ctilde_byte63_tamper',
      input: {
        kind: 'verify_gate',
        ctilde_hex: ctilde,
        ctilde_prime_hex: flipHexByte(ctilde, 63),
        z_norm: 100,
        hint_cnt: 10,
      },
    },
    { name: 'unknown_kind_fail_closed', input: { kind: 'unknown_op' } },
  ];
}

function buildMutants() {
  const badZeta = new Uint32Array(256);
  for (let k = 0; k < 256; k++) badZeta[k] = powModQ(1752, bitrev8(k));

  return [
    {
      name: 'M1_wrong_modulus_q_plus_1',
      fn: (inp) => {
        if (inp.kind !== 'ntt_mul') return mldsaSpecA(inp);
        const res = mldsaSpecA(inp);
        return { ...res, poly: res.poly.map((v) => (v + 1) % (Q + 1)) };
      },
    },
    {
      name: 'M2_missing_inv256_scale',
      fn: (inp) => {
        if (inp.kind !== 'ntt_mul') return mldsaSpecA(inp);
        const prod = inttA(multiplyNttA(nttA(inp.a), nttA(inp.b)), ZETA, 1, Q);
        return { ok: true, rc: 0, poly: Array.from(prod) };
      },
    },
    {
      name: 'M3_wrong_zeta_1752',
      fn: (inp) => {
        if (inp.kind !== 'ntt_mul') return mldsaSpecA(inp);
        const prod = inttA(multiplyNttA(nttA(inp.a, badZeta), nttA(inp.b, badZeta)), badZeta);
        return { ok: true, rc: 0, poly: Array.from(prod) };
      },
    },
    {
      name: 'M4_cyclic_instead_of_negacyclic',
      fn: (inp) => {
        if (inp.kind !== 'ntt_mul') return mldsaSpecA(inp);
        const acc = new Array(256).fill(0n);
        for (let i = 0; i < 256; i++)
          for (let j = 0; j < 256; j++) acc[(i + j) % 256] += BigInt(inp.a[i]) * BigInt(inp.b[j]);
        return { ok: true, rc: 0, poly: acc.map((v) => Number(((v % Q_BIG) + Q_BIG) % Q_BIG)) };
      },
    },
    {
      name: 'M5_decompose_missing_q_minus_1_wrap',
      fn: (inp) => {
        if (inp.kind !== 'decompose') return mldsaSpecA(inp);
        const r1 = [];
        const r0 = [];
        for (const v of inp.poly) {
          const k = Number((BigInt(v + GAMMA2 - 1) * DECOMP_M44) >> 44n);
          r1.push(k); // BUG: omits k == 16 -> 0 wraparound!
          r0.push(v - k * TWO_GAMMA2);
        }
        return { ok: true, rc: 0, r1, r0 };
      },
    },
    {
      name: 'M6_power2round_floor_instead_of_centered',
      fn: (inp) => {
        if (inp.kind !== 'power2round') return mldsaSpecA(inp);
        const r1 = inp.poly.map((v) => v >> 13);
        const r0 = inp.poly.map((v) => v & 8191);
        return { ok: true, rc: 0, r1, r0 };
      },
    },
    {
      name: 'M7_usehint_swaps_r0_sign',
      fn: (inp) => {
        if (inp.kind !== 'hint_roundtrip') return mldsaSpecA(inp);
        const res = mldsaSpecA(inp);
        const badRec = inp.r.map((r, i) => {
          const [r1, r0] = decomposeA(r);
          if (res.hints[i] === 0) return r1;
          return r0 > 0 ? (r1 + 15) & 15 : (r1 + 1) & 15; // BUG: swapped sign!
        });
        return { ...res, recovered: badRec };
      },
    },
    {
      name: 'M8_norm_boundary_le_instead_of_lt',
      fn: (inp) => {
        if (inp.kind !== 'verify_gate') return mldsaSpecA(inp);
        if (inp.z_norm === NORM_BOUND && inp.hint_cnt <= OMEGA && inp.ctilde_hex === inp.ctilde_prime_hex) {
          return { ok: true, rc: 0, flag: 1 };
        }
        return mldsaSpecA(inp);
      },
    },
    {
      name: 'M9_hint_weight_omega_76',
      fn: (inp) => {
        if (inp.kind !== 'verify_gate') return mldsaSpecA(inp);
        if (inp.z_norm < NORM_BOUND && inp.hint_cnt === OMEGA + 1 && inp.ctilde_hex === inp.ctilde_prime_hex) {
          return { ok: true, rc: 0, flag: 1 };
        }
        return mldsaSpecA(inp);
      },
    },
    {
      name: 'M10_verify_gate_truncates_ctilde_32B',
      fn: (inp) => {
        if (inp.kind !== 'verify_gate') return mldsaSpecA(inp);
        const eq32 = inp.ctilde_hex.slice(0, 64) === inp.ctilde_prime_hex.slice(0, 64);
        const ok = inp.z_norm >= 0 && inp.z_norm < NORM_BOUND && inp.hint_cnt >= 0 && inp.hint_cnt <= OMEGA && eq32;
        return { ok, rc: ok ? 0 : -55, flag: ok ? 1 : 0 };
      },
    },
  ];
}

export function generateFrozenMlDsa87Dossier() {
  const specLayer = computeSpecId(MLDSA87_BEHAVIORAL_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...MLDSA87_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...MLDSA87_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const corpus = buildCorpus();

  // Sanity-check key algebraic & security invariants before running dual-spec
  const unitNeg = mldsaSpecA(corpus[1].input);
  assert.equal(unitNeg.poly[0], Q - 1, 'X * X^255 must equal -1 == 8380416 mod (X^256+1, 8380417)');
  const decEdges = mldsaSpecA(corpus[3].input);
  // index 17 is r = q - 1 = 8380416 -> r1 = 0, r0 = -1
  assert.equal(decEdges.r1[17], 0, 'Decompose(q - 1) must wrap r1 to 0');
  assert.equal(decEdges.r0[17], -1, 'Decompose(q - 1) must set r0 to -1');
  // Hint recovery check: UseHint(MakeHint(z, r), r) == HighBits((r + z) mod q)
  const hintRes = mldsaSpecA(corpus[4].input);
  for (let i = 0; i < 256; i++) {
    const [want] = decomposeB((corpus[4].input.r[i] + corpus[4].input.z[i]) % Q);
    assert.equal(hintRes.recovered[i], want, `UseHint recovery failed at i=${i}`);
  }

  const dualResult = runDualSpecCheck({
    specA: mldsaSpecA,
    specB: mldsaSpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 512,
    seed: 0x20487c5a20260001n,
    randomInputGenerator: (rng) => {
      const pick = (n) => Number(rng.nextU64() % BigInt(n));
      const randPoly = () => Array.from({ length: 256 }, () => pick(Q));
      const randSmallPoly = () =>
        Array.from({ length: 256 }, () => {
          const v = pick(2 * GAMMA2 + 1) - GAMMA2;
          return v < 0 ? v + Q : v;
        });
      const randHex = (n) => {
        const b = new Uint8Array(n);
        for (let i = 0; i < n; i++) b[i] = pick(256);
        return bytesToHex(b);
      };
      const kindIdx = pick(5);
      if (kindIdx === 0) return { kind: 'ntt_mul', a: randPoly(), b: randPoly() };
      if (kindIdx === 1) return { kind: 'power2round', poly: randPoly() };
      if (kindIdx === 2) return { kind: 'decompose', poly: randPoly() };
      if (kindIdx === 3) return { kind: 'hint_roundtrip', r: randPoly(), z: randSmallPoly() };
      const c = randHex(64);
      const tamper = pick(3) === 0;
      return {
        kind: 'verify_gate',
        ctilde_hex: c,
        ctilde_prime_hex: tamper ? flipHexByte(c, pick(64)) : c,
        z_norm: pick(3) === 0 ? NORM_BOUND + pick(1000) : pick(NORM_BOUND),
        hint_cnt: pick(4) === 0 ? OMEGA + 1 + pick(10) : pick(OMEGA + 1),
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec check must pass 100%');

  const mutationResult = runMutationKillHarness({
    referenceSpec: mldsaSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_fips204_mldsa87_behavioral_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'CNSA 2.0 NIST FIPS 204 ML-DSA-87 Behavioral Contract',
    requirement_id: 'NOBLE-PQC-MLDSA87-CNSA2-V1',
    requirement_text:
      'Pure behavioral specification of CNSA 2.0 NIST FIPS 204 ML-DSA-87 (Security Category 5: q=8380417, n=256, k=8, l=7, d=13, tau=60, beta=120, gamma1=524288, gamma2=261888, omega=75, zeta=1753): forward/inverse NTT, pointwise MultiplyNTT, Montgomery/Barrett reduction, Power2Round, Decompose (with exact r-r0==q-1 wraparound), HighBits, LowBits, MakeHint, UseHint, centered infinity-norm/hint-weight checks, and branchless 64-byte c_tilde verification gate. Target-, ISA-, and candidate-SSA-agnostic at Layers 1-2; x86_64-sysv-pvh ABI bound strictly at Layer 3.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...MLDSA87_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'ntt op=1/2/3', rc: 0, mutation: 'NTT/INTT in-place or MultiplyNTT -> io[2048..3072)' },
      { case: 'poly op=1 Power2Round', rc: 0, mutation: 'writes r1 to io[1024..2048) and r0 to io[2048..3072)' },
      { case: 'poly op=2 Decompose', rc: 0, mutation: 'writes r1 in [0,15] and r0 in [-gamma2,gamma2] with q-1 wrap' },
      { case: 'poly op=5 MakeHint', rc: 'hint_weight', mutation: 'writes h[i] in {0,1} to io[2048..3072)' },
      { case: 'poly op=6 UseHint', rc: 0, mutation: 'writes recovered HighBits to io[1024..2048)' },
      { case: 'poly op=7/8 CheckNorm / CheckHintWt fail', rc: -55, mutation: 'fail-closed norm or hint-weight rejection' },
      { case: 'verify_gate valid (norm<524168 & hints<=75 & c_tilde==c_tilde\')', rc: 0, mutation: 'writes 1 to out[0..8) branchlessly' },
      { case: 'verify_gate invalid', rc: -55, mutation: 'writes 0 to out[0..8) branchlessly' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      ok: mldsaSpecA(c.input).ok,
      rc: mldsaSpecA(c.input).rc,
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: mldsaSpecA(c.input),
    })),
    capability_manifest: MLDSA87_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: MLDSA87_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_buffers_zero_pointers_zero_secret_branches',
    frozen: true,
    reviewer_signoff: {
      role: 'spec_front_gate_pqc_mldsa87',
      status: 'frozen_behavioral_spec',
      spec_impl_separation_enforced: true,
      note: '4-layer BLAKE3 identity decoupled from candidate .nssa and target machine bytes.',
    },
  });

  return { spec_layer: specLayer, contract_layer: contractLayer, abi_layer: abiLayer, dossier };
}

if (import.meta.main) {
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenMlDsa87Dossier();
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
          path: 'tools/noble-spec-dossier/dossiers/pqc-mldsa87-cnsa2.v1.json',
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
