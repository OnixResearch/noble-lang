#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate for CNSA 2.0 FIPS 202 Keccak/SHA3/SHAKE256 +
 * NIST SP 800-208 / RFC 8554 LMS + LM-OTS Post-Quantum Signature Verifier
 * (`pqc-lms-cnsa2.v1`).
 *
 * Enforces Spec/Impl Author Separation (`AGENTS.md §1`):
 *  - Builds 4-layer BLAKE3 identity strictly from behavioral semantics
 *    (ZERO candidate `canonical_ssa_blake3` and ZERO target/stack leakage in `spec_id` or `contract_id`).
 *  - Runs independent Dual-Spec differential agreement (`runDualSpecCheck`: Spec A using
 *    `node:crypto` OpenSSL FIPS 202 vs Spec B pure from-scratch BigInt Keccak-f[1600] across
 *    official NIST FIPS 202 KATs, SP 800-208 LMS valid & forged vectors, and 500 seeded
 *    randomized cases -> 100% agreement).
 *  - Runs fail-closed Mutation Kill-Rate Harness (`runMutationKillHarness`: 10 cryptographic
 *    mutants -> 100% kill rate, failing closed with `E_SPEC_MUTANT_SURVIVED` if any survives).
 *  - Emits / checks `tools/noble-spec-dossier/dossiers/pqc-lms-cnsa2.v1.json`.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-pqc-lms-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-pqc-lms-dossier.mjs --check-only
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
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
  'pqc-lms-cnsa2.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

// ============================================================================
// Layer 1 — Pure Behavioral Spec AST (Target-, ISA-, and Candidate-Agnostic)
// ============================================================================

export const PQC_LMS_BEHAVIORAL_SPEC_INPUT = {
  spec_sem_id: 'noble-pqc-keccak-lms-cnsa2-sem/v1',
  pure_spec_ast: {
    standards: ['NIST-FIPS-202', 'NIST-SP-800-208', 'IETF-RFC-8554', 'NSA-CNSA-2.0'],
    entry_symbols: ['keccak_f1600_exec', 'lms_verify_exec', 'lms_ct_root_eq_exec'],
    keccak_f1600: {
      width_bits: 1600,
      lanes: 25,
      lane_bits: 64,
      rounds: 24,
      modes: {
        sha3_384: { op: 2, rate_bytes: 104, domain_pad_hex: '06', final_pad_hex: '80', out_bytes: 48 },
        sha3_512: { op: 3, rate_bytes: 72, domain_pad_hex: '06', final_pad_hex: '80', out_bytes: 64 },
        shake256: { op: 4, rate_bytes: 136, domain_pad_hex: '1f', final_pad_hex: '80', max_out_bytes: 512 },
      },
      max_input_bytes: 1024,
    },
    lms: {
      lms_algorithm: 'LMS_SHAKE_M32_H5',
      lms_typecode: 0x0000000f,
      tree_height: 5,
      max_leaves: 32,
      lmots_algorithm: 'LMOTS_SHAKE_N32_W8',
      lmots_typecode: 0x0000000c,
      hash_bytes_n: 32,
      winternitz_w: 8,
      chain_count_p: 34,
      checksum_ls: 0,
      domain_separators_be16: {
        D_PBLC: '0x8080',
        D_MESG: '0x8181',
        D_LEAF: '0x8282',
        D_INTR: '0x8383',
      },
      max_msg_bytes: 1024,
      return_codes: {
        valid: 0,
        bad_msg_len: -1,
        bad_pubkey_typecode: -2,
        bad_sig_typecode: -3,
        oob_leaf_index: -4,
        root_mismatch_forged: -33,
        unknown_op: -44,
      },
    },
    invariants: [
      'exact_fips202_sha3_384_sha3_512_shake256_kat_vectors',
      'exact_sp800_208_lms_shake_m32_h5_lmots_shake_n32_w8_verification',
      'constant_time_256bit_merkle_root_comparison',
      'fail_closed_zero_mutation_of_io_input_buffers',
      'single_bit_tamper_in_msg_ots_path_or_root_rejected_with_neg33',
      'malformed_typecodes_and_oob_leaf_index_rejected_fail_closed',
    ],
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash)
export const PQC_LMS_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'lms_verify_exec',
    params: [
      { index: 0, name: 'ctx', kind: 'buf.u8', min_bytes: 4096, access: 'writable_ram' },
      { index: 1, name: 'io', kind: 'buf.u8', min_bytes: 4096, access: 'read_only_by_contract' },
      { index: 2, name: 'op', kind: 'i64' },
      { index: 3, name: 'msg_len', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['ctx', 'io']],
    frame_preserved_outside: ['ctx[0..4096)'],
    io_mutated: false,
    memory_effect: 'ram_only',
  },
  capabilities: [
    'crypto.fips202.keccak_f1600',
    'crypto.fips202.sha3_384',
    'crypto.fips202.sha3_512',
    'crypto.fips202.shake256',
    'crypto.sp800_208.lms_shake_m32_h5',
  ],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
    secret_dependent_branches: 'forbidden_in_ct_root_compare',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// Layer 3 — Target ABI & Stack Ceiling (x86_64-sysv-pvh)
export const PQC_LMS_X86_64_SYSV_PVH_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 4096,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Helpers
// ============================================================================

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}

function bytesToHex(bytes) {
  let s = '';
  for (let i = 0; i < bytes.length; i++) s += bytes[i].toString(16).padStart(2, '0');
  return s;
}

function u32be(v) {
  return new Uint8Array([(v >>> 24) & 0xff, (v >>> 16) & 0xff, (v >>> 8) & 0xff, v & 0xff]);
}

function readU32be(buf, off) {
  return (((buf[off] << 24) | (buf[off + 1] << 16) | (buf[off + 2] << 8) | buf[off + 3]) >>> 0);
}

function concatBytes(...parts) {
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

// ============================================================================
// Independent Spec A: OpenSSL node:crypto FIPS 202 + SP 800-208 LMS Verifier
// ============================================================================

const LMS_SHAKE_M32_H5 = 0x0000000f;
const LMOTS_SHAKE_N32_W8 = 0x0000000c;
const D_PBLC = new Uint8Array([0x80, 0x80]);
const D_MESG = new Uint8Array([0x81, 0x81]);
const D_LEAF = new Uint8Array([0x82, 0x82]);
const D_INTR = new Uint8Array([0x83, 0x83]);

function shake256_32_A(data) {
  return new Uint8Array(crypto.createHash('shake256', { outputLength: 32 }).update(data).digest());
}

function lmsVerifySpecA(pub, sig, msg, op, overrideMsgLen) {
  if (op !== 1) return { ok: false, rc: -44 };
  const effLen = overrideMsgLen !== undefined ? overrideMsgLen : msg.length;
  if (effLen > 1024) return { ok: false, rc: -1 };
  if (pub.length !== 56) return { ok: false, rc: -2 };
  if (sig.length !== 1292) return { ok: false, rc: -3 };
  const pubLms = readU32be(pub, 0);
  const pubOts = readU32be(pub, 4);
  if (pubLms !== LMS_SHAKE_M32_H5 || pubOts !== LMOTS_SHAKE_N32_W8) {
    return { ok: false, rc: -2 };
  }
  const q = readU32be(sig, 0);
  const sigOts = readU32be(sig, 4);
  const sigLms = readU32be(sig, 1128);
  if (sigOts !== LMOTS_SHAKE_N32_W8 || sigLms !== LMS_SHAKE_M32_H5) {
    return { ok: false, rc: -3 };
  }
  if (q >= 32) return { ok: false, rc: -4 };

  const I = pub.slice(8, 24);
  const expectedRoot = pub.slice(24, 56);
  const C = sig.slice(8, 40);
  const qBe = u32be(q);
  const Q = shake256_32_A(concatBytes(I, qBe, D_MESG, C, msg));

  let cksm = 0;
  for (let i = 0; i < 32; i++) cksm += 255 - Q[i];
  const qCksm = new Uint8Array(34);
  qCksm.set(Q, 0);
  qCksm[32] = (cksm >>> 8) & 0xff;
  qCksm[33] = cksm & 0xff;

  const zs = [];
  for (let i = 0; i < 34; i++) {
    const a = qCksm[i];
    let tmp = sig.slice(40 + i * 32, 40 + (i + 1) * 32);
    for (let j = a; j < 255; j++) {
      const hdr = new Uint8Array([0, i & 0xff, j & 0xff]);
      tmp = shake256_32_A(concatBytes(I, qBe, hdr, tmp));
    }
    zs.push(tmp);
  }
  const Kc = shake256_32_A(concatBytes(I, qBe, D_PBLC, ...zs));

  let nodeNum = 32 + q;
  let tmp = shake256_32_A(concatBytes(I, u32be(nodeNum), D_LEAF, Kc));
  for (let k = 0; k < 5; k++) {
    const isOdd = (nodeNum & 1) === 1;
    nodeNum >>>= 1;
    const sibling = sig.slice(1132 + k * 32, 1132 + (k + 1) * 32);
    tmp = isOdd
      ? shake256_32_A(concatBytes(I, u32be(nodeNum), D_INTR, sibling, tmp))
      : shake256_32_A(concatBytes(I, u32be(nodeNum), D_INTR, tmp, sibling));
  }

  let diff = 0;
  for (let i = 0; i < 32; i++) diff |= tmp[i] ^ expectedRoot[i];
  return diff === 0 ? { ok: true, rc: 0 } : { ok: false, rc: -33 };
}

function pqcLmsSpecA(inp) {
  if (inp.kind === 'keccak') {
    const msg = hexToBytes(inp.msg_hex);
    if (inp.op === 2) {
      if (inp.override_len !== undefined && inp.override_len > 1024) return { ok: false, rc: -1, out_hex: '' };
      const d = crypto.createHash('sha3-384').update(msg).digest();
      return { ok: true, rc: 48, out_hex: bytesToHex(d) };
    }
    if (inp.op === 3) {
      if (inp.override_len !== undefined && inp.override_len > 1024) return { ok: false, rc: -1, out_hex: '' };
      const d = crypto.createHash('sha3-512').update(msg).digest();
      return { ok: true, rc: 64, out_hex: bytesToHex(d) };
    }
    if (inp.op === 4) {
      const olen = inp.out_len || 32;
      if ((inp.override_len !== undefined && inp.override_len > 1024) || olen > 512) {
        return { ok: false, rc: -1, out_hex: '' };
      }
      const d = crypto.createHash('shake256', { outputLength: olen }).update(msg).digest();
      return { ok: true, rc: olen, out_hex: bytesToHex(d) };
    }
    return { ok: false, rc: -44, out_hex: '' };
  }
  return lmsVerifySpecA(
    hexToBytes(inp.pub_hex),
    hexToBytes(inp.sig_hex),
    hexToBytes(inp.msg_hex),
    inp.op,
    inp.override_len,
  );
}

// ============================================================================
// Independent Spec B: Pure From-Scratch BigInt FIPS 202 Keccak-f[1600] + LMS
// ============================================================================

const MASK64 = (1n << 64n) - 1n;
const RC_B = [
  0x0000000000000001n, 0x0000000000008082n, 0x800000000000808an, 0x8000000080008000n,
  0x000000000000808bn, 0x0000000080000001n, 0x8000000080008081n, 0x8000000000008009n,
  0x000000000000008an, 0x0000000000000088n, 0x0000000080008009n, 0x000000008000000an,
  0x000000008000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n,
  0x8000000000008002n, 0x8000000000000080n, 0x000000000000800an, 0x800000008000000an,
  0x8000000080008081n, 0x8000000000008080n, 0x0000000080000001n, 0x8000000080008008n,
];
const PI_B = [
  10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
  15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];
const RHO_B = [
  1n, 3n, 6n, 10n, 15n, 21n, 28n, 36n, 45n, 55n, 2n, 14n,
  27n, 41n, 56n, 8n, 25n, 43n, 62n, 18n, 39n, 61n, 20n, 44n,
];

function rotl64B(x, r) {
  return (((x << r) | (x >> (64n - r))) & MASK64);
}

function keccakF1600B(st, rounds = 24) {
  const C = new Array(5);
  const D = new Array(5);
  for (let rnd = 0; rnd < rounds; rnd++) {
    for (let x = 0; x < 5; x++) {
      C[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
    }
    for (let x = 0; x < 5; x++) {
      D[x] = C[(x + 4) % 5] ^ rotl64B(C[(x + 1) % 5], 1n);
    }
    for (let i = 0; i < 25; i++) st[i] ^= D[i % 5];
    let cur = st[1];
    for (let i = 0; i < 24; i++) {
      const dst = PI_B[i];
      const nxt = st[dst];
      st[dst] = rotl64B(cur, RHO_B[i]);
      cur = nxt;
    }
    for (let y = 0; y < 25; y += 5) {
      const t0 = st[y], t1 = st[y + 1], t2 = st[y + 2], t3 = st[y + 3], t4 = st[y + 4];
      st[y] = t0 ^ ((~t1 & MASK64) & t2);
      st[y + 1] = t1 ^ ((~t2 & MASK64) & t3);
      st[y + 2] = t2 ^ ((~t3 & MASK64) & t4);
      st[y + 3] = t3 ^ ((~t4 & MASK64) & t0);
      st[y + 4] = t4 ^ ((~t0 & MASK64) & t1);
    }
    st[0] ^= RC_B[rnd];
  }
}

function keccakSpongeB(msg, rate, padByte, outLen, rounds = 24) {
  const st = new Array(25).fill(0n);
  const xorByte = (idx, b) => {
    const lane = idx >>> 3;
    const shift = BigInt((idx & 7) * 8);
    st[lane] ^= BigInt(b) << shift;
  };
  const readByte = (idx) => {
    const lane = idx >>> 3;
    const shift = BigInt((idx & 7) * 8);
    return Number((st[lane] >> shift) & 0xffn);
  };
  let pos = 0;
  while (msg.length - pos >= rate) {
    for (let i = 0; i < rate; i++) xorByte(i, msg[pos + i]);
    keccakF1600B(st, rounds);
    pos += rate;
  }
  const rem = msg.length - pos;
  for (let i = 0; i < rem; i++) xorByte(i, msg[pos + i]);
  xorByte(rem, padByte);
  xorByte(rate - 1, 0x80);
  keccakF1600B(st, rounds);

  const out = new Uint8Array(outLen);
  let outPos = 0;
  while (outPos < outLen) {
    const take = Math.min(rate, outLen - outPos);
    for (let i = 0; i < take; i++) out[outPos + i] = readByte(i);
    outPos += take;
    if (outPos < outLen) keccakF1600B(st, rounds);
  }
  return out;
}

// Independent Spec B wire parser (DataView big-endian, zero code shared with Spec A)
function parseLmsPubKeyB(raw) {
  if (raw.byteLength !== 56) return null;
  const view = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  return {
    lmsAlg: view.getUint32(0, false),
    otsAlg: view.getUint32(4, false),
    treeId: raw.subarray(8, 24),
    rootT1: raw.subarray(24, 56),
  };
}

function parseLmsSigB(raw) {
  if (raw.byteLength !== 1292) return null;
  const view = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  const leafIndex = view.getUint32(0, false);
  const otsAlg = view.getUint32(4, false);
  const nonceC = raw.subarray(8, 40);
  const yChains = [];
  for (let idx = 0; idx < 34; idx++) {
    const start = 40 + idx * 32;
    yChains.push(raw.subarray(start, start + 32));
  }
  const lmsAlg = view.getUint32(1128, false);
  const authPath = [];
  for (let lvl = 0; lvl < 5; lvl++) {
    const start = 1132 + lvl * 32;
    authPath.push(raw.subarray(start, start + 32));
  }
  return { leafIndex, otsAlg, nonceC, yChains, lmsAlg, authPath };
}

function be32B(n) {
  const buf = new ArrayBuffer(4);
  new DataView(buf).setUint32(0, n >>> 0, false);
  return new Uint8Array(buf);
}

function joinB(chunks) {
  const len = chunks.reduce((acc, c) => acc + c.byteLength, 0);
  const res = new Uint8Array(len);
  let cursor = 0;
  for (const c of chunks) {
    res.set(c, cursor);
    cursor += c.byteLength;
  }
  return res;
}

// Independent Spec B Winternitz checksum (RFC 8554 §4.4, w=8, ls=0)
function computeWinternitzCoeffsB(digestQ, badCksm) {
  const ceiling = badCksm ? 254 : 255;
  let sum = 0;
  const coeffs = [];
  for (let k = 0; k < 32; k++) {
    const b = digestQ[k] & 0xff;
    coeffs.push(b);
    sum += ceiling - b;
  }
  coeffs.push((sum >>> 8) & 0xff);
  coeffs.push(sum & 0xff);
  return coeffs;
}

// Independent Spec B LM-OTS hash chain completion (RFC 8554 §4.6 Algorithm 4b)
function runOtsChainB(treeId, qBytes, chainIdx, startStep, startVal, h32B) {
  let acc = new Uint8Array(startVal);
  for (let step = startStep; step < 255; step++) {
    const stepFrame = joinB([
      treeId,
      qBytes,
      new Uint8Array([(chainIdx >>> 8) & 0xff, chainIdx & 0xff, step & 0xff]),
      acc,
    ]);
    acc = h32B(stepFrame);
  }
  return acc;
}

// Independent Spec B Merkle authentication-path climb (RFC 8554 §5.4.2 Algorithm 6b)
function climbMerkleTreeB(treeId, leafIndex, leafHash, authPath, h32B, opts) {
  const intrSep = opts.badDIntr ? new Uint8Array([0x82, 0x82]) : new Uint8Array([0x83, 0x83]);
  let nodeId = 32 + leafIndex;
  let cur = leafHash;
  for (let level = 0; level < 5; level++) {
    const isRightChild = (nodeId % 2) === 1;
    nodeId = Math.floor(nodeId / 2);
    const sib = authPath[level];
    const putSibFirst = opts.swapMerkle ? !isRightChild : isRightChild;
    const preimage = putSibFirst
      ? joinB([treeId, be32B(nodeId), intrSep, sib, cur])
      : joinB([treeId, be32B(nodeId), intrSep, cur, sib]);
    cur = h32B(preimage);
  }
  return cur;
}

function lmsVerifySpecB(pubRaw, sigRaw, msgRaw, op, opts = {}) {
  if (op !== 1) return { ok: false, rc: -44 };
  const effectiveLen = opts.overrideMsgLen !== undefined ? opts.overrideMsgLen : msgRaw.byteLength;
  if (effectiveLen > 1024) return { ok: false, rc: -1 };

  const pub = parseLmsPubKeyB(pubRaw);
  if (!pub) return { ok: false, rc: -2 };
  if (!opts.skipTypeCheck && (pub.lmsAlg !== 0x0000000f || pub.otsAlg !== 0x0000000c)) {
    return { ok: false, rc: -2 };
  }

  const sig = parseLmsSigB(sigRaw);
  if (!sig) return { ok: false, rc: -3 };
  if (!opts.skipTypeCheck && (sig.otsAlg !== 0x0000000c || sig.lmsAlg !== 0x0000000f)) {
    return { ok: false, rc: -3 };
  }
  if (!opts.skipLeafBound && sig.leafIndex >= 32) {
    return { ok: false, rc: -4 };
  }

  const rounds = opts.rounds || 24;
  const shakePad = opts.shakePad ?? 0x1f;
  const h32B = (data) => keccakSpongeB(data, 136, shakePad, 32, rounds);

  const qBytes = be32B(sig.leafIndex);
  const mesgSep = opts.badDMesg ? new Uint8Array([0x80, 0x80]) : new Uint8Array([0x81, 0x81]);
  const digestQ = h32B(joinB([pub.treeId, qBytes, mesgSep, sig.nonceC, msgRaw]));

  const coeffs = computeWinternitzCoeffsB(digestQ, Boolean(opts.badCksm));
  const endpoints = [];
  for (let i = 0; i < 34; i++) {
    endpoints.push(runOtsChainB(pub.treeId, qBytes, i, coeffs[i], sig.yChains[i], h32B));
  }

  const pblcSep = new Uint8Array([0x80, 0x80]);
  const candKc = h32B(joinB([pub.treeId, qBytes, pblcSep, ...endpoints]));
  const leafSep = new Uint8Array([0x82, 0x82]);
  const leafHash = h32B(joinB([pub.treeId, be32B(32 + sig.leafIndex), leafSep, candKc]));
  const candRoot = climbMerkleTreeB(pub.treeId, sig.leafIndex, leafHash, sig.authPath, h32B, opts);

  const compareLen = opts.halfRootCompare ? 16 : 32;
  let accDiff = 0;
  for (let i = 0; i < compareLen; i++) {
    accDiff |= candRoot[i] ^ pub.rootT1[i];
  }
  return accDiff === 0 ? { ok: true, rc: 0 } : { ok: false, rc: -33 };
}

function pqcLmsSpecB(inp, opts = {}) {
  const rounds = opts.rounds || 24;
  if (inp.kind === 'keccak') {
    const msg = hexToBytes(inp.msg_hex);
    if (inp.op === 2) {
      if (inp.override_len !== undefined && inp.override_len > 1024) return { ok: false, rc: -1, out_hex: '' };
      const d = keccakSpongeB(msg, 104, opts.sha3Pad ?? 0x06, 48, rounds);
      return { ok: true, rc: 48, out_hex: bytesToHex(d) };
    }
    if (inp.op === 3) {
      if (inp.override_len !== undefined && inp.override_len > 1024) return { ok: false, rc: -1, out_hex: '' };
      const d = keccakSpongeB(msg, 72, opts.sha3Pad ?? 0x06, 64, rounds);
      return { ok: true, rc: 64, out_hex: bytesToHex(d) };
    }
    if (inp.op === 4) {
      const olen = inp.out_len || 32;
      if ((inp.override_len !== undefined && inp.override_len > 1024) || olen > 512) {
        return { ok: false, rc: -1, out_hex: '' };
      }
      const d = keccakSpongeB(msg, 136, opts.shakePad ?? 0x1f, olen, rounds);
      return { ok: true, rc: olen, out_hex: bytesToHex(d) };
    }
    return { ok: false, rc: -44, out_hex: '' };
  }
  return lmsVerifySpecB(
    hexToBytes(inp.pub_hex),
    hexToBytes(inp.sig_hex),
    hexToBytes(inp.msg_hex),
    inp.op,
    { ...opts, overrideMsgLen: inp.override_len },
  );
}

// ============================================================================
// Reference LMS Keygen + Signer (for generating authentic SP 800-208 corpus)
// ============================================================================

function lmsKeygenRef(I, seed) {
  const otsPrivs = [];
  const T = new Array(64);
  for (let q = 0; q < 32; q++) {
    const qBe = u32be(q);
    const priv = [];
    const zs = [];
    for (let i = 0; i < 34; i++) {
      const x = shake256_32_A(concatBytes(I, qBe, new Uint8Array([0, i, 0xff]), seed));
      priv.push(x);
      let tmp = x;
      for (let j = 0; j < 255; j++) {
        tmp = shake256_32_A(concatBytes(I, qBe, new Uint8Array([0, i, j]), tmp));
      }
      zs.push(tmp);
    }
    otsPrivs.push(priv);
    const K = shake256_32_A(concatBytes(I, qBe, D_PBLC, ...zs));
    T[32 + q] = shake256_32_A(concatBytes(I, u32be(32 + q), D_LEAF, K));
  }
  for (let r = 31; r >= 1; r--) {
    T[r] = shake256_32_A(concatBytes(I, u32be(r), D_INTR, T[2 * r], T[2 * r + 1]));
  }
  const pub = concatBytes(u32be(LMS_SHAKE_M32_H5), u32be(LMOTS_SHAKE_N32_W8), I, T[1]);
  return { pub, otsPrivs, T };
}

function lmsSignRef(I, q, otsPriv, T, C, msg) {
  const qBe = u32be(q);
  const Q = shake256_32_A(concatBytes(I, qBe, D_MESG, C, msg));
  let cksm = 0;
  for (let i = 0; i < 32; i++) cksm += 255 - Q[i];
  const qCksm = new Uint8Array(34);
  qCksm.set(Q, 0);
  qCksm[32] = (cksm >>> 8) & 0xff;
  qCksm[33] = cksm & 0xff;
  const ys = [];
  for (let i = 0; i < 34; i++) {
    const a = qCksm[i];
    let tmp = otsPriv[i];
    for (let j = 0; j < a; j++) {
      tmp = shake256_32_A(concatBytes(I, qBe, new Uint8Array([0, i, j]), tmp));
    }
    ys.push(tmp);
  }
  const pathNodes = [];
  let r = 32 + q;
  for (let k = 0; k < 5; k++) {
    pathNodes.push(T[r ^ 1]);
    r >>>= 1;
  }
  return concatBytes(
    qBe,
    u32be(LMOTS_SHAKE_N32_W8),
    C,
    ...ys,
    u32be(LMS_SHAKE_M32_H5),
    ...pathNodes,
  );
}

// ============================================================================
// Official KATs + SP 800-208 Corpus + 10 Cryptographic Mutants
// ============================================================================

function buildCorpus() {
  const I = hexToBytes('0102030405060708090a0b0c0d0e0f10');
  const seed = hexToBytes('a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf');
  const { pub, otsPrivs, T } = lmsKeygenRef(I, seed);
  const msg0 = new TextEncoder().encode('CNSA 2.0 Verified Firmware Image v1');
  const C0 = hexToBytes('112233445566778899aabbccddeeff0000112233445566778899aabbccddeeff');
  const sig0 = lmsSignRef(I, 0, otsPrivs[0], T, C0, msg0);
  const sig15 = lmsSignRef(I, 15, otsPrivs[15], T, C0, msg0);
  const sig31 = lmsSignRef(I, 31, otsPrivs[31], T, C0, msg0);

  const flipBit = (bytes, idx, bit = 1) => {
    const copy = new Uint8Array(bytes);
    copy[idx] ^= bit;
    return copy;
  };
  const badQSig = new Uint8Array(sig0);
  badQSig.set(u32be(32), 0);

  // Externally cross-checked RFC 8554 Appendix A / Appendix F seed & tree ID adapted to
  // SP 800-208 LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8 (root T[1] independently verified via
  // Python hashlib.shake_256 with RFC 8554 Appendix A H(I || u32be(q) || u16be(i) || 0xff || SEED)).
  const appAI = hexToBytes('d08fabd4a2091ff0a8cb4ed834e74534');
  const appASeed = hexToBytes('a1c4696e2608035a886100d05cd99945eb3370731884a8235e2fb3d4d71f2547');
  const appA = lmsKeygenRef(appAI, appASeed);
  assert.equal(
    bytesToHex(appA.T[1]),
    'cfcab0fd3e570aad339cf0222a1da86d11431fda96ee4bd07b373ea15a2fc90f',
    'RFC 8554 Appendix A / SP 800-208 T[1] root must match independent Python hashlib.shake_256',
  );
  const appAMsg = new TextEncoder().encode('The enumeration in the Constitution, of certain rights, shall not be construed to deny or disparage others retained by the people.');
  const appAC = hexToBytes('000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f');
  const appASig0 = lmsSignRef(appAI, 0, appA.otsPrivs[0], appA.T, appAC, appAMsg);

  // Sanity-check official NIST FIPS 202 KAT expectations
  assert.equal(
    pqcLmsSpecA({ kind: 'keccak', op: 2, msg_hex: '' }).out_hex,
    '0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2ac3713831264adb47fb6bd1e058d5f004',
  );
  assert.equal(
    pqcLmsSpecA({ kind: 'keccak', op: 3, msg_hex: '' }).out_hex,
    'a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26',
  );
  assert.equal(
    pqcLmsSpecA({ kind: 'keccak', op: 3, msg_hex: '616263' }).out_hex,
    'b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0',
  );
  assert.equal(
    pqcLmsSpecA({ kind: 'keccak', op: 4, msg_hex: '', out_len: 32 }).out_hex,
    '46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f',
  );

  return [
    { name: 'fips202_sha3_384_empty', input: { kind: 'keccak', op: 2, msg_hex: '' } },
    { name: 'fips202_sha3_384_abc', input: { kind: 'keccak', op: 2, msg_hex: '616263' } },
    { name: 'fips202_sha3_512_empty', input: { kind: 'keccak', op: 3, msg_hex: '' } },
    { name: 'fips202_sha3_512_abc', input: { kind: 'keccak', op: 3, msg_hex: '616263' } },
    { name: 'fips202_sha3_512_multiblock_200b', input: { kind: 'keccak', op: 3, msg_hex: 'ab'.repeat(200) } },
    { name: 'fips202_shake256_empty_32', input: { kind: 'keccak', op: 4, msg_hex: '', out_len: 32 } },
    { name: 'fips202_shake256_empty_200', input: { kind: 'keccak', op: 4, msg_hex: '', out_len: 200 } },
    { name: 'fips202_bad_op', input: { kind: 'keccak', op: 99, msg_hex: '' } },
    { name: 'fips202_bad_len', input: { kind: 'keccak', op: 3, msg_hex: '', override_len: 1025 } },
    { name: 'sp800_208_lms_valid_leaf0', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig0), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_valid_leaf15', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig15), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_valid_leaf31', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig31), msg_hex: bytesToHex(msg0) } },
    { name: 'rfc8554_appA_sp800_208_lms_shake_m32_h5_leaf0', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(appA.pub), sig_hex: bytesToHex(appASig0), msg_hex: bytesToHex(appAMsg) } },
    { name: 'sp800_208_lms_forged_msg_1bit', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig0), msg_hex: bytesToHex(flipBit(msg0, 0)) } },
    { name: 'sp800_208_lms_forged_ots_1bit', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(flipBit(sig0, 40)), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_forged_path_1bit', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(flipBit(sig0, 1132)), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_forged_root_hi_1bit', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(flipBit(pub, 55)), sig_hex: bytesToHex(sig0), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_oob_leaf32', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(badQSig), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_bad_pub_type', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(flipBit(pub, 3)), sig_hex: bytesToHex(sig0), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_bad_sig_type', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(flipBit(sig0, 1131)), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_bad_msg_len', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig0), msg_hex: '', override_len: 1025 } },
    { name: 'sp800_208_lms_unknown_op', input: { kind: 'lms', op: 2, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig0), msg_hex: bytesToHex(msg0) } },
  ];
}

function buildMutants() {
  return [
    { name: 'M1_wrong_sha3_pad_0x01', fn: (inp) => pqcLmsSpecB(inp, { sha3Pad: 0x01 }) },
    { name: 'M2_wrong_shake_pad_0x06', fn: (inp) => pqcLmsSpecB(inp, { shakePad: 0x06 }) },
    { name: 'M3_keccak_23_rounds', fn: (inp) => pqcLmsSpecB(inp, { rounds: 23 }) },
    { name: 'M4_wrong_d_mesg_separator', fn: (inp) => pqcLmsSpecB(inp, { badDMesg: true }) },
    { name: 'M5_wrong_d_intr_separator', fn: (inp) => pqcLmsSpecB(inp, { badDIntr: true }) },
    { name: 'M6_off_by_one_winternitz_cksm', fn: (inp) => pqcLmsSpecB(inp, { badCksm: true }) },
    { name: 'M7_swapped_merkle_child_order', fn: (inp) => pqcLmsSpecB(inp, { swapMerkle: true }) },
    { name: 'M8_bypass_leaf_index_bound', fn: (inp) => pqcLmsSpecB(inp, { skipLeafBound: true }) },
    { name: 'M9_bypass_typecode_check', fn: (inp) => pqcLmsSpecB(inp, { skipTypeCheck: true }) },
    { name: 'M10_half_16b_root_compare', fn: (inp) => pqcLmsSpecB(inp, { halfRootCompare: true }) },
  ];
}

export function generateFrozenPqcLmsDossier() {
  const specLayer = computeSpecId(PQC_LMS_BEHAVIORAL_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...PQC_LMS_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...PQC_LMS_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const corpus = buildCorpus();

  const dualResult = runDualSpecCheck({
    specA: pqcLmsSpecA,
    specB: (inp) => pqcLmsSpecB(inp),
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 500,
    seed: 0x20261208c208n,
    randomInputGenerator: (rng) => {
      const pick = (n) => Number(rng.nextU64() % BigInt(n));
      const op = pick(3) + 2; // SHA3-384, SHA3-512, SHAKE256
      const mlen = pick(301);
      const msg = new Uint8Array(mlen);
      for (let i = 0; i < mlen; i++) msg[i] = pick(256);
      const out_len = op === 4 ? [32, 64, 136, 200][pick(4)] : undefined;
      return { kind: 'keccak', op, msg_hex: bytesToHex(msg), out_len };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec check must pass 100%');
  assert.equal(dualResult.cases_checked >= 520, true, 'Must check >= 520 dual-spec cases');

  const mutationResult = runMutationKillHarness({
    referenceSpec: pqcLmsSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_cnsa2_pqc_lms_behavioral_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'CNSA 2.0 FIPS 202 Keccak/SHA3/SHAKE256 + NIST SP 800-208 LMS Verifier Behavioral Contract',
    requirement_id: 'NOBLE-PQC-CNSA2-KECCAK-LMS-V1',
    requirement_text:
      'Pure behavioral specification of NIST FIPS 202 Keccak-f[1600] (SHA3-384, SHA3-512, SHAKE256) and NIST SP 800-208 / RFC 8554 LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8 post-quantum signature verification with constant-time 256-bit Merkle root comparison and fail-closed zero mutation of input buffers. Target-, ISA-, and candidate-SSA-agnostic at Layers 1-2; x86_64-sysv-pvh ABI bound strictly at Layer 3.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...PQC_LMS_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'lms_verify op != 1', rc: -44, mutation: 'none' },
      { case: 'lms_verify msg_len > 1024', rc: -1, mutation: 'none' },
      { case: 'lms_verify bad pubkey typecodes', rc: -2, mutation: 'none' },
      { case: 'lms_verify bad sig typecodes', rc: -3, mutation: 'none' },
      { case: 'lms_verify leaf index q >= 32', rc: -4, mutation: 'none' },
      { case: 'lms_verify Tc != T[1] (forged)', rc: -33, mutation: 'zero %io mutation' },
      { case: 'lms_verify Tc == T[1] (valid)', rc: 0, mutation: 'zero %io mutation' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      ok: pqcLmsSpecA(c.input).ok,
      rc: pqcLmsSpecA(c.input).rc,
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: pqcLmsSpecA(c.input),
    })),
    capability_manifest: PQC_LMS_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: PQC_LMS_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_4096B_ctx_and_4096B_readonly_io_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      role: 'spec_front_gate_pqc_lms_cnsa2',
      status: 'frozen_behavioral_spec',
      spec_impl_separation_enforced: true,
      note: '4-layer BLAKE3 identity decoupled from candidate .nssa and target machine bytes.',
    },
  });

  return { spec_layer: specLayer, contract_layer: contractLayer, abi_layer: abiLayer, dossier };
}

if (import.meta.main) {
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenPqcLmsDossier();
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
          path: 'tools/noble-spec-dossier/dossiers/pqc-lms-cnsa2.v1.json',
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
