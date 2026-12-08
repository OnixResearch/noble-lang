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

/**
 * Independent Spec A SP 800-208 / RFC 8554 LMS verifier (OpenSSL node:crypto SHAKE256).
 * Shares ZERO verification code with Spec B (`lmsVerifySpecB`).
 */
function lmsVerifySpecA(pub, sig, msg, op, overrideMsgLen) {
  if (op !== 1) return { ok: false, rc: -44 };
  const effLen = overrideMsgLen !== undefined ? overrideMsgLen : msg.length;
  if (effLen > 1024) return { ok: false, rc: -1 };
  if (pub.length !== 56) return { ok: false, rc: -2 };
  if (sig.length !== 1292) return { ok: false, rc: -3 };

  const pubView = new DataView(pub.buffer, pub.byteOffset, pub.byteLength);
  const pubLms = pubView.getUint32(0, false);
  const pubOts = pubView.getUint32(4, false);
  if (pubLms !== LMS_SHAKE_M32_H5 || pubOts !== LMOTS_SHAKE_N32_W8) {
    return { ok: false, rc: -2 };
  }

  const sigView = new DataView(sig.buffer, sig.byteOffset, sig.byteLength);
  const q = sigView.getUint32(0, false);
  const sigOts = sigView.getUint32(4, false);
  const sigLms = sigView.getUint32(1128, false);
  if (sigOts !== LMOTS_SHAKE_N32_W8 || sigLms !== LMS_SHAKE_M32_H5) {
    return { ok: false, rc: -3 };
  }
  if (q >= 32) return { ok: false, rc: -4 };

  const I = pub.subarray(8, 24);
  const expectedRoot = pub.subarray(24, 56);
  const C = sig.subarray(8, 40);
  const qBe = u32be(q);
  const Q = shake256_32_A(Buffer.concat([I, qBe, D_MESG, C, msg]));

  let cksm = 0;
  for (let i = 0; i < 32; i++) cksm += 255 - Q[i];
  const qCksm = new Uint8Array(34);
  qCksm.set(Q, 0);
  qCksm[32] = (cksm >>> 8) & 0xff;
  qCksm[33] = cksm & 0xff;

  const kcHasher = crypto.createHash('shake256', { outputLength: 32 });
  kcHasher.update(I);
  kcHasher.update(qBe);
  kcHasher.update(D_PBLC);
  for (let i = 0; i < 34; i++) {
    let cur = sig.subarray(40 + i * 32, 40 + (i + 1) * 32);
    for (let j = qCksm[i]; j < 255; j++) {
      const stepHash = crypto.createHash('shake256', { outputLength: 32 });
      stepHash.update(I);
      stepHash.update(qBe);
      stepHash.update(Uint8Array.of(0, i & 0xff, j & 0xff));
      stepHash.update(cur);
      cur = new Uint8Array(stepHash.digest());
    }
    kcHasher.update(cur);
  }
  const Kc = new Uint8Array(kcHasher.digest());

  let nodeNum = 32 + q;
  let tmp = shake256_32_A(Buffer.concat([I, u32be(nodeNum), D_LEAF, Kc]));
  for (let k = 0; k < 5; k++) {
    const isRightChild = (nodeNum & 1) === 1;
    nodeNum >>>= 1;
    const sibling = sig.subarray(1132 + k * 32, 1132 + (k + 1) * 32);
    tmp = isRightChild
      ? shake256_32_A(Buffer.concat([I, u32be(nodeNum), D_INTR, sibling, tmp]))
      : shake256_32_A(Buffer.concat([I, u32be(nodeNum), D_INTR, tmp, sibling]));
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

// Completely independent Spec B SP 800-208 / RFC 8554 LMS verifier helpers
// (ZERO code shared with Spec A: separate wire parser, separate Winternitz checksum,
// separate OTS chain evaluation, separate Merkle climb, and separate constant-time compare).

function be32ArrayB(val) {
  return [(val >>> 24) & 0xff, (val >>> 16) & 0xff, (val >>> 8) & 0xff, val & 0xff];
}

function parseBe32CursorB(bytes, cursor) {
  const b0 = bytes[cursor.pos++];
  const b1 = bytes[cursor.pos++];
  const b2 = bytes[cursor.pos++];
  const b3 = bytes[cursor.pos++];
  return (((b0 * 16777216) + (b1 * 65536) + (b2 * 256) + b3) >>> 0);
}

function takeSliceCursorB(bytes, cursor, len) {
  const out = [];
  for (let i = 0; i < len; i++) out.push(bytes[cursor.pos++]);
  return out;
}

function parseLmsPubKeyB(rawBytes) {
  if (rawBytes.length !== 56) return null;
  const cursor = { pos: 0 };
  const lmsType = parseBe32CursorB(rawBytes, cursor);
  const otsType = parseBe32CursorB(rawBytes, cursor);
  const treeI = takeSliceCursorB(rawBytes, cursor, 16);
  const rootT1 = takeSliceCursorB(rawBytes, cursor, 32);
  if (cursor.pos !== 56) return null;
  return { lmsType, otsType, treeI, rootT1 };
}

function parseLmsSigB(rawBytes) {
  if (rawBytes.length !== 1292) return null;
  const cursor = { pos: 0 };
  const leafQ = parseBe32CursorB(rawBytes, cursor);
  const otsType = parseBe32CursorB(rawBytes, cursor);
  const randC = takeSliceCursorB(rawBytes, cursor, 32);
  const yChains = [];
  for (let i = 0; i < 34; i++) {
    yChains.push(takeSliceCursorB(rawBytes, cursor, 32));
  }
  const lmsType = parseBe32CursorB(rawBytes, cursor);
  const authPath = [];
  for (let k = 0; k < 5; k++) {
    authPath.push(takeSliceCursorB(rawBytes, cursor, 32));
  }
  if (cursor.pos !== 1292) return null;
  return { leafQ, otsType, randC, yChains, lmsType, authPath };
}

function computeWinternitzDigestB(qBytes, badCksm) {
  // RFC 8554 §4.4 Checksum(S) for w = 8, ls = 0: sum_{i=0}^{31} ((2^w - 1) - coef(S, i, w))
  const topVal = badCksm ? 254n : 255n;
  let acc = 0n;
  for (let idx = 0; idx < 32; idx++) {
    acc += topVal - BigInt(qBytes[idx]);
  }
  const digits = [];
  for (let idx = 0; idx < 32; idx++) digits.push(qBytes[idx]);
  digits.push(Number((acc >> 8n) & 0xffn));
  digits.push(Number(acc & 0xffn));
  return digits;
}

function evalLmotsPublicKeyB(treeI, leafQ, digits, yChains, shake32B) {
  const qBytes = be32ArrayB(leafQ);
  const preimageKc = [...treeI, ...qBytes, 0x80, 0x80];
  for (let chainIdx = 0; chainIdx < 34; chainIdx++) {
    let cur = yChains[chainIdx];
    const startStep = digits[chainIdx];
    const idxHi = (chainIdx >>> 8) & 0xff;
    const idxLo = chainIdx & 0xff;
    for (let step = startStep; step < 255; step++) {
      const stepInput = [...treeI, ...qBytes, idxHi, idxLo, step & 0xff, ...cur];
      cur = Array.from(shake32B(Uint8Array.from(stepInput)));
    }
    for (let b = 0; b < 32; b++) preimageKc.push(cur[b]);
  }
  return Array.from(shake32B(Uint8Array.from(preimageKc)));
}

function climbMerkleTreeB(treeI, leafQ, kcBytes, authPath, shake32B, opts) {
  const dIntrBytes = opts.badDIntr ? [0x82, 0x82] : [0x83, 0x83];
  let nodeIdx = 32 + leafQ;
  let curNode = Array.from(
    shake32B(Uint8Array.from([...treeI, ...be32ArrayB(nodeIdx), 0x82, 0x82, ...kcBytes])),
  );
  for (let level = 0; level < 5; level++) {
    const oddBit = nodeIdx % 2 === 1;
    nodeIdx = Math.floor(nodeIdx / 2);
    const sib = authPath[level];
    const rightSide = opts.swapMerkle ? !oddBit : oddBit;
    const combined = rightSide
      ? [...treeI, ...be32ArrayB(nodeIdx), ...dIntrBytes, ...sib, ...curNode]
      : [...treeI, ...be32ArrayB(nodeIdx), ...dIntrBytes, ...curNode, ...sib];
    curNode = Array.from(shake32B(Uint8Array.from(combined)));
  }
  return curNode;
}

function lmsVerifySpecB(pubBytes, sigBytes, msgBytes, op, overrideMsgLen, opts) {
  if (op !== 1) return { ok: false, rc: -44 };
  const effLen = overrideMsgLen !== undefined ? overrideMsgLen : msgBytes.length;
  if (effLen > 1024) return { ok: false, rc: -1 };

  const pk = parseLmsPubKeyB(pubBytes);
  if (!pk) return { ok: false, rc: -2 };
  if (!opts.skipTypeCheck && (pk.lmsType !== 0x0000000f || pk.otsType !== 0x0000000c)) {
    return { ok: false, rc: -2 };
  }

  const sig = parseLmsSigB(sigBytes);
  if (!sig) return { ok: false, rc: -3 };
  if (!opts.skipTypeCheck && (sig.otsType !== 0x0000000c || sig.lmsType !== 0x0000000f)) {
    return { ok: false, rc: -3 };
  }
  if (!opts.skipLeafBound && sig.leafQ >= 32) return { ok: false, rc: -4 };

  const rounds = opts.rounds || 24;
  const shakePad = opts.shakePad ?? 0x1f;
  const shake32B = (buf) => keccakSpongeB(buf, 136, shakePad, 32, rounds);

  const dMesgBytes = opts.badDMesg ? [0x80, 0x80] : [0x81, 0x81];
  const msgPreimage = [
    ...pk.treeI,
    ...be32ArrayB(sig.leafQ),
    ...dMesgBytes,
    ...sig.randC,
    ...Array.from(msgBytes),
  ];
  const qDigest = Array.from(shake32B(Uint8Array.from(msgPreimage)));
  const wDigits = computeWinternitzDigestB(qDigest, Boolean(opts.badCksm));
  const kcBytes = evalLmotsPublicKeyB(pk.treeI, sig.leafQ, wDigits, sig.yChains, shake32B);
  const candRoot = climbMerkleTreeB(pk.treeI, sig.leafQ, kcBytes, sig.authPath, shake32B, opts);

  const cmpLen = opts.halfRootCompare ? 16 : 32;
  let accumXor = 0;
  for (let i = 0; i < cmpLen; i++) {
    accumXor |= candRoot[i] ^ pk.rootT1[i];
  }
  return accumXor === 0 ? { ok: true, rc: 0 } : { ok: false, rc: -33 };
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
    inp.override_len,
    opts,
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

  // Externally cross-checked RFC 8554 Appendix A / SP 800-208 §4.2 derivation vector:
  // x[i] = H(I || u32be(q) || u16be(i) || 0xff || SEED) with RFC 8554 Appendix C tree I, SEED, and message
  const rfcI = hexToBytes('d08fabd4a2091ff0a8cb4ed834e74534');
  const rfcSeed = hexToBytes('a1c4696e2608035a886100d05cd99945eb3370731884a8235e2fb3d4d71f2547');
  const rfcC = hexToBytes('1394058e625e0e740b63e794c4e43767312e577e9f9d4558148d7f9f5d5e1c3f');
  const rfcMsg = new TextEncoder().encode(
    'The enumeration in the Constitution, of certain rights, shall not be construed to deny or disparage others retained by the people.\n',
  );
  const rfcX0Preimage = concatBytes(rfcI, u32be(0), new Uint8Array([0x00, 0x00, 0xff]), rfcSeed);
  const rfcTree = lmsKeygenRef(rfcI, rfcSeed);
  const rfcSig0 = lmsSignRef(rfcI, 0, rfcTree.otsPrivs[0], rfcTree.T, rfcC, rfcMsg);
  const rfcSig17 = lmsSignRef(rfcI, 17, rfcTree.otsPrivs[17], rfcTree.T, rfcC, rfcMsg);

  // External cross-check assertions (verified independently via Python hashlib.shake_256)
  assert.equal(
    bytesToHex(shake256_32_A(rfcX0Preimage)),
    'b77dba3443751e844b0678cd37c2f29b1281bd797461cff6274a845d386b9bb6',
    'RFC 8554 App A x[0] derivation digest mismatch',
  );
  assert.equal(
    bytesToHex(rfcTree.T[1]),
    'cfcab0fd3e570aad339cf0222a1da86d11431fda96ee4bd07b373ea15a2fc90f',
    'RFC 8554 / SP 800-208 App A Merkle root T[1] mismatch',
  );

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
    { name: 'rfc8554_sp800_208_app_a_x0_derivation', input: { kind: 'keccak', op: 4, msg_hex: bytesToHex(rfcX0Preimage), out_len: 32 } },
    { name: 'fips202_bad_op', input: { kind: 'keccak', op: 99, msg_hex: '' } },
    { name: 'fips202_bad_len', input: { kind: 'keccak', op: 3, msg_hex: '', override_len: 1025 } },
    { name: 'sp800_208_lms_valid_leaf0', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig0), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_valid_leaf15', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig15), msg_hex: bytesToHex(msg0) } },
    { name: 'sp800_208_lms_valid_leaf31', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(pub), sig_hex: bytesToHex(sig31), msg_hex: bytesToHex(msg0) } },
    { name: 'rfc8554_sp800_208_app_a_lms_valid_leaf0', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(rfcTree.pub), sig_hex: bytesToHex(rfcSig0), msg_hex: bytesToHex(rfcMsg) } },
    { name: 'rfc8554_sp800_208_app_a_lms_valid_leaf17', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(rfcTree.pub), sig_hex: bytesToHex(rfcSig17), msg_hex: bytesToHex(rfcMsg) } },
    { name: 'rfc8554_sp800_208_app_a_lms_forged_1bit', input: { kind: 'lms', op: 1, pub_hex: bytesToHex(rfcTree.pub), sig_hex: bytesToHex(flipBit(rfcSig17, 1132)), msg_hex: bytesToHex(rfcMsg) } },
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
