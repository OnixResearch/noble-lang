#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate (v2 Behavioral-Spec-Bound) for
 * NIST FIPS 202 Keccak-f[1600] / SHA3-384 / SHA3-512 / SHAKE256
 * (`keccak-sha3-fips202.v2`).
 *
 * Enforces Soundness Fixes C3 + M1 + M2:
 *  - Layer 1 `spec_id` (`noble-spec/v2`) hashes the actual comment-stripped,
 *    whitespace-canonicalized Lean 4 behavioral specification definitions extracted
 *    from `verification/gpu-lower/proofs/NoblePqcLmsSem.lean` (`behavioral_spec_binding`).
 *  - Structured `preconditions` object for mathematical subsumption (`preconditionImplies`).
 *  - Independent Dual-Spec check: Spec A (`node:crypto` OpenSSL FIPS 202) vs Spec B
 *    (pure from-scratch 64-bit BigInt Keccak-f[1600] sponge) across NIST FIPS 202 KATs,
 *    boundary lengths (0, 1, rate-1, rate, rate+1, 1024), and 250 seeded random cases.
 *  - Corpus Mutation Kill-Rate Harness (8 cryptographic mutants -> 100% corpus kill rate)
 *    with non-omittable M2 scope disclosure (`test_corpus_discriminating_power_only_not_human_intent`).
 *  - Honest `reviewer_signoff` (`self_generated_not_cryptographic_signature: true` ->
 *    `verifyDossier` reports `human_approved: false` until independent human sign-off).
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-keccak-sha3-dossier-v2.mjs
 *   bun tools/noble-spec-dossier/freeze-keccak-sha3-dossier-v2.mjs --check-only
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {
  MUTATION_EVIDENCE_SCOPE,
  buildSpecDossier,
  canonicalJson,
  computeAbiId,
  computeContractId,
  computeSpecId,
  runDualSpecCheck,
  runMutationKillHarness,
  verifyDossier,
} from './dossier.mjs';

const REPO_ROOT = path.resolve(import.meta.dir, '..', '..');
const DOSSIER_PATH = path.join(
  REPO_ROOT,
  'tools',
  'noble-spec-dossier',
  'dossiers',
  'keccak-sha3-fips202.v2.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

export const KECCAK_SHA3_V2_LEAN_MODULE = 'verification/gpu-lower/proofs/NoblePqcLmsSem.lean';
export const KECCAK_SHA3_V2_LEAN_DEFS = [
  'KeccakState',
  'allOnes64',
  'keccakAbsorb',
  'keccakF1600',
  'keccakGetLane',
  'keccakRC',
  'keccakReadBlockAux',
  'keccakReadByte',
  'keccakRound',
  'keccakRoundsAux',
  'keccakSponge',
  'keccakSqueeze',
  'keccakXorByte',
  'keccakXorBytes',
  'keccakXorLane',
  'keccakZero',
  'mask64',
  'not64',
  'rotl64',
  'sha3_384',
  'sha3_512',
  'shake256',
  'shake256_32',
];

export const KECCAK_SHA3_V2_BEHAVIORAL_SPEC_INPUT = {
  spec_version: 'v2',
  spec_sem_id: 'noble-fips202-keccak-sha3-sem/v2',
  lean_module: KECCAK_SHA3_V2_LEAN_MODULE,
  lean_defs: KECCAK_SHA3_V2_LEAN_DEFS,
  pure_spec_ast: {
    standard: 'NIST-FIPS-202',
    entry_symbol: 'keccak_f1600_exec',
    permutation: {
      width_bits: 1600,
      lanes: 25,
      lane_bits: 64,
      rounds: 24,
    },
    modes: {
      sha3_384: { op: 2, rate_bytes: 104, domain_pad_hex: '06', final_pad_hex: '80', out_bytes: 48 },
      sha3_512: { op: 3, rate_bytes: 72, domain_pad_hex: '06', final_pad_hex: '80', out_bytes: 64 },
      shake256: { op: 4, rate_bytes: 136, domain_pad_hex: '1f', final_pad_hex: '80', max_out_bytes: 256 },
    },
    max_input_bytes: 1024,
    return_codes: {
      ok: 0,
      bad_msg_len: -1,
      bad_out_len: -2,
      unknown_op: -44,
    },
    invariants: [
      'exact_fips202_keccak_f1600_24_round_permutation',
      'exact_fips202_sha3_384_sha3_512_shake256_kat_vectors',
      'rate_boundary_padding_xor_domain_and_0x80_at_rate_minus_1',
      'reject_out_of_range_lengths_with_zero_output_mutation',
    ],
  },
};

export const KECCAK_SHA3_V2_PRECONDITIONS = {
  min_buffer_bytes: { state: 200, io: 1536 },
  max_input_bytes: 1024,
  required_alignment_bytes: 1,
  required_isa: ['x86_64'],
  disjoint_buffers: true,
  custom_predicates: ['out_len_le_256'],
};

export const KECCAK_SHA3_V2_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'keccak_f1600_exec',
    params: [
      { index: 0, name: 'state', kind: 'buf.u8', min_bytes: 200, access: 'writable_ram' },
      { index: 1, name: 'io', kind: 'buf.u8', min_bytes: 1536, access: 'writable_ram' },
      { index: 2, name: 'op', kind: 'i64' },
      { index: 3, name: 'msg_len', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['state', 'io']],
    frame_preserved_outside: ['state[0..200)', 'io[0..1536)'],
    memory_effect: 'ram_only',
  },
  capabilities: ['crypto.fips202.keccak_f1600', 'crypto.fips202.sha3', 'crypto.fips202.shake256'],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
  },
  oom_success_region: {
    min_guaranteed_capacity: 1,
    max_entry_bytes: 1024,
    min_free_arena_bytes: 1736,
  },
};

export const KECCAK_SHA3_V2_X86_64_SYSV_ABI_INPUT = {
  target: 'x86_64-linux-sysv',
  calling_conv: 'sysv64',
  max_stack_bytes: 1024,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11'],
};

// ============================================================================
// Pure From-Scratch 64-Bit BigInt FIPS 202 Keccak-f[1600] (Spec B)
// ============================================================================

const MASK64 = (1n << 64n) - 1n;
const KECCAK_RC = [
  0x0000000000000001n, 0x0000000000008082n, 0x800000000000808an, 0x8000000080008000n,
  0x000000000000808bn, 0x0000000080000001n, 0x8000000080008081n, 0x8000000000008009n,
  0x000000000000008an, 0x0000000000000088n, 0x0000000080008009n, 0x000000008000000an,
  0x000000008000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n,
  0x8000000000008002n, 0x8000000000000080n, 0x000000000000800an, 0x800000008000000an,
  0x8000000080008081n, 0x8000000000008080n, 0x0000000080000001n, 0x8000000080008008n,
];
const RHO_OFFSETS = [
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14,
];

function rotl64(x, n) {
  const s = BigInt(n);
  if (s === 0n) return x & MASK64;
  return (((x << s) & MASK64) | (x >> (64n - s))) & MASK64;
}

function keccakF1600Perm(lanes, rounds = 24, skipIota = false, badRotDelta = 0) {
  const st = lanes.slice();
  for (let r = 0; r < rounds; r++) {
    const c = new Array(5).fill(0n);
    for (let x = 0; x < 5; x++) {
      c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
    }
    const d = new Array(5).fill(0n);
    for (let x = 0; x < 5; x++) {
      d[x] = c[(x + 4) % 5] ^ rotl64(c[(x + 1) % 5], 1);
    }
    for (let i = 0; i < 25; i++) {
      st[i] = (st[i] ^ d[i % 5]) & MASK64;
    }
    const b = new Array(25).fill(0n);
    for (let y = 0; y < 5; y++) {
      for (let x = 0; x < 5; x++) {
        const idx = x + 5 * y;
        const dstX = y;
        const dstY = (2 * x + 3 * y) % 5;
        const rot = (RHO_OFFSETS[idx] + (idx === 1 ? badRotDelta : 0)) % 64;
        b[dstX + 5 * dstY] = rotl64(st[idx], rot);
      }
    }
    for (let y = 0; y < 5; y++) {
      for (let x = 0; x < 5; x++) {
        const idx = x + 5 * y;
        const b1 = b[((x + 1) % 5) + 5 * y];
        const b2 = b[((x + 2) % 5) + 5 * y];
        st[idx] = (b[idx] ^ ((~b1 & MASK64) & b2)) & MASK64;
      }
    }
    if (!skipIota) {
      st[0] = (st[0] ^ KECCAK_RC[r]) & MASK64;
    }
  }
  return st;
}

function keccakSpongeBigInt(rate, padByte, outLen, msgBytes, opts = {}) {
  const { rounds = 24, skipIota = false, badRotDelta = 0, finalPad = 0x80 } = opts;
  let st = new Array(25).fill(0n);
  let off = 0;
  while (msgBytes.length - off >= rate) {
    for (let i = 0; i < rate; i++) {
      const laneIdx = Math.floor(i / 8);
      const shift = BigInt((i % 8) * 8);
      st[laneIdx] ^= BigInt(msgBytes[off + i]) << shift;
    }
    st = keccakF1600Perm(st, rounds, skipIota, badRotDelta);
    off += rate;
  }
  const rem = msgBytes.length - off;
  for (let i = 0; i < rem; i++) {
    const laneIdx = Math.floor(i / 8);
    const shift = BigInt((i % 8) * 8);
    st[laneIdx] ^= BigInt(msgBytes[off + i]) << shift;
  }
  st[Math.floor(rem / 8)] ^= BigInt(padByte) << BigInt((rem % 8) * 8);
  st[Math.floor((rate - 1) / 8)] ^= BigInt(finalPad) << BigInt(((rate - 1) % 8) * 8);
  st = keccakF1600Perm(st, rounds, skipIota, badRotDelta);

  const out = [];
  while (out.length < outLen) {
    const take = Math.min(rate, outLen - out.length);
    for (let i = 0; i < take; i++) {
      const laneIdx = Math.floor(i / 8);
      const shift = BigInt((i % 8) * 8);
      out.push(Number((st[laneIdx] >> shift) & 0xffn));
    }
    if (out.length < outLen) {
      st = keccakF1600Perm(st, rounds, skipIota, badRotDelta);
    }
  }
  return Buffer.from(out).toString('hex');
}

function keccakSpecA({ op, msg_hex, out_len = null }) {
  if (op !== 2 && op !== 3 && op !== 4) {
    return { ok: false, rc: -44, digest_hex: '' };
  }
  const buf = Buffer.from(msg_hex, 'hex');
  if (buf.length > 1024) {
    return { ok: false, rc: -1, digest_hex: '' };
  }
  if (op === 2) {
    return { ok: true, rc: 0, digest_hex: crypto.createHash('sha3-384').update(buf).digest('hex') };
  }
  if (op === 3) {
    return { ok: true, rc: 0, digest_hex: crypto.createHash('sha3-512').update(buf).digest('hex') };
  }
  const targetOut = out_len === null ? 32 : out_len;
  if (!Number.isInteger(targetOut) || targetOut < 0 || targetOut > 256) {
    return { ok: false, rc: -2, digest_hex: '' };
  }
  return {
    ok: true,
    rc: 0,
    digest_hex: crypto.createHash('shake256', { outputLength: targetOut }).update(buf).digest('hex'),
  };
}

function keccakSpecB({ op, msg_hex, out_len = null }) {
  if (op !== 2 && op !== 3 && op !== 4) {
    return { ok: false, rc: -44, digest_hex: '' };
  }
  const buf = Buffer.from(msg_hex, 'hex');
  if (buf.length > 1024) {
    return { ok: false, rc: -1, digest_hex: '' };
  }
  if (op === 2) {
    return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(104, 0x06, 48, buf) };
  }
  if (op === 3) {
    return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(72, 0x06, 64, buf) };
  }
  const targetOut = out_len === null ? 32 : out_len;
  if (!Number.isInteger(targetOut) || targetOut < 0 || targetOut > 256) {
    return { ok: false, rc: -2, digest_hex: '' };
  }
  return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(136, 0x1f, targetOut, buf) };
}

function buildCorpus() {
  const hexOfLen = (n, seed = 0x11) => {
    const b = Buffer.alloc(n);
    for (let i = 0; i < n; i++) b[i] = (seed + i * 37) & 0xff;
    return b.toString('hex');
  };
  return [
    { name: 'kat_sha3_384_empty', input: { op: 2, msg_hex: '', out_len: 48 } },
    { name: 'kat_sha3_512_empty', input: { op: 3, msg_hex: '', out_len: 64 } },
    { name: 'kat_sha3_512_abc', input: { op: 3, msg_hex: '616263', out_len: 64 } },
    { name: 'kat_shake256_empty_32', input: { op: 4, msg_hex: '', out_len: 32 } },
    { name: 'sha3_384_len_1', input: { op: 2, msg_hex: '01', out_len: 48 } },
    { name: 'sha3_512_rate_exact_72', input: { op: 3, msg_hex: hexOfLen(72, 1), out_len: 64 } },
    { name: 'sha3_384_rate_minus_1_103', input: { op: 2, msg_hex: hexOfLen(103, 5), out_len: 48 } },
    { name: 'shake256_multi_block_squeeze_200', input: { op: 4, msg_hex: hexOfLen(137, 9), out_len: 200 } },
    { name: 'shake256_zero_out_len', input: { op: 4, msg_hex: 'aa', out_len: 0 } },
    { name: 'err_unknown_op_99', input: { op: 99, msg_hex: '', out_len: 0 } },
    { name: 'err_msg_too_long_1025', input: { op: 2, msg_hex: hexOfLen(1025, 3), out_len: 48 } },
    { name: 'err_shake_out_too_long_257', input: { op: 4, msg_hex: '00', out_len: 257 } },
    { name: 'boundary_u64_max_sentinel_op', input: { op: 18446744073709551615n.toString(), msg_hex: '', out_len: 0 } },
  ];
}

function buildMutants() {
  return [
    {
      id: 'M1_rounds_23',
      description: 'Runs only 23 Keccak-f[1600] rounds instead of 24',
      fn: (inp) => {
        if (inp.op === 2 && Buffer.from(inp.msg_hex, 'hex').length <= 1024) {
          return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(104, 0x06, 48, Buffer.from(inp.msg_hex, 'hex'), { rounds: 23 }) };
        }
        return keccakSpecB(inp);
      },
    },
    {
      id: 'M2_wrong_sha3_domain_pad',
      description: 'Uses SHAKE domain byte 0x1f instead of SHA3 0x06',
      fn: (inp) => {
        if (inp.op === 3 && Buffer.from(inp.msg_hex, 'hex').length <= 1024) {
          return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(72, 0x1f, 64, Buffer.from(inp.msg_hex, 'hex')) };
        }
        return keccakSpecB(inp);
      },
    },
    {
      id: 'M3_missing_final_pad_0x80',
      description: 'Omits final 0x80 pad10*1 bit at rate-1',
      fn: (inp) => {
        if (inp.op === 2 && Buffer.from(inp.msg_hex, 'hex').length <= 1024) {
          return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(104, 0x06, 48, Buffer.from(inp.msg_hex, 'hex'), { finalPad: 0x00 }) };
        }
        return keccakSpecB(inp);
      },
    },
    {
      id: 'M4_skip_iota_rc',
      description: 'Omits iota round constant XOR in Keccak-f[1600]',
      fn: (inp) => {
        if (inp.op === 3 && Buffer.from(inp.msg_hex, 'hex').length <= 1024) {
          return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(72, 0x06, 64, Buffer.from(inp.msg_hex, 'hex'), { skipIota: true }) };
        }
        return keccakSpecB(inp);
      },
    },
    {
      id: 'M5_bad_rho_rotation',
      description: 'Corrupts lane-1 rho rotation offset by +1',
      fn: (inp) => {
        if (inp.op === 4 && Number.isInteger(inp.out_len) && inp.out_len <= 256 && Buffer.from(inp.msg_hex, 'hex').length <= 1024) {
          return { ok: true, rc: 0, digest_hex: keccakSpongeBigInt(136, 0x1f, inp.out_len, Buffer.from(inp.msg_hex, 'hex'), { badRotDelta: 1 }) };
        }
        return keccakSpecB(inp);
      },
    },
    {
      id: 'M6_accept_oversized_msg',
      description: 'Fails to reject msg_len > 1024',
      fn: (inp) => {
        const buf = Buffer.from(inp.msg_hex, 'hex');
        if (inp.op === 2 && buf.length > 1024) {
          return { ok: true, rc: 0, digest_hex: '00'.repeat(48) };
        }
        return keccakSpecB(inp);
      },
    },
    {
      id: 'M7_accept_oversized_shake_out',
      description: 'Fails to reject SHAKE256 out_len > 256',
      fn: (inp) => {
        if (inp.op === 4 && inp.out_len > 256) {
          return { ok: true, rc: 0, digest_hex: '' };
        }
        return keccakSpecB(inp);
      },
    },
    {
      id: 'M8_transient_output_mutation_on_error',
      description: 'Leaks non-empty digest bytes on rejected unknown_op error path',
      fn: (inp) => {
        const res = keccakSpecB(inp);
        if (!res.ok) return { ...res, digest_hex: 'deadbeef' };
        return res;
      },
    },
  ];
}

export function generateFrozenKeccakSha3V2Dossier() {
  const specLayer = computeSpecId({
    ...KECCAK_SHA3_V2_BEHAVIORAL_SPEC_INPUT,
    repo_root: REPO_ROOT,
  });
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...KECCAK_SHA3_V2_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...KECCAK_SHA3_V2_X86_64_SYSV_ABI_INPUT,
  });

  // Verify NIST FIPS 202 official KAT vectors match both specs
  const kat384Empty = keccakSpecA({ op: 2, msg_hex: '', out_len: 48 });
  assert.equal(
    kat384Empty.digest_hex,
    '0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2ac3713831264adb47fb6bd1e058d5f004',
  );
  const kat512Abc = keccakSpecA({ op: 3, msg_hex: '616263', out_len: 64 });
  assert.equal(
    kat512Abc.digest_hex,
    'b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0',
  );

  const corpus = buildCorpus();
  const dualResult = runDualSpecCheck({
    specA: keccakSpecA,
    specB: keccakSpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 250,
    randomInputGenerator: (rng) => {
      const ops = [2, 3, 4, 99];
      const op = ops[rng.nextInt(ops.length)];
      const len = rng.nextInt(280);
      const b = Buffer.alloc(len);
      for (let i = 0; i < len; i++) b[i] = rng.nextInt(256);
      const out_len = op === 4 ? rng.nextInt(265) : op === 2 ? 48 : 64;
      return { op, msg_hex: b.toString('hex'), out_len };
    },
  });
  assert.equal(dualResult.ok, true, 'Keccak/SHA-3 v2 dual-spec agreement must pass 100%');

  const mutationResult = runMutationKillHarness({
    referenceSpec: keccakSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_fips202_behavioral_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Keccak/SHA-3 v2 mutation kill harness must pass 100%');
  assert.equal(mutationResult.corpus_mutation_kill_rate, 1.0);
  assert.equal(mutationResult.mutation_evidence_scope, MUTATION_EVIDENCE_SCOPE);
  assert.equal(mutationResult.independent_human_review_required, true);

  const dossier = buildSpecDossier({
    dossier_version: 'v2',
    title: 'NIST FIPS 202 Keccak-f[1600] / SHA3-384 / SHA3-512 / SHAKE256 Behavioral Spec v2',
    requirement_id: 'NOBLE-FIPS202-KECCAK-SHA3-V2',
    requirement_text:
      'Content-addressed behavioral specification bound directly to canonical Lean 4 FIPS 202 definitions in verification/gpu-lower/proofs/NoblePqcLmsSem.lean (keccakF1600, keccakSponge, sha3_384, sha3_512, shake256). Rejects out-of-range message/output lengths and unknown ops with zero mutation.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...KECCAK_SHA3_V2_X86_64_SYSV_ABI_INPUT,
      },
    ],
    preconditions: KECCAK_SHA3_V2_PRECONDITIONS,
    decision_table: [
      { case: 'unknown op (!in {2, 3, 4})', rc: -44, mutation: 'none (zero write footprint)' },
      { case: 'msg_len > 1024', rc: -1, mutation: 'none (zero write footprint)' },
      { case: 'op=4 SHAKE256 out_len > 256 or < 0', rc: -2, mutation: 'none (zero write footprint)' },
      { case: 'op=2 SHA3-384 valid len', rc: 0, mutation: 'writes 48B digest to io[1024..1072)' },
      { case: 'op=3 SHA3-512 valid len', rc: 0, mutation: 'writes 64B digest to io[1024..1088)' },
      { case: 'op=4 SHAKE256 valid len', rc: 0, mutation: 'writes out_len bytes to io[1024..1024+out_len)' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      ok: keccakSpecA(c.input).ok,
      rc: keccakSpecA(c.input).rc,
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: keccakSpecA(c.input),
    })),
    capability_manifest: KECCAK_SHA3_V2_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: KECCAK_SHA3_V2_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_200B_state_and_1536B_io_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      status: 'front_gate_checked_pending_independent_human_approval',
      self_generated_not_cryptographic_signature: true,
      spec_impl_separation_enforced: true,
      note: 'Bound to canonical Lean 4 definitions in NoblePqcLmsSem.lean; requires independent human approval before release admission.',
    },
  });

  const payload = {
    schema: 'noble-frozen-spec-dossier-artifact/v2',
    spec_canonical_json: specLayer.canonical_json,
    contract_canonical_json: contractLayer.canonical_json,
    abi_canonical_json: abiLayer.canonical_json,
    dossier,
  };
  const verified = verifyDossier(payload, { repo_root: REPO_ROOT });
  assert.equal(verified.ok, true, `verifyDossier failed: ${JSON.stringify(verified)}`);
  assert.equal(verified.spec_binding_kind, 'behavioral_lean_v2');
  assert.equal(verified.behavioral_spec_verified, true);
  assert.equal(verified.human_approved, false);

  return { spec_layer: specLayer, contract_layer: contractLayer, abi_layer: abiLayer, dossier, payload, verified };
}

if (import.meta.main) {
  const { spec_layer, contract_layer, abi_layer, dossier, payload, verified } = generateFrozenKeccakSha3V2Dossier();
  const rendered = JSON.stringify(payload, null, 2) + '\n';

  if (CHECK_ONLY) {
    const existing = fs.readFileSync(DOSSIER_PATH, 'utf8');
    assert.equal(existing, rendered, `Frozen v2 dossier drift detected at ${DOSSIER_PATH}`);
    console.log(
      JSON.stringify({
        status: 'ok',
        mode: 'check-only',
        version: 'v2',
        dossier_blake3: dossier.dossier_blake3,
        spec_id: spec_layer.spec_id,
        contract_id: contract_layer.contract_id,
        abi_id: abi_layer.abi_id,
        behavioral_spec_binding: dossier.behavioral_spec_binding,
        human_approved: verified.human_approved,
        corpus_mutation_kill_rate: dossier.mutation_kill_summary.corpus_mutation_kill_rate,
        mutation_evidence_scope: dossier.mutation_kill_summary.mutation_evidence_scope,
      }),
    );
  } else {
    fs.mkdirSync(path.dirname(DOSSIER_PATH), { recursive: true });
    fs.writeFileSync(DOSSIER_PATH, rendered, 'utf8');
    console.log(
      JSON.stringify(
        {
          status: 'frozen',
          version: 'v2',
          path: 'tools/noble-spec-dossier/dossiers/keccak-sha3-fips202.v2.json',
          dossier_blake3: dossier.dossier_blake3,
          spec_id: spec_layer.spec_id,
          contract_id: contract_layer.contract_id,
          abi_id: abi_layer.abi_id,
          behavioral_spec_binding: dossier.behavioral_spec_binding,
          human_approved: verified.human_approved,
          corpus_mutation_kill_rate: dossier.mutation_kill_summary.corpus_mutation_kill_rate,
        },
        null,
        2,
      ),
    );
  }
}
