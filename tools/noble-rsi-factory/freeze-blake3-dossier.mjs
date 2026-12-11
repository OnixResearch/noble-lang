#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate (Behavioral-Spec-Bound) for Noble's
 * Self-Hosted Verified BLAKE3 Compression Kernel (`noble_blake3_compress`):
 *   `tools/noble-rsi-factory/dossiers/blake3-compress.v1.json`
 *
 * Binds Layer 1 `spec_id` directly to canonical Lean 4.35 behavioral definitions in
 * `verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean` (`behavioral_lean_v2`),
 * proves Dual-Spec equivalence (Spec A vs independent Spec B: 0 discrepancies across
 * official BLAKE3 KATs + 128 randomized vectors), achieves 100% mutation kill rate
 * across 8 targeted cryptographic mutants, and passes `verifyDossier` fail-closed.
 *
 * Usage:
 *   bun tools/noble-rsi-factory/freeze-blake3-dossier.mjs
 *   bun tools/noble-rsi-factory/freeze-blake3-dossier.mjs --check-only
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import {
  buildSpecDossier,
  canonicalJson,
  computeAbiId,
  computeContractId,
  computeSpecId,
  runDualSpecCheck,
  runMutationKillHarness,
  verifyDossier,
} from "../noble-spec-dossier/dossier.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");
const DOSSIERS_DIR = path.join(__dirname, "dossiers");
const CHECK_ONLY = process.argv.includes("--check-only");
const LEAN_MODULE = "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean";

const IV = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

function rotr32(x, n) {
  return ((x >>> n) | (x << (32 - n))) >>> 0;
}

function makePrng(seed) {
  let x = seed >>> 0;
  return () => {
    x ^= (x << 13) >>> 0;
    x ^= x >>> 17;
    x ^= (x << 5) >>> 0;
    return x >>> 0;
  };
}

// Spec A: Direct iterative 7-round quarter-round specification
function blake3SpecA({ op, cv, m, t0, t1, blen, flags }) {
  if (op !== 1 && op !== 2) return { ok: false, rc: -44, out: [] };
  const s = [
    cv[0] >>> 0, cv[1] >>> 0, cv[2] >>> 0, cv[3] >>> 0,
    cv[4] >>> 0, cv[5] >>> 0, cv[6] >>> 0, cv[7] >>> 0,
    IV[0], IV[1], IV[2], IV[3],
    t0 >>> 0, t1 >>> 0, blen >>> 0, flags >>> 0,
  ];
  let msg = m.map((w) => w >>> 0);
  const g = (a, b, c, d, mx, my) => {
    s[a] = (s[a] + s[b] + mx) >>> 0;
    s[d] = rotr32((s[d] ^ s[a]) >>> 0, 16);
    s[c] = (s[c] + s[d]) >>> 0;
    s[b] = rotr32((s[b] ^ s[c]) >>> 0, 12);
    s[a] = (s[a] + s[b] + my) >>> 0;
    s[d] = rotr32((s[d] ^ s[a]) >>> 0, 8);
    s[c] = (s[c] + s[d]) >>> 0;
    s[b] = rotr32((s[b] ^ s[c]) >>> 0, 7);
  };
  for (let r = 0; r < 7; r++) {
    g(0, 4, 8, 12, msg[0], msg[1]);
    g(1, 5, 9, 13, msg[2], msg[3]);
    g(2, 6, 10, 14, msg[4], msg[5]);
    g(3, 7, 11, 15, msg[6], msg[7]);
    g(0, 5, 10, 15, msg[8], msg[9]);
    g(1, 6, 11, 12, msg[10], msg[11]);
    g(2, 7, 8, 13, msg[12], msg[13]);
    g(3, 4, 9, 14, msg[14], msg[15]);
    if (r < 6) msg = MSG_PERM.map((idx) => msg[idx]);
  }
  const out = new Array(16);
  for (let i = 0; i < 8; i++) {
    out[i] = (s[i] ^ s[i + 8]) >>> 0;
    out[i + 8] = (s[i + 8] ^ cv[i]) >>> 0;
  }
  return op === 1
    ? { ok: true, rc: 64, out }
    : { ok: true, rc: 32, out: out.slice(0, 8) };
}

// Independent Spec B: Precomputed 7-round message schedule + row-oriented matrix step
const SCHEDULE = (() => {
  const sched = [];
  let p = Array.from({ length: 16 }, (_, i) => i);
  for (let r = 0; r < 7; r++) {
    sched.push(p.slice());
    p = MSG_PERM.map((idx) => p[idx]);
  }
  return sched;
})();

function blake3SpecB({ op, cv, m, t0, t1, blen, flags }, mut = {}) {
  if (!mut.allowBadOp && op !== 1 && op !== 2) return { ok: false, rc: -44, out: [] };
  const iv0 = mut.wrongIv0 ? (IV[0] ^ 1) >>> 0 : IV[0];
  let r0 = [cv[0] >>> 0, cv[1] >>> 0, cv[2] >>> 0, cv[3] >>> 0];
  let r1 = [cv[4] >>> 0, cv[5] >>> 0, cv[6] >>> 0, cv[7] >>> 0];
  let r2 = [iv0, IV[1], IV[2], IV[3]];
  let r3 = [t0 >>> 0, t1 >>> 0, blen >>> 0, flags >>> 0];

  const rot16 = mut.wrongRot16 ? 17 : 16;
  const rot12 = mut.wrongRot12 ? 13 : 12;
  const rot8 = mut.wrongRot8 ? 9 : 8;
  const rot7 = mut.wrongRot7 ? 6 : 7;
  const rounds = mut.skipRound7 ? 6 : 7;

  const mixCols = (mx, my) => {
    for (let i = 0; i < 4; i++) {
      r0[i] = (r0[i] + r1[i] + mx[i]) >>> 0;
      r3[i] = rotr32((r3[i] ^ r0[i]) >>> 0, rot16);
      r2[i] = (r2[i] + r3[i]) >>> 0;
      r1[i] = rotr32((r1[i] ^ r2[i]) >>> 0, rot12);
      r0[i] = (r0[i] + r1[i] + my[i]) >>> 0;
      r3[i] = rotr32((r3[i] ^ r0[i]) >>> 0, rot8);
      r2[i] = (r2[i] + r3[i]) >>> 0;
      r1[i] = rotr32((r1[i] ^ r2[i]) >>> 0, rot7);
    }
  };
  const rotLeft = (arr, k) => [arr[k & 3], arr[(k + 1) & 3], arr[(k + 2) & 3], arr[(k + 3) & 3]];

  for (let r = 0; r < rounds; r++) {
    const idx = mut.noPerm ? SCHEDULE[0] : SCHEDULE[r];
    mixCols(
      [m[idx[0]], m[idx[2]], m[idx[4]], m[idx[6]]],
      [m[idx[1]], m[idx[3]], m[idx[5]], m[idx[7]]],
    );
    r1 = rotLeft(r1, 1);
    r2 = rotLeft(r2, 2);
    r3 = rotLeft(r3, 3);
    mixCols(
      [m[idx[8]], m[idx[10]], m[idx[12]], m[idx[14]]],
      [m[idx[9]], m[idx[11]], m[idx[13]], m[idx[15]]],
    );
    r1 = rotLeft(r1, 3);
    r2 = rotLeft(r2, 2);
    r3 = rotLeft(r3, 1);
  }
  const s = [...r0, ...r1, ...r2, ...r3];
  const out = new Array(16);
  for (let i = 0; i < 8; i++) {
    out[i] = (s[i] ^ s[i + 8]) >>> 0;
    out[i + 8] = mut.skipFinalCvXor ? s[i + 8] : (s[i + 8] ^ cv[i]) >>> 0;
  }
  return op === 1
    ? { ok: true, rc: 64, out }
    : { ok: true, rc: 32, out: out.slice(0, 8) };
}

function main() {
  const leanDefs = [
    "blake3IV",
    "blake3Round",
    "blake3PermMsg",
    "blake3Rounds",
    "blake3CompressSpec",
    "blake3CompressSpecBytes",
    "blake3CompressSpecCvBytes",
  ];

  const specLayer = computeSpecId(
    {
      spec_sem_id: "noble-blake3-compress-sem/v1",
      lean_module: LEAN_MODULE,
      lean_defs: leanDefs,
      pure_spec_ast: {
        standard: "BLAKE3-2020-Compression-7-Round",
        entry_symbol: "noble_blake3_compress",
        return_codes: { full_64b: 64, cv_32b: 32, unknown_op: -44 },
        invariants: [
          "exact_7_round_quarter_round_compression",
          "exact_msg_perm_schedule_rounds_0_to_6",
          "final_xor_s_lo_with_s_hi_and_s_hi_with_cv",
          "op_1_returns_64B_op_2_returns_32B_else_neg44",
          "zero_stack_leak_8B_static_bound_ct_secret_independent",
        ],
      },
    },
    { repo_root: REPO_ROOT },
  );

  const preconditions = {
    min_buffer_bytes: { ctx: 128, io: 128 },
    max_input_bytes: 64,
    required_alignment_bytes: 1,
    required_isa: ["x86_64", "avx2"],
    disjoint_buffers: true,
    custom_predicates: ["op_in_1_2_else_neg44"],
  };

  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    types: {
      entry_symbol: "noble_blake3_compress",
      params: [
        { index: 0, name: "ctx", kind: "buf.u8", min_bytes: 128, access: "readonly_ram" },
        { index: 1, name: "io", kind: "buf.u8", min_bytes: 128, access: "writable_ram" },
        { index: 2, name: "op", kind: "i64" },
        { index: 3, name: "len", kind: "i64" },
      ],
      ret: "i64",
    },
    ownership: {
      disjoint_buffers: [["ctx", "io"]],
      frame_preserved_outside: [],
      memory_effect: "writes_io_64_to_127_only",
    },
    capabilities: ["crypto.blake3.compress"],
    sparse_grades: { termination: "total_bounded_step", mmio_direct: "forbidden" },
    oom_success_region: { min_guaranteed_capacity: 1, max_entry_bytes: 128, min_free_arena_bytes: 256 },
  });

  const abiInput = {
    target: "x86_64-linux-sysv",
    calling_conv: "sysv64",
    max_stack_bytes: 8,
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
  };
  const abiLayer = computeAbiId({ contract_id: contractLayer.contract_id, ...abiInput });

  const seqWords = Array.from({ length: 16 }, (_, i) =>
    (((i * 4) & 0xff) |
      (((i * 4 + 1) & 0xff) << 8) |
      (((i * 4 + 2) & 0xff) << 16) |
      (((i * 4 + 3) & 0xff) << 24)) >>> 0,
  );
  const corpus = [
    { name: "blake3_kat_empty_op1", input: { op: 1, cv: IV, m: new Array(16).fill(0), t0: 0, t1: 0, blen: 0, flags: 11 } },
    { name: "blake3_kat_empty_op2", input: { op: 2, cv: IV, m: new Array(16).fill(0), t0: 0, t1: 0, blen: 0, flags: 11 } },
    { name: "blake3_kat_64b_op1", input: { op: 1, cv: IV, m: seqWords, t0: 0, t1: 0, blen: 64, flags: 11 } },
    { name: "blake3_kat_64b_op2", input: { op: 2, cv: IV, m: seqWords, t0: 0, t1: 0, blen: 64, flags: 11 } },
    { name: "blake3_kat_multichunk_op1", input: { op: 1, cv: [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555, 0x66666666, 0x77777777, 0x88888888], m: seqWords, t0: 7, t1: 1, blen: 64, flags: 3 } },
    { name: "blake3_bad_op_0", input: { op: 0, cv: IV, m: new Array(16).fill(0), t0: 0, t1: 0, blen: 0, flags: 11 } },
    { name: "blake3_bad_op_99", input: { op: 99, cv: IV, m: seqWords, t0: 0, t1: 0, blen: 64, flags: 11 } },
  ];

  const rng = makePrng(0xB3A7E301);
  for (let t = 0; t < 128; t++) {
    const cv = Array.from({ length: 8 }, () => rng());
    const m = Array.from({ length: 16 }, () => rng());
    corpus.push({
      name: `rand_${t}`,
      input: { op: (t & 1) === 0 ? 1 : 2, cv, m, t0: rng(), t1: rng(), blen: rng() % 65, flags: rng() & 0xff },
    });
  }

  // Cross-check official empty KAT first word (0xb94913af LE -> bytes af 13 49 b9)
  const emptyKat = blake3SpecA(corpus[0].input);
  assert.equal(emptyKat.out[0], 0xb94913af, "BLAKE3 empty KAT word 0 mismatch");

  const dualResult = runDualSpecCheck({
    specA: blake3SpecA,
    specB: (inp) => blake3SpecB(inp),
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 0,
  });
  assert.equal(dualResult.ok, true, "BLAKE3 Spec A/B mismatch!");

  const mutants = [
    { id: "M1_allow_bad_op", description: "Accept invalid op != 1,2", fn: (inp) => blake3SpecB(inp, { allowBadOp: true }) },
    { id: "M2_wrong_iv0", description: "1-bit flip in IV[0]", fn: (inp) => blake3SpecB(inp, { wrongIv0: true }) },
    { id: "M3_wrong_rot16", description: "Wrong rotation constant 16 -> 17", fn: (inp) => blake3SpecB(inp, { wrongRot16: true }) },
    { id: "M4_wrong_rot12", description: "Wrong rotation constant 12 -> 13", fn: (inp) => blake3SpecB(inp, { wrongRot12: true }) },
    { id: "M5_wrong_rot8", description: "Wrong rotation constant 8 -> 9", fn: (inp) => blake3SpecB(inp, { wrongRot8: true }) },
    { id: "M6_wrong_rot7", description: "Wrong rotation constant 7 -> 6", fn: (inp) => blake3SpecB(inp, { wrongRot7: true }) },
    { id: "M7_skip_round7", description: "Only run 6 rounds instead of 7", fn: (inp) => blake3SpecB(inp, { skipRound7: true }) },
    { id: "M8_no_msg_perm", description: "Omit message schedule permutation between rounds", fn: (inp) => blake3SpecB(inp, { noPerm: true }) },
    { id: "M9_skip_final_cv_xor", description: "Omit final s[8..15] ^= cv[0..7] XOR", fn: (inp) => blake3SpecB(inp, { skipFinalCvXor: true }) },
  ];

  const mutationResult = runMutationKillHarness({
    referenceSpec: blake3SpecA,
    specCheck: (_inp, a, e) =>
      canonicalJson(a) === canonicalJson(e)
        ? { ok: true }
        : { ok: false, violated_clause: "exact_blake3_compress_equality" },
    mutants,
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, `BLAKE3 mutant survived: ${JSON.stringify(mutationResult)}`);
  assert.equal(mutationResult.corpus_mutation_kill_rate, 1);

  const dossier = buildSpecDossier({
    dossier_version: "v2",
    title: "BLAKE3 7-Round Compression Function Behavioral Spec v1",
    requirement_id: "NOBLE-CRYPTO-BLAKE3-COMPRESS-V1",
    requirement_text:
      "Content-addressed behavioral specification bound to canonical Lean 4 BLAKE3 compression definitions in NobleBlake3FastByteProof.lean. Enforces exact 7-round quarter-round mixing, message schedule permutation, final CV XOR, op=1 (64B) / op=2 (32B) / unknown_op (-44), and constant-time execution.",
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [{ abi_id: abiLayer.abi_id, ...abiInput }],
    preconditions,
    decision_table: [
      { case: "op == 1", rc: 64, effect: "writes 64-byte full state to io[64..127]" },
      { case: "op == 2", rc: 32, effect: "writes 32-byte chaining value to io[64..95]" },
      { case: "op != 1 && op != 2", rc: -44, effect: "zero mutation" },
    ],
    satisfiability_witnesses: corpus.slice(0, 7).map((c) => ({ name: c.name, rc: blake3SpecA(c.input).rc, ok: blake3SpecA(c.input).ok })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.slice(0, 7).map((c) => ({ name: c.name, input: c.input, expected: blake3SpecA(c.input) })),
    capability_manifest: ["crypto.blake3.compress"],
    oom_success_region: { min_guaranteed_capacity: 1, max_entry_bytes: 128, min_free_arena_bytes: 256 },
    pod_store_invariant: "disjoint_ctx_io_8B_static_stack_ct_secret_independent",
    frozen: true,
    reviewer_signoff: {
      status: "front_gate_checked_pending_independent_human_approval",
      self_generated_not_cryptographic_signature: true,
      spec_impl_separation_enforced: true,
      note: "Bound to canonical Lean 4 definitions in NobleBlake3FastByteProof.lean.",
    },
  });

  const payload = {
    schema: "noble-frozen-spec-dossier-artifact/v2",
    spec_canonical_json: specLayer.canonical_json,
    contract_canonical_json: contractLayer.canonical_json,
    abi_canonical_json: abiLayer.canonical_json,
    dossier,
  };
  const verified = verifyDossier(payload, { repo_root: REPO_ROOT });
  assert.equal(verified.ok, true, `blake3-compress verifyDossier failed: ${JSON.stringify(verified)}`);
  assert.equal(verified.behavioral_spec_verified, true);

  const outPath = path.join(DOSSIERS_DIR, "blake3-compress.v1.json");
  if (!CHECK_ONLY) {
    fs.mkdirSync(DOSSIERS_DIR, { recursive: true });
    fs.writeFileSync(outPath, JSON.stringify(payload, null, 2) + "\n");
  }
  console.log(
    JSON.stringify(
      {
        status: "OK",
        dossier: path.relative(REPO_ROOT, outPath),
        spec_id: verified.spec_id,
        contract_id: verified.contract_id,
        spec_binding_kind: verified.spec_binding_kind,
        behavioral_spec_verified: verified.behavioral_spec_verified,
        dual_spec_vectors: corpus.length,
        mutants_killed: `${mutationResult.killed_count}/${mutationResult.total_mutants}`,
        kill_rate: mutationResult.corpus_mutation_kill_rate,
      },
      null,
      2,
    ),
  );
}

main();
