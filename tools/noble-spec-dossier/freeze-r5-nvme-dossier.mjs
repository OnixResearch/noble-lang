#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate for `os_nvme_queue_exec` (`r5-nvme-queue-behavioral.v1`).
 *
 * Enforces Spec/Impl Author Separation (`AGENTS.md §1`):
 *  - Builds the 4-layer Unison-style BLAKE3 identity strictly from behavioral semantics
 *    (ZERO candidate `canonical_ssa_blake3` and ZERO target/stack leakage in `spec_id` or `contract_id`).
 *  - Runs independent Dual-Spec differential agreement (`runDualSpecCheck`: exhaustive boundary
 *    cases + 2,000 seeded random cases -> 100% agreement).
 *  - Runs fail-closed Mutation Kill-Rate Harness (`runMutationKillHarness`: 8 realistic mutants ->
 *    100% kill rate, failing closed with `E_SPEC_MUTANT_SURVIVED` if any mutant survives).
 *  - Emits / checks the frozen signed dossier JSON at
 *    `tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v1.json`.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-r5-nvme-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-r5-nvme-dossier.mjs --check-only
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
  'r5-nvme-queue-behavioral.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

// ============================================================================
// Pure Behavioral Spec AST (Layer 1 — 100% Target-, ISA-, and Candidate-Agnostic)
// ============================================================================

export const NVME_BEHAVIORAL_SPEC_INPUT = {
  spec_sem_id: 'noble-nvme-queue-behavioral-sem/v1',
  pure_spec_ast: {
    entry_symbol: 'os_nvme_queue_exec',
    queue_size: 16,
    sq_entry_bytes: 64,
    cq_entry_bytes: 16,
    ops: {
      submit_cmd: {
        op_code: 1,
        valid_opcodes: [0, 1, 2],
        required_nsid: 1,
        nlb_range: [1, 8],
        prp1_align_bytes: 4096,
        overflow_free_lba_check: 'slba <= max_lba && nlb <= max_lba - slba',
        full_condition: '(submitted - completed) >= 16',
        full_error: -97,
        bad_cmd_error: -95,
        accept_return: 0,
        sq_tail_update: '(sq_tail + 1) & 15',
        cid_rule: 'submitted & 0xFFFF',
      },
      poll_cq: {
        op_code: 2,
        phase_mismatch_return: 1,
        phase_match_ok_return: 0,
        phase_match_error_status_return: -96,
        cq_head_update: '(cq_head + 1) & 15',
        cq_phase_update: 'cq_phase ^ (((cq_head + 1) & 15) == 0 ? 1 : 0)',
        completed_update: 'completed + 1',
      },
    },
    invariants: [
      'invalid_qsize_or_bad_cmd_mutates_zero_state',
      'full_sq_returns_neg97_and_mutates_zero_state',
      'valid_submit_writes_exact_64b_sqe_and_advances_sq_tail_mod16_and_submitted',
      'poll_phase_mismatch_returns_1_and_mutates_zero_state',
      'poll_phase_match_advances_cq_head_mod16_flips_phase_on_wrap_and_increments_completed_even_on_error_status_neg96',
    ],
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash!)
export const NVME_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'os_nvme_queue_exec',
    params: [
      { index: 0, name: 'nvme', kind: 'buf.u8', min_bytes: 4096, access: 'writable_ram' },
      { index: 1, name: 'io', kind: 'buf.u8', min_bytes: 64, access: 'writable_ram' },
      { index: 2, name: 'op', kind: 'i64' },
      { index: 3, name: 'arg', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['nvme', 'io']],
    frame_preserved_outside: ['nvme[0..4096)', 'io[0..64)'],
    memory_effect: 'ram_only',
  },
  capabilities: ['nvme.queue.ram_state', 'nvme.queue.io_mailbox'],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// Layer 3 — Target ABI & Stack Ceiling (target calling convention, clobbers, stack ceiling = 856 B)
export const NVME_X86_64_SYSV_PVH_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 856,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Independent Dual Specifications (Spec A: Procedural State Machine, Spec B: Clause Table)
// ============================================================================

function nvmeSpecA(inp) {
  const state = {
    qsize: inp.qsize,
    sq_tail: inp.sq_tail,
    cq_head: inp.cq_head,
    cq_phase: inp.cq_phase,
    max_lba: inp.max_lba,
    submitted: inp.submitted,
    completed: inp.completed,
    sqe: null,
    out_io: {},
  };

  if (inp.qsize !== 16) {
    return { outcome: 'bad_qsize', rc: -95, state };
  }

  if (inp.op === 1) {
    const opOk = inp.opcode >= 0 && inp.opcode <= 2;
    const nsOk = inp.nsid === 1;
    const prpOk = (inp.prp1 & 4095) === 0;
    const nlbOk = inp.nlb >= 1 && inp.nlb <= 8;
    const lbaOk = inp.slba >= 0 && inp.slba <= inp.max_lba && inp.nlb <= inp.max_lba - inp.slba;
    if (!(opOk && nsOk && prpOk && nlbOk && lbaOk)) {
      return { outcome: 'bad_cmd', rc: -95, state };
    }
    const inflight = inp.submitted - inp.completed;
    if (inflight >= 16) {
      return { outcome: 'sq_full', rc: -97, state };
    }
    const slot = inp.sq_tail & 15;
    const cid = inp.submitted & 0xffff;
    const newTail = (inp.sq_tail + 1) & 15;
    state.sqe = {
      slot,
      cdw0: ((cid << 16) | inp.opcode) >>> 0,
      nsid: inp.nsid,
      prp1: inp.prp1,
      slba: inp.slba,
      cdw12: inp.nlb - 1,
    };
    state.sq_tail = newTail;
    state.submitted = inp.submitted + 1;
    state.out_io = { cid, new_sq_tail: newTail };
    return { outcome: 'submit_ok', rc: 0, state };
  }

  if (inp.op === 2) {
    const phaseBit = inp.cqe_status & 1;
    if (phaseBit !== inp.cq_phase) {
      return { outcome: 'poll_stale', rc: 1, state };
    }
    const newHead = (inp.cq_head + 1) & 15;
    const wrapped = newHead === 0 ? 1 : 0;
    const newPhase = inp.cq_phase ^ wrapped;
    state.cq_head = newHead;
    state.cq_phase = newPhase;
    state.completed = inp.completed + 1;
    state.out_io = { cid: inp.cqe_cid, new_cq_head: newHead, new_cq_phase: newPhase };
    const sf = inp.cqe_status & 0xfffe;
    if (sf === 0) {
      return { outcome: 'poll_ok', rc: 0, state };
    }
    return { outcome: 'poll_err_status', rc: -96, state };
  }

  return { outcome: 'bad_op', rc: -95, state };
}

function nvmeSpecB(inp) {
  const baseState = {
    qsize: inp.qsize,
    sq_tail: inp.sq_tail,
    cq_head: inp.cq_head,
    cq_phase: inp.cq_phase,
    max_lba: inp.max_lba,
    submitted: inp.submitted,
    completed: inp.completed,
    sqe: null,
    out_io: {},
  };

  const rules = [
    {
      match: (x) => x.qsize !== 16,
      eval: () => ({ outcome: 'bad_qsize', rc: -95, state: baseState }),
    },
    {
      match: (x) => x.op !== 1 && x.op !== 2,
      eval: () => ({ outcome: 'bad_op', rc: -95, state: baseState }),
    },
    {
      match: (x) =>
        x.op === 1 &&
        (x.opcode < 0 ||
          x.opcode > 2 ||
          x.nsid !== 1 ||
          x.prp1 % 4096 !== 0 ||
          x.nlb < 1 ||
          x.nlb > 8 ||
          x.slba < 0 ||
          x.slba + x.nlb > x.max_lba),
      eval: () => ({ outcome: 'bad_cmd', rc: -95, state: baseState }),
    },
    {
      match: (x) => x.op === 1 && x.submitted - x.completed >= 16,
      eval: () => ({ outcome: 'sq_full', rc: -97, state: baseState }),
    },
    {
      match: (x) => x.op === 1,
      eval: (x) => {
        const cid = x.submitted % 65536;
        const nextTail = (x.sq_tail + 1) % 16;
        return {
          outcome: 'submit_ok',
          rc: 0,
          state: {
            ...baseState,
            sq_tail: nextTail,
            submitted: x.submitted + 1,
            sqe: {
              slot: x.sq_tail % 16,
              cdw0: (cid * 65536 + x.opcode) >>> 0,
              nsid: x.nsid,
              prp1: x.prp1,
              slba: x.slba,
              cdw12: x.nlb - 1,
            },
            out_io: { cid, new_sq_tail: nextTail },
          },
        };
      },
    },
    {
      match: (x) => x.op === 2 && x.cqe_status % 2 !== x.cq_phase,
      eval: () => ({ outcome: 'poll_stale', rc: 1, state: baseState }),
    },
    {
      match: (x) => x.op === 2,
      eval: (x) => {
        const nextHead = (x.cq_head + 1) % 16;
        const nextPhase = nextHead === 0 ? 1 - x.cq_phase : x.cq_phase;
        const err = Math.floor(x.cqe_status / 2) !== 0;
        return {
          outcome: err ? 'poll_err_status' : 'poll_ok',
          rc: err ? -96 : 0,
          state: {
            ...baseState,
            cq_head: nextHead,
            cq_phase: nextPhase,
            completed: x.completed + 1,
            out_io: { cid: x.cqe_cid, new_cq_head: nextHead, new_cq_phase: nextPhase },
          },
        };
      },
    },
  ];

  for (const r of rules) {
    if (r.match(inp)) return r.eval(inp);
  }
  throw new Error('Unreachable rule fallback');
}

function buildExhaustiveCorpus() {
  return [
    {
      name: 'bad_qsize_zero',
      input: { qsize: 0, sq_tail: 0, cq_head: 0, cq_phase: 1, max_lba: 2048, submitted: 0, completed: 0, op: 1, opcode: 1, nsid: 1, slba: 0, nlb: 1, prp1: 0x10000, cqe_cid: 0, cqe_status: 1 },
    },
    {
      name: 'submit_full_at_16',
      input: { qsize: 16, sq_tail: 7, cq_head: 7, cq_phase: 1, max_lba: 2048, submitted: 16, completed: 0, op: 1, opcode: 1, nsid: 1, slba: 10, nlb: 2, prp1: 0x20000, cqe_cid: 0, cqe_status: 1 },
    },
    {
      name: 'submit_accept_wrap_15_to_0',
      input: { qsize: 16, sq_tail: 15, cq_head: 1, cq_phase: 1, max_lba: 2048, submitted: 31, completed: 16, op: 1, opcode: 2, nsid: 1, slba: 2040, nlb: 8, prp1: 0x40000, cqe_cid: 0, cqe_status: 1 },
    },
    {
      name: 'submit_bad_prp_unaligned',
      input: { qsize: 16, sq_tail: 2, cq_head: 0, cq_phase: 1, max_lba: 2048, submitted: 2, completed: 0, op: 1, opcode: 1, nsid: 1, slba: 0, nlb: 1, prp1: 0x20004, cqe_cid: 0, cqe_status: 1 },
    },
    {
      name: 'submit_bad_lba_overflow',
      input: { qsize: 16, sq_tail: 2, cq_head: 0, cq_phase: 1, max_lba: 2048, submitted: 2, completed: 0, op: 1, opcode: 1, nsid: 1, slba: 2045, nlb: 4, prp1: 0x20000, cqe_cid: 0, cqe_status: 1 },
    },
    {
      name: 'poll_ok_wrap_15_to_0_flip_phase',
      input: { qsize: 16, sq_tail: 3, cq_head: 15, cq_phase: 1, max_lba: 2048, submitted: 19, completed: 15, op: 2, opcode: 0, nsid: 1, slba: 0, nlb: 1, prp1: 0x20000, cqe_cid: 15, cqe_status: 0x0001 },
    },
    {
      name: 'poll_error_cqe_wrap_15_to_0_flip_phase',
      input: { qsize: 16, sq_tail: 3, cq_head: 15, cq_phase: 0, max_lba: 2048, submitted: 35, completed: 31, op: 2, opcode: 0, nsid: 1, slba: 0, nlb: 1, prp1: 0x20000, cqe_cid: 31, cqe_status: 0x0024 },
    },
    {
      name: 'poll_stale_phase_mismatch',
      input: { qsize: 16, sq_tail: 4, cq_head: 3, cq_phase: 1, max_lba: 2048, submitted: 4, completed: 3, op: 2, opcode: 0, nsid: 1, slba: 0, nlb: 1, prp1: 0x20000, cqe_cid: 3, cqe_status: 0x0000 },
    },
    {
      name: 'bad_op_code',
      input: { qsize: 16, sq_tail: 0, cq_head: 0, cq_phase: 1, max_lba: 2048, submitted: 0, completed: 0, op: 9, opcode: 0, nsid: 1, slba: 0, nlb: 1, prp1: 0x20000, cqe_cid: 0, cqe_status: 1 },
    },
  ];
}

function buildMutants() {
  return [
    {
      id: 'M1_off_by_one_inflight',
      description: 'Allows inflight == 16 to submit instead of rejecting with -97',
      fn: (inp) => {
        if (inp.qsize === 16 && inp.op === 1 && inp.submitted - inp.completed === 16) {
          return nvmeSpecA({ ...inp, completed: inp.completed + 1 });
        }
        return nvmeSpecA(inp);
      },
    },
    {
      id: 'M2_no_sq_tail_wrap',
      description: 'Increments sq_tail without mod-16 wraparound',
      fn: (inp) => {
        const r = nvmeSpecA(inp);
        if (r.outcome === 'submit_ok') {
          r.state.sq_tail = inp.sq_tail + 1;
          r.state.out_io.new_sq_tail = inp.sq_tail + 1;
        }
        return r;
      },
    },
    {
      id: 'M3_no_cq_phase_flip',
      description: 'Forgets to toggle cq_phase when cq_head wraps from 15 to 0',
      fn: (inp) => {
        const r = nvmeSpecA(inp);
        if (r.outcome === 'poll_ok' || r.outcome === 'poll_err_status') {
          r.state.cq_phase = inp.cq_phase;
          r.state.out_io.new_cq_phase = inp.cq_phase;
        }
        return r;
      },
    },
    {
      id: 'M4_skip_completed_inc_on_error_cqe',
      description: 'Returns -96 on error CQE without advancing completed counter',
      fn: (inp) => {
        const r = nvmeSpecA(inp);
        if (r.outcome === 'poll_err_status') {
          r.state.completed = inp.completed;
        }
        return r;
      },
    },
    {
      id: 'M5_skip_prp1_alignment',
      description: 'Accepts unaligned PRP1 addresses',
      fn: (inp) => {
        if (inp.op === 1 && (inp.prp1 & 4095) !== 0) {
          return nvmeSpecA({ ...inp, prp1: inp.prp1 & ~4095 });
        }
        return nvmeSpecA(inp);
      },
    },
    {
      id: 'M6_skip_lba_bounds',
      description: 'Accepts slba + nlb > max_lba',
      fn: (inp) => {
        if (inp.op === 1 && inp.slba + inp.nlb > inp.max_lba) {
          return nvmeSpecA({ ...inp, max_lba: inp.slba + inp.nlb });
        }
        return nvmeSpecA(inp);
      },
    },
    {
      id: 'M7_ignore_cqe_error_sf',
      description: 'Returns 0 instead of -96 when CQE status field SF != 0',
      fn: (inp) => {
        const r = nvmeSpecA(inp);
        if (r.outcome === 'poll_err_status') {
          r.rc = 0;
          r.outcome = 'poll_ok';
        }
        return r;
      },
    },
    {
      id: 'M8_mutate_on_full_submit',
      description: 'Increments submitted even when returning -97 on full queue',
      fn: (inp) => {
        const r = nvmeSpecA(inp);
        if (r.outcome === 'sq_full') {
          r.state.submitted = inp.submitted + 1;
        }
        return r;
      },
    },
  ];
}

export function generateFrozenNvmeDossier() {
  const specLayer = computeSpecId(NVME_BEHAVIORAL_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...NVME_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...NVME_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const corpus = buildExhaustiveCorpus();
  const dualResult = runDualSpecCheck({
    specA: nvmeSpecA,
    specB: nvmeSpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 2000,
    randomInputGenerator: (rng) => {
      const pick = (n) => rng.nextInt(n);
      const completed = pick(64);
      const inflight = pick(19);
      return {
        qsize: pick(10) === 0 ? 8 : 16,
        sq_tail: pick(16),
        cq_head: pick(16),
        cq_phase: pick(2),
        max_lba: 2048,
        submitted: completed + inflight,
        completed,
        op: [1, 1, 2, 2, 3][pick(5)],
        opcode: pick(4),
        nsid: pick(8) === 0 ? 2 : 1,
        slba: pick(2060),
        nlb: pick(10),
        prp1: pick(8) === 0 ? 0x20004 : (pick(64) + 1) * 4096,
        cqe_cid: pick(65536),
        cqe_status: (pick(4) === 0 ? 0x24 : 0) | pick(2),
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec check must pass 100%');

  const mutationResult = runMutationKillHarness({
    referenceSpec: nvmeSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_behavioral_transition_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'R5-HW NVMe 1.4 Queue Behavioral Contract (os_nvme_queue_exec)',
    requirement_id: 'NOBLE-R5-NVME-QUEUE-BEHAVIORAL-V1',
    requirement_text:
      'Pure behavioral specification of the 16-entry NVMe 1.4 SQ/CQ state machine (os_nvme_queue_exec): zero-mutation bad-command (-95) and full-SQ (-97) refusal, exact 64B SQE + mod-16 wraparound on valid submit (0), zero-mutation stale CQE refusal (1), and mod-16 cq_head wraparound + phase toggle + completed increment on valid (0) and error (-96) CQEs. Target-, ISA-, and candidate-SSA-agnostic at Layers 1-2; x86_64-sysv-pvh stack ceiling <= 856 B bound strictly at Layer 3.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...NVME_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'qsize != 16', rc: -95, mutation: 'none' },
      { case: 'op=1 invalid cmd/bounds/prp1', rc: -95, mutation: 'none' },
      { case: 'op=1 inflight >= 16', rc: -97, mutation: 'none' },
      { case: 'op=1 valid & space', rc: 0, mutation: '64B SQE + sq_tail=(tail+1)&15 + submitted+1 + io[40,48]' },
      { case: 'op=2 phase mismatch', rc: 1, mutation: 'none' },
      { case: 'op=2 phase match & SF==0', rc: 0, mutation: 'cq_head=(head+1)&15 + phase^wrap + completed+1 + io[32,40,48]' },
      { case: 'op=2 phase match & SF!=0', rc: -96, mutation: 'cq_head=(head+1)&15 + phase^wrap + completed+1 + io[32,40,48]' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      outcome: nvmeSpecA(c.input).outcome,
      rc: nvmeSpecA(c.input).rc,
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: nvmeSpecA(c.input),
    })),
    capability_manifest: NVME_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: NVME_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_4096B_nvme_and_64B_io_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      role: 'spec_front_gate_coordinator',
      status: 'frozen_before_track_1a_impl',
      spec_impl_separation_enforced: true,
      note: 'Frozen independently prior to Track 1A implementation; implementation agents consume this dossier strictly read-only (E_SPEC_WRITE_FORBIDDEN).',
    },
  });

  return {
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layer: abiLayer,
    dossier,
  };
}

if (import.meta.main) {
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenNvmeDossier();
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
    assert.equal(
      existing,
      rendered,
      `Frozen dossier drift detected at ${DOSSIER_PATH} (spec/impl separation violation!)`,
    );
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
          path: 'tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v1.json',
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
