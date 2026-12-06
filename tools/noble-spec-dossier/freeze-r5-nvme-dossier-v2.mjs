#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate v2 for `os_nvme_queue_exec` (`r5-nvme-queue-behavioral.v2`).
 *
 * Supersedes v1 (retained untouched as historical record) to align 1-for-1 with the exact
 * 64-bit unsigned wrapping semantics and 4 proved cases of `NobleNvmeConnectedE2E.lean`:
 *   1. `submit_full`    (`nvme_submit_full_exact`:    Qsize16 ∧ op=1 ∧ ValidSubmit ∧ u64Sub(submitted, completed) >= 16 -> rc=-97, zero mutation)
 *   2. `submit_accept`  (`nvme_submit_accept_exact`:  Qsize16 ∧ op=1 ∧ ValidSubmit ∧ u64Sub(submitted, completed) < 16  -> rc=0, exact 64B SQE + tail wrap + submitted+1 mod 2^64)
 *   3. `poll_error_cqe` (`nvme_poll_error_cqe_exact`: Qsize16 ∧ op=2 ∧ PhaseMatches ∧ ErrorStatusNonzero              -> rc=-96, head wrap + phase flip + completed+1 mod 2^64)
 *   4. `poll_stale_cqe` (`nvme_poll_stale_cqe_exact`: Qsize16 ∧ op=2 ∧ !PhaseMatches                                  -> rc=1, zero mutation)
 *
 * Explicitly excludes unproved out-of-scope cases (`bad_qsize`, `bad_cmd`, `bad_op`,
 * `poll_ok_sf_zero`) so the dossier matches the live connected Lean theorem's exact scope.
 * Uses exact `BigInt` 64-bit unsigned modular arithmetic everywhere and includes the exact
 * Lean wraparound witness (`submitted = 5`, `completed = 2^64 - 11`, diff = 16 -> full!).
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-r5-nvme-dossier-v2.mjs
 *   bun tools/noble-spec-dossier/freeze-r5-nvme-dossier-v2.mjs --check-only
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
  'r5-nvme-queue-behavioral.v2.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

const U64_MOD = 1n << 64n;
const U64_MASK = U64_MOD - 1n;
const u64Add = (a, b) => (BigInt(a) + BigInt(b)) & U64_MASK;
const u64Sub = (a, b) => (BigInt(a) - BigInt(b)) & U64_MASK;

// ============================================================================
// Pure Behavioral Spec AST (Layer 1 — Exact 4 Proved Cases + Wrapping u64 Arithmetic)
// ============================================================================

export const NVME_V2_BEHAVIORAL_SPEC_INPUT = {
  spec_sem_id: 'noble-nvme-queue-behavioral-sem/v2',
  pure_spec_ast: {
    entry_symbol: 'os_nvme_queue_exec',
    arithmetic_width_bits: 64,
    counter_difference_semantics: 'unsigned_wrapping_u64_sub',
    queue_size: 16,
    sq_entry_bytes: 64,
    cq_entry_bytes: 16,
    proved_cases: ['submit_full', 'submit_accept', 'poll_error_cqe', 'poll_stale_cqe'],
    out_of_scope_unproved_cases: ['bad_qsize', 'bad_cmd', 'bad_op', 'poll_ok_sf_zero'],
    cases: {
      submit_full: {
        precond: 'Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) >= 16',
        return_i64: -97,
        memory_effect: 'unchanged',
      },
      submit_accept: {
        precond: 'Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) < 16',
        return_i64: 0,
        sq_slot: 'sq_tail & 15',
        cid_rule: 'submitted & 0xFFFF',
        sq_tail_update: '(sq_tail + 1) & 15',
        submitted_update: 'u64_add(submitted, 1)',
        io_outputs: { cid_off: 40, new_tail_off: 48 },
      },
      poll_error_cqe: {
        precond: 'Qsize16 && op == 2 && (cqe_status & 1) == cq_phase && (cqe_status & 0xFFFE) != 0',
        return_i64: -96,
        cq_head_update: '(cq_head + 1) & 15',
        cq_phase_update: 'cq_phase ^ (((cq_head + 1) & 15) == 0 ? 1 : 0)',
        completed_update: 'u64_add(completed, 1)',
        io_outputs: { cid_off: 32, new_head_off: 40, new_phase_off: 48 },
      },
      poll_stale_cqe: {
        precond: 'Qsize16 && op == 2 && (cqe_status & 1) != cq_phase',
        return_i64: 1,
        memory_effect: 'unchanged',
      },
    },
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash!)
export const NVME_V2_PORTABLE_CONTRACT_INPUT = {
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

// Layer 3 — Target ABI & Stack Ceiling (strictly target-bound; candidate proves <= 856 B)
export const NVME_V2_X86_64_SYSV_PVH_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 856,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Independent Dual Specifications over the Exact 4 Proved Wrapping Cases
// ============================================================================

function parseU64(s) {
  return BigInt(s) & U64_MASK;
}

function checkValidSubmitU64(inp) {
  const opcode = parseU64(inp.opcode);
  const nsid = parseU64(inp.nsid);
  const slba = parseU64(inp.slba);
  const nlb = parseU64(inp.nlb);
  const prp1 = parseU64(inp.prp1);
  const maxLba = parseU64(inp.max_lba);
  return (
    opcode <= 2n &&
    nsid === 1n &&
    (prp1 & 4095n) === 0n &&
    nlb >= 1n &&
    nlb <= 8n &&
    slba <= maxLba &&
    nlb <= maxLba - slba
  );
}

/** Spec A: Bit-vector procedural transition over the 4 proved `NvmeFrozenCase` domains. */
function nvmeV2SpecA(inp) {
  const qsize = parseU64(inp.qsize);
  const sqTail = parseU64(inp.sq_tail);
  const cqHead = parseU64(inp.cq_head);
  const cqPhase = parseU64(inp.cq_phase);
  const submitted = parseU64(inp.submitted);
  const completed = parseU64(inp.completed);
  const cqeCid = parseU64(inp.cqe_cid);
  const cqeStatus = parseU64(inp.cqe_status);

  const unchanged = {
    sq_tail: sqTail.toString(),
    cq_head: cqHead.toString(),
    cq_phase: cqPhase.toString(),
    submitted: submitted.toString(),
    completed: completed.toString(),
    sqe: null,
    out_io: {},
  };

  assert.equal(qsize, 16n, '4-case domain requires Qsize16');

  if (inp.op === 1) {
    assert.equal(checkValidSubmitU64(inp), true, 'op=1 domain requires ValidSubmit');
    const inflight = u64Sub(submitted, completed);
    if (inflight >= 16n) {
      return { outcome: 'submit_full', rc: -97, state: unchanged };
    }
    const slot = sqTail & 15n;
    const cid = submitted & 0xffffn;
    const newTail = u64Add(sqTail, 1n) & 15n;
    const newSub = u64Add(submitted, 1n);
    const opcode = parseU64(inp.opcode);
    const nlb = parseU64(inp.nlb);
    return {
      outcome: 'submit_accept',
      rc: 0,
      state: {
        sq_tail: newTail.toString(),
        cq_head: cqHead.toString(),
        cq_phase: cqPhase.toString(),
        submitted: newSub.toString(),
        completed: completed.toString(),
        sqe: {
          slot: slot.toString(),
          cdw0: (((cid << 16n) | opcode) & 0xffffffffn).toString(),
          nsid: parseU64(inp.nsid).toString(),
          prp1: parseU64(inp.prp1).toString(),
          slba: parseU64(inp.slba).toString(),
          cdw12: u64Sub(nlb, 1n).toString(),
        },
        out_io: {
          cid: cid.toString(),
          new_sq_tail: newTail.toString(),
        },
      },
    };
  }

  if (inp.op === 2) {
    const phaseBit = cqeStatus & 1n;
    if (phaseBit !== cqPhase) {
      return { outcome: 'poll_stale_cqe', rc: 1, state: unchanged };
    }
    const sf = cqeStatus & 0xfffen;
    assert.notEqual(sf, 0n, 'op=2 phase-matched domain in 4-case spec requires ErrorStatusNonzero');
    const newHead = u64Add(cqHead, 1n) & 15n;
    const wrapped = newHead === 0n ? 1n : 0n;
    const newPhase = cqPhase ^ wrapped;
    const newCompleted = u64Add(completed, 1n);
    return {
      outcome: 'poll_error_cqe',
      rc: -96,
      state: {
        sq_tail: sqTail.toString(),
        cq_head: newHead.toString(),
        cq_phase: newPhase.toString(),
        submitted: submitted.toString(),
        completed: newCompleted.toString(),
        sqe: null,
        out_io: {
          cid: cqeCid.toString(),
          new_cq_head: newHead.toString(),
          new_cq_phase: newPhase.toString(),
        },
      },
    };
  }

  throw new Error(`Input outside 4-case proved domain: op=${inp.op}`);
}

/** Spec B: Independent modular-arithmetic declarative clause evaluator. */
function nvmeV2SpecB(inp) {
  const mod64 = (n) => ((n % U64_MOD) + U64_MOD) % U64_MOD;
  const sub = mod64(BigInt(inp.submitted));
  const cmp = mod64(BigInt(inp.completed));
  const tail = mod64(BigInt(inp.sq_tail));
  const head = mod64(BigInt(inp.cq_head));
  const phase = mod64(BigInt(inp.cq_phase));
  const cqeStatus = mod64(BigInt(inp.cqe_status));
  const cqeCid = mod64(BigInt(inp.cqe_cid));

  const diffMod64 = mod64(sub - cmp);
  const unchanged = {
    sq_tail: tail.toString(),
    cq_head: head.toString(),
    cq_phase: phase.toString(),
    submitted: sub.toString(),
    completed: cmp.toString(),
    sqe: null,
    out_io: {},
  };

  const table = [
    {
      cond: () => inp.op === 1 && diffMod64 >= 16n,
      run: () => ({ outcome: 'submit_full', rc: -97, state: unchanged }),
    },
    {
      cond: () => inp.op === 1 && diffMod64 < 16n,
      run: () => {
        const cid = sub % 65536n;
        const nextTail = mod64(tail + 1n) % 16n;
        const nextSub = mod64(sub + 1n);
        const opcode = mod64(BigInt(inp.opcode));
        const nlb = mod64(BigInt(inp.nlb));
        return {
          outcome: 'submit_accept',
          rc: 0,
          state: {
            ...unchanged,
            sq_tail: nextTail.toString(),
            submitted: nextSub.toString(),
            sqe: {
              slot: (tail % 16n).toString(),
              cdw0: ((cid * 65536n + opcode) % (1n << 32n)).toString(),
              nsid: mod64(BigInt(inp.nsid)).toString(),
              prp1: mod64(BigInt(inp.prp1)).toString(),
              slba: mod64(BigInt(inp.slba)).toString(),
              cdw12: mod64(nlb - 1n).toString(),
            },
            out_io: { cid: cid.toString(), new_sq_tail: nextTail.toString() },
          },
        };
      },
    },
    {
      cond: () => inp.op === 2 && cqeStatus % 2n !== phase,
      run: () => ({ outcome: 'poll_stale_cqe', rc: 1, state: unchanged }),
    },
    {
      cond: () => inp.op === 2 && cqeStatus % 2n === phase && (cqeStatus - (cqeStatus % 2n)) !== 0n,
      run: () => {
        const nextHead = mod64(head + 1n) % 16n;
        const nextPhase = nextHead === 0n ? 1n - phase : phase;
        const nextCmp = mod64(cmp + 1n);
        return {
          outcome: 'poll_error_cqe',
          rc: -96,
          state: {
            ...unchanged,
            cq_head: nextHead.toString(),
            cq_phase: nextPhase.toString(),
            completed: nextCmp.toString(),
            out_io: {
              cid: cqeCid.toString(),
              new_cq_head: nextHead.toString(),
              new_cq_phase: nextPhase.toString(),
            },
          },
        };
      },
    },
  ];

  for (const row of table) {
    if (row.cond()) return row.run();
  }
  throw new Error('Input did not match any of the 4 proved clauses');
}

function buildExhaustiveCorpus() {
  const U64_MAX_M10 = (U64_MOD - 11n).toString(); // 2^64 - 11 (exact Lean witness!)
  const U64_MAX = (U64_MOD - 1n).toString(); // 2^64 - 1
  return [
    {
      // Exact Lean witness `nvme_witness_full_submit` (NobleNvmeConnectedE2E.lean:2117-2130)!
      name: 'lean_witness_1_submit_full_u64_wrap_5_minus_2pow64m11',
      input: {
        qsize: '16',
        sq_tail: '3',
        cq_head: '3',
        cq_phase: '1',
        max_lba: '2048',
        submitted: '5',
        completed: U64_MAX_M10,
        op: 1,
        opcode: '1',
        nsid: '1',
        slba: '10',
        nlb: '2',
        prp1: '131072',
        cqe_cid: '0',
        cqe_status: '1',
      },
    },
    {
      // Exact Lean witness `nvme_witness_accept_wraparound` (NobleNvmeConnectedE2E.lean:2133-2150)!
      name: 'lean_witness_2_submit_accept_tail_15_to_0_cid_mask',
      input: {
        qsize: '16',
        sq_tail: '15',
        cq_head: '1',
        cq_phase: '1',
        max_lba: '2048',
        submitted: '65541', // 0x10005 -> cid = 5, new submitted = 0x10006
        completed: '65536',
        op: 1,
        opcode: '2',
        nsid: '1',
        slba: '2040',
        nlb: '8',
        prp1: '262144',
        cqe_cid: '0',
        cqe_status: '1',
      },
    },
    {
      // Boundary: submitted = 2^64 - 1 wrapping to 0 on accepted submit (diff = 15 < 16)!
      name: 'submit_accept_u64_counter_wrap_to_zero',
      input: {
        qsize: '16',
        sq_tail: '15',
        cq_head: '0',
        cq_phase: '1',
        max_lba: '2048',
        submitted: U64_MAX,
        completed: (U64_MOD - 16n).toString(),
        op: 1,
        opcode: '1',
        nsid: '1',
        slba: '0',
        nlb: '1',
        prp1: '65536',
        cqe_cid: '0',
        cqe_status: '1',
      },
    },
    {
      // Boundary: submitted = 4, completed = 2^64 - 11 -> wrapping diff = 15 (< 16 -> accept!)
      name: 'submit_accept_u64_wrap_diff_15',
      input: {
        qsize: '16',
        sq_tail: '7',
        cq_head: '8',
        cq_phase: '1',
        max_lba: '2048',
        submitted: '4',
        completed: U64_MAX_M10,
        op: 1,
        opcode: '0',
        nsid: '1',
        slba: '100',
        nlb: '4',
        prp1: '65536',
        cqe_cid: '0',
        cqe_status: '1',
      },
    },
    {
      // Exact Lean witness `nvme_witness_error_cqe_wraparound` (NobleNvmeConnectedE2E.lean:2163-2183)!
      name: 'lean_witness_3_poll_error_cqe_wrap_15_to_0_phase_1_to_0',
      input: {
        qsize: '16',
        sq_tail: '3',
        cq_head: '15',
        cq_phase: '1',
        max_lba: '2048',
        submitted: '35',
        completed: '31',
        op: 2,
        opcode: '0',
        nsid: '1',
        slba: '0',
        nlb: '1',
        prp1: '131072',
        cqe_cid: '31',
        cqe_status: '37', // 0x0025: phase=1, SF=0x0024 != 0
      },
    },
    {
      // Boundary: poll error CQE wrapping completed = 2^64 - 1 -> 0 and phase 0 -> 1!
      name: 'poll_error_cqe_completed_u64_wrap_phase_0_to_1',
      input: {
        qsize: '16',
        sq_tail: '2',
        cq_head: '15',
        cq_phase: '0',
        max_lba: '2048',
        submitted: '5',
        completed: U64_MAX,
        op: 2,
        opcode: '0',
        nsid: '1',
        slba: '0',
        nlb: '1',
        prp1: '131072',
        cqe_cid: '65535',
        cqe_status: '36', // 0x0024: phase=0, SF=0x0024 != 0
      },
    },
    {
      // Exact Lean witness `nvme_witness_stale_cqe` (NobleNvmeConnectedE2E.lean:2185-2197)!
      name: 'lean_witness_4_poll_stale_cqe_phase_mismatch',
      input: {
        qsize: '16',
        sq_tail: '4',
        cq_head: '3',
        cq_phase: '1',
        max_lba: '2048',
        submitted: '4',
        completed: '3',
        op: 2,
        opcode: '0',
        nsid: '1',
        slba: '0',
        nlb: '1',
        prp1: '131072',
        cqe_cid: '3',
        cqe_status: '0', // phase=0 != cq_phase=1
      },
    },
  ];
}

function buildMutants() {
  return [
    {
      id: 'M1_non_wrapping_sub_v1_bug',
      description: 'Uses ordinary signed subtraction instead of wrapping u64 subtraction (the exact v1 bug caught on submitted=5, completed=2^64-11!)',
      fn: (inp) => {
        if (inp.op === 1) {
          const rawDiff = BigInt(inp.submitted) - BigInt(inp.completed);
          if (rawDiff < 16n && u64Sub(inp.submitted, inp.completed) >= 16n) {
            return nvmeV2SpecA({ ...inp, completed: inp.submitted });
          }
        }
        return nvmeV2SpecA(inp);
      },
    },
    {
      id: 'M2_off_by_one_inflight_le_16',
      description: 'Allows wrapping inflight == 16 to accept instead of returning -97',
      fn: (inp) => {
        if (inp.op === 1 && u64Sub(inp.submitted, inp.completed) === 16n) {
          return nvmeV2SpecA({ ...inp, completed: u64Add(inp.completed, 1n).toString() });
        }
        return nvmeV2SpecA(inp);
      },
    },
    {
      id: 'M3_no_sq_tail_wrap',
      description: 'Increments sq_tail without mod-16 wraparound on submit_accept',
      fn: (inp) => {
        const r = nvmeV2SpecA(inp);
        if (r.outcome === 'submit_accept') {
          const bad = (BigInt(inp.sq_tail) + 1n).toString();
          r.state.sq_tail = bad;
          r.state.out_io.new_sq_tail = bad;
        }
        return r;
      },
    },
    {
      id: 'M4_no_cid_16bit_mask',
      description: 'Fails to mask cid = submitted & 0xFFFF',
      fn: (inp) => {
        const r = nvmeV2SpecA(inp);
        if (r.outcome === 'submit_accept') {
          r.state.out_io.cid = BigInt(inp.submitted).toString();
        }
        return r;
      },
    },
    {
      id: 'M5_no_cq_phase_flip_on_wrap',
      description: 'Forgets to toggle cq_phase when cq_head wraps from 15 to 0',
      fn: (inp) => {
        const r = nvmeV2SpecA(inp);
        if (r.outcome === 'poll_error_cqe') {
          r.state.cq_phase = BigInt(inp.cq_phase).toString();
          r.state.out_io.new_cq_phase = BigInt(inp.cq_phase).toString();
        }
        return r;
      },
    },
    {
      id: 'M6_skip_completed_inc_on_error_cqe',
      description: 'Returns -96 on error CQE without advancing completed counter mod 2^64',
      fn: (inp) => {
        const r = nvmeV2SpecA(inp);
        if (r.outcome === 'poll_error_cqe') {
          r.state.completed = BigInt(inp.completed).toString();
        }
        return r;
      },
    },
    {
      id: 'M7_mutate_on_full_submit',
      description: 'Increments submitted even when returning -97 on full queue',
      fn: (inp) => {
        const r = nvmeV2SpecA(inp);
        if (r.outcome === 'submit_full') {
          r.state.submitted = u64Add(inp.submitted, 1n).toString();
        }
        return r;
      },
    },
    {
      id: 'M8_mutate_on_stale_cqe',
      description: 'Advances cq_head on stale CQE instead of preserving state',
      fn: (inp) => {
        const r = nvmeV2SpecA(inp);
        if (r.outcome === 'poll_stale_cqe') {
          r.state.cq_head = ((BigInt(inp.cq_head) + 1n) & 15n).toString();
        }
        return r;
      },
    },
  ];
}

export function generateFrozenNvmeV2Dossier() {
  const specLayer = computeSpecId(NVME_V2_BEHAVIORAL_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...NVME_V2_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...NVME_V2_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const corpus = buildExhaustiveCorpus();
  const dualResult = runDualSpecCheck({
    specA: nvmeV2SpecA,
    specB: nvmeV2SpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 2000,
    randomInputGenerator: (rng) => {
      const pick = (n) => rng.nextInt(n);
      // Explicitly exercise BOTH normal and u64-wraparound completed/submitted counters!
      const useWrap = pick(2) === 0;
      const completed = useWrap
        ? u64Sub(U64_MOD, BigInt(pick(32) + 1))
        : BigInt(pick(100000));
      const inflight = BigInt(pick(24)); // 0..23 -> exercises both <16 and >=16 across u64 wrap!
      const submitted = u64Add(completed, inflight);
      const op = pick(2) === 0 ? 1 : 2;
      const cqPhase = pick(2);
      const phaseMatch = pick(2) === 0;
      const statusPhase = phaseMatch ? cqPhase : 1 - cqPhase;
      const sf = ((pick(255) + 1) << 1); // nonzero SF for proved error CQE case
      const nlb = pick(8) + 1;
      const maxLba = 2048;
      const slba = pick(maxLba - nlb + 1);
      return {
        qsize: '16',
        sq_tail: String(pick(16)),
        cq_head: String(pick(16)),
        cq_phase: String(cqPhase),
        max_lba: String(maxLba),
        submitted: submitted.toString(),
        completed: completed.toString(),
        op,
        opcode: String(pick(3)),
        nsid: '1',
        slba: String(slba),
        nlb: String(nlb),
        prp1: String((pick(64) + 1) * 4096),
        cqe_cid: String(pick(65536)),
        cqe_status: String(sf | statusPhase),
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec v2 check must pass 100%');

  const mutationResult = runMutationKillHarness({
    referenceSpec: nvmeV2SpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_4case_wrapping_u64_transition_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness v2 must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate v2 must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'R5-HW NVMe 1.4 Queue 4-Case Wrapping Behavioral Contract v2 (os_nvme_queue_exec)',
    requirement_id: 'NOBLE-R5-NVME-QUEUE-BEHAVIORAL-V2',
    requirement_text:
      'Exact 64-bit unsigned wrapping behavioral specification matching the 4 proved NvmeFrozenCase theorems of NobleNvmeConnectedE2E (submit_full -> -97 zero mutation on u64_sub(submitted, completed) >= 16; submit_accept -> 0 exact 64B SQE + tail wrap + submitted+1 mod 2^64; poll_error_cqe -> -96 head wrap + phase flip + completed+1 mod 2^64; poll_stale_cqe -> 1 zero mutation). Out-of-scope cases (bad_qsize, bad_cmd, bad_op, poll_ok_sf_zero) are explicitly excluded. Target-, ISA-, and candidate-SSA-agnostic at Layers 1-2; x86_64-sysv-pvh stack ceiling <= 856 B bound strictly at Layer 3.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...NVME_V2_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'submit_full (Qsize16 && op=1 && ValidSubmit && u64_sub(sub,cmp) >= 16)', rc: -97, mutation: 'none' },
      { case: 'submit_accept (Qsize16 && op=1 && ValidSubmit && u64_sub(sub,cmp) < 16)', rc: 0, mutation: '64B SQE + sq_tail=(tail+1)&15 + u64_add(submitted,1) + io[40,48]' },
      { case: 'poll_error_cqe (Qsize16 && op=2 && phase_match && SF != 0)', rc: -96, mutation: 'cq_head=(head+1)&15 + phase^wrap + u64_add(completed,1) + io[32,40,48]' },
      { case: 'poll_stale_cqe (Qsize16 && op=2 && !phase_match)', rc: 1, mutation: 'none' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      outcome: nvmeV2SpecA(c.input).outcome,
      rc: nvmeV2SpecA(c.input).rc,
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: nvmeV2SpecA(c.input),
    })),
    capability_manifest: NVME_V2_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: NVME_V2_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_4096B_nvme_and_64B_io_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      status: 'front_gate_checked_pending_external_cryptographic_signature',
      self_generated_not_cryptographic_signature: true,
      supersedes: 'tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v1.json',
      spec_impl_separation_enforced: true,
      note: 'Generated & checked independently prior to consumer implementation; v1 retained untouched as historical record; does not claim an external cryptographic signature.',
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
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenNvmeV2Dossier();
  const payload = {
    schema: 'noble-frozen-spec-dossier-artifact/v2',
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
      `Frozen v2 dossier drift detected at ${DOSSIER_PATH} (spec/impl separation violation!)`,
    );
    console.log(
      JSON.stringify({
        status: 'ok',
        mode: 'check-only',
        version: 'v2',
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
          version: 'v2',
          path: 'tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json',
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
