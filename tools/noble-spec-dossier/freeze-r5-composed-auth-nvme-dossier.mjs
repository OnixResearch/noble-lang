#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate for Step 2:
 * `R5-HW Composed Root Authorized NVMe Submit & Poll` (`r5-composed-auth-nvme.v1`).
 *
 * Preserves Step 1 `v1.json`, `v2.json`, and `v2.erratum.json` 100% untouched.
 *
 * Separates:
 *  - Layer 1 (`spec_id`): Pure 64-bit wrapping behavioral authorization + queue transition spec
 *    scoped explicitly to `nvme_event_3_dispatch_only` (non-3 events such as event=0 boot and
 *    event=1 cap_arena are governed by their own separate contracts and classify as `bad_event`
 *    under this NVMe dispatch model). Binds the FULL 12-row decision table (guards, queue depth
 *    threshold `16`, submit command invariants, return codes, all 4 distinct observations
 *    `cap_check_ok`/`queue_child_invoked`/`queue_accepted`/`device_notified`, and both
 *    `bridge_pre_root_write_footprint` and `root_nvme_write_footprint`) directly into
 *    `pure_spec_ast` so changing ANY guard, threshold, return code, or write footprint changes
 *    `spec_id`.
 *  - Layer 2 (`contract_id`): Portable types, ownership (protected NVMe/Cap regions, explicit
 *    16B poll CQE ingress boundary before root entry + denial preservation from root entry),
 *    capabilities, and sparse grades (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash).
 *  - Layer 3 (`abi_id`): Target `x86_64-sysv-pvh` calling convention, allowed clobbers, and
 *    static stack ceiling (`max_stack_bytes: 1536`), plus target bridge single-transaction
 *    publication contract.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-r5-composed-auth-nvme-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-r5-composed-auth-nvme-dossier.mjs --check-only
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
  'r5-composed-auth-nvme.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

const U64_MOD = 1n << 64n;
const U64_MASK = U64_MOD - 1n;
const U16_MAX = 0xffffn;
const u64Add = (a, b) => (BigInt(a) + BigInt(b)) & U64_MASK;
const u64Sub = (a, b) => (BigInt(a) - BigInt(b)) & U64_MASK;

const BLK_SCHEME = 5;
const BLK_RIGHT_READ = 1;
const BLK_RIGHT_WRITE = 2;
const QUEUE_DEPTH = 16;

// Complete 12-row behavioral decision table — bound directly into `pure_spec_ast` (`spec_id`)!
export const FROZEN_DECISION_TABLE = [
  {
    case: 'bad_event',
    guard: 'event != 3 (outside nvme_event_3_dispatch_only scope)',
    cap_check_ok: false,
    queue_child_invoked: false,
    queue_accepted: false,
    device_notified: 'none',
    rc: -2,
    bridge_pre_root_write_footprint: 'none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'unbooted',
    guard: 'event == 3 && !booted',
    cap_check_ok: false,
    queue_child_invoked: false,
    queue_accepted: false,
    device_notified: 'none',
    rc: -30,
    bridge_pre_root_write_footprint: 'sub_op==2 ? poll_cqe_16b_slot(cq_head&15) : none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'invalid_sub_op',
    guard: 'event == 3 && booted && sub_op not in {1, 2}',
    cap_check_ok: false,
    queue_child_invoked: false,
    queue_accepted: false,
    device_notified: 'none',
    rc: -2,
    bridge_pre_root_write_footprint: 'none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'stale_or_revoked_cap',
    guard: '!(cap_live && !cap_revoked && cap_slot_valid && req_epoch == cap_epoch && cap_scheme == 5)',
    cap_check_ok: false,
    queue_child_invoked: false,
    queue_accepted: false,
    device_notified: 'none',
    rc: -30,
    bridge_pre_root_write_footprint: 'sub_op==2 ? poll_cqe_16b_slot(cq_head&15) : none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'submit_flush_requires_write',
    guard: 'sub_op == 1 && opcode == 0 && (cap_rights & 2) != 2',
    cap_check_ok: false,
    queue_child_invoked: false,
    queue_accepted: false,
    device_notified: 'none',
    rc: -30,
    bridge_pre_root_write_footprint: 'none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'insufficient_rights',
    guard: '(cap_rights & req_right) != req_right && !(sub_op == 1 && opcode == 0)',
    cap_check_ok: false,
    queue_child_invoked: false,
    queue_accepted: false,
    device_notified: 'none',
    rc: -30,
    bridge_pre_root_write_footprint: 'sub_op==2 ? poll_cqe_16b_slot(cq_head&15) : none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'submit_bad_cmd',
    guard:
      'sub_op == 1 && cap_check_ok && !(opcode in {0,1,2} && nsid == 1 && prp1 % 4096 == 0 && 1 <= nlb <= 8 && slba <= max_lba && nlb <= max_lba - slba)',
    cap_check_ok: true,
    queue_child_invoked: true,
    queue_accepted: false,
    device_notified: 'none',
    rc: -95,
    bridge_pre_root_write_footprint: 'none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'submit_full',
    guard: 'sub_op == 1 && cap_check_ok && valid_cmd && u64_sub(submitted, completed) >= 16',
    cap_check_ok: true,
    queue_child_invoked: true,
    queue_accepted: false,
    device_notified: 'none',
    rc: -97,
    bridge_pre_root_write_footprint: 'none',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'submit_accept',
    guard: 'sub_op == 1 && cap_check_ok && valid_cmd && u64_sub(submitted, completed) < 16',
    cap_check_ok: true,
    queue_child_invoked: true,
    queue_accepted: true,
    device_notified: 'sq1_tail_doorbell',
    rc: 0,
    bridge_pre_root_write_footprint: 'none',
    root_nvme_write_footprint: 'sqe_64b_slot(sq_tail&15)_and_sq_header',
  },
  {
    case: 'poll_stale_cqe',
    guard: 'sub_op == 2 && cap_check_ok && (cqe_status & 1) != cq_phase',
    cap_check_ok: true,
    queue_child_invoked: true,
    queue_accepted: false,
    device_notified: 'none',
    rc: 1,
    bridge_pre_root_write_footprint: 'poll_cqe_16b_slot(cq_head&15)',
    root_nvme_write_footprint: 'none',
  },
  {
    case: 'poll_error_cqe',
    guard: 'sub_op == 2 && cap_check_ok && (cqe_status & 1) == cq_phase && ((cqe_status >> 1) & 0x7fff) != 0',
    cap_check_ok: true,
    queue_child_invoked: true,
    queue_accepted: true,
    device_notified: 'cq1_head_doorbell',
    rc: -96,
    bridge_pre_root_write_footprint: 'poll_cqe_16b_slot(cq_head&15)',
    root_nvme_write_footprint: 'cq_header_only',
  },
  {
    case: 'poll_ok_sf_zero',
    guard: 'sub_op == 2 && cap_check_ok && (cqe_status & 1) == cq_phase && ((cqe_status >> 1) & 0x7fff) == 0',
    cap_check_ok: true,
    queue_child_invoked: true,
    queue_accepted: true,
    device_notified: 'cq1_head_doorbell',
    rc: 0,
    bridge_pre_root_write_footprint: 'poll_cqe_16b_slot(cq_head&15)',
    root_nvme_write_footprint: 'cq_header_only',
  },
];

// ============================================================================
// Layer 1 — Pure Behavioral Spec AST (Target-, ISA-, and Candidate-Agnostic)
// ============================================================================

export const COMPOSED_AUTH_NVME_SPEC_INPUT = {
  spec_sem_id: 'noble-composed-auth-nvme-behavioral-sem/v1',
  pure_spec_ast: {
    root_entry_symbol: 'os_step_root_nvme_auth_exec',
    dispatch_scope: 'nvme_event_3_dispatch_only',
    out_of_scope_events_note:
      'event=0 (boot) and event=1 (cap_arena mint/attenuate/revoke) are governed by their separate contracts; any non-3 event supplied to this NVMe dispatch contract resolves to bad_event (-2).',
    arithmetic_width_bits: 64,
    cqe_status_width_bits: 16,
    queue_depth_limit: QUEUE_DEPTH,
    counter_difference_semantics: 'unsigned_wrapping_u64_sub',
    nvme_event_id: 3,
    blk_scheme_id: BLK_SCHEME,
    input_domain_invariants: {
      opcode_type: 'uint8_integer_only_0_to_255',
      cqe_status_type: 'uint16_only_0_to_65535',
      sq_tail_and_cq_head_range: '0_to_15',
      cq_phase_range: '0_or_1',
    },
    submit_cmd_constraints: {
      valid_opcodes: [0, 1, 2],
      required_nsid: 1,
      prp1_alignment_bytes: 4096,
      nlb_min: 1,
      nlb_max: 8,
      lba_bounds: 'slba <= max_lba && nlb <= max_lba - slba',
    },
    right_policy: {
      submit_opcode_0_flush: BLK_RIGHT_WRITE,
      submit_opcode_1_write: BLK_RIGHT_WRITE,
      submit_opcode_2_read: BLK_RIGHT_READ,
      submit_other_opcode_default_right: BLK_RIGHT_READ,
      poll_sub_op_2: BLK_RIGHT_READ,
    },
    distinct_observations: [
      'cap_check_ok',
      'queue_child_invoked',
      'queue_accepted',
      'device_notified',
      'bridge_pre_root_write_footprint',
      'root_nvme_write_footprint',
    ],
    decision_table: FROZEN_DECISION_TABLE,
    write_layout: {
      sqe_base_offset: 64,
      sqe_stride_bytes: 64,
      sqe_len_bytes: 64,
      sqe_ring_slots: QUEUE_DEPTH,
      sqe_offset_formula: '64 + 64 * (sq_tail & 15), len=64',
      cqe_base_offset: 1088,
      cqe_stride_bytes: 16,
      cqe_len_bytes: 16,
      cqe_ring_slots: QUEUE_DEPTH,
      cqe_offset_formula: '1088 + 16 * (cq_head & 15), len=16',
    },
    state_transitions: {
      submit_accept: {
        sq_tail_increment: 1,
        submitted_increment: 1,
        sq_tail_next: '(sq_tail + 1) & 15',
        submitted_next: 'u64_add(submitted, 1)',
        completed_next: 'completed',
        cq_head_next: 'cq_head',
        cq_phase_next: 'cq_phase',
        sqe_slot: 'sq_tail & 15',
        sqe_cdw0: '(((submitted & 0xffff) << 16) | opcode) & 0xffffffff',
        sqe_nsid: 'nsid',
        sqe_prp1: 'prp1',
        sqe_slba: 'slba',
        sqe_cdw12: 'nlb - 1',
      },
      poll_consumed: {
        outcomes: ['poll_error_cqe', 'poll_ok_sf_zero'],
        cq_head_increment: 1,
        completed_increment: 1,
        cq_head_next: '(cq_head + 1) & 15',
        cq_phase_next: 'cq_phase ^ (cq_head_next == 0 ? 1 : 0)',
        completed_next: 'u64_add(completed, 1)',
        sq_tail_next: 'sq_tail',
        submitted_next: 'submitted',
      },
      all_other_outcomes: 'state_unchanged_from_root_entry',
    },
    frame_conditions: {
      denial_preserves_nvme_subarena_from_root_entry: true,
      poll_cqe_bridge_ingress_scoped_to_16b_slot_before_root_entry: true,
      poll_cqe_ingress_slot_formula: 'nvme_state + 1088 + 16 * (cq_head & 15), len=16',
      unauthorized_path_forbids_sq1_and_cq1_doorbell: true,
    },
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash!)
export const COMPOSED_AUTH_NVME_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'os_step_root_nvme_auth_exec',
    params: [
      { index: 0, name: 'world', kind: 'buf.u8', min_bytes: 16384, access: 'writable_ram_partitioned' },
      { index: 1, name: 'io', kind: 'buf.u8', min_bytes: 128, access: 'writable_ram_mailbox' },
      { index: 2, name: 'event', kind: 'i64' },
      { index: 3, name: 'arg', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['world', 'io']],
    protected_subarenas: {
      cap_arena: { base: 'world', offset: 0, len: 2048, owner: 'os_cap_arena_exec' },
      gpu_disp: { base: 'world', offset: 4096, len: 4096, owner: 'os_gpu_compositor_auth_exec' },
      nvme_state: { base: 'world', offset: 8192, len: 4096, owner: 'os_nvme_queue_exec_and_boot_init' },
    },
    frame_preserved_outside: ['world[0..16384)', 'io[0..128)'],
    memory_effect: 'ram_only_root_plus_checked_bridge_mmio_and_16b_poll_cqe_ingress',
  },
  capabilities: [
    'os.cap_arena.check_op2_permit_producer',
    'os.nvme.queue.permit_consumer_arg3',
    'os.nvme.boot_init.event0_only',
  ],
  sparse_grades: {
    termination: 'total_bounded_step',
    bridge_direct_subsystem_edges: 'zero',
    direct_mmio_in_root: 'forbidden',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// Layer 3 — Target ABI & Stack Ceiling (target-bound; candidate proves <= max_stack_bytes)
export const COMPOSED_AUTH_NVME_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg_composed_root',
  max_stack_bytes: 1536,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Common Input-Domain Enforcement (Rejects Out-Of-Domain Encodings Before Eval)
// ============================================================================

function parseU64Field(val, name) {
  if (typeof val !== 'string' && typeof val !== 'bigint' && !Number.isSafeInteger(val)) {
    throw new RangeError(`E_DOMAIN_INVALID_${name}: expected integer or decimal string, got ${typeof val}`);
  }
  if (typeof val === 'string' && !/^[0-9]+$/.test(val)) {
    throw new RangeError(`E_DOMAIN_INVALID_${name}: non-decimal u64 string "${val}"`);
  }
  const n = BigInt(val);
  if (n < 0n || n > U64_MASK) {
    throw new RangeError(`E_DOMAIN_RANGE_${name}: ${n} outside [0, 2^64-1]`);
  }
  return n;
}

export function assertValidDomainInput(inp) {
  if (!inp || typeof inp !== 'object') {
    throw new TypeError('E_DOMAIN_INPUT_NOT_OBJECT');
  }
  for (const b of ['booted', 'cap_live', 'cap_revoked', 'cap_slot_valid']) {
    if (typeof inp[b] !== 'boolean') {
      throw new TypeError(`E_DOMAIN_BOOL_${b}: expected boolean`);
    }
  }
  for (const k of ['event', 'sub_op', 'cap_scheme', 'cap_epoch', 'req_epoch']) {
    if (typeof inp[k] !== 'number' || !Number.isSafeInteger(inp[k])) {
      throw new TypeError(`E_DOMAIN_INT_${k}: expected safe integer`);
    }
  }
  if (typeof inp.opcode !== 'number' || !Number.isSafeInteger(inp.opcode) || inp.opcode < 0 || inp.opcode > 255) {
    throw new RangeError(`E_DOMAIN_OPCODE: expected integer in [0, 255], got ${JSON.stringify(inp.opcode)}`);
  }
  if (
    typeof inp.cap_rights !== 'number' ||
    !Number.isSafeInteger(inp.cap_rights) ||
    inp.cap_rights < 0 ||
    inp.cap_rights > 255
  ) {
    throw new RangeError(`E_DOMAIN_CAP_RIGHTS: expected integer in [0, 255]`);
  }
  const sqTail = parseU64Field(inp.sq_tail, 'sq_tail');
  const cqHead = parseU64Field(inp.cq_head, 'cq_head');
  const cqPhase = parseU64Field(inp.cq_phase, 'cq_phase');
  const cqeStatus = parseU64Field(inp.cqe_status, 'cqe_status');
  const submitted = parseU64Field(inp.submitted, 'submitted');
  const completed = parseU64Field(inp.completed, 'completed');
  const maxLba = parseU64Field(inp.max_lba, 'max_lba');
  const nsid = parseU64Field(inp.nsid, 'nsid');
  const slba = parseU64Field(inp.slba, 'slba');
  const nlb = parseU64Field(inp.nlb, 'nlb');
  const prp1 = parseU64Field(inp.prp1, 'prp1');

  if (sqTail > 15n) throw new RangeError(`E_DOMAIN_SQ_TAIL: ${sqTail} > 15`);
  if (cqHead > 15n) throw new RangeError(`E_DOMAIN_CQ_HEAD: ${cqHead} > 15`);
  if (cqPhase !== 0n && cqPhase !== 1n) throw new RangeError(`E_DOMAIN_CQ_PHASE: ${cqPhase} not in {0,1}`);
  if (cqeStatus > U16_MAX) {
    throw new RangeError(`E_DOMAIN_CQE_STATUS_U16: ${cqeStatus} exceeds 16-bit CQE status [0, 65535]`);
  }

  return {
    sqTail,
    cqHead,
    cqPhase,
    cqeStatus,
    submitted,
    completed,
    maxLba,
    nsid,
    slba,
    nlb,
    prp1,
  };
}

// ============================================================================
// Independent Dual Specifications (Spec A: Procedural, Spec B: Declarative Table)
// ZERO shared command-validation or rights-policy helpers between A and B!
// ============================================================================

/** Spec A: Step-by-step procedural model with bitmask/shift arithmetic. */
export function composedSpecA(inp) {
  const dom = assertValidDomainInput(inp);
  const { sqTail, cqHead, cqPhase, cqeStatus, submitted, completed, maxLba, nsid, slba, nlb, prp1 } = dom;

  const unchangedState = {
    sq_tail: sqTail.toString(),
    cq_head: cqHead.toString(),
    cq_phase: cqPhase.toString(),
    submitted: submitted.toString(),
    completed: completed.toString(),
    sqe: null,
  };

  // The frozen CQ1 poll bridge transaction copies ONLY the 16-byte CQE ingress slot
  // `nvme_state + 1088 + 16*(cq_head & 15)` immediately before invoking root(event=3, sub_op=2).
  // All other events/sub_ops perform ZERO pre-root writes to `nvme_state`.
  const pollSlot = cqHead & 15n;
  const bridgePreWrite =
    inp.event === 3 && inp.sub_op === 2
      ? {
          kind: 'poll_cqe_16b_slot',
          slot: Number(pollSlot),
          nvme_state_offset: 1088 + 16 * Number(pollSlot),
          len_bytes: 16,
        }
      : { kind: 'none' };

  if (inp.event !== 3) {
    return {
      outcome: 'bad_event',
      rc: -2,
      cap_check_ok: false,
      queue_child_invoked: false,
      queue_accepted: false,
      device_notified: 'none',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: { kind: 'none' },
      state: unchangedState,
    };
  }
  if (!inp.booted) {
    return {
      outcome: 'unbooted',
      rc: -30,
      cap_check_ok: false,
      queue_child_invoked: false,
      queue_accepted: false,
      device_notified: 'none',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: { kind: 'none' },
      state: unchangedState,
    };
  }
  if (inp.sub_op !== 1 && inp.sub_op !== 2) {
    return {
      outcome: 'invalid_sub_op',
      rc: -2,
      cap_check_ok: false,
      queue_child_invoked: false,
      queue_accepted: false,
      device_notified: 'none',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: { kind: 'none' },
      state: unchangedState,
    };
  }

  // Independent Spec A rights calculation
  let reqRightA = BLK_RIGHT_READ;
  if (inp.sub_op === 1) {
    if (inp.opcode === 0 || inp.opcode === 1) {
      reqRightA = BLK_RIGHT_WRITE;
    }
  }

  const capAlive =
    inp.cap_live && !inp.cap_revoked && inp.cap_slot_valid && inp.req_epoch === inp.cap_epoch;
  if (!capAlive || inp.cap_scheme !== BLK_SCHEME) {
    return {
      outcome: 'stale_or_revoked_cap',
      rc: -30,
      cap_check_ok: false,
      queue_child_invoked: false,
      queue_accepted: false,
      device_notified: 'none',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: { kind: 'none' },
      state: unchangedState,
    };
  }
  if ((inp.cap_rights & reqRightA) !== reqRightA) {
    const outcome =
      inp.sub_op === 1 && inp.opcode === 0 ? 'submit_flush_requires_write' : 'insufficient_rights';
    return {
      outcome,
      rc: -30,
      cap_check_ok: false,
      queue_child_invoked: false,
      queue_accepted: false,
      device_notified: 'none',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: { kind: 'none' },
      state: unchangedState,
    };
  }

  // Cap CHECK passed -> queue child is invoked with affine permit.
  if (inp.sub_op === 1) {
    // Independent Spec A command validation (bitmask & u64 checks)
    const opcodeOk = inp.opcode === 0 || inp.opcode === 1 || inp.opcode === 2;
    const nsidOk = nsid === 1n;
    const prp1Aligned = (prp1 & 4095n) === 0n;
    const nlbOk = nlb >= 1n && nlb <= 8n;
    const lbaOk = slba <= maxLba && nlb <= maxLba - slba;
    if (!(opcodeOk && nsidOk && prp1Aligned && nlbOk && lbaOk)) {
      return {
        outcome: 'submit_bad_cmd',
        rc: -95,
        cap_check_ok: true,
        queue_child_invoked: true,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: bridgePreWrite,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchangedState,
      };
    }
    const inflight = u64Sub(submitted, completed);
    if (inflight >= BigInt(QUEUE_DEPTH)) {
      return {
        outcome: 'submit_full',
        rc: -97,
        cap_check_ok: true,
        queue_child_invoked: true,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: bridgePreWrite,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchangedState,
      };
    }
    const slot = sqTail & 15n;
    const cid = submitted & 0xffffn;
    const newTail = u64Add(sqTail, 1n) & 15n;
    const newSub = u64Add(submitted, 1n);
    return {
      outcome: 'submit_accept',
      rc: 0,
      cap_check_ok: true,
      queue_child_invoked: true,
      queue_accepted: true,
      device_notified: 'sq1_tail_doorbell',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: {
        kind: 'sqe_64b_slot_and_sq_header',
        slot: Number(slot),
        sqe_offset: 64 + 64 * Number(slot),
        sqe_len_bytes: 64,
      },
      state: {
        sq_tail: newTail.toString(),
        cq_head: cqHead.toString(),
        cq_phase: cqPhase.toString(),
        submitted: newSub.toString(),
        completed: completed.toString(),
        sqe: {
          slot: slot.toString(),
          cdw0: (((cid << 16n) | BigInt(inp.opcode)) & 0xffffffffn).toString(),
          nsid: nsid.toString(),
          prp1: prp1.toString(),
          slba: slba.toString(),
          cdw12: (nlb - 1n).toString(),
        },
      },
    };
  }

  // sub_op === 2 (POLL)
  const phaseBit = cqeStatus & 1n;
  if (phaseBit !== cqPhase) {
    return {
      outcome: 'poll_stale_cqe',
      rc: 1,
      cap_check_ok: true,
      queue_child_invoked: true,
      queue_accepted: false,
      device_notified: 'none',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: { kind: 'none' },
      state: unchangedState,
    };
  }
  const newHead = u64Add(cqHead, 1n) & 15n;
  const newPhase = cqPhase ^ (newHead === 0n ? 1n : 0n);
  const newCmp = u64Add(completed, 1n);
  const sf = cqeStatus & 0xfffen;
  if (sf !== 0n) {
    return {
      outcome: 'poll_error_cqe',
      rc: -96,
      cap_check_ok: true,
      queue_child_invoked: true,
      queue_accepted: true,
      device_notified: 'cq1_head_doorbell',
      bridge_pre_root_write_footprint: bridgePreWrite,
      root_nvme_write_footprint: { kind: 'cq_header_only' },
      state: {
        sq_tail: sqTail.toString(),
        cq_head: newHead.toString(),
        cq_phase: newPhase.toString(),
        submitted: submitted.toString(),
        completed: newCmp.toString(),
        sqe: null,
      },
    };
  }
  return {
    outcome: 'poll_ok_sf_zero',
    rc: 0,
    cap_check_ok: true,
    queue_child_invoked: true,
    queue_accepted: true,
    device_notified: 'cq1_head_doorbell',
    bridge_pre_root_write_footprint: bridgePreWrite,
    root_nvme_write_footprint: { kind: 'cq_header_only' },
    state: {
      sq_tail: sqTail.toString(),
      cq_head: newHead.toString(),
      cq_phase: newPhase.toString(),
      submitted: submitted.toString(),
      completed: newCmp.toString(),
      sqe: null,
    },
  };
}

/** Spec B: Independent declarative decision-table evaluator with mod/div arithmetic. */
export function composedSpecB(inp) {
  const dom = assertValidDomainInput(inp);
  const mod64 = (n) => ((n % U64_MOD) + U64_MOD) % U64_MOD;
  const tail = dom.sqTail;
  const head = dom.cqHead;
  const phase = dom.cqPhase;
  const sub = dom.submitted;
  const cmp = dom.completed;
  const cqeStatus = dom.cqeStatus;

  const unchanged = {
    sq_tail: tail.toString(),
    cq_head: head.toString(),
    cq_phase: phase.toString(),
    submitted: sub.toString(),
    completed: cmp.toString(),
    sqe: null,
  };

  const preFootprint =
    inp.event === 3 && inp.sub_op === 2
      ? {
          kind: 'poll_cqe_16b_slot',
          slot: Number(head % 16n),
          nvme_state_offset: 1088 + 16 * Number(head % 16n),
          len_bytes: 16,
        }
      : { kind: 'none' };

  // Independent Spec B right policy & command validity (using division/modulo, NOT bitmasks!)
  const needWrite = inp.sub_op === 1 && (inp.opcode === 0 || inp.opcode === 1);
  const hasRight = needWrite ? Math.floor(inp.cap_rights / 2) % 2 === 1 : inp.cap_rights % 2 === 1;
  const handleValid =
    inp.cap_live &&
    !inp.cap_revoked &&
    inp.cap_slot_valid &&
    inp.req_epoch === inp.cap_epoch &&
    inp.cap_scheme === 5;
  const cmdValidB =
    [0, 1, 2].includes(inp.opcode) &&
    dom.nsid === 1n &&
    dom.prp1 % 4096n === 0n &&
    dom.nlb >= 1n &&
    dom.nlb <= 8n &&
    dom.slba + dom.nlb <= dom.maxLba;
  const inflight = mod64(sub - cmp);
  const statusField15 = (cqeStatus - (cqeStatus % 2n)) / 2n;

  const clauses = [
    {
      cond: () => inp.event !== 3,
      out: () => ({
        outcome: 'bad_event',
        rc: -2,
        cap_check_ok: false,
        queue_child_invoked: false,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => !inp.booted,
      out: () => ({
        outcome: 'unbooted',
        rc: -30,
        cap_check_ok: false,
        queue_child_invoked: false,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => inp.sub_op !== 1 && inp.sub_op !== 2,
      out: () => ({
        outcome: 'invalid_sub_op',
        rc: -2,
        cap_check_ok: false,
        queue_child_invoked: false,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => !handleValid,
      out: () => ({
        outcome: 'stale_or_revoked_cap',
        rc: -30,
        cap_check_ok: false,
        queue_child_invoked: false,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => !hasRight && inp.sub_op === 1 && inp.opcode === 0,
      out: () => ({
        outcome: 'submit_flush_requires_write',
        rc: -30,
        cap_check_ok: false,
        queue_child_invoked: false,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => !hasRight,
      out: () => ({
        outcome: 'insufficient_rights',
        rc: -30,
        cap_check_ok: false,
        queue_child_invoked: false,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => inp.sub_op === 1 && !cmdValidB,
      out: () => ({
        outcome: 'submit_bad_cmd',
        rc: -95,
        cap_check_ok: true,
        queue_child_invoked: true,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => inp.sub_op === 1 && inflight >= 16n,
      out: () => ({
        outcome: 'submit_full',
        rc: -97,
        cap_check_ok: true,
        queue_child_invoked: true,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => inp.sub_op === 1,
      out: () => {
        const cid = sub % 65536n;
        const nextTail = mod64(tail + 1n) % 16n;
        const nextSub = mod64(sub + 1n);
        const slot = tail % 16n;
        return {
          outcome: 'submit_accept',
          rc: 0,
          cap_check_ok: true,
          queue_child_invoked: true,
          queue_accepted: true,
          device_notified: 'sq1_tail_doorbell',
          bridge_pre_root_write_footprint: preFootprint,
          root_nvme_write_footprint: {
            kind: 'sqe_64b_slot_and_sq_header',
            slot: Number(slot),
            sqe_offset: 64 + 64 * Number(slot),
            sqe_len_bytes: 64,
          },
          state: {
            ...unchanged,
            sq_tail: nextTail.toString(),
            submitted: nextSub.toString(),
            sqe: {
              slot: slot.toString(),
              cdw0: ((cid * 65536n + BigInt(inp.opcode)) % (1n << 32n)).toString(),
              nsid: dom.nsid.toString(),
              prp1: dom.prp1.toString(),
              slba: dom.slba.toString(),
              cdw12: (dom.nlb - 1n).toString(),
            },
          },
        };
      },
    },
    {
      cond: () => inp.sub_op === 2 && cqeStatus % 2n !== phase,
      out: () => ({
        outcome: 'poll_stale_cqe',
        rc: 1,
        cap_check_ok: true,
        queue_child_invoked: true,
        queue_accepted: false,
        device_notified: 'none',
        bridge_pre_root_write_footprint: preFootprint,
        root_nvme_write_footprint: { kind: 'none' },
        state: unchanged,
      }),
    },
    {
      cond: () => inp.sub_op === 2 && statusField15 !== 0n,
      out: () => {
        const nextHead = mod64(head + 1n) % 16n;
        const nextPhase = nextHead === 0n ? 1n - phase : phase;
        const nextCmp = mod64(cmp + 1n);
        return {
          outcome: 'poll_error_cqe',
          rc: -96,
          cap_check_ok: true,
          queue_child_invoked: true,
          queue_accepted: true,
          device_notified: 'cq1_head_doorbell',
          bridge_pre_root_write_footprint: preFootprint,
          root_nvme_write_footprint: { kind: 'cq_header_only' },
          state: {
            ...unchanged,
            cq_head: nextHead.toString(),
            cq_phase: nextPhase.toString(),
            completed: nextCmp.toString(),
          },
        };
      },
    },
    {
      cond: () => inp.sub_op === 2,
      out: () => {
        const nextHead = mod64(head + 1n) % 16n;
        const nextPhase = nextHead === 0n ? 1n - phase : phase;
        const nextCmp = mod64(cmp + 1n);
        return {
          outcome: 'poll_ok_sf_zero',
          rc: 0,
          cap_check_ok: true,
          queue_child_invoked: true,
          queue_accepted: true,
          device_notified: 'cq1_head_doorbell',
          bridge_pre_root_write_footprint: preFootprint,
          root_nvme_write_footprint: { kind: 'cq_header_only' },
          state: {
            ...unchanged,
            cq_head: nextHead.toString(),
            cq_phase: nextPhase.toString(),
            completed: nextCmp.toString(),
          },
        };
      },
    },
  ];

  for (const c of clauses) {
    if (c.cond()) return c.out();
  }
  throw new Error('Unreachable clause fallback');
}

function buildExhaustiveCorpus() {
  const base = {
    booted: true,
    event: 3,
    sub_op: 1,
    cap_live: true,
    cap_revoked: false,
    cap_slot_valid: true,
    cap_scheme: BLK_SCHEME,
    cap_epoch: 1,
    req_epoch: 1,
    cap_rights: 3,
    sq_tail: '0',
    cq_head: '0',
    cq_phase: '1',
    max_lba: '2048',
    submitted: '0',
    completed: '0',
    opcode: 1,
    nsid: '1',
    slba: '0',
    nlb: '1',
    prp1: '131072',
    cqe_status: '1',
  };
  return [
    { name: 'case_01_unbooted', input: { ...base, booted: false } },
    { name: 'case_02_bad_event', input: { ...base, event: 4 } },
    { name: 'case_03_invalid_sub_op', input: { ...base, sub_op: 9 } },
    { name: 'case_04_revoked_cap', input: { ...base, cap_revoked: true } },
    { name: 'case_04b_stale_epoch', input: { ...base, req_epoch: 2 } },
    { name: 'case_05_insufficient_rights_write_with_readonly_cap', input: { ...base, opcode: 1, cap_rights: 1 } },
    { name: 'case_06_flush_requires_write_denied_with_readonly_cap', input: { ...base, opcode: 0, cap_rights: 1 } },
    {
      name: 'case_06b_poll_denied_preserves_nvme_state_from_root_entry',
      input: { ...base, sub_op: 2, cap_revoked: true, cq_head: '7', cq_phase: '1', cqe_status: '1' },
    },
    {
      name: 'case_07a_submit_bad_cmd_unaligned_prp1',
      input: { ...base, prp1: '131073', opcode: 1 },
    },
    {
      name: 'case_07b_submit_bad_cmd_invalid_opcode',
      input: { ...base, opcode: 9 },
    },
    {
      name: 'case_07c_submit_full_u64_wrap_5_minus_2pow64m11',
      input: { ...base, submitted: '5', completed: (U64_MOD - 11n).toString(), sq_tail: '3' },
    },
    {
      name: 'case_08_submit_accept_write_tail_wrap_15_to_0',
      input: { ...base, sq_tail: '15', submitted: '65541', completed: '65536', opcode: 1 },
    },
    {
      name: 'case_08b_submit_accept_flush_with_write_right',
      input: { ...base, sq_tail: '4', submitted: '10', completed: '10', opcode: 0, cap_rights: 2 },
    },
    {
      name: 'case_09_poll_stale_cqe_no_doorbell',
      input: { ...base, sub_op: 2, cap_rights: 1, cq_head: '3', cq_phase: '1', cqe_status: '0' },
    },
    {
      name: 'case_10_poll_error_cqe_wrap_completed_u64_and_ring_cq1',
      input: {
        ...base,
        sub_op: 2,
        cap_rights: 1,
        cq_head: '15',
        cq_phase: '1',
        completed: (U64_MOD - 1n).toString(),
        cqe_status: '37',
      },
    },
    {
      name: 'case_11_poll_ok_sf_zero_wrap_and_ring_cq1',
      input: { ...base, sub_op: 2, cap_rights: 1, cq_head: '15', cq_phase: '1', completed: '15', cqe_status: '1' },
    },
  ];
}

function buildMutants() {
  return [
    {
      id: 'M1_bypass_unbooted_check',
      description: 'Allows event=3 submission when booted==false',
      fn: (inp) => (!inp.booted && inp.event === 3 ? composedSpecA({ ...inp, booted: true }) : composedSpecA(inp)),
    },
    {
      id: 'M2_ignore_revoked_cap_rings_sq1',
      description: 'Invokes NVMe queue and notifies SQ1 even when cap is revoked',
      fn: (inp) => (inp.cap_revoked ? composedSpecA({ ...inp, cap_revoked: false }) : composedSpecA(inp)),
    },
    {
      id: 'M3_allow_flush_with_read_only_cap',
      description: 'Treats opcode=0 (FLUSH) as READ-only instead of requiring WRITE right',
      fn: (inp) =>
        inp.sub_op === 1 && inp.opcode === 0 && (inp.cap_rights & 1) === 1
          ? composedSpecA({ ...inp, cap_rights: inp.cap_rights | 2 })
          : composedSpecA(inp),
    },
    {
      id: 'M4_allow_write_with_read_only_cap',
      description: 'Allows opcode=1 (WRITE) with READ-only cap',
      fn: (inp) =>
        inp.sub_op === 1 && inp.opcode === 1 && (inp.cap_rights & 1) === 1
          ? composedSpecA({ ...inp, cap_rights: inp.cap_rights | 2 })
          : composedSpecA(inp),
    },
    {
      id: 'M5_bridge_rings_sq1_on_full_queue_neg97',
      description: 'Bridge ignores rc=-97 and still rings sq1_tail_doorbell',
      fn: (inp) => {
        const r = composedSpecA(inp);
        if (r.outcome === 'submit_full') r.device_notified = 'sq1_tail_doorbell';
        return r;
      },
    },
    {
      id: 'M6_bridge_rings_sq1_on_bad_event_4',
      description: 'Bridge treats event=4 (QUERY_STATUS) as SQ1 submission',
      fn: (inp) => {
        const r = composedSpecA(inp);
        if (r.outcome === 'bad_event') r.device_notified = 'sq1_tail_doorbell';
        return r;
      },
    },
    {
      id: 'M7_non_wrapping_u64_inflight_sub',
      description: 'Uses signed subtraction instead of wrapping u64_sub(submitted, completed)',
      fn: (inp) => {
        if (inp.booted && inp.event === 3 && inp.sub_op === 1) {
          const rawDiff = BigInt(inp.submitted) - BigInt(inp.completed);
          if (rawDiff < 16n && u64Sub(inp.submitted, inp.completed) >= 16n) {
            return composedSpecA({ ...inp, completed: inp.submitted });
          }
        }
        return composedSpecA(inp);
      },
    },
    {
      id: 'M8_ring_cq1_on_stale_cqe_rc_1',
      description: 'Bridge rings cq1_head_doorbell on stale CQE (rc == 1)',
      fn: (inp) => {
        const r = composedSpecA(inp);
        if (r.outcome === 'poll_stale_cqe') r.device_notified = 'cq1_head_doorbell';
        return r;
      },
    },
    {
      id: 'M9_skip_cq1_doorbell_on_error_cqe_neg96',
      description: 'Bridge forgets to ring cq1_head_doorbell on consumed error CQE (rc == -96)',
      fn: (inp) => {
        const r = composedSpecA(inp);
        if (r.outcome === 'poll_error_cqe') r.device_notified = 'none';
        return r;
      },
    },
    {
      id: 'M10_skip_cq1_doorbell_on_poll_ok_sf_zero',
      description: 'Bridge forgets to ring cq1_head_doorbell on successful completion (rc == 0)',
      fn: (inp) => {
        const r = composedSpecA(inp);
        if (r.outcome === 'poll_ok_sf_zero') r.device_notified = 'none';
        return r;
      },
    },
    {
      id: 'M11_accept_malformed_submit_unaligned_prp1',
      description: 'Accepts unaligned PRP1 submit command instead of rejecting with submit_bad_cmd (-95)',
      fn: (inp) => {
        const r = composedSpecA(inp);
        if (r.outcome === 'submit_bad_cmd') {
          return composedSpecA({ ...inp, opcode: 1, nsid: '1', prp1: '131072', slba: '0', nlb: '1' });
        }
        return r;
      },
    },
    {
      id: 'M12_poll_denied_writes_outside_16b_cqe_slot',
      description: 'Unauthorized POLL mutates nvme_state header outside the permitted 16B pre-root CQE ingress slot',
      fn: (inp) => {
        const r = composedSpecA(inp);
        if (inp.sub_op === 2 && !r.cap_check_ok) {
          r.root_nvme_write_footprint = { kind: 'cq_header_only' };
        }
        return r;
      },
    },
  ];
}

function verifyDomainRejectionSelfTests(sampleInput) {
  // Verify BOTH Spec A and Spec B reject string opcodes and >16-bit cqe_status before evaluation!
  for (const [label, bad] of [
    ['string_opcode_flush', { ...sampleInput, opcode: '0' }],
    ['string_opcode_name', { ...sampleInput, opcode: 'FLUSH' }],
    ['cqe_status_overflow_65537', { ...sampleInput, sub_op: 2, cqe_status: '65537' }],
    ['sq_tail_oob_16', { ...sampleInput, sq_tail: '16' }],
    ['cq_phase_oob_2', { ...sampleInput, cq_phase: '2' }],
  ]) {
    assert.throws(() => composedSpecA(bad), `Spec A must reject out-of-domain input ${label}`);
    assert.throws(() => composedSpecB(bad), `Spec B must reject out-of-domain input ${label}`);
  }
}

export function generateFrozenComposedAuthNvmeDossier() {
  const specLayer = computeSpecId(COMPOSED_AUTH_NVME_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...COMPOSED_AUTH_NVME_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...COMPOSED_AUTH_NVME_ABI_INPUT,
  });

  const corpus = buildExhaustiveCorpus();
  verifyDomainRejectionSelfTests(corpus[0].input);

  const dualResult = runDualSpecCheck({
    specA: composedSpecA,
    specB: composedSpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 2500,
    randomInputGenerator: (rng) => {
      const pick = (n) => rng.nextInt(n);
      const useWrap = pick(2) === 0;
      const completed = useWrap ? u64Sub(U64_MOD, BigInt(pick(32) + 1)) : BigInt(pick(100000));
      const inflight = BigInt(pick(22));
      const submitted = u64Add(completed, inflight);
      const cqPhase = pick(2);
      const phaseMatch = pick(2) === 0;
      // Full 16-bit CQE status space [0, 65535]: bit 0 is phase, bits 15:1 are 15-bit SF
      const sf15 = pick(2) === 0 ? 0 : pick(0x7fff) + 1;
      const cqeStatus16 = (sf15 << 1) | (phaseMatch ? cqPhase : 1 - cqPhase);

      const injectBadCmd = pick(6) === 0;
      let opcode = pick(3);
      let nsid = '1';
      let nlb = pick(8) + 1;
      let slba = pick(2048 - nlb + 1);
      let prp1 = (pick(64) + 1) * 4096;
      if (injectBadCmd) {
        const mode = pick(5);
        if (mode === 0) opcode = 3 + pick(5);
        else if (mode === 1) nsid = '2';
        else if (mode === 2) prp1 += 1;
        else if (mode === 3) nlb = pick(2) === 0 ? 0 : 9;
        else slba = 2048; // slba + nlb > max_lba (2048) since nlb >= 1
      }

      return {
        booted: pick(8) !== 0,
        event: pick(8) === 0 ? 4 : 3,
        sub_op: [1, 1, 2, 2, 9][pick(5)],
        cap_live: pick(8) !== 0,
        cap_revoked: pick(6) === 0,
        cap_slot_valid: true,
        cap_scheme: pick(8) === 0 ? 1 : BLK_SCHEME,
        cap_epoch: 1,
        req_epoch: pick(6) === 0 ? 2 : 1,
        cap_rights: pick(4),
        sq_tail: String(pick(16)),
        cq_head: String(pick(16)),
        cq_phase: String(cqPhase),
        max_lba: '2048',
        submitted: submitted.toString(),
        completed: completed.toString(),
        opcode,
        nsid,
        slba: String(slba),
        nlb: String(nlb),
        prp1: String(prp1),
        cqe_status: String(cqeStatus16),
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Step 2 dual-spec check must pass 100%');
  // Ensure ALL 12 decision-table outcomes were exercised in dual-spec testing!
  for (const row of FROZEN_DECISION_TABLE) {
    assert.ok(
      (dualResult.outcome_counts[row.case] ?? 0) > 0,
      `Decision-table outcome "${row.case}" was never exercised in dual-spec testing!`,
    );
  }
  // Independently verify BOTH Spec A and Spec B satisfy the exact frozen `write_layout` and
  // `state_transitions` formulas bound inside `pure_spec_ast` across the entire exhaustive corpus
  // PLUS all 16 SQ slots (0..15) and all 16 CQ slots (0..15), asserting COMPLETE next-state equality!
  const wl = COMPOSED_AUTH_NVME_SPEC_INPUT.pure_spec_ast.write_layout;
  const st = COMPOSED_AUTH_NVME_SPEC_INPUT.pure_spec_ast.state_transitions;
  const submitTemplate = corpus.find((c) => c.name === 'case_08_submit_accept_write_tail_wrap_15_to_0').input;
  const pollOkTemplate = corpus.find((c) => c.name === 'case_11_poll_ok_sf_zero_wrap_and_ring_cq1').input;
  const pollDeniedTemplate = corpus.find((c) => c.name === 'case_06b_poll_denied_preserves_nvme_state_from_root_entry').input;
  const slotSweepInputs = [];
  for (let s = 0; s < wl.sqe_ring_slots; s++) {
    slotSweepInputs.push({ name: `sweep_submit_slot_${s}`, input: { ...submitTemplate, sq_tail: String(s) } });
  }
  for (let h = 0; h < wl.cqe_ring_slots; h++) {
    slotSweepInputs.push({ name: `sweep_poll_ok_slot_${h}`, input: { ...pollOkTemplate, cq_head: String(h) } });
    slotSweepInputs.push({ name: `sweep_poll_denied_slot_${h}`, input: { ...pollDeniedTemplate, cq_head: String(h) } });
  }
  for (const item of [...corpus, ...slotSweepInputs]) {
    for (const [label, fn] of [
      ['SpecA', composedSpecA],
      ['SpecB', composedSpecB],
    ]) {
      const inp = item.input;
      const out = fn(inp);
      const row = FROZEN_DECISION_TABLE.find((r) => r.case === out.outcome);
      assert.ok(row, `${label} produced unknown outcome ${out.outcome}`);
      assert.equal(out.rc, row.rc);
      assert.equal(out.cap_check_ok, row.cap_check_ok);
      assert.equal(out.queue_child_invoked, row.queue_child_invoked);
      assert.equal(out.queue_accepted, row.queue_accepted);
      assert.equal(out.device_notified, row.device_notified);
      const cqSlot = Number(BigInt(inp.cq_head) & BigInt(wl.cqe_ring_slots - 1));
      if (inp.event === 3 && inp.sub_op === 2) {
        assert.deepEqual(out.bridge_pre_root_write_footprint, {
          kind: 'poll_cqe_16b_slot',
          slot: cqSlot,
          nvme_state_offset: wl.cqe_base_offset + wl.cqe_stride_bytes * cqSlot,
          len_bytes: wl.cqe_len_bytes,
        });
      } else {
        assert.deepEqual(out.bridge_pre_root_write_footprint, { kind: 'none' });
      }
      if (out.outcome === 'submit_accept') {
        const sqSlot = Number(BigInt(inp.sq_tail) & BigInt(wl.sqe_ring_slots - 1));
        assert.deepEqual(out.root_nvme_write_footprint, {
          kind: 'sqe_64b_slot_and_sq_header',
          slot: sqSlot,
          sqe_offset: wl.sqe_base_offset + wl.sqe_stride_bytes * sqSlot,
          sqe_len_bytes: wl.sqe_len_bytes,
        });
        const cid = BigInt(inp.submitted) & 0xffffn;
        const expNextState = {
          sq_tail: (
            u64Add(inp.sq_tail, BigInt(st.submit_accept.sq_tail_increment)) & BigInt(wl.sqe_ring_slots - 1)
          ).toString(),
          cq_head: String(inp.cq_head),
          cq_phase: String(inp.cq_phase),
          submitted: u64Add(inp.submitted, BigInt(st.submit_accept.submitted_increment)).toString(),
          completed: String(inp.completed),
          sqe: {
            slot: String(sqSlot),
            cdw0: (((cid << 16n) | BigInt(inp.opcode)) & 0xffffffffn).toString(),
            nsid: String(inp.nsid),
            prp1: String(inp.prp1),
            slba: String(inp.slba),
            cdw12: (BigInt(inp.nlb) - 1n).toString(),
          },
        };
        assert.deepEqual(out.state, expNextState);
      } else if (out.outcome === 'poll_error_cqe' || out.outcome === 'poll_ok_sf_zero') {
        assert.deepEqual(out.root_nvme_write_footprint, { kind: 'cq_header_only' });
        const expHead =
          u64Add(inp.cq_head, BigInt(st.poll_consumed.cq_head_increment)) & BigInt(wl.cqe_ring_slots - 1);
        const expPhase = BigInt(inp.cq_phase) ^ (expHead === 0n ? 1n : 0n);
        const expNextState = {
          sq_tail: String(inp.sq_tail),
          cq_head: expHead.toString(),
          cq_phase: expPhase.toString(),
          submitted: String(inp.submitted),
          completed: u64Add(inp.completed, BigInt(st.poll_consumed.completed_increment)).toString(),
          sqe: null,
        };
        assert.deepEqual(out.state, expNextState);
      } else {
        assert.deepEqual(out.root_nvme_write_footprint, { kind: 'none' });
        assert.deepEqual(out.state, {
          sq_tail: String(inp.sq_tail),
          cq_head: String(inp.cq_head),
          cq_phase: String(inp.cq_phase),
          submitted: String(inp.submitted),
          completed: String(inp.completed),
          sqe: null,
        });
      }
    }
  }

  const mutationResult = runMutationKillHarness({
    referenceSpec: composedSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_auth_nvme_and_write_footprint_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Step 2 mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Step 2 mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'R5-HW Composed Root Authorized NVMe Submit & Poll Contract (Step 2)',
    requirement_id: 'NOBLE-R5-COMPOSED-AUTH-NVME-V1',
    requirement_text:
      'End-to-end behavioral authorization, write-footprint, and device-notification contract scoped to NVMe event=3 dispatch for the zero-bypass R5-HW composed root (os_step_root_nvme_auth_exec -> os_cap_arena_exec CHECK op=2 -> affine permit -> os_nvme_queue_exec -> single-use SQ1/CQ1 bridge publication). Binds all 12 decision-table rows (including submit_bad_cmd rc=-95) directly in spec_id, enforces strict uint8 opcode and uint16 CQE status input domains, requires BLK_RIGHT_WRITE (0x02) for both WRITE (opcode=1) and FLUSH (opcode=0), uses exact wrapping 64-bit unsigned arithmetic, and enforces exact 16B poll CQE ingress scoping before root entry with zero root-side NVMe state mutation on denial.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...COMPOSED_AUTH_NVME_ABI_INPUT,
      },
    ],
    decision_table: FROZEN_DECISION_TABLE,
    satisfiability_witnesses: corpus.map((c) => {
      const o = composedSpecA(c.input);
      return {
        name: c.name,
        outcome: o.outcome,
        rc: o.rc,
        cap_check_ok: o.cap_check_ok,
        queue_child_invoked: o.queue_child_invoked,
        queue_accepted: o.queue_accepted,
        device_notified: o.device_notified,
        bridge_pre_root_write_footprint: o.bridge_pre_root_write_footprint,
        root_nvme_write_footprint: o.root_nvme_write_footprint,
      };
    }),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: composedSpecA(c.input),
    })),
    capability_manifest: COMPOSED_AUTH_NVME_CONTRACT_INPUT.capabilities,
    oom_success_region: COMPOSED_AUTH_NVME_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_partitioned_16384B_world_and_128B_io_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      status: 'awaiting_explicit_human_approval_before_wave1_dispatch',
      self_generated_not_cryptographic_signature: true,
      spec_impl_separation_enforced: true,
      note: 'Wave 1 implementation dispatch is gated on explicit human approval of this exact dossier_blake3 digest.',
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
  const { spec_layer, contract_layer, abi_layer, dossier } =
    generateFrozenComposedAuthNvmeDossier();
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
      `Frozen Step 2 dossier drift detected at ${DOSSIER_PATH}`,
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
          status: 'frozen_awaiting_human_approval',
          path: 'tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json',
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
