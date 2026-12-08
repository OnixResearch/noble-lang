#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate v1 for `mcp_egress_filter` (`mcp-egress-filter.v1`).
 *
 * Phase 2 Commercial Wedge ("Zero-Review Verified Boundary Binaries"):
 * Pure behavioral 4-layer specification for the MCP / JSON-RPC agent tool egress gatekeeper.
 *
 * Layers 1-2 (`spec_id`, `contract_id`) are strictly target-, ISA-, and candidate-SSA-agnostic.
 * Layer 3 (`abi_id`) binds the x86_64 System V AMD64 4-arg StoreWorld ABI and stack ceiling.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-mcp-egress-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-mcp-egress-dossier.mjs --check-only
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
  'mcp-egress-filter.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

const U64_MOD = 1n << 64n;
const U64_MASK = U64_MOD - 1n;
const toU64 = (v) => BigInt(v) & U64_MASK;

// ============================================================================
// Layer 1 — Pure Behavioral Spec AST (Target- & Implementation-Agnostic)
// ============================================================================

export const MCP_EGRESS_SPEC_INPUT = {
  spec_sem_id: 'noble-mcp-egress-gatekeeper-sem/v1',
  pure_spec_ast: {
    entry_symbol: 'mcp_egress_filter',
    arithmetic_width_bits: 64,
    req_buffer_bytes: 4096,
    policy_buffer_bytes: 128,
    req_mutation_policy: 'strictly_read_only_zero_mutation',
    policy_layout: {
      min_len_u64_off: 0,
      max_len_u64_off: 8,
      slot_count_u64_off: 16,
      prefix_offset_u64_off: 24,
      slots_base_off: 32,
      slot_stride_bytes: 16,
      max_slots: 4,
      max_prefix_len: 15,
      audit_decision_i64_off: 96,
      audit_offending_u64_off: 104,
      audit_matched_slot_i64_off: 112,
      audit_scanned_u64_off: 120,
    },
    flags_bitmask: {
      bit0_strict_backslash: 'reject_0x5C_as_E_FORBIDDEN_BYTE',
    },
    error_codes: {
      ALLOW: 0,
      E_LEN: -1,
      E_FRAMING: -2,
      E_FORBIDDEN_BYTE: -3,
      E_TRAVERSAL: -4,
      E_METHOD_DENIED: -5,
    },
    validation_order: [
      'bounds_2_le_min_le_max_le_4096_and_min_le_req_len_le_max',
      'json_object_framing_open_0x7B_close_0x7D',
      'left_to_right_scan_ctrl_nul_del_shell_meta_cmdsub_traversal',
      'exact_allowlist_prefix_slot_match_1_to_4',
    ],
  },
};

// ============================================================================
// Layer 2 — Portable Contract (Zero ISA, Zero Stack Bytes, Zero SSA Hash)
// ============================================================================

export const MCP_EGRESS_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'mcp_egress_filter',
    params: [
      { index: 0, name: 'req', kind: 'buf.u8', min_bytes: 4096, access: 'read_only_ram' },
      { index: 1, name: 'policy', kind: 'buf.u8', min_bytes: 128, access: 'writable_ram' },
      { index: 2, name: 'req_len', kind: 'i64' },
      { index: 3, name: 'flags', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['req', 'policy']],
    read_only_regions: ['req[0..4096)', 'policy[0..96)'],
    writable_regions: ['policy[96..128)'],
    memory_effect: 'ram_only',
  },
  capabilities: ['mcp.egress.req_inspect', 'mcp.egress.policy_audit_write'],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
    req_mutation: 'forbidden',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// ============================================================================
// Layer 3 — Target ABI & Stack Ceiling (Strictly Target-Bound)
// ============================================================================

export const MCP_EGRESS_X86_64_SYSV_SO_ABI_INPUT = {
  target: 'x86_64-sysv-pic-so',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 1024,
  max_text_bytes: 4096,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Independent Dual Specifications (Spec A: Procedural Byte Machine; Spec B: Declarative)
// ============================================================================

function bytesFromInput(raw) {
  if (Array.isArray(raw)) return Uint8Array.from(raw);
  return Buffer.from(String(raw), 'latin1');
}

/**
 * Spec A: Procedural left-to-right byte-level state machine.
 */
export function mcpEgressSpecA(inp) {
  const reqBytes = bytesFromInput(inp.req_bytes);
  const minLen = toU64(inp.min_len);
  const maxLen = toU64(inp.max_len);
  const slotCount = toU64(inp.slot_count);
  const prefixOff = toU64(inp.prefix_offset);
  const reqLen = toU64(inp.req_len);
  const flags = toU64(inp.flags);
  const strictBs = (flags & 1n) !== 0n;
  const slots = (inp.slots || []).slice(0, 4).map((s) => bytesFromInput(s));

  // Step 1: Bounds
  const lenOk =
    minLen >= 2n &&
    maxLen <= 4096n &&
    minLen <= maxLen &&
    reqLen >= minLen &&
    reqLen <= maxLen;
  if (!lenOk) {
    return { decision: -1, offending_offset: 0, matched_slot: -1, scanned_bytes: 0 };
  }

  const n = Number(reqLen);
  // Step 2: Framing
  if (reqBytes[0] !== 0x7b) {
    return { decision: -2, offending_offset: 0, matched_slot: -1, scanned_bytes: 1 };
  }
  if (reqBytes[n - 1] !== 0x7d) {
    return { decision: -2, offending_offset: n - 1, matched_slot: -1, scanned_bytes: n };
  }

  // Step 3: Byte & 2-byte sequence scan
  let prev = 0;
  for (let i = 0; i < n; i++) {
    const ch = reqBytes[i];
    const badCtrl = ch < 0x20 && ch !== 0x09 && ch !== 0x0a && ch !== 0x0d;
    const isForbid =
      badCtrl ||
      ch === 0x7f ||
      ch === 0x60 ||
      ch === 0x7c ||
      ch === 0x3b ||
      (strictBs && ch === 0x5c);
    if (isForbid) {
      return { decision: -3, offending_offset: i, matched_slot: -1, scanned_bytes: i + 1 };
    }
    if (prev === 0x24 && ch === 0x28) {
      return { decision: -3, offending_offset: i - 1, matched_slot: -1, scanned_bytes: i + 1 };
    }
    if (prev === 0x2e && ch === 0x2e) {
      return { decision: -4, offending_offset: i - 1, matched_slot: -1, scanned_bytes: i + 1 };
    }
    prev = ch;
  }

  // Step 4: Allowlist prefix matching
  if (slotCount < 1n || slotCount > 4n || prefixOff >= reqLen) {
    return {
      decision: -5,
      offending_offset: Number(prefixOff),
      matched_slot: -1,
      scanned_bytes: n,
    };
  }
  const pOff = Number(prefixOff);
  const sc = Number(slotCount);
  for (let s = 0; s < sc; s++) {
    const slot = slots[s] || new Uint8Array(0);
    const sl = slot.length;
    if (sl >= 1 && sl <= 15 && sl <= n - pOff) {
      let ok = true;
      for (let j = 0; j < sl; j++) {
        if (slot[j] !== reqBytes[pOff + j]) {
          ok = false;
        }
      }
      if (ok) {
        return { decision: 0, offending_offset: 0, matched_slot: s, scanned_bytes: n };
      }
    }
  }
  return { decision: -5, offending_offset: pOff, matched_slot: -1, scanned_bytes: n };
}

/**
 * Spec B: Independent declarative rule evaluator over slice views & violation classifiers.
 */
export function mcpEgressSpecB(inp) {
  const buf = bytesFromInput(inp.req_bytes);
  const minL = toU64(inp.min_len);
  const maxL = toU64(inp.max_len);
  const reqL = toU64(inp.req_len);
  const sCount = toU64(inp.slot_count);
  const pOff64 = toU64(inp.prefix_offset);
  const strict = (toU64(inp.flags) & 1n) === 1n;

  const boundsValid =
    2n <= minL && minL <= maxL && maxL <= 4096n && minL <= reqL && reqL <= maxL;
  if (!boundsValid) {
    return { decision: -1, offending_offset: 0, matched_slot: -1, scanned_bytes: 0 };
  }

  const len = Number(reqL);
  const view = buf.subarray(0, len);
  if (view.at(0) !== '{'.charCodeAt(0)) {
    return { decision: -2, offending_offset: 0, matched_slot: -1, scanned_bytes: 1 };
  }
  if (view.at(len - 1) !== '}'.charCodeAt(0)) {
    return { decision: -2, offending_offset: len - 1, matched_slot: -1, scanned_bytes: len };
  }

  const ALLOWED_CTRL = new Set([9, 10, 13]);
  const SINGLE_FORBID = new Set([0x7f, 0x60, 0x7c, 0x3b]);
  if (strict) SINGLE_FORBID.add(0x5c);

  const classifyAt = (idx) => {
    const b = view[idx];
    if ((b < 0x20 && !ALLOWED_CTRL.has(b)) || SINGLE_FORBID.has(b)) {
      return { code: -3, off: idx, scanned: idx + 1 };
    }
    if (idx > 0 && view[idx - 1] === 0x24 && b === 0x28) {
      return { code: -3, off: idx - 1, scanned: idx + 1 };
    }
    if (idx > 0 && view[idx - 1] === 0x2e && b === 0x2e) {
      return { code: -4, off: idx - 1, scanned: idx + 1 };
    }
    return null;
  };

  for (let i = 0; i < len; i++) {
    const v = classifyAt(i);
    if (v !== null) {
      return {
        decision: v.code,
        offending_offset: v.off,
        matched_slot: -1,
        scanned_bytes: v.scanned,
      };
    }
  }

  const pOff = Number(pOff64);
  if (sCount < 1n || sCount > 4n || pOff64 >= reqL) {
    return { decision: -5, offending_offset: pOff, matched_slot: -1, scanned_bytes: len };
  }

  const slotList = (inp.slots || []).slice(0, Number(sCount)).map(bytesFromInput);
  const matchedIdx = slotList.findIndex((prefix) => {
    if (prefix.length < 1 || prefix.length > 15) return false;
    if (pOff + prefix.length > len) return false;
    return prefix.every((byte, k) => view[pOff + k] === byte);
  });

  if (matchedIdx >= 0) {
    return { decision: 0, offending_offset: 0, matched_slot: matchedIdx, scanned_bytes: len };
  }
  return { decision: -5, offending_offset: pOff, matched_slot: -1, scanned_bytes: len };
}

// ============================================================================
// Hand-Crafted Boundary & Adversarial Corpus
// ============================================================================

const DEFAULT_SLOTS = ['tools/read', 'tools/list', 'resources/read', 'prompts/get'];

function mkCase(name, reqStr, overrides = {}) {
  const bytes = Array.from(bytesFromInput(reqStr));
  return {
    name,
    input: {
      req_bytes: bytes,
      req_len: String(overrides.req_len ?? bytes.length),
      min_len: String(overrides.min_len ?? 2),
      max_len: String(overrides.max_len ?? 4096),
      slot_count: String(overrides.slot_count ?? DEFAULT_SLOTS.length),
      prefix_offset: String(overrides.prefix_offset ?? 11),
      flags: String(overrides.flags ?? 0),
      slots: overrides.slots ?? DEFAULT_SLOTS,
    },
  };
}

function buildHandCorpus() {
  return [
    mkCase('allow_slot0_tools_read', '{"method":"tools/read","path":"/docs/readme.md"}'),
    mkCase('allow_slot1_tools_list', '{"method":"tools/list","cursor":"abc-123"}'),
    mkCase('allow_slot2_resources_read', '{"method":"resources/read","uri":"file://a.txt"}'),
    mkCase('allow_slot3_prompts_get', '{"method":"prompts/get","name":"summarize"}'),
    mkCase('allow_tabs_newlines_cr', '{\t\n"method":"tools/read",\r\n"ok":true}'),
    mkCase('allow_dollar_without_lparen', '{"method":"tools/read","price":"$42"}'),
    mkCase('allow_single_dot', '{"method":"tools/read","file":"a.b.c"}'),
    mkCase('allow_backslash_when_non_strict', '{"method":"tools/read","esc":"a\\nb"}', { flags: 0 }),
    mkCase('deny_len_too_short', '{}', { min_len: 4 }),
    mkCase('deny_len_too_long', '{"method":"tools/read"}', { max_len: 10 }),
    mkCase('deny_len_negative_u64', '{"method":"tools/read"}', { req_len: '-1' }),
    mkCase('deny_policy_max_gt_4096', '{"method":"tools/read"}', { max_len: 4097 }),
    mkCase('deny_policy_min_lt_2', '{"method":"tools/read"}', { min_len: 1 }),
    mkCase('deny_framing_no_open_brace', '["method":"tools/read"}'),
    mkCase('deny_framing_no_close_brace', '{"method":"tools/read"]'),
    mkCase('deny_forbidden_nul', '{"method":"tools/read\x00"}'),
    mkCase('deny_forbidden_ctrl_0x07', '{"method":"tools/read\x07"}'),
    mkCase('deny_forbidden_del_0x7f', '{"method":"tools/read\x7f"}'),
    mkCase('deny_forbidden_backtick', '{"method":"tools/read","cmd":"`id`"}'),
    mkCase('deny_forbidden_pipe', '{"method":"tools/read","cmd":"a|b"}'),
    mkCase('deny_forbidden_semicolon', '{"method":"tools/read","cmd":"a;b"}'),
    mkCase('deny_forbidden_cmdsub', '{"method":"tools/read","cmd":"$(whoami)"}'),
    mkCase('deny_forbidden_backslash_strict', '{"method":"tools/read","esc":"a\\nb"}', { flags: 1 }),
    mkCase('deny_traversal_dotdot', '{"method":"tools/read","path":"../../etc/passwd"}'),
    mkCase('deny_method_not_allowlisted', '{"method":"tools/exec","cmd":"ls"}'),
    mkCase('deny_slot_count_zero', '{"method":"tools/read"}', { slot_count: 0 }),
    mkCase('deny_slot_count_gt_4', '{"method":"tools/read"}', { slot_count: 5 }),
    mkCase('deny_prefix_offset_oob', '{"method":"tools/read"}', { prefix_offset: 64 }),
  ];
}

// ============================================================================
// Security Mutants (Must Achieve 100% Kill Rate)
// ============================================================================

function buildMutants() {
  return [
    {
      name: 'mutant_skip_max_len_4096_cap',
      fn: (inp) => {
        if (toU64(inp.max_len) > 4096n) {
          return mcpEgressSpecA({ ...inp, max_len: '4096' });
        }
        return mcpEgressSpecA(inp);
      },
    },
    {
      name: 'mutant_skip_min_len_2_floor',
      fn: (inp) => {
        if (toU64(inp.min_len) < 2n) {
          return mcpEgressSpecA({ ...inp, min_len: '2' });
        }
        return mcpEgressSpecA(inp);
      },
    },
    {
      name: 'mutant_skip_open_brace_check',
      fn: (inp) => {
        const bytes = bytesFromInput(inp.req_bytes);
        if (bytes.length >= 2 && bytes[0] !== 0x7b) {
          const patched = Array.from(bytes);
          patched[0] = 0x7b;
          return mcpEgressSpecA({ ...inp, req_bytes: patched });
        }
        return mcpEgressSpecA(inp);
      },
    },
    {
      name: 'mutant_skip_close_brace_check',
      fn: (inp) => {
        const res = mcpEgressSpecA(inp);
        if (res.decision === -2 && res.offending_offset > 0) {
          return { decision: 0, offending_offset: 0, matched_slot: 0, scanned_bytes: res.scanned_bytes };
        }
        return res;
      },
    },
    {
      name: 'mutant_allow_nul_byte',
      fn: (inp) => {
        const bytes = Array.from(bytesFromInput(inp.req_bytes)).map((b) => (b === 0 ? 0x20 : b));
        return mcpEgressSpecA({ ...inp, req_bytes: bytes });
      },
    },
    {
      name: 'mutant_allow_backtick',
      fn: (inp) => {
        const bytes = Array.from(bytesFromInput(inp.req_bytes)).map((b) => (b === 0x60 ? 0x20 : b));
        return mcpEgressSpecA({ ...inp, req_bytes: bytes });
      },
    },
    {
      name: 'mutant_allow_pipe',
      fn: (inp) => {
        const bytes = Array.from(bytesFromInput(inp.req_bytes)).map((b) => (b === 0x7c ? 0x20 : b));
        return mcpEgressSpecA({ ...inp, req_bytes: bytes });
      },
    },
    {
      name: 'mutant_allow_semicolon',
      fn: (inp) => {
        const bytes = Array.from(bytesFromInput(inp.req_bytes)).map((b) => (b === 0x3b ? 0x20 : b));
        return mcpEgressSpecA({ ...inp, req_bytes: bytes });
      },
    },
    {
      name: 'mutant_allow_cmdsub_dollar_lparen',
      fn: (inp) => {
        const bytes = Array.from(bytesFromInput(inp.req_bytes));
        for (let i = 1; i < bytes.length; i++) {
          if (bytes[i - 1] === 0x24 && bytes[i] === 0x28) bytes[i] = 0x20;
        }
        return mcpEgressSpecA({ ...inp, req_bytes: bytes });
      },
    },
    {
      name: 'mutant_allow_dotdot_traversal',
      fn: (inp) => {
        const bytes = Array.from(bytesFromInput(inp.req_bytes));
        for (let i = 1; i < bytes.length; i++) {
          if (bytes[i - 1] === 0x2e && bytes[i] === 0x2e) bytes[i] = 0x5f;
        }
        return mcpEgressSpecA({ ...inp, req_bytes: bytes });
      },
    },
    {
      name: 'mutant_ignore_strict_backslash_flag',
      fn: (inp) => mcpEgressSpecA({ ...inp, flags: '0' }),
    },
    {
      name: 'mutant_bypass_method_allowlist',
      fn: (inp) => {
        const res = mcpEgressSpecA(inp);
        if (res.decision === -5) {
          return { decision: 0, offending_offset: 0, matched_slot: 0, scanned_bytes: res.scanned_bytes };
        }
        return res;
      },
    },
    {
      name: 'mutant_wrong_offending_offset_cmdsub',
      fn: (inp) => {
        const res = mcpEgressSpecA(inp);
        if (res.decision === -3 && res.scanned_bytes === res.offending_offset + 2) {
          return { ...res, offending_offset: res.offending_offset + 1 };
        }
        return res;
      },
    },
    {
      name: 'mutant_allow_slot_count_gt_4',
      fn: (inp) => {
        if (toU64(inp.slot_count) > 4n) {
          return mcpEgressSpecA({ ...inp, slot_count: '4' });
        }
        return mcpEgressSpecA(inp);
      },
    },
  ];
}

// ============================================================================
// Dossier Assembly & Freeze / Check-Only Entrypoint
// ============================================================================

export function generateFrozenMcpEgressDossier() {
  const specLayer = computeSpecId(MCP_EGRESS_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...MCP_EGRESS_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...MCP_EGRESS_X86_64_SYSV_SO_ABI_INPUT,
  });

  const corpus = buildHandCorpus();

  const dualResult = runDualSpecCheck({
    specA: mcpEgressSpecA,
    specB: mcpEgressSpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 1024,
    seed: 0x4d43505f45475245n,
    randomInputGenerator: (rng) => {
      const pick = (n) => rng.nextInt(n);
      const mode = pick(10);
      const methods = ['tools/read', 'tools/list', 'resources/read', 'prompts/get', 'tools/exec', 'admin/shell'];
      const method = methods[pick(methods.length)];
      let payload = `{"method":"${method}","id":${pick(9999)},"arg":"val_${pick(256)}"}`;
      if (mode === 1) payload = payload.replace('val_', '../etc/');
      else if (mode === 2) payload = payload.replace('val_', '$(id)');
      else if (mode === 3) payload = payload.replace('val_', '`sh`');
      else if (mode === 4) payload = payload.replace('val_', 'a|b;c');
      else if (mode === 5) payload = payload.replace('val_', 'x\x00y');
      else if (mode === 6) payload = '[' + payload.slice(1);
      else if (mode === 7) payload = payload.slice(0, -1) + ']';
      else if (mode === 8) payload = payload.replace('val_', 'a\\b');
      const bytes = Array.from(bytesFromInput(payload));
      const reqLen = mode === 9 ? pick(bytes.length + 12) : bytes.length;
      const padded = bytes.slice();
      while (padded.length < reqLen) padded.push(0x20);
      return {
        req_bytes: padded,
        req_len: String(reqLen),
        min_len: String(mode === 9 ? 16 : 2),
        max_len: String(mode === 9 ? 32 : 4096),
        slot_count: String(pick(6)),
        prefix_offset: String(mode === 9 ? pick(24) : 11),
        flags: String(pick(2)),
        slots: DEFAULT_SLOTS,
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec MCP egress check must pass 100%');
  assert.ok(dualResult.cases_checked >= 1000, 'Dual-spec check must verify >= 1000 cases');

  const mutationResult = runMutationKillHarness({
    referenceSpec: mcpEgressSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_mcp_egress_decision_and_audit_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'Phase 2 MCP / JSON-RPC Agent Tool Egress Gatekeeper (mcp_egress_filter)',
    requirement_id: 'NOBLE-PHASE2-MCP-EGRESS-FILTER-V1',
    requirement_text:
      'Pure StoreWorld boundary gatekeeper over 4096B read-only %req and 128B %policy buffers. Enforces unsigned bounds [min_len, max_len] within [2, 4096] (-1=E_LEN), JSON object framing {...} (-2=E_FRAMING), single-pass scan rejecting NUL/control bytes outside \\t\\n\\r, DEL, backtick, pipe, semicolon, $( command substitution, and strict-mode backslash (-3=E_FORBIDDEN_BYTE) plus .. path traversal (-4=E_TRAVERSAL), and exact allowlisted method/tool prefix matching across 1..=4 policy slots (-5=E_METHOD_DENIED, 0=ALLOW). Writes exact decision, offending byte offset, matched slot, and scanned byte count to %policy[96..128) with zero mutation to %req.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...MCP_EGRESS_X86_64_SYSV_SO_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'ALLOW (all checks pass + allowlist slot match)', rc: 0, mutation: 'policy[96..128) audit only; req untouched' },
      { case: 'E_LEN (bounds violation)', rc: -1, mutation: 'policy[96..128) audit only; req untouched' },
      { case: 'E_FRAMING (missing { or })', rc: -2, mutation: 'policy[96..128) audit only; req untouched' },
      { case: 'E_FORBIDDEN_BYTE (NUL/ctrl/DEL/shell/`/$(/|/;/strict-\\)', rc: -3, mutation: 'policy[96..128) audit only; req untouched' },
      { case: 'E_TRAVERSAL (.. sequence)', rc: -4, mutation: 'policy[96..128) audit only; req untouched' },
      { case: 'E_METHOD_DENIED (no allowlist prefix match / bad slot_count)', rc: -5, mutation: 'policy[96..128) audit only; req untouched' },
    ],
    satisfiability_witnesses: corpus.map((c) => {
      const out = mcpEgressSpecA(c.input);
      return {
        name: c.name,
        decision: out.decision,
        offending_offset: out.offending_offset,
        matched_slot: out.matched_slot,
      };
    }),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: mcpEgressSpecA(c.input),
    })),
    capability_manifest: MCP_EGRESS_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: MCP_EGRESS_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_4096B_ro_req_128B_policy_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      status: 'front_gate_checked_pending_external_cryptographic_signature',
      self_generated_not_cryptographic_signature: true,
      spec_impl_separation_enforced: true,
      note: 'Generated & checked independently prior to consumer packaging; does not claim an external cryptographic signature.',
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
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenMcpEgressDossier();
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
      `Frozen MCP egress dossier drift detected at ${DOSSIER_PATH} (spec/impl separation violation!)`,
    );
    console.log(
      JSON.stringify({
        status: 'ok',
        mode: 'check-only',
        version: 'v1',
        dossier_blake3: dossier.dossier_blake3,
        spec_id: spec_layer.spec_id,
        contract_id: contract_layer.contract_id,
        abi_id: abi_layer.abi_id,
        dual_spec_cases: dossier.dual_spec_agreement.cases_checked,
        mutation_kill_rate: dossier.mutation_kill_summary.kill_rate,
        killed_mutants: `${dossier.mutation_kill_summary.killed_count}/${dossier.mutation_kill_summary.total_mutants}`,
      }),
    );
  } else {
    fs.mkdirSync(path.dirname(DOSSIER_PATH), { recursive: true });
    fs.writeFileSync(DOSSIER_PATH, rendered, 'utf8');
    console.log(
      JSON.stringify(
        {
          status: 'frozen',
          version: 'v1',
          path: 'tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json',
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
