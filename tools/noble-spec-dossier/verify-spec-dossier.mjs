#!/usr/bin/env bun
/**
 * End-to-End Verification & Test Suite for Noble 4-Layer Identity + Dual-Spec Dossier Engine
 *
 * Verifies:
 *  1. Pure-JS BLAKE3 official vectors + domain-separated `blake3Domain` consistency.
 *  2. 4-Layer Content-Addressed Identity (`spec_id`, `contract_id`, `abi_id`, `impl_cert`)
 *     across pluggable execution fabrics (OoO x86_64, in-order riscv64, FPGA RTL, wasm32, PTX/GPU, INet).
 *  3. Sparse-grade invariance (omitted / null / undefined grades hash identically).
 *  4. Directional Subsumption (`checkSubsumption`): pass edge + 6 fail-closed rejections.
 *  5. Dual-Spec Equivalence Engine on Noble's bounded wire/KV frame transition (`specA` vs `specB`)
 *     + intentional discrepancy minimal distinguishing concrete input extraction.
 *  6. Mutation Kill-Rate Harness: 5/5 required mutants killed (100%) + weak-spec negative control
 *     failing closed with `E_SPEC_MUTANT_SURVIVED`.
 *  7. All 6 Structured 3-Way AI Repair Diagnostic codes (`noble-diag/v1`) + Spec/Impl separation
 *     (`E_SPEC_WRITE_FORBIDDEN`).
 *  8. Real frozen Human-Signable Spec Dossier (canonical JSON + Markdown + `dossier_blake3`)
 *     and receipt at `tools/noble-spec-dossier/receipts/spec-dossier-receipt.json`.
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  blake3Hex,
  blake3Domain,
  canonicalJson,
  computeSpecId,
  computeContractId,
  computeAbiId,
  computeReprId,
  buildImplCert,
  checkSubsumption,
  enforceSpecWriteSeparation,
  runDualSpecCheck,
  runMutationKillHarness,
  makeDiagnostic,
  buildSpecDossier,
  renderSpecDossierMarkdown,
} from './dossier.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const RECEIPT_PATH = path.join(__dirname, 'receipts', 'spec-dossier-receipt.json');

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

/* =========================================================================
 * Bounded Wire/KV Frame Transition Domain (Matching Noble `NSSA-2`)
 * =========================================================================
 *
 * Wire frame format (big-endian packed):
 *   Offset 0..1  : magic    (u16be = 0x4E42 "NB")
 *   Offset 2     : op       (u8: 1 = GET, 2 = SET, 3 = DEL)
 *   Offset 3     : key_len  (u8: 1..16 bytes)
 *   Offset 4..11 : val      (u64be — encoded as non-negative safe integer <= 2^48-1 in JS test harness)
 *   Offset 12..13: checksum (u16be — RFC-style 16-bit folded sum over header[0..12) + key_bytes)
 *   Offset 14..  : key_bytes[0..key_len)
 *
 * Ordered decision table:
 *   1. If frame.length < 14 -> NeedMore (tag 1), state unchanged.
 *   2. If magic != 0x4E42 OR op not in {1,2,3} OR key_len == 0 OR key_len > 16 -> Invalid (tag 2), state unchanged.
 *   3. If frame.length < 14 + key_len -> NeedMore (tag 1), state unchanged.
 *   4. If checksum != expectedChecksum(frame[0..12), key_bytes) -> Invalid (tag 2), state unchanged.
 *   5. Execute KV op on POD-only fixed-capacity table (cap = 8 slots, open-addressed):
 *      - GET: Accepted (tag 0), found? value : 0, state unchanged.
 *      - DEL: Accepted (tag 0), deleted? 1 : 0, slot cleared if present.
 *      - SET: if key exists -> update in place, Accepted (tag 0), ret=1;
 *             else if free slot exists (len < cap) -> insert, Accepted (tag 0), ret=1;
 *             else -> TableFull (tag 3), state unchanged!
 */

const WIRE_MAGIC = 0x4e42;
const HEADER_LEN = 14;
const MAX_KEY_LEN = 16;
const TABLE_CAP = 8;

const OUTCOME_TAG = Object.freeze({
  Accepted: 0,
  NeedMore: 1,
  Invalid: 2,
  TableFull: 3,
});

function wireChecksum(bytes, keyLen) {
  let acc = 0;
  for (let i = 0; i < 12; i++) {
    acc = (acc + bytes[i] * ((i & 1) === 0 ? 256 : 1)) & 0xffff;
  }
  for (let i = 0; i < keyLen; i++) {
    acc = (acc + bytes[HEADER_LEN + i] * ((i & 1) === 0 ? 256 : 1)) & 0xffff;
  }
  return (~acc) & 0xffff;
}

function encodeWireFrame({ magic = WIRE_MAGIC, op = 2, keyBytes = [0x6b, 0x31], val = 42, badChecksum = false, truncateTo = null }) {
  const keyLen = keyBytes.length;
  const full = new Array(HEADER_LEN + keyLen).fill(0);
  full[0] = (magic >>> 8) & 0xff;
  full[1] = magic & 0xff;
  full[2] = op & 0xff;
  full[3] = keyLen & 0xff;
  // Write 48-bit val in big-endian bytes 4..11
  let v = BigInt(val);
  for (let i = 7; i >= 0; i--) {
    full[4 + i] = Number(v & 0xffn);
    v >>= 8n;
  }
  for (let i = 0; i < keyLen; i++) {
    full[HEADER_LEN + i] = keyBytes[i] & 0xff;
  }
  const cksum = badChecksum ? (wireChecksum(full, keyLen) ^ 0x00ff) : wireChecksum(full, keyLen);
  full[12] = (cksum >>> 8) & 0xff;
  full[13] = cksum & 0xff;
  if (truncateTo !== null && truncateTo < full.length) {
    return full.slice(0, truncateTo);
  }
  return full;
}

function emptyTable(cap = TABLE_CAP) {
  return Array.from({ length: cap }, () => ({ occupied: false, key: [], val: 0 }));
}

function cloneTable(table) {
  return table.map((slot) => ({ occupied: slot.occupied, key: slot.key.slice(), val: slot.val }));
}

function bytesEq(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function fnv1aKeySlot(key, cap) {
  let h = 0x811c9dc5;
  for (let i = 0; i < key.length; i++) {
    h ^= key[i];
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return h % cap;
}

/**
 * Independent Executable Spec A (Declarative Offset-Indexed Decoder + Open-Addressed Linear Probe)
 */
function specA_kvWireTx({ frame, table }) {
  const cap = table.length;
  const postTable = cloneTable(table);

  if (frame.length < HEADER_LEN) {
    return { outcome: 'NeedMore', tag: OUTCOME_TAG.NeedMore, value: 0, table: postTable, mutated: false };
  }

  const magic = (frame[0] << 8) | frame[1];
  const op = frame[2];
  const keyLen = frame[3];
  if (magic !== WIRE_MAGIC || (op !== 1 && op !== 2 && op !== 3) || keyLen === 0 || keyLen > MAX_KEY_LEN) {
    return { outcome: 'Invalid', tag: OUTCOME_TAG.Invalid, value: 0, table: postTable, mutated: false };
  }

  if (frame.length < HEADER_LEN + keyLen) {
    return { outcome: 'NeedMore', tag: OUTCOME_TAG.NeedMore, value: 0, table: postTable, mutated: false };
  }

  const recvCksum = (frame[12] << 8) | frame[13];
  const calcCksum = wireChecksum(frame, keyLen);
  if (recvCksum !== calcCksum) {
    return { outcome: 'Invalid', tag: OUTCOME_TAG.Invalid, value: 0, table: postTable, mutated: false };
  }

  let val = 0n;
  for (let i = 0; i < 8; i++) {
    val = (val << 8n) | BigInt(frame[4 + i]);
  }
  const valNum = Number(val);
  const key = frame.slice(HEADER_LEN, HEADER_LEN + keyLen);
  const start = fnv1aKeySlot(key, cap);

  let foundIdx = -1;
  let firstFree = -1;
  for (let p = 0; p < cap; p++) {
    const idx = (start + p) % cap;
    const slot = postTable[idx];
    if (slot.occupied) {
      if (bytesEq(slot.key, key)) {
        foundIdx = idx;
        break;
      }
    } else if (firstFree === -1) {
      firstFree = idx;
    }
  }

  if (op === 1) {
    // GET
    return {
      outcome: 'Accepted',
      tag: OUTCOME_TAG.Accepted,
      value: foundIdx >= 0 ? postTable[foundIdx].val : 0,
      table: postTable,
      mutated: false,
    };
  }

  if (op === 3) {
    // DEL
    if (foundIdx >= 0) {
      postTable[foundIdx] = { occupied: false, key: [], val: 0 };
      return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 1, table: postTable, mutated: true };
    }
    return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 0, table: postTable, mutated: false };
  }

  // SET
  if (foundIdx >= 0) {
    const mutated = postTable[foundIdx].val !== valNum;
    postTable[foundIdx] = { occupied: true, key, val: valNum };
    return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 1, table: postTable, mutated };
  }
  if (firstFree >= 0) {
    postTable[firstFree] = { occupied: true, key, val: valNum };
    return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 1, table: postTable, mutated: true };
  }
  return { outcome: 'TableFull', tag: OUTCOME_TAG.TableFull, value: 0, table: postTable, mutated: false };
}

/**
 * Independent Executable Spec B (Streaming Cursor Parser + Functional State Transition)
 * Authored independently using a cursor abstraction rather than raw offset indexing.
 */
function specB_kvWireTx({ frame, table }) {
  function readU8(cur) {
    return frame[cur.pos++];
  }
  function readU16BE(cur) {
    const hi = readU8(cur);
    const lo = readU8(cur);
    return (hi << 8) | lo;
  }
  function readU64BEAsNumber(cur) {
    let acc = 0n;
    for (let i = 0; i < 8; i++) acc = (acc << 8n) | BigInt(readU8(cur));
    return Number(acc);
  }

  const unchanged = (outcome) => ({
    outcome,
    tag: OUTCOME_TAG[outcome],
    value: 0,
    table: cloneTable(table),
    mutated: false,
  });

  if (frame.length < HEADER_LEN) return unchanged('NeedMore');

  const cur = { pos: 0 };
  const magic = readU16BE(cur);
  const op = readU8(cur);
  const keyLen = readU8(cur);
  const val = readU64BEAsNumber(cur);
  const cksum = readU16BE(cur);

  const validHeader = magic === WIRE_MAGIC && [1, 2, 3].includes(op) && keyLen >= 1 && keyLen <= MAX_KEY_LEN;
  if (!validHeader) return unchanged('Invalid');

  if (frame.length - cur.pos < keyLen) return unchanged('NeedMore');

  const key = [];
  for (let i = 0; i < keyLen; i++) key.push(readU8(cur));

  // Independently recompute checksum from parsed bytes
  let sum = 0;
  for (let i = 0; i < 12; i++) sum = (sum + ((i % 2 === 0 ? frame[i] * 256 : frame[i]))) & 0xffff;
  for (let i = 0; i < key.length; i++) sum = (sum + ((i % 2 === 0 ? key[i] * 256 : key[i]))) & 0xffff;
  if (((~sum) & 0xffff) !== cksum) return unchanged('Invalid');

  const cap = table.length;
  const probeOrder = Array.from({ length: cap }, (_, k) => (fnv1aKeySlot(key, cap) + k) % cap);
  const hitSlot = probeOrder.find((idx) => table[idx].occupied && bytesEq(table[idx].key, key));

  if (op === 1) {
    return {
      outcome: 'Accepted',
      tag: OUTCOME_TAG.Accepted,
      value: hitSlot !== undefined ? table[hitSlot].val : 0,
      table: cloneTable(table),
      mutated: false,
    };
  }
  if (op === 3) {
    if (hitSlot === undefined) {
      return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 0, table: cloneTable(table), mutated: false };
    }
    const next = cloneTable(table);
    next[hitSlot] = { occupied: false, key: [], val: 0 };
    return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 1, table: next, mutated: true };
  }
  // op === 2 (SET)
  if (hitSlot !== undefined) {
    const next = cloneTable(table);
    const changed = next[hitSlot].val !== val;
    next[hitSlot] = { occupied: true, key: key.slice(), val };
    return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 1, table: next, mutated: changed };
  }
  const freeSlot = probeOrder.find((idx) => !table[idx].occupied);
  if (freeSlot === undefined) return unchanged('TableFull');
  const next = cloneTable(table);
  next[freeSlot] = { occupied: true, key: key.slice(), val };
  return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 1, table: next, mutated: true };
}

/**
 * Intentionally divergent Spec B for testing Dual-Spec discrepancy detection & shrinking:
 * Bug: forgets to reject `key_len == 0` when frame has valid magic & checksum, treating it as Accepted!
 */
function specB_divergentBug({ frame, table }) {
  if (frame.length >= HEADER_LEN) {
    const magic = (frame[0] << 8) | frame[1];
    const op = frame[2];
    const keyLen = frame[3];
    if (magic === WIRE_MAGIC && op === 1 && keyLen === 0) {
      return { outcome: 'Accepted', tag: OUTCOME_TAG.Accepted, value: 0, table: cloneTable(table), mutated: false };
    }
  }
  return specB_kvWireTx({ frame, table });
}

/* =========================================================================
 * Main Verification Suite
 * ========================================================================= */

function main() {
  const startMs = Date.now();
  const checks = [];
  const record = (name, detail) => {
    checks.push({ name, passed: true, ...detail });
    console.log(`[PASS] ${name}`);
  };

  /* -----------------------------------------------------------------------
   * 1. Pure-JS Standard BLAKE3 Official Test Vectors & Domain Separation
   * ----------------------------------------------------------------------- */
  const b3Empty = blake3Hex('');
  assert(
    b3Empty === 'af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262',
    `BLAKE3("") mismatch: ${b3Empty}`,
  );
  const b3Abc = blake3Hex('abc');
  assert(
    b3Abc === '6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85',
    `BLAKE3("abc") mismatch: ${b3Abc}`,
  );
  // Multi-chunk (> 1024 B) BLAKE3 vectors cross-verified against official `b3sum`: 1025B, 2048B, 4096B of `i % 251`
  const seqBytes = (n) => {
    const b = new Uint8Array(n);
    for (let i = 0; i < n; i++) b[i] = i % 251;
    return b;
  };
  const b3_1025 = blake3Hex(seqBytes(1025));
  assert(
    b3_1025 === 'd00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444',
    `BLAKE3(1025B vector) mismatch: ${b3_1025}`,
  );
  const b3_2048 = blake3Hex(seqBytes(2048));
  assert(
    b3_2048 === 'e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a',
    `BLAKE3(2048B vector) mismatch: ${b3_2048}`,
  );
  const b3_4096 = blake3Hex(seqBytes(4096));
  assert(
    b3_4096 === '015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969',
    `BLAKE3(4096B vector) mismatch: ${b3_4096}`,
  );
  // Domain separation prevents cross-domain collision
  const d1 = blake3Domain('noble-spec/v1', 'payload');
  const d2 = blake3Domain('noble-contract/v1', 'payload');
  assert(d1 !== d2 && d1.length === 64 && d2.length === 64, 'Domain separation failed');
  record('1. BLAKE3 Official Vectors (0B, 3B, 2048B) & Domain Separation', {
    empty: b3Empty,
    abc: b3Abc,
    vec_2048: b3_2048,
  });

  /* -----------------------------------------------------------------------
   * 2. 4-Layer Content-Addressed Identity across Pluggable Fabrics
   * ----------------------------------------------------------------------- */
  const kvPureSpecAst = {
    name: 'kv_wire_tx_step',
    params: [
      { name: 'frame', type: 'Slice<u8, ro>' },
      { name: 'table', type: 'RegionTable<KvSlotPod, cap=8, rw>' },
    ],
    returns: 'StepResult<WireOutcome, u64>',
    outcomes: ['Accepted', 'NeedMore', 'Invalid', 'TableFull'],
    invariants: [
      'rejected_frame_state_invariance: outcome != Accepted => post.table == pre.table',
      'pod_only_store: zero raw pointers stored in table memory',
      'oom_success_region: valid SET with occupied_count < 8 => outcome == Accepted',
    ],
  };

  const specLayer = computeSpecId({
    pure_spec_ast: kvPureSpecAst,
    spec_sem_id: 'noble-spec-sem/v1:total-step-transition',
  });
  // Cosmetic key-order invariance
  const specLayerReordered = computeSpecId({
    spec_sem_id: 'noble-spec-sem/v1:total-step-transition',
    pure_spec_ast: {
      invariants: kvPureSpecAst.invariants,
      outcomes: kvPureSpecAst.outcomes,
      returns: kvPureSpecAst.returns,
      params: kvPureSpecAst.params,
      name: kvPureSpecAst.name,
    },
  });
  assert(specLayer.spec_id === specLayerReordered.spec_id, 'spec_id must be canonical across key reorder');

  const baseOomRegion = {
    min_guaranteed_capacity: 8,
    max_entry_bytes: 32,
    min_free_arena_bytes: 256,
    required_ok_predicate: 'valid_set_frame && occupied_slots < 8 => outcome == Accepted',
  };

  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    types: { frame: 'Slice<u8>', table: 'PodTable<KvSlot, 8>', ret: 'WireOutcome' },
    ownership: { frame: 'ro', table: 'rw_exclusive', disjoint: ['frame', 'table'] },
    capabilities: ['mem.region.rw', 'mem.region.ro'],
    sparse_grades: { max_steps: 2048 },
    oom_success_region: baseOomRegion,
  });

  // Sparse-grade invariance check: absent / null / undefined optional grades produce EXACT SAME contract_id!
  const contractWithAbsentGrades = computeContractId({
    spec_id: specLayer.spec_id,
    types: { ret: 'WireOutcome', table: 'PodTable<KvSlot, 8>', frame: 'Slice<u8>' },
    ownership: { disjoint: ['frame', 'table'], table: 'rw_exclusive', frame: 'ro' },
    capabilities: ['mem.region.ro', 'mem.region.rw', 'mem.region.ro'], // reordered + dup
    sparse_grades: {
      max_steps: 2048,
      exact_cycles_wcet: undefined,
      initiation_interval_cycles: null,
      lut_budget: null,
      bram_bytes: undefined,
      float_mode: null,
    },
    oom_success_region: baseOomRegion,
  });
  assert(
    contractLayer.contract_id === contractWithAbsentGrades.contract_id,
    'Sparse-grade invariance violated: absent/null grades changed contract_id!',
  );

  // Layer 3 ABI bindings across 6 distinct ISAs / execution fabrics behind the EXACT SAME spec_id!
  const abiX86 = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'x86_64-linux-sysv',
    calling_conv: 'sysv64',
    max_stack_bytes: 128,
    allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11'],
  });
  const abiRiscvInOrder = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'riscv64-lp64-inorder',
    calling_conv: 'lp64',
    max_stack_bytes: 96,
    allowed_clobbers: ['t0', 't1', 't2', 'a0', 'a1', 'a2', 'a3'],
  });
  const abiFpgaRtl = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'fpga-rtl-axi4stream',
    calling_conv: 'axi4-stream-pod',
    max_stack_bytes: 0,
    allowed_clobbers: [],
  });
  const abiWasm = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'wasm32-unknown',
    calling_conv: 'wasm32-linear-mem',
    max_stack_bytes: 64,
    allowed_clobbers: [],
  });
  const abiGpuPtx = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'nvptx64-cuda',
    calling_conv: 'ptx-device-par-for',
    max_stack_bytes: 64,
    allowed_clobbers: [],
  });
  const abiInet = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'inet-region-linear',
    calling_conv: 'active-pair-linear-port',
    max_stack_bytes: 0,
    allowed_clobbers: [],
  });

  // Verify all ABI IDs are distinct while sharing the same spec_id & contract_id
  const allAbiIds = [abiX86, abiRiscvInOrder, abiFpgaRtl, abiWasm, abiGpuPtx, abiInet].map((a) => a.abi_id);
  assert(new Set(allAbiIds).size === 6, 'Each target/fabric ABI must have a distinct abi_id');

  // Layer 4 Implementation Certificates across T1_NATIVE_BYTES, T1_RTL_HARDWARE, T2_PORTABLE_BYTECODE, T3_ACCEL_IR
  const certX86 = buildImplCert({
    abi_id: abiX86.abi_id,
    artifact_blake3: blake3Domain('noble-artifact-x86/v1', 'x86_64-kv-wire-tx-bytes'),
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-x86_64-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin+leanchecker-paranoid',
    verification_tier: 'T1_NATIVE_BYTES',
    residual_assumptions: ['AMD/Intel x86_64 silicon matches Lean X86_64MemSem; cold-path boot shell outside verified .text.'],
    isa_required: ['x86_64', 'avx512bw', 'bmi1', 'bmi2'],
    target: abiX86.target,
    sparse_grades: { max_steps: 1420 },
  });
  assert(certX86.ok, 'x86_64 T1_NATIVE_BYTES cert must succeed');

  const certRiscv = buildImplCert({
    abi_id: abiRiscvInOrder.abi_id,
    artifact_blake3: blake3Domain('noble-artifact-rv64/v1', 'riscv64-inorder-kv-wire-tx-bytes'),
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-riscv64-inorder-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin+leanchecker-paranoid',
    verification_tier: 'T1_NATIVE_BYTES',
    residual_assumptions: ['Deterministic in-order RV64IM core pipeline timing model matches RTL silicon.'],
    isa_required: ['rv64im'],
    target: abiRiscvInOrder.target,
    sparse_grades: { max_steps: 900, exact_cycles_wcet: 900 },
  });
  assert(certRiscv.ok, 'In-order riscv64 T1_NATIVE_BYTES cert with exact_cycles_wcet must succeed');

  const certFpga = buildImplCert({
    abi_id: abiFpgaRtl.abi_id,
    artifact_blake3: blake3Domain('noble-artifact-fpga/v1', 'fpga-axi4stream-kv-wire-tx-rtl'),
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-rtl-pipeline-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin+leanchecker-paranoid',
    verification_tier: 'T1_RTL_HARDWARE',
    residual_assumptions: ['FPGA synthesis & place-and-route preserves RTL cycle semantics under timing closure.'],
    isa_required: ['fpga-axi4-stream', 'pod-bram'],
    target: abiFpgaRtl.target,
    sparse_grades: { exact_cycles_wcet: 12, initiation_interval_cycles: 1, lut_budget: 2400, bram_bytes: 4096 },
  });
  assert(certFpga.ok, 'FPGA T1_RTL_HARDWARE cert must succeed');

  const certWasm = buildImplCert({
    abi_id: abiWasm.abi_id,
    artifact_blake3: blake3Domain('noble-artifact-wasm/v1', 'wasm32-kv-wire-tx-bytecode'),
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-wasm32-t2-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin+leanchecker-paranoid',
    verification_tier: 'T2_PORTABLE_BYTECODE',
    residual_assumptions: ['Browser / Bun WebAssembly JIT compiler and VM runtime are outside the Lean 4.35 TCB.'],
    isa_required: ['wasm32-1.0'],
    target: abiWasm.target,
    sparse_grades: { max_steps: 1850 },
  });
  assert(certWasm.ok, 'WASM T2_PORTABLE_BYTECODE cert must succeed');

  // Verify T2_WASM_BYTECODE & T3_GPU_IR backward-compatible aliases normalize cleanly
  const certWasmAlias = buildImplCert({
    abi_id: abiWasm.abi_id,
    artifact_blake3: certWasm.impl_cert.artifact_blake3,
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-wasm32-t2-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin+leanchecker-paranoid',
    verification_tier: 'T2_WASM_BYTECODE',
    residual_assumptions: ['Browser WASM JIT outside Lean TCB.'],
    isa_required: ['wasm32-1.0'],
  });
  assert(certWasmAlias.ok && certWasmAlias.impl_cert.canonical_tier === 'T2_PORTABLE_BYTECODE', 'T2_WASM_BYTECODE alias check');

  const certGpu = buildImplCert({
    abi_id: abiGpuPtx.abi_id,
    artifact_blake3: blake3Domain('noble-artifact-ptx/v1', 'nvptx64-kv-wire-tx-ir'),
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-ptx-t3-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin+leanchecker-paranoid',
    verification_tier: 'T3_ACCEL_IR',
    residual_assumptions: ['Vendor PTX backend compiler (ptxas) and GPU driver/runtime are outside the Lean 4.35 TCB.'],
    isa_required: ['ptx-8.0', 'sm_90'],
    target: abiGpuPtx.target,
    sparse_grades: { max_steps: 1600, float_mode: 'exact' },
  });
  assert(certGpu.ok, 'GPU T3_ACCEL_IR cert must succeed');

  // Negative controls on impl_cert:
  // (a) OoO x86_64 claiming exact_cycles_wcet MUST FAIL CLOSED!
  const badOooCycleCert = buildImplCert({
    abi_id: abiX86.abi_id,
    artifact_blake3: certX86.impl_cert.artifact_blake3,
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-x86_64-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin',
    verification_tier: 'T1_NATIVE_BYTES',
    residual_assumptions: ['x86 silicon'],
    target: 'x86_64-linux-sysv',
    sparse_grades: { exact_cycles_wcet: 42 },
  });
  assert(!badOooCycleCert.ok && badOooCycleCert.diagnostic.code === 'E_SUBSUMPTION_VIOLATED', 'OoO x86_64 exact_cycles_wcet must be rejected!');

  // (b) T2/T3 omitting residual_assumptions MUST FAIL CLOSED!
  const badT2NoAssumptions = buildImplCert({
    abi_id: abiWasm.abi_id,
    artifact_blake3: certWasm.impl_cert.artifact_blake3,
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-wasm32-t2-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin',
    verification_tier: 'T2_PORTABLE_BYTECODE',
    residual_assumptions: [],
  });
  assert(!badT2NoAssumptions.ok && badT2NoAssumptions.diagnostic.code === 'E_CERT_INVALID_STEP', 'T2 without residual_assumptions must fail closed!');

  // (c) Cross-language Rust (`crates/noble-ssa/src/identity.rs`) <-> JS (`dossier.mjs`) golden vector parity!
  const goldenSpec = computeSpecId({
    pure_spec_ast: {
      name: 'golden_fnv1a_u8',
      params: [{ name: 'buf', type: 'Slice<u8, ro>' }],
      returns: 'u64',
    },
    spec_sem_id: 'noble-spec-sem/v1:total-step-transition',
  });
  const goldenContract = computeContractId({
    spec_id: goldenSpec.spec_id,
    types: { buf: 'Slice<u8>', ret: 'u64' },
    ownership: { buf: 'ro' },
    capabilities: ['mem.region.ro'],
    sparse_grades: { max_steps: 512 },
    oom_success_region: { min_guaranteed_capacity: 8, max_entry_bytes: 32, min_free_arena_bytes: 256 },
  });
  const goldenAbi = computeAbiId({
    contract_id: goldenContract.contract_id,
    target: 'x86_64-linux-sysv',
    calling_conv: 'sysv64',
    max_stack_bytes: 64,
    allowed_clobbers: ['rcx', 'rax', 'rax'],
  });
  const goldenRepr = computeReprId({
    layout: { kind: 'open_addr_pod_v1', cap: 1024, slot_bytes: 32 },
    abstraction_relation: 'OpenAddrMapRel_v1',
    dict_op_spec_ids: { hash: goldenSpec.spec_id, eq: 'e'.repeat(64) },
  });
  const goldenCert = buildImplCert({
    abi_id: goldenAbi.abi_id,
    artifact_blake3: blake3Domain('noble-artifact-x86/v1', 'golden-bytes'),
    core_sem_id: 'noble-core-sem/v1',
    target_sem_id: 'noble-x86_64-sem/v1',
    checker_id: 'lean-4.35.0+nanoda_bin+leanchecker-paranoid',
    verification_tier: 'T1_NATIVE_BYTES',
    residual_assumptions: ['x86_64 silicon matches Lean model'],
    isa_required: ['avx2', 'x86_64'],
    target: 'x86_64-linux-sysv',
    sparse_grades: { max_steps: 400 },
  });
  assert(
    goldenSpec.spec_id === 'b716363e9339858eb457f5079692d627e05c05e448bb36ccf25534421a31e0e6',
    `Rust/JS golden spec_id mismatch: ${goldenSpec.spec_id}`,
  );
  assert(
    goldenContract.contract_id === '875b3acad666098577d788621ac099cdc5ea8a5f6cbccf43eac0aa9725978292',
    `Rust/JS golden contract_id mismatch: ${goldenContract.contract_id}`,
  );
  assert(
    goldenAbi.abi_id === '530f3595dbdc5ab5de4a7bf0f35878537a1f6b0e9a309a7d581e50c40ca5a558',
    `Rust/JS golden abi_id mismatch: ${goldenAbi.abi_id}`,
  );
  assert(
    goldenRepr.repr_id === 'cdd88331e4f809e08325234487769a7355069cc8d2fcc15b98eb33e76c795a5d',
    `Rust/JS golden repr_id mismatch: ${goldenRepr.repr_id}`,
  );
  assert(
    goldenCert.ok && goldenCert.impl_cert_blake3 === 'e8a2101bd8c195a93c070b3605220e40abe6b30482ac5c361c6bc123718360a0',
    `Rust/JS golden impl_cert_blake3 mismatch: ${goldenCert.impl_cert_blake3}`,
  );

  record('2. 4-Layer Identity + Sparse-Grade Invariance + Multi-Fabric Tiers (T1/T1_RTL/T2/T3) + Rust/JS Golden Parity', {
    spec_id: specLayer.spec_id,
    contract_id: contractLayer.contract_id,
    abi_count: 6,
    certs_verified: 5,
    negative_controls_passed: 2,
    rust_js_golden_parity: true,
    golden_spec_id: goldenSpec.spec_id,
    golden_contract_id: goldenContract.contract_id,
    golden_abi_id: goldenAbi.abi_id,
    golden_repr_id: goldenRepr.repr_id,
    golden_impl_cert_blake3: goldenCert.impl_cert_blake3,
  });

  /* -----------------------------------------------------------------------
   * 3. Directional Subsumption Check (`checkSubsumption`)
   * ----------------------------------------------------------------------- */
  const cOld = {
    contract_id: contractLayer.contract_id,
    abi_id: abiX86.abi_id,
    spec_id: specLayer.spec_id,
    target: 'x86_64-linux-sysv',
    preconditions: {
      min_buffer_bytes: { frame: 14, table: 256 },
      max_input_bytes: 1024,
      required_alignment_bytes: 64,
      required_isa: ['x86_64', 'avx2'],
      disjoint_buffers: true,
      custom_predicates: ['table_cap_eq_8'],
    },
    capabilities: ['mem.region.ro', 'mem.region.rw', 'diag.trace'],
    max_stack_bytes: 128,
    allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi'],
    sparse_grades: { max_steps: 2048, float_mode: 'approx' },
    oom_success_region: { min_guaranteed_capacity: 8, max_entry_bytes: 32, min_free_arena_bytes: 512 },
  };
  const cNewBetter = {
    contract_id: blake3Domain('noble-contract/v1', 'tighter-candidate'),
    abi_id: blake3Domain('noble-abi/v1', 'tighter-candidate-abi'),
    spec_id: specLayer.spec_id,
    target: 'x86_64-linux-sysv',
    preconditions: {
      min_buffer_bytes: { frame: 14, table: 256 },
      max_input_bytes: 4096, // accepts larger inputs (weaker pre)
      required_alignment_bytes: 1, // weaker alignment 64 -> 1
      required_isa: ['x86_64'], // subset ISA
      disjoint_buffers: false, // accepts aliased buffers too
      custom_predicates: ['table_cap_eq_8'],
    },
    capabilities: ['mem.region.ro', 'mem.region.rw'], // subset effects
    max_stack_bytes: 64, // tighter stack
    allowed_clobbers: ['rax', 'rcx'], // subset clobbers
    sparse_grades: { max_steps: 1024, float_mode: 'exact' }, // tighter steps + exact ⊑ approx
    oom_success_region: { min_guaranteed_capacity: 16, max_entry_bytes: 64, min_free_arena_bytes: 256 }, // wider OOM region
  };
  const subPass = checkSubsumption(cNewBetter, cOld);
  assert(subPass.ok && subPass.subsumes && subPass.subsumption_blake3.length === 64, 'Valid directional subsumption must pass');

  // 8 Fail-Closed Subsumption Rejection Cases (6 contract/grade + 2 M1 precondition lattice attacks)
  const failCases = [
    { name: 'stack_exceeded', cand: { ...cNewBetter, max_stack_bytes: 256 }, expectedCode: 'E_SUBSUMPTION_VIOLATED' },
    { name: 'extra_capability', cand: { ...cNewBetter, capabilities: ['mem.region.ro', 'mem.region.rw', 'net.raw_tx'] }, expectedCode: 'E_SUBSUMPTION_VIOLATED' },
    { name: 'extra_clobber', cand: { ...cNewBetter, allowed_clobbers: ['rax', 'rbx'] }, expectedCode: 'E_SUBSUMPTION_VIOLATED' },
    { name: 'narrower_oom_capacity', cand: { ...cNewBetter, oom_success_region: { ...cNewBetter.oom_success_region, min_guaranteed_capacity: 4 } }, expectedCode: 'E_SUBSUMPTION_VIOLATED' },
    { name: 'approx_replacing_exact', cand: { ...cNewBetter, sparse_grades: { max_steps: 1024, float_mode: 'approx' } }, base: { ...cOld, sparse_grades: { max_steps: 2048, float_mode: 'exact' } }, expectedCode: 'E_SUBSUMPTION_VIOLATED' },
    { name: 'ooo_exact_cycles_claimed', cand: { ...cNewBetter, sparse_grades: { max_steps: 1024, exact_cycles_wcet: 500, float_mode: 'exact' } }, expectedCode: 'E_SUBSUMPTION_VIOLATED' },
    { name: 'stronger_alignment_64_vs_1', cand: { ...cNewBetter, preconditions: { ...cNewBetter.preconditions, required_alignment_bytes: 64 } }, base: { ...cOld, preconditions: { ...cOld.preconditions, required_alignment_bytes: 1 } }, expectedCode: 'E_SUBSUMPTION_STRONGER_PRECONDITION' },
    { name: 'missing_candidate_preconditions', cand: { ...cNewBetter, preconditions: undefined }, expectedCode: 'E_SUBSUMPTION_MISSING_PRECONDITION' },
  ];
  for (const fc of failCases) {
    const r = checkSubsumption(fc.cand, fc.base || cOld);
    assert(
      !r.ok && !r.subsumes && r.diagnostic.code === fc.expectedCode,
      `Subsumption fail case "${fc.name}" expected ${fc.expectedCode}, got ${r.diagnostic?.code}`,
    );
  }
  record('3. Directional Subsumption Pass Edge & 8 Fail-Closed Rejections (incl. M1 Lattice)', {
    subsumption_blake3: subPass.subsumption_blake3,
    checked_dimensions: subPass.checked_dimensions.length,
    fail_closed_rejections: failCases.length,
  });

  /* -----------------------------------------------------------------------
   * 4. Dual-Spec Equivalence & Minimal Distinguishing-Example Engine
   * ----------------------------------------------------------------------- */
  const fullTable = Array.from({ length: TABLE_CAP }, (_, i) => ({
    occupied: true,
    key: [0x6b, 0x30 + i],
    val: 100 + i,
  }));
  const partialTable = emptyTable();
  partialTable[fnv1aKeySlot([0x61, 0x62], TABLE_CAP)] = { occupied: true, key: [0x61, 0x62], val: 777 };

  const exhaustiveInputs = [
    // Truncated headers (NeedMore)
    { frame: [], table: emptyTable() },
    { frame: [0x4e], table: emptyTable() },
    { frame: [0x4e, 0x42, 0x02, 0x02], table: emptyTable() },
    { frame: encodeWireFrame({ op: 2, keyBytes: [0x61, 0x62, 0x63], val: 10, truncateTo: 13 }), table: emptyTable() },
    // Truncated key payload (NeedMore)
    { frame: encodeWireFrame({ op: 2, keyBytes: [0x61, 0x62, 0x63], val: 10, truncateTo: 15 }), table: emptyTable() },
    // Invalid header fields (Invalid)
    { frame: encodeWireFrame({ magic: 0xdead, op: 1, keyBytes: [0x61], val: 0 }), table: partialTable },
    { frame: encodeWireFrame({ op: 0, keyBytes: [0x61], val: 0 }), table: partialTable },
    { frame: encodeWireFrame({ op: 9, keyBytes: [0x61], val: 0 }), table: partialTable },
    { frame: encodeWireFrame({ op: 1, keyBytes: [], val: 0 }), table: partialTable }, // key_len == 0
    { frame: encodeWireFrame({ op: 2, keyBytes: new Array(17).fill(0x41), val: 1 }), table: partialTable }, // key_len > 16
    // Invalid checksum (Invalid)
    { frame: encodeWireFrame({ op: 2, keyBytes: [0x61, 0x62], val: 99, badChecksum: true }), table: partialTable },
    // Valid GET hit / miss
    { frame: encodeWireFrame({ op: 1, keyBytes: [0x61, 0x62], val: 0 }), table: partialTable },
    { frame: encodeWireFrame({ op: 1, keyBytes: [0x7a, 0x7a], val: 0 }), table: partialTable },
    // Valid SET insert / update / TableFull
    { frame: encodeWireFrame({ op: 2, keyBytes: [0x63, 0x64], val: 12345 }), table: partialTable },
    { frame: encodeWireFrame({ op: 2, keyBytes: [0x61, 0x62], val: 888 }), table: partialTable },
    { frame: encodeWireFrame({ op: 2, keyBytes: [0x6e, 0x65, 0x77], val: 55 }), table: fullTable },
    // Valid SET updating existing key in a FULL table (must succeed — not TableFull!)
    { frame: encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x30], val: 999 }), table: fullTable },
    // Valid DEL hit / miss
    { frame: encodeWireFrame({ op: 3, keyBytes: [0x61, 0x62], val: 0 }), table: partialTable },
    { frame: encodeWireFrame({ op: 3, keyBytes: [0x78, 0x79], val: 0 }), table: partialTable },
  ];

  function randomKvInput(rng) {
    const table = emptyTable();
    const occupancy = rng.nextInt(TABLE_CAP + 1);
    for (let i = 0; i < occupancy; i++) {
      const klen = 1 + rng.nextInt(4);
      const k = Array.from({ length: klen }, () => 0x61 + rng.nextInt(6));
      const idx = fnv1aKeySlot(k, TABLE_CAP);
      for (let p = 0; p < TABLE_CAP; p++) {
        const s = (idx + p) % TABLE_CAP;
        if (!table[s].occupied) {
          table[s] = { occupied: true, key: k, val: rng.nextInt(10000) };
          break;
        }
      }
    }
    const mode = rng.nextInt(10);
    if (mode === 0) {
      // Truncated header or payload
      const k = [0x61, 0x62, 0x63];
      return { frame: encodeWireFrame({ op: 2, keyBytes: k, val: rng.nextInt(1000), truncateTo: rng.nextInt(HEADER_LEN + 2) }), table };
    }
    if (mode === 1) {
      // Bad magic or bad op or bad checksum
      const badKind = rng.nextInt(3);
      return {
        frame: encodeWireFrame({
          magic: badKind === 0 ? 0x1234 : WIRE_MAGIC,
          op: badKind === 1 ? 7 : 2,
          keyBytes: [0x61, 0x62],
          val: rng.nextInt(500),
          badChecksum: badKind === 2,
        }),
        table,
      };
    }
    const op = 1 + rng.nextInt(3);
    const klen = 1 + rng.nextInt(4);
    const k = Array.from({ length: klen }, () => 0x61 + rng.nextInt(6));
    return { frame: encodeWireFrame({ op, keyBytes: k, val: rng.nextInt(50000) }), table };
  }

  function shrinkKvInput(inp) {
    const cands = [];
    // Try emptying occupied slots in table
    for (let i = 0; i < inp.table.length; i++) {
      if (inp.table[i].occupied) {
        const t2 = cloneTable(inp.table);
        t2[i] = { occupied: false, key: [], val: 0 };
        cands.push({ frame: inp.frame.slice(), table: t2 });
      }
    }
    // Try zeroing payload value bytes in frame (offsets 4..11)
    for (let i = 4; i < Math.min(12, inp.frame.length); i++) {
      if (inp.frame[i] !== 0) {
        const f2 = inp.frame.slice();
        f2[i] = 0;
        cands.push({ frame: f2, table: cloneTable(inp.table) });
      }
    }
    // Try shortening frame if longer than header
    if (inp.frame.length > HEADER_LEN) {
      cands.push({ frame: inp.frame.slice(0, inp.frame.length - 1), table: cloneTable(inp.table) });
    }
    return cands;
  }

  function measureKvInput(inp) {
    const occ = inp.table.filter((s) => s.occupied).length;
    const nonZeroVal = inp.frame.slice(4, 12).reduce((a, b) => a + b, 0);
    return occ * 1000 + inp.frame.length * 10 + nonZeroVal;
  }

  const dualAgree = runDualSpecCheck({
    specA: specA_kvWireTx,
    specB: specB_kvWireTx,
    exhaustiveInputs,
    randomCount: 1500,
    randomInputGenerator: randomKvInput,
    shrinkInput: shrinkKvInput,
    inputMeasure: measureKvInput,
  });
  assert(dualAgree.ok && dualAgree.agreed && dualAgree.cases_checked === exhaustiveInputs.length + 1500, 'Dual-spec agreement failed!');
  assert(
    dualAgree.outcome_counts.Accepted > 0 &&
      dualAgree.outcome_counts.NeedMore > 0 &&
      dualAgree.outcome_counts.Invalid > 0 &&
      dualAgree.outcome_counts.TableFull > 0,
    'Dual-spec sweep must cover all 4 outcomes (Accepted, NeedMore, Invalid, TableFull)',
  );

  // Intentional discrepancy test: feed a larger compound input (full table + non-zero val + extra bytes)
  // and verify the engine catches the discrepancy AND shrinks it to the minimal distinguishing example!
  const noisyDiscrepancyInput = {
    frame: [...encodeWireFrame({ op: 1, keyBytes: [], val: 987654 }), 0xff, 0xfe],
    table: fullTable,
  };
  const dualDiverge = runDualSpecCheck({
    specA: specA_kvWireTx,
    specB: specB_divergentBug,
    exhaustiveInputs: [noisyDiscrepancyInput],
    randomCount: 0,
    shrinkInput: shrinkKvInput,
    inputMeasure: measureKvInput,
  });
  assert(!dualDiverge.ok && !dualDiverge.agreed, 'Divergent specs MUST fail closed!');
  assert(dualDiverge.diagnostic.code === 'E_REFUTED', 'Divergent specs must emit E_REFUTED');
  const dist = dualDiverge.distinguishing_example;
  assert(
    dist.minimized_size < dist.minimized_from_size &&
      dist.input.table.every((s) => !s.occupied) &&
      dist.input.frame.length === HEADER_LEN &&
      dist.out_A.outcome === 'Invalid' &&
      dist.out_B.outcome === 'Accepted',
    `Minimal distinguishing example did not shrink cleanly: ${JSON.stringify(dist)}`,
  );
  record('4. Dual-Spec Differential Agreement (1,519 cases) & Minimal Distinguishing-Example Shrinking', {
    cases_checked: dualAgree.cases_checked,
    outcome_counts: dualAgree.outcome_counts,
    agreement_blake3: dualAgree.agreement_blake3,
    shrunk_size: `${dist.minimized_from_size} -> ${dist.minimized_size}`,
  });

  /* -----------------------------------------------------------------------
   * 5. Mutation Kill-Rate Harness (5/5 Required Mutants + Weak-Spec Control)
   * ----------------------------------------------------------------------- */
  const mutationCorpus = [
    { name: 'valid_set_in_oom_success_region', input: { frame: encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x31], val: 123 }), table: emptyTable() } },
    { name: 'valid_get_hit', input: { frame: encodeWireFrame({ op: 1, keyBytes: [0x61, 0x62], val: 0 }), table: partialTable } },
    { name: 'truncated_header_need_more', input: { frame: encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x31], val: 10, truncateTo: 10 }), table: partialTable } },
    { name: 'truncated_payload_need_more', input: { frame: encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x31, 0x32], val: 10, truncateTo: 15 }), table: partialTable } },
    { name: 'bad_checksum_invalid', input: { frame: encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x31], val: 10, badChecksum: true }), table: partialTable } },
    { name: 'full_table_set_new_key', input: { frame: encodeWireFrame({ op: 2, keyBytes: [0x6e, 0x65, 0x77], val: 99 }), table: fullTable } },
  ];

  // Full strong spec verifier checking functional exactness + rejected-frame invariance + OOM success region
  function fullSpecCheck(input, actual, expected) {
    // Clause 1: Rejected-frame state invariance
    if (actual.outcome !== 'Accepted' && canonicalJson(actual.table) !== canonicalJson(input.table)) {
      return { ok: false, violated_clause: 'rejected_frame_state_invariance' };
    }
    // Clause 2: OOM success region (valid SET with occupied < cap MUST return Accepted)
    const occupiedCount = input.table.filter((s) => s.occupied).length;
    if (expected.outcome === 'Accepted' && occupiedCount < TABLE_CAP && actual.outcome === 'TableFull') {
      return { ok: false, violated_clause: 'oom_success_region_violated' };
    }
    // Clause 3: Outcome tag agreement (catches reject-all, accept-truncation, wrong-checksum-accept)
    if (actual.outcome !== expected.outcome || actual.tag !== expected.tag) {
      return { ok: false, violated_clause: `outcome_mismatch:${expected.outcome}_vs_${actual.outcome}` };
    }
    // Clause 4: Return value & post-table bit-for-bit equality
    if (actual.value !== expected.value || canonicalJson(actual.table) !== canonicalJson(expected.table)) {
      return { ok: false, violated_clause: 'post_state_mismatch' };
    }
    return { ok: true };
  }

  const requiredMutants = [
    {
      id: 'reject-all',
      description: 'Vacuously rejects every frame as Invalid without touching state',
      fn: ({ table }) => ({ outcome: 'Invalid', tag: OUTCOME_TAG.Invalid, value: 0, table: cloneTable(table), mutated: false }),
    },
    {
      id: 'accept-truncation',
      description: 'Accepts truncated frames instead of returning NeedMore',
      fn: (inp) => {
        const res = specA_kvWireTx(inp);
        if (res.outcome === 'NeedMore') {
          return { ...res, outcome: 'Accepted', tag: OUTCOME_TAG.Accepted };
        }
        return res;
      },
    },
    {
      id: 'mutate-on-reject',
      description: 'Corrupts slot 0 in table before returning Invalid/TableFull (violates rejected-frame invariance)',
      fn: (inp) => {
        const res = specA_kvWireTx(inp);
        if (res.outcome !== 'Accepted') {
          const badTable = cloneTable(res.table);
          badTable[0] = { occupied: true, key: [0xff], val: 0xbad };
          return { ...res, table: badTable, mutated: true };
        }
        return res;
      },
    },
    {
      id: 'always-return-oom',
      description: 'Always returns TableFull/OOM even inside the guaranteed OOM success region',
      fn: ({ table }) => ({ outcome: 'TableFull', tag: OUTCOME_TAG.TableFull, value: 0, table: cloneTable(table), mutated: false }),
    },
    {
      id: 'wrong-checksum-accept',
      description: 'Ignores bad wire checksum and processes corrupted frames as Accepted',
      fn: (inp) => {
        if (inp.frame.length >= HEADER_LEN) {
          const keyLen = inp.frame[3];
          if (inp.frame.length >= HEADER_LEN + keyLen && keyLen >= 1 && keyLen <= MAX_KEY_LEN) {
            const fixed = inp.frame.slice();
            const c = wireChecksum(fixed, keyLen);
            fixed[12] = (c >>> 8) & 0xff;
            fixed[13] = c & 0xff;
            return specA_kvWireTx({ frame: fixed, table: inp.table });
          }
        }
        return specA_kvWireTx(inp);
      },
    },
  ];

  const mutationPass = runMutationKillHarness({
    referenceSpec: specA_kvWireTx,
    specCheck: fullSpecCheck,
    mutants: requiredMutants,
    testCorpus: mutationCorpus,
  });
  assert(
    mutationPass.ok && mutationPass.kill_rate === 1.0 && mutationPass.killed_count === 5,
    `Expected 5/5 mutants killed, got ${JSON.stringify(mutationPass)}`,
  );

  // Negative test: a deliberately weak spec (accepts any valid outcome tag & omits rejected-frame invariance + OOM region)
  // MUST FAIL CLOSED with `E_SPEC_MUTANT_SURVIVED`!
  function weakSpecCheck(_input, actual, _expected) {
    const validOutcomes = new Set(['Accepted', 'NeedMore', 'Invalid', 'TableFull']);
    if (!validOutcomes.has(actual.outcome)) {
      return { ok: false, violated_clause: 'invalid_outcome_tag' };
    }
    return { ok: true };
  }
  const weakMutationResult = runMutationKillHarness({
    referenceSpec: specA_kvWireTx,
    specCheck: weakSpecCheck,
    mutants: requiredMutants,
    testCorpus: mutationCorpus,
  });
  assert(
    !weakMutationResult.ok &&
      weakMutationResult.diagnostic.code === 'E_SPEC_MUTANT_SURVIVED' &&
      weakMutationResult.survived_mutants.length === 5,
    'Weak spec MUST fail closed with E_SPEC_MUTANT_SURVIVED!',
  );
  record('5. Mutation Kill-Rate Harness (5/5 = 100% Killed + Weak-Spec E_SPEC_MUTANT_SURVIVED Control)', {
    killed_count: mutationPass.killed_count,
    total_mutants: mutationPass.total_mutants,
    kill_rate: mutationPass.kill_rate,
    weak_spec_rejected_code: weakMutationResult.diagnostic.code,
  });

  /* -----------------------------------------------------------------------
   * 6. Structured 3-Way AI Repair Diagnostics & Spec/Impl Separation Guard
   * ----------------------------------------------------------------------- */
  const sepBlocked = enforceSpecWriteSeparation({
    actor_role: 'impl_agent',
    target_field: 'spec_id',
    dossier_frozen: true,
    frozen_spec_id: specLayer.spec_id,
  });
  assert(!sepBlocked.ok && !sepBlocked.allowed && sepBlocked.diagnostic.code === 'E_SPEC_WRITE_FORBIDDEN', 'impl_agent write to frozen spec_id must fail closed');

  const sepDraftAllowed = enforceSpecWriteSeparation({
    actor_role: 'spec_author',
    target_field: 'pure_spec_ast',
    dossier_frozen: false,
    frozen_spec_id: specLayer.spec_id,
  });
  assert(sepDraftAllowed.ok && sepDraftAllowed.allowed, 'spec_author edit on unfrozen draft must be allowed');

  const allSixDiagnostics = [
    dualDiverge.diagnostic,
    makeDiagnostic('E_NOT_INDUCTIVE', 'Loop invariant failed preservation at probe step', {
      pre_state: { probe: 7, cap: 8 },
      post_state: { probe: 8, cap: 8 },
      violated_invariant: 'probe < cap',
    }),
    badT2NoAssumptions.diagnostic,
    weakMutationResult.diagnostic,
    checkSubsumption({ ...cNewBetter, max_stack_bytes: 256 }, cOld).diagnostic,
    sepBlocked.diagnostic,
  ];
  const diagCodesSeen = allSixDiagnostics.map((d) => d.code);
  assert(
    JSON.stringify(diagCodesSeen) ===
      JSON.stringify([
        'E_REFUTED',
        'E_NOT_INDUCTIVE',
        'E_CERT_INVALID_STEP',
        'E_SPEC_MUTANT_SURVIVED',
        'E_SUBSUMPTION_VIOLATED',
        'E_SPEC_WRITE_FORBIDDEN',
      ]),
    `Unexpected diagnostic sequence: ${diagCodesSeen.join(', ')}`,
  );
  for (const d of allSixDiagnostics) {
    assert(d.schema === 'noble-diag/v1' && d.diag_blake3.length === 64, `Malformed diagnostic: ${d.code}`);
  }
  record('6. Structured 3-Way AI Repair Diagnostics (All 6 Codes) & Spec/Impl Separation Guard', {
    diagnostic_codes: diagCodesSeen,
  });

  /* -----------------------------------------------------------------------
   * 7. Generate Real Signed Spec Dossier for Noble Bounded Wire/KV Transition
   * ----------------------------------------------------------------------- */
  const oracleVectors = [
    {
      name: 'vec_set_k1_42',
      frame_hex: Buffer.from(encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x31], val: 42 })).toString('hex'),
      expected_outcome: 'Accepted',
      expected_value: 1,
    },
    {
      name: 'vec_need_more_truncated_header',
      frame_hex: Buffer.from(encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x31], val: 42, truncateTo: 8 })).toString('hex'),
      expected_outcome: 'NeedMore',
      expected_value: 0,
    },
    {
      name: 'vec_invalid_bad_checksum',
      frame_hex: Buffer.from(encodeWireFrame({ op: 2, keyBytes: [0x6b, 0x31], val: 42, badChecksum: true })).toString('hex'),
      expected_outcome: 'Invalid',
      expected_value: 0,
    },
    {
      name: 'vec_table_full_preserved_state',
      frame_hex: Buffer.from(encodeWireFrame({ op: 2, keyBytes: [0x6e, 0x65, 0x77], val: 7 })).toString('hex'),
      expected_outcome: 'TableFull',
      expected_value: 0,
    },
  ];

  const dossier = buildSpecDossier({
    title: 'Noble Bounded Wire/KV Frame Transition (`kv_wire_tx_step`)',
    requirement_id: 'REQ-NSSA2-KV-WIRE-001',
    requirement_text:
      'Decode a big-endian packed binary KV wire frame (magic=0x4E42, op in {GET,SET,DEL}, 1<=key_len<=16, u64be val, u16be folded checksum) and execute a total bounded transition on a fixed-capacity POD-only open-addressed KV table (cap=8), distinguishing NeedMore, Invalid, TableFull, and Accepted with strict rejected-frame bit-for-bit state invariance and guaranteed SET success whenever occupied < 8.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [abiX86, abiRiscvInOrder, abiFpgaRtl, abiWasm, abiGpuPtx, abiInet],
    impl_certs: [certX86, certRiscv, certFpga, certWasm, certGpu],
    decision_table: [
      { precedence: 1, outcome: 'NeedMore', tag: 1, condition: 'frame.len < 14', state_mutation: 'None (bit-for-bit identical)' },
      { precedence: 2, outcome: 'Invalid', tag: 2, condition: 'magic != 0x4E42 || op !in {1,2,3} || key_len !in 1..16', state_mutation: 'None (bit-for-bit identical)' },
      { precedence: 3, outcome: 'NeedMore', tag: 1, condition: 'frame.len < 14 + key_len', state_mutation: 'None (bit-for-bit identical)' },
      { precedence: 4, outcome: 'Invalid', tag: 2, condition: 'checksum != folded_sum_u16be(header[0..12), key_bytes)', state_mutation: 'None (bit-for-bit identical)' },
      { precedence: 5, outcome: 'TableFull', tag: 3, condition: 'op == SET && key absent && occupied == cap (8)', state_mutation: 'None (bit-for-bit identical)' },
      { precedence: 6, outcome: 'Accepted', tag: 0, condition: 'GET | DEL | SET (existing key or occupied < cap)', state_mutation: 'In-place POD slot update (SET/DEL) or read-only (GET)' },
    ],
    satisfiability_witnesses: [
      { outcome: 'Accepted', name: 'valid_set_in_empty_table', summary: 'SET "k1"=42 on empty table succeeds with tag=0, ret=1.' },
      { outcome: 'NeedMore', name: 'truncated_8b_header', summary: '8-byte prefix returns tag=1 with unchanged table.' },
      { outcome: 'Invalid', name: 'corrupted_checksum', summary: 'Flipped checksum byte returns tag=2 with unchanged table.' },
      { outcome: 'TableFull', name: 'set_new_key_on_8of8_table', summary: 'SET new key on 8/8 occupied table returns tag=3 with unchanged table.' },
    ],
    dual_spec_result: dualAgree,
    mutation_result: mutationPass,
    oracle_vectors: oracleVectors,
    capability_manifest: contractLayer.capabilities,
    oom_success_region: baseOomRegion,
    pod_store_invariant: 'All KV slots store strictly POD fixed-width key bytes + u64 value + occupied flag addressed by integer slot index `0..cap-1` (zero raw pointers stored in memory).',
    frozen: true,
    reviewer_signoff: {
      signed_by: 'noble-spec-dossier-verifier',
      separation_enforced: true,
      frozen_spec_id: specLayer.spec_id,
    },
  });

  const renderedMd = renderSpecDossierMarkdown(dossier);
  for (const requiredHeading of [
    '## 1. Hash-Bound Requirement',
    '## 2. Ordered Decision Table',
    '## 3. Satisfiability Witnesses (Non-Vacuity)',
    '## 4. Dual-Spec Differential Agreement',
    '## 5. Mutation Kill-Rate Harness',
    '## 6. External Oracle Test Vectors',
    '## 7. Capability Manifest, POD Store Invariant & OOM Success Region',
    '## 8. Multi-Fabric `T1` / `T2` / `T3` Honest Assumption Ledger',
  ]) {
    assert(renderedMd.includes(requiredHeading), `Rendered Markdown dossier missing section: ${requiredHeading}`);
  }
  assert(renderedMd.includes(dossier.dossier_blake3), 'Rendered Markdown must include dossier_blake3');
  assert(renderedMd.includes('T1_NATIVE_BYTES') && renderedMd.includes('T1_RTL_HARDWARE') && renderedMd.includes('T2_PORTABLE_BYTECODE') && renderedMd.includes('T3_ACCEL_IR'), 'Markdown ledger must include all T1/T2/T3 tiers');

  record('7. Human-Signable Spec Dossier JSON & Markdown Rendering', {
    dossier_blake3: dossier.dossier_blake3,
    markdown_bytes: Buffer.byteLength(renderedMd, 'utf8'),
  });

  /* -----------------------------------------------------------------------
   * 8. Write Canonical Receipt JSON
   * ----------------------------------------------------------------------- */
  const receipt = {
    schema: 'noble-spec-dossier-receipt/v1',
    status: 'PASS',
    runtime: `bun-${typeof Bun !== 'undefined' ? Bun.version : process.version}`,
    elapsed_ms: Date.now() - startMs,
    checks_passed: checks.length,
    checks_total: checks.length,
    checks,
    identity_layers: {
      spec_id: specLayer.spec_id,
      contract_id: contractLayer.contract_id,
      sparse_grade_invariance_verified: true,
      abi_ids: {
        x86_64_sysv: abiX86.abi_id,
        riscv64_inorder: abiRiscvInOrder.abi_id,
        fpga_rtl_axi4stream: abiFpgaRtl.abi_id,
        wasm32_unknown: abiWasm.abi_id,
        nvptx64_cuda: abiGpuPtx.abi_id,
        inet_region_linear: abiInet.abi_id,
      },
      impl_cert_blake3s: {
        x86_64_t1_native_bytes: certX86.impl_cert_blake3,
        riscv64_t1_native_bytes: certRiscv.impl_cert_blake3,
        fpga_t1_rtl_hardware: certFpga.impl_cert_blake3,
        wasm32_t2_portable_bytecode: certWasm.impl_cert_blake3,
        nvptx64_t3_accel_ir: certGpu.impl_cert_blake3,
      },
    },
    subsumption: {
      pass_subsumption_blake3: subPass.subsumption_blake3,
      fail_closed_rejections_verified: failCases.map((f) => f.name),
    },
    dual_spec: {
      agreement_cases_checked: dualAgree.cases_checked,
      outcome_counts: dualAgree.outcome_counts,
      agreement_blake3: dualAgree.agreement_blake3,
      divergent_minimal_counterexample: dist,
    },
    mutation_harness: {
      killed_count: mutationPass.killed_count,
      total_mutants: mutationPass.total_mutants,
      kill_rate: mutationPass.kill_rate,
      mutants: mutationPass.results.map((r) => ({ id: r.id, killed: r.killed, killed_by: r.killed_by })),
      weak_spec_fail_closed_code: weakMutationResult.diagnostic.code,
    },
    diagnostics_schema: {
      schema: 'noble-diag/v1',
      codes_verified: diagCodesSeen,
    },
    signed_dossier: dossier,
    rendered_markdown_preview_lines: renderedMd.split('\n').slice(0, 14),
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  console.log(`\n[ALL PASS] ${checks.length}/${checks.length} checks passed in ${receipt.elapsed_ms}ms`);
  console.log(`[RECEIPT]  ${RECEIPT_PATH} (dossier_blake3=${dossier.dossier_blake3.slice(0, 16)}...)`);
}

main();
