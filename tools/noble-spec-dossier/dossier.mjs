#!/usr/bin/env bun
/**
 * Noble 4-Layer Content-Addressed Identity & Dual-Spec Dossier Engine
 *
 * Pure zero-dependency ESM module (Bun 1.3.10 / standard ES2022, offline-capable).
 *
 * Implements:
 *  1. Standard pure-JS BLAKE3 + Noble domain-separated hashing:
 *       blake3Domain(domain, payload) = BLAKE3(utf8(domain) || 0x00 || payload)
 *     matching `crates/noble-ssa/src/ir.rs:blake3_domain`.
 *  2. 4-Layer Content-Addressed Identity (ISA-agnostic & fabric-agnostic):
 *       - spec_id     = BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})
 *       - contract_id = BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})
 *       - abi_id      = BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})
 *       - impl_cert   = { abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }
 *     Pluggable fabric verification tiers:
 *       - T1_NATIVE_BYTES      (OoO CPUs: step-count only; in-order CPUs/DSPs: exact cycle-WCET allowed)
 *       - T1_RTL_HARDWARE      (FPGA / hardware pipelines: exact cycle latency, II, LUT/BRAM, POD streaming buffers)
 *       - T2_PORTABLE_BYTECODE (wasm32; alias T2_WASM_BYTECODE accepted; JIT/runtime explicitly outside Lean TCB)
 *       - T3_ACCEL_IR          (GPU/TPU/systolic PTX/SPIR-V; alias T3_GPU_IR accepted; vendor compiler/driver outside Lean TCB)
 *  3. Directional Subsumption (`checkSubsumption(c_new, c_old)`) emitting `subsumption_blake3`.
 *  4. Dual-Spec Equivalence & Minimal Distinguishing-Example Engine (`runDualSpecCheck`).
 *  5. Fail-Closed Mutation Kill-Rate Harness (`runMutationKillHarness` — requires 100% kill rate).
 *  6. Spec/Impl Separation of Duties Guard (`enforceSpecWriteSeparation` -> `E_SPEC_WRITE_FORBIDDEN`).
 *  7. Structured 3-Way AI Repair Diagnostics Schema (`noble-diag/v1`).
 *  8. Human-Signable Spec Dossier Builder & Markdown Renderer (`buildSpecDossier`, `renderSpecDossierMarkdown`).
 */

const TEXT_ENCODER = new TextEncoder();

/* =========================================================================
 * 1. Pure-JS Standard BLAKE3 (RFC / official spec compliant, zero deps)
 * ========================================================================= */

const B3_IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);
const B3_MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_START = 1;
const B3_CHUNK_END = 2;
const B3_PARENT = 4;
const B3_ROOT = 8;

function rotr32(x, n) {
  return ((x >>> n) | (x << (32 - n))) >>> 0;
}

function b3G(s, a, b, c, d, mx, my) {
  s[a] = (s[a] + s[b] + mx) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b] + my) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 7);
}

function b3Compress(cv, blockWords, counter, blockLen, flags) {
  const s = new Uint32Array(16);
  for (let i = 0; i < 8; i++) s[i] = cv[i];
  s[8] = B3_IV[0];
  s[9] = B3_IV[1];
  s[10] = B3_IV[2];
  s[11] = B3_IV[3];
  s[12] = counter >>> 0;
  s[13] = Math.floor(counter / 0x100000000) >>> 0;
  s[14] = blockLen >>> 0;
  s[15] = flags >>> 0;

  let m = new Uint32Array(blockWords);
  for (let r = 0; r < 7; r++) {
    b3G(s, 0, 4, 8, 12, m[0], m[1]);
    b3G(s, 1, 5, 9, 13, m[2], m[3]);
    b3G(s, 2, 6, 10, 14, m[4], m[5]);
    b3G(s, 3, 7, 11, 15, m[6], m[7]);
    b3G(s, 0, 5, 10, 15, m[8], m[9]);
    b3G(s, 1, 6, 11, 12, m[10], m[11]);
    b3G(s, 2, 7, 8, 13, m[12], m[13]);
    b3G(s, 3, 4, 9, 14, m[14], m[15]);
    if (r < 6) {
      const next = new Uint32Array(16);
      for (let i = 0; i < 16; i++) next[i] = m[B3_MSG_PERM[i]];
      m = next;
    }
  }
  const out = new Uint32Array(16);
  for (let i = 0; i < 8; i++) {
    out[i] = (s[i] ^ s[i + 8]) >>> 0;
    out[i + 8] = (s[i + 8] ^ cv[i]) >>> 0;
  }
  return out;
}

function b3ChunkCv(chunk, chunkCounter, isRoot) {
  let cv = new Uint32Array(B3_IV);
  if (chunk.length === 0) {
    const words = new Uint32Array(16);
    const flags = B3_CHUNK_START | B3_CHUNK_END | (isRoot ? B3_ROOT : 0);
    return b3Compress(cv, words, chunkCounter, 0, flags).subarray(0, 8);
  }
  let off = 0;
  while (off < chunk.length) {
    const blen = Math.min(64, chunk.length - off);
    const blk = new Uint8Array(64);
    blk.set(chunk.subarray(off, off + blen), 0);
    const dv = new DataView(blk.buffer);
    const words = new Uint32Array(16);
    for (let i = 0; i < 16; i++) words[i] = dv.getUint32(i * 4, true);
    let flags = 0;
    if (off === 0) flags |= B3_CHUNK_START;
    if (off + blen === chunk.length) {
      flags |= B3_CHUNK_END;
      if (isRoot) flags |= B3_ROOT;
    }
    cv = new Uint32Array(b3Compress(cv, words, chunkCounter, blen, flags).subarray(0, 8));
    off += blen;
  }
  return cv;
}

export function blake3Bytes(data) {
  const bytes =
    data instanceof Uint8Array
      ? data
      : typeof data === 'string'
        ? TEXT_ENCODER.encode(data)
        : new Uint8Array(data);
  const out = new Uint8Array(32);
  const outDv = new DataView(out.buffer);
  if (bytes.length <= 1024) {
    const cv = b3ChunkCv(bytes, 0, true);
    for (let i = 0; i < 8; i++) outDv.setUint32(i * 4, cv[i], true);
    return out;
  }
  const stack = [];
  let pos = 0;
  let chunkIdx = 0;
  while (pos < bytes.length) {
    const clen = Math.min(1024, bytes.length - pos);
    let cv = b3ChunkCv(bytes.subarray(pos, pos + clen), chunkIdx, false);
    pos += clen;
    chunkIdx++;
    let total = chunkIdx;
    if (pos < bytes.length) {
      while ((total & 1) === 0) {
        const left = stack.pop();
        const pw = new Uint32Array(16);
        pw.set(left, 0);
        pw.set(cv, 8);
        cv = new Uint32Array(b3Compress(B3_IV, pw, 0, 64, B3_PARENT).subarray(0, 8));
        total >>>= 1;
      }
      stack.push(cv);
    } else {
      while (stack.length > 1) {
        const left = stack.pop();
        const pw = new Uint32Array(16);
        pw.set(left, 0);
        pw.set(cv, 8);
        cv = new Uint32Array(b3Compress(B3_IV, pw, 0, 64, B3_PARENT).subarray(0, 8));
      }
      const rootW = new Uint32Array(16);
      rootW.set(stack[0], 0);
      rootW.set(cv, 8);
      const out16 = b3Compress(B3_IV, rootW, 0, 64, B3_PARENT | B3_ROOT);
      for (let i = 0; i < 8; i++) outDv.setUint32(i * 4, out16[i], true);
      return out;
    }
  }
  return out;
}

export function bytesToHex(bytes) {
  let s = '';
  for (let i = 0; i < bytes.length; i++) {
    s += bytes[i].toString(16).padStart(2, '0');
  }
  return s;
}

export function blake3Hex(data) {
  return bytesToHex(blake3Bytes(data));
}

/**
 * Domain-separated BLAKE3 matching `crates/noble-ssa/src/ir.rs:blake3_domain`:
 *   BLAKE3(utf8(domain) || 0x00 || payload_bytes)
 */
export function blake3Domain(domain, data) {
  if (typeof domain !== 'string' || domain.length === 0) {
    throw new Error('blake3Domain requires a non-empty domain string');
  }
  const domBytes = TEXT_ENCODER.encode(domain);
  const payloadBytes =
    data instanceof Uint8Array
      ? data
      : typeof data === 'string'
        ? TEXT_ENCODER.encode(data)
        : new Uint8Array(data);
  const combined = new Uint8Array(domBytes.length + 1 + payloadBytes.length);
  combined.set(domBytes, 0);
  combined[domBytes.length] = 0;
  combined.set(payloadBytes, domBytes.length + 1);
  return bytesToHex(blake3Bytes(combined));
}

/* =========================================================================
 * 2. Deterministic Canonical Encoding
 * ========================================================================= */

export function canonicalizeValue(value) {
  if (value === null) return null;
  if (value === undefined) return undefined;
  const t = typeof value;
  if (t === 'boolean' || t === 'string') return value;
  if (t === 'number') {
    if (!Number.isFinite(value)) {
      throw new Error(`Non-finite number cannot be canonically serialized: ${value}`);
    }
    return Object.is(value, -0) ? 0 : value;
  }
  if (t === 'bigint') {
    return `${value.toString()}n`;
  }
  if (value instanceof Uint8Array) {
    return { __bytes_hex__: bytesToHex(value) };
  }
  if (Array.isArray(value)) {
    return value.map((item) => {
      const c = canonicalizeValue(item);
      return c === undefined ? null : c;
    });
  }
  if (t === 'object') {
    const keys = Object.keys(value).sort();
    const out = {};
    for (const k of keys) {
      const v = canonicalizeValue(value[k]);
      if (v !== undefined) {
        out[k] = v;
      }
    }
    return out;
  }
  throw new Error(`Unsupported value type in canonical encoding: ${t}`);
}

export function canonicalJson(value) {
  return JSON.stringify(canonicalizeValue(value));
}

function sortedUniqueStrings(list) {
  if (!list) return [];
  const s = new Set();
  for (const item of list) {
    if (typeof item !== 'string' || item.length === 0) {
      throw new Error(`Expected non-empty string element, got: ${JSON.stringify(item)}`);
    }
    s.add(item);
  }
  return Array.from(s).sort();
}

/* =========================================================================
 * 3. Structured 3-Way AI Repair Diagnostics Schema (`noble-diag/v1`)
 * ========================================================================= */

export const DIAGNOSTIC_CODES = Object.freeze({
  E_REFUTED: {
    repair_class: 'refuted',
    repair_hint: 'Concrete counterexample found; fix logic or adjudicate requirement discrepancy.',
  },
  E_NOT_INDUCTIVE: {
    repair_class: 'not_inductive',
    repair_hint: 'Invariant is not preserved across step (CTI); strengthen loop/state invariant.',
  },
  E_CERT_INVALID_STEP: {
    repair_class: 'cert_invalid',
    repair_hint: 'Proof certificate/witness failed deterministic check at step; regenerate valid witness.',
  },
  E_SPEC_MUTANT_SURVIVED: {
    repair_class: 'spec_weak',
    repair_hint: 'One or more deliberately broken mutants survived; strengthen spec predicates or OOM success region.',
  },
  E_SUBSUMPTION_VIOLATED: {
    repair_class: 'subsumption_failed',
    repair_hint: 'Candidate contract/ABI violates pointwise grade, effect, clobber, stack, timing, or OOM subsumption.',
  },
  E_SPEC_WRITE_FORBIDDEN: {
    repair_class: 'separation_violation',
    repair_hint: 'Spec/impl separation of duties violated; implementation agents cannot modify a frozen spec_id/dossier.',
  },
});

export function makeDiagnostic(code, message, payload = {}) {
  const meta = DIAGNOSTIC_CODES[code];
  if (!meta) {
    throw new Error(`Unknown Noble diagnostic code: ${code}`);
  }
  const core = {
    schema: 'noble-diag/v1',
    code,
    repair_class: meta.repair_class,
    repair_hint: meta.repair_hint,
    message,
    payload: canonicalizeValue(payload),
  };
  return {
    ...core,
    diag_blake3: blake3Domain('noble-diag/v1', canonicalJson(core)),
  };
}

/* =========================================================================
 * 4. Pluggable Verification Tiers & Target/Fabric Timing Discipline
 * ========================================================================= */

export const VERIFICATION_TIERS = Object.freeze({
  T1_NATIVE_BYTES: {
    tier: 'T1_NATIVE_BYTES',
    canonical_tier: 'T1_NATIVE_BYTES',
    label: 'Tier 1 — Native Machine Bytes (CPU / DSP)',
    description:
      'Refinement verified directly down to exact machine bytes in pure Lean 4.35 + nanoda_bin + leanchecker-paranoid.',
    requires_residual_assumptions: false,
    default_residual_assumptions: [
      'Hardware ISA decoder/silicon execution matches Lean ISA model; boot/PCI cold-path shell outside verified bytes.',
    ],
  },
  T1_RTL_HARDWARE: {
    tier: 'T1_RTL_HARDWARE',
    canonical_tier: 'T1_RTL_HARDWARE',
    label: 'Tier 1 — RTL Hardware Pipeline (FPGA / ASIC)',
    description:
      'Refinement verified to deterministic RTL state-machine / streaming pipeline with exact cycle latency, initiation interval (II), LUT/BRAM grades, and POD-only streaming buffers.',
    requires_residual_assumptions: false,
    default_residual_assumptions: [
      'Place-and-route / synthesis toolchain preserves verified RTL semantics within timing closure.',
    ],
  },
  T2_PORTABLE_BYTECODE: {
    tier: 'T2_PORTABLE_BYTECODE',
    canonical_tier: 'T2_PORTABLE_BYTECODE',
    label: 'Tier 2 — Portable Bytecode (WebAssembly 1.0 / wasm32)',
    description:
      'Refinement verified to exact portable WebAssembly 1.0 bytecode semantics; host/browser JIT compiler and VM runtime remain explicitly outside the Lean TCB.',
    requires_residual_assumptions: true,
    default_residual_assumptions: [
      'Host WebAssembly JIT/interpreter (browser / Bun / Wasmtime) is outside the Lean 4.35 TCB.',
    ],
  },
  T2_WASM_BYTECODE: {
    tier: 'T2_WASM_BYTECODE',
    canonical_tier: 'T2_PORTABLE_BYTECODE',
    label: 'Tier 2 — WebAssembly 1.0 Bytecode (alias of T2_PORTABLE_BYTECODE)',
    description:
      'Refinement verified to exact WebAssembly 1.0 bytecode semantics; host/browser WASM JIT remains outside the Lean TCB.',
    requires_residual_assumptions: true,
    default_residual_assumptions: [
      'Host WebAssembly JIT/interpreter (browser / Bun / Wasmtime) is outside the Lean 4.35 TCB.',
    ],
  },
  T3_ACCEL_IR: {
    tier: 'T3_ACCEL_IR',
    canonical_tier: 'T3_ACCEL_IR',
    label: 'Tier 3 — Accelerator IR (GPU / TPU / Systolic: PTX / SPIR-V)',
    description:
      'Refinement verified to structured accelerator IR (PTX/SPIR-V) with pure data-parallel par_for and explicit exact/approx float grades; vendor backend compiler and device driver remain outside the Lean TCB.',
    requires_residual_assumptions: true,
    default_residual_assumptions: [
      'Vendor accelerator backend compiler (ptxas / SPIR-V compiler) and GPU/TPU driver/runtime are outside the Lean 4.35 TCB.',
    ],
  },
  T3_GPU_IR: {
    tier: 'T3_GPU_IR',
    canonical_tier: 'T3_ACCEL_IR',
    label: 'Tier 3 — GPU IR (alias of T3_ACCEL_IR)',
    description:
      'Refinement verified to GPU IR (PTX/SPIR-V); vendor backend compiler and driver remain outside the Lean TCB.',
    requires_residual_assumptions: true,
    default_residual_assumptions: [
      'Vendor GPU backend compiler (ptxas / SPIR-V compiler) and driver/runtime are outside the Lean 4.35 TCB.',
    ],
  },
});

/**
 * Execution fabric classification governing timing-grade honesty:
 *  - Out-of-order CPUs (`x86_64`, `aarch64`): step/instruction counts ONLY — NEVER fake exact cycle-WCET!
 *  - In-order / deterministic CPUs & DSPs (`riscv64`, `rv32`, `vliw`, `dsp`): exact cycle-WCET IS provable.
 *  - FPGAs / RTL hardware (`fpga`, `rtl`): exact cycle latency, initiation interval `II`, LUT/BRAM provable.
 *  - Portable bytecode (`wasm32`): step-count / instruction-count only.
 *  - Accelerators (`nvptx`, `ptx`, `spirv`, `gpu`, `tpu`, `systolic`): step-count + exact/approx float grades.
 *  - Dataflow / region-linear Interaction-Net (`inet`): interaction/work-span step grades.
 */
export function classifyTargetFabric(target) {
  const t = String(target || '').toLowerCase();
  if (t.includes('fpga') || t.includes('rtl') || t.includes('asic')) {
    return { fabric: 'fpga_rtl', deterministic_cycles: true, allows_hw_resources: true };
  }
  if (
    t.includes('riscv') ||
    t.includes('rv32') ||
    t.includes('rv64') ||
    t.includes('vliw') ||
    t.includes('dsp') ||
    t.includes('inorder')
  ) {
    return { fabric: 'inorder_cpu_dsp', deterministic_cycles: true, allows_hw_resources: false };
  }
  if (t.includes('x86_64') || t.includes('x86-64') || t.includes('amd64') || t.includes('aarch64') || t.includes('arm64')) {
    return { fabric: 'ooo_cpu', deterministic_cycles: false, allows_hw_resources: false };
  }
  if (t.includes('wasm')) {
    return { fabric: 'portable_bytecode', deterministic_cycles: false, allows_hw_resources: false };
  }
  if (t.includes('ptx') || t.includes('spirv') || t.includes('gpu') || t.includes('tpu') || t.includes('systolic')) {
    return { fabric: 'accelerator_ir', deterministic_cycles: false, allows_hw_resources: false };
  }
  if (t.includes('inet') || t.includes('dataflow')) {
    return { fabric: 'dataflow_inet', deterministic_cycles: false, allows_hw_resources: false };
  }
  return { fabric: 'generic_target', deterministic_cycles: false, allows_hw_resources: false };
}

/* =========================================================================
 * 5. 4-Layer Content-Addressed Identity
 * ========================================================================= */

export const DOMAIN_SPEC = 'noble-spec/v1';
export const DOMAIN_CONTRACT = 'noble-contract/v1';
export const DOMAIN_ABI = 'noble-abi/v1';
export const DOMAIN_IMPL_CERT = 'noble-impl-cert/v1';
export const DOMAIN_SUBSUMPTION = 'noble-subsumption/v1';
export const DOMAIN_DOSSIER = 'noble-spec-dossier/v1';

/**
 * Strip absent / null / undefined / unconstrained sparse grade fields so that
 * omitting a grade dimension produces the EXACT same canonical bytes and `contract_id`.
 */
export function normalizeSparseGrades(sparseGrades) {
  if (!sparseGrades || typeof sparseGrades !== 'object') return {};
  const out = {};
  const keys = Object.keys(sparseGrades).sort();
  for (const k of keys) {
    const v = sparseGrades[k];
    if (v === undefined || v === null) continue;
    if (typeof v === 'object' && !Array.isArray(v) && Object.keys(v).length === 0) continue;
    out[k] = canonicalizeValue(v);
  }
  return out;
}

/**
 * Layer 1: Target-agnostic behavioral specification identity.
 *   spec_id = BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})
 */
export function computeSpecId({ pure_spec_ast, spec_sem_id }) {
  if (!pure_spec_ast || typeof pure_spec_ast !== 'object') {
    throw new Error('computeSpecId requires pure_spec_ast object');
  }
  if (typeof spec_sem_id !== 'string' || spec_sem_id.length === 0) {
    throw new Error('computeSpecId requires non-empty spec_sem_id');
  }
  const canonical = canonicalizeValue({
    pure_spec_ast,
    spec_sem_id,
  });
  const canonical_json = JSON.stringify(canonical);
  const spec_id = blake3Domain(DOMAIN_SPEC, canonical_json);
  return {
    layer: 1,
    domain: DOMAIN_SPEC,
    spec_id,
    spec_sem_id,
    canonical_json,
  };
}

/**
 * Layer 2: Portable contract identity (absent grades omitted -> sparse-grade invariance).
 *   contract_id = BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})
 */
export function computeContractId({
  spec_id,
  types,
  ownership,
  capabilities = [],
  sparse_grades = {},
  oom_success_region = null,
}) {
  if (typeof spec_id !== 'string' || spec_id.length !== 64) {
    throw new Error('computeContractId requires a 64-hex-char spec_id');
  }
  if (!types || typeof types !== 'object') {
    throw new Error('computeContractId requires types specification');
  }
  if (!ownership || typeof ownership !== 'object') {
    throw new Error('computeContractId requires ownership specification');
  }
  const normGrades = normalizeSparseGrades(sparse_grades);
  const normCaps = sortedUniqueStrings(capabilities);
  const payload = {
    spec_id,
    types: canonicalizeValue(types),
    ownership: canonicalizeValue(ownership),
    capabilities: normCaps,
    sparse_grades: normGrades,
    oom_success_region: oom_success_region === undefined ? null : canonicalizeValue(oom_success_region),
  };
  const canonical = canonicalizeValue(payload);
  const canonical_json = JSON.stringify(canonical);
  const contract_id = blake3Domain(DOMAIN_CONTRACT, canonical_json);
  return {
    layer: 2,
    domain: DOMAIN_CONTRACT,
    contract_id,
    spec_id,
    capabilities: normCaps,
    sparse_grades: normGrades,
    oom_success_region: payload.oom_success_region,
    canonical_json,
  };
}

/**
 * Layer 3: Target/calling-convention/stack/clobber ABI binding identity.
 *   abi_id = BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})
 */
export function computeAbiId({
  contract_id,
  target,
  calling_conv,
  max_stack_bytes,
  allowed_clobbers = [],
}) {
  if (typeof contract_id !== 'string' || contract_id.length !== 64) {
    throw new Error('computeAbiId requires a 64-hex-char contract_id');
  }
  if (typeof target !== 'string' || target.length === 0) {
    throw new Error('computeAbiId requires non-empty target');
  }
  if (typeof calling_conv !== 'string' || calling_conv.length === 0) {
    throw new Error('computeAbiId requires non-empty calling_conv');
  }
  if (!Number.isInteger(max_stack_bytes) || max_stack_bytes < 0) {
    throw new Error('computeAbiId requires non-negative integer max_stack_bytes');
  }
  const normClobbers = sortedUniqueStrings(allowed_clobbers);
  const canonical = canonicalizeValue({
    contract_id,
    target,
    calling_conv,
    max_stack_bytes,
    allowed_clobbers: normClobbers,
  });
  const canonical_json = JSON.stringify(canonical);
  const abi_id = blake3Domain(DOMAIN_ABI, canonical_json);
  return {
    layer: 3,
    domain: DOMAIN_ABI,
    abi_id,
    contract_id,
    target,
    calling_conv,
    max_stack_bytes,
    allowed_clobbers: normClobbers,
    fabric: classifyTargetFabric(target),
    canonical_json,
  };
}

/**
 * Layer 4: Implementation verification certificate with honest T1/T2/T3 tier & residual TCB ledger.
 */
export function buildImplCert({
  abi_id,
  artifact_blake3,
  core_sem_id,
  target_sem_id,
  checker_id,
  verification_tier,
  residual_assumptions = [],
  isa_required = [],
  target = null,
  sparse_grades = null,
}) {
  if (typeof abi_id !== 'string' || abi_id.length !== 64) {
    throw new Error('buildImplCert requires a 64-hex-char abi_id');
  }
  if (typeof artifact_blake3 !== 'string' || artifact_blake3.length !== 64) {
    throw new Error('buildImplCert requires a 64-hex-char artifact_blake3');
  }
  const tierMeta = VERIFICATION_TIERS[verification_tier];
  if (!tierMeta) {
    throw new Error(
      `Invalid verification_tier "${verification_tier}"; allowed: ${Object.keys(VERIFICATION_TIERS).join(', ')}`,
    );
  }
  if (typeof core_sem_id !== 'string' || !core_sem_id) {
    throw new Error('buildImplCert requires non-empty core_sem_id');
  }
  if (typeof target_sem_id !== 'string' || !target_sem_id) {
    throw new Error('buildImplCert requires non-empty target_sem_id');
  }
  if (typeof checker_id !== 'string' || !checker_id) {
    throw new Error('buildImplCert requires non-empty checker_id');
  }

  const assumptions = sortedUniqueStrings(residual_assumptions);
  if (tierMeta.requires_residual_assumptions && assumptions.length === 0) {
    return {
      ok: false,
      diagnostic: makeDiagnostic(
        'E_CERT_INVALID_STEP',
        `Verification tier ${verification_tier} MUST explicitly disclose non-empty residual_assumptions (JIT/vendor compiler outside Lean TCB).`,
        { verification_tier, abi_id },
      ),
    };
  }

  // Timing-grade honesty guard: OoO CPUs MUST NOT claim exact cycle-WCET grades.
  if (target && sparse_grades) {
    const fabric = classifyTargetFabric(target);
    const normGrades = normalizeSparseGrades(sparse_grades);
    if (!fabric.deterministic_cycles && normGrades.exact_cycles_wcet !== undefined) {
      return {
        ok: false,
        diagnostic: makeDiagnostic(
          'E_SUBSUMPTION_VIOLATED',
          `Target "${target}" (${fabric.fabric}) is not cycle-deterministic; exact_cycles_wcet grade is forbidden (use max_steps instead).`,
          { target, fabric: fabric.fabric, exact_cycles_wcet: normGrades.exact_cycles_wcet },
        ),
      };
    }
    if (!fabric.allows_hw_resources && (normGrades.lut_budget !== undefined || normGrades.bram_bytes !== undefined)) {
      return {
        ok: false,
        diagnostic: makeDiagnostic(
          'E_SUBSUMPTION_VIOLATED',
          `Target "${target}" (${fabric.fabric}) cannot attach FPGA LUT/BRAM hardware resource grades.`,
          { target, fabric: fabric.fabric },
        ),
      };
    }
  }

  const normIsa = sortedUniqueStrings(isa_required);
  const certCore = canonicalizeValue({
    abi_id,
    artifact_blake3,
    core_sem_id,
    target_sem_id,
    checker_id,
    verification_tier,
    canonical_tier: tierMeta.canonical_tier,
    residual_assumptions: assumptions,
    isa_required: normIsa,
  });
  const canonical_json = JSON.stringify(certCore);
  const impl_cert_blake3 = blake3Domain(DOMAIN_IMPL_CERT, canonical_json);

  return {
    ok: true,
    layer: 4,
    domain: DOMAIN_IMPL_CERT,
    impl_cert: certCore,
    impl_cert_blake3,
    canonical_json,
  };
}

/* =========================================================================
 * 6. Directional Subsumption Check (`c_new ⊑ c_old`)
 * ========================================================================= */

const UPPER_BOUND_GRADES = [
  'max_steps',
  'exact_cycles_wcet',
  'initiation_interval_cycles',
  'lut_budget',
  'bram_bytes',
  'max_heap_alloc_bytes',
  'max_scratch_bytes',
];

const FLOAT_PRECISION_RANK = {
  exact: 0, // stronger / more precise (subsumes approx)
  approx: 1, // weaker / approximate
};

/**
 * Checks directional subsumption `c_new ⊑ c_old` (can `c_new` safely replace `c_old`?).
 *
 * Accepts either contract-level objects or combined contract+ABI objects:
 *  - Same `spec_id`
 *  - Weaker-or-equal precondition (`precondition_strength`: lower number = weaker requirement)
 *  - Subset capabilities (`caps_new ⊆ caps_old`)
 *  - Tighter-or-equal stack (`max_stack_bytes_new <= max_stack_bytes_old`)
 *  - Subset clobbers (`clobbers_new ⊆ clobbers_old`)
 *  - Pointwise sparse-grade ordering (tighter upper bounds; `exact ⊑ approx` for `float_mode`)
 *  - Wider-or-equal OOM success region:
 *      min_guaranteed_capacity_new >= min_guaranteed_capacity_old
 *      max_entry_bytes_new >= max_entry_bytes_old
 *      min_free_arena_bytes_new <= min_free_arena_bytes_old
 *  - Timing-grade fabric honesty on `c_new.target` if provided.
 */
export function checkSubsumption(cNew, cOld) {
  const violations = [];
  const checkedDimensions = [];

  // 1. Behavioral spec match
  if (cNew.spec_id !== cOld.spec_id) {
    violations.push({
      dimension: 'spec_id',
      reason: 'Behavioral spec_id mismatch',
      new_val: cNew.spec_id,
      old_val: cOld.spec_id,
    });
  } else {
    checkedDimensions.push('spec_id:equal');
  }

  // 2. Precondition strength (lower integer = weaker precondition; cNew must require <= cOld)
  const preNew = cNew.precondition_strength ?? 0;
  const preOld = cOld.precondition_strength ?? 0;
  if (preNew > preOld) {
    violations.push({
      dimension: 'precondition_strength',
      reason: 'New contract requires a stronger precondition than old contract',
      new_val: preNew,
      old_val: preOld,
    });
  } else {
    checkedDimensions.push(`precondition_strength:${preNew}<=${preOld}`);
  }

  // 3. Capabilities / effects subset
  const capsNew = sortedUniqueStrings(cNew.capabilities || []);
  const capsOldSet = new Set(sortedUniqueStrings(cOld.capabilities || []));
  const extraCaps = capsNew.filter((c) => !capsOldSet.has(c));
  if (extraCaps.length > 0) {
    violations.push({
      dimension: 'capabilities',
      reason: 'New contract requests capabilities not permitted by old contract',
      extra_capabilities: extraCaps,
      new_val: capsNew,
      old_val: Array.from(capsOldSet).sort(),
    });
  } else {
    checkedDimensions.push('capabilities:subset');
  }

  // 4. Stack bound (if specified on old)
  if (cOld.max_stack_bytes !== undefined && cOld.max_stack_bytes !== null) {
    if (cNew.max_stack_bytes === undefined || cNew.max_stack_bytes === null) {
      violations.push({
        dimension: 'max_stack_bytes',
        reason: 'Old ABI bounds stack usage but new ABI omits max_stack_bytes',
        new_val: null,
        old_val: cOld.max_stack_bytes,
      });
    } else if (cNew.max_stack_bytes > cOld.max_stack_bytes) {
      violations.push({
        dimension: 'max_stack_bytes',
        reason: 'New ABI stack bound exceeds old ABI stack bound',
        new_val: cNew.max_stack_bytes,
        old_val: cOld.max_stack_bytes,
      });
    } else {
      checkedDimensions.push(`max_stack_bytes:${cNew.max_stack_bytes}<=${cOld.max_stack_bytes}`);
    }
  }

  // 5. Allowed clobbers subset (if specified on old)
  if (cOld.allowed_clobbers !== undefined && cOld.allowed_clobbers !== null) {
    const clobNew = sortedUniqueStrings(cNew.allowed_clobbers || []);
    const clobOldSet = new Set(sortedUniqueStrings(cOld.allowed_clobbers || []));
    const extraClobbers = clobNew.filter((r) => !clobOldSet.has(r));
    if (extraClobbers.length > 0) {
      violations.push({
        dimension: 'allowed_clobbers',
        reason: 'New ABI clobbers registers/resources forbidden by old ABI',
        extra_clobbers: extraClobbers,
        new_val: clobNew,
        old_val: Array.from(clobOldSet).sort(),
      });
    } else {
      checkedDimensions.push('allowed_clobbers:subset');
    }
  }

  // 6. Sparse grades pointwise ordering
  const gNew = normalizeSparseGrades(cNew.sparse_grades);
  const gOld = normalizeSparseGrades(cOld.sparse_grades);

  // Target timing-grade honesty check on cNew
  if (cNew.target) {
    const fabric = classifyTargetFabric(cNew.target);
    if (!fabric.deterministic_cycles && gNew.exact_cycles_wcet !== undefined) {
      violations.push({
        dimension: 'sparse_grades.exact_cycles_wcet',
        reason: `Target "${cNew.target}" (${fabric.fabric}) forbids exact_cycles_wcet claims`,
        new_val: gNew.exact_cycles_wcet,
        old_val: gOld.exact_cycles_wcet ?? null,
      });
    }
  }

  for (const gradeKey of UPPER_BOUND_GRADES) {
    if (gOld[gradeKey] !== undefined) {
      if (gNew[gradeKey] === undefined) {
        violations.push({
          dimension: `sparse_grades.${gradeKey}`,
          reason: `Old contract requires upper-bound grade "${gradeKey}" which new contract omits`,
          new_val: null,
          old_val: gOld[gradeKey],
        });
      } else if (gNew[gradeKey] > gOld[gradeKey]) {
        violations.push({
          dimension: `sparse_grades.${gradeKey}`,
          reason: `New grade "${gradeKey}" (${gNew[gradeKey]}) exceeds old bound (${gOld[gradeKey]})`,
          new_val: gNew[gradeKey],
          old_val: gOld[gradeKey],
        });
      } else {
        checkedDimensions.push(`grade.${gradeKey}:${gNew[gradeKey]}<=${gOld[gradeKey]}`);
      }
    }
  }

  if (gOld.float_mode !== undefined) {
    const rOld = FLOAT_PRECISION_RANK[gOld.float_mode];
    const rNew = FLOAT_PRECISION_RANK[gNew.float_mode];
    if (rNew === undefined || rOld === undefined || rNew > rOld) {
      violations.push({
        dimension: 'sparse_grades.float_mode',
        reason: `Float precision "${gNew.float_mode ?? 'omitted'}" does not subsume "${gOld.float_mode}"`,
        new_val: gNew.float_mode ?? null,
        old_val: gOld.float_mode,
      });
    } else {
      checkedDimensions.push(`grade.float_mode:${gNew.float_mode}<=${gOld.float_mode}`);
    }
  }

  // 7. OOM Success Region (cNew must guarantee success on a wider-or-equal region than cOld)
  const oomOld = cOld.oom_success_region;
  const oomNew = cNew.oom_success_region;
  if (oomOld) {
    if (!oomNew) {
      violations.push({
        dimension: 'oom_success_region',
        reason: 'Old contract guarantees an OOM success region that new contract drops',
        new_val: null,
        old_val: oomOld,
      });
    } else {
      if (
        oomOld.min_guaranteed_capacity !== undefined &&
        (oomNew.min_guaranteed_capacity === undefined ||
          oomNew.min_guaranteed_capacity < oomOld.min_guaranteed_capacity)
      ) {
        violations.push({
          dimension: 'oom_success_region.min_guaranteed_capacity',
          reason: 'New OOM success region narrows guaranteed capacity',
          new_val: oomNew.min_guaranteed_capacity ?? null,
          old_val: oomOld.min_guaranteed_capacity,
        });
      } else if (oomOld.min_guaranteed_capacity !== undefined) {
        checkedDimensions.push(
          `oom.min_guaranteed_capacity:${oomNew.min_guaranteed_capacity}>=${oomOld.min_guaranteed_capacity}`,
        );
      }

      if (
        oomOld.max_entry_bytes !== undefined &&
        (oomNew.max_entry_bytes === undefined || oomNew.max_entry_bytes < oomOld.max_entry_bytes)
      ) {
        violations.push({
          dimension: 'oom_success_region.max_entry_bytes',
          reason: 'New OOM success region shrinks max guaranteed entry size',
          new_val: oomNew.max_entry_bytes ?? null,
          old_val: oomOld.max_entry_bytes,
        });
      } else if (oomOld.max_entry_bytes !== undefined) {
        checkedDimensions.push(`oom.max_entry_bytes:${oomNew.max_entry_bytes}>=${oomOld.max_entry_bytes}`);
      }

      if (
        oomOld.min_free_arena_bytes !== undefined &&
        (oomNew.min_free_arena_bytes === undefined ||
          oomNew.min_free_arena_bytes > oomOld.min_free_arena_bytes)
      ) {
        violations.push({
          dimension: 'oom_success_region.min_free_arena_bytes',
          reason: 'New OOM success region requires MORE free arena memory to guarantee success (narrower region)',
          new_val: oomNew.min_free_arena_bytes ?? null,
          old_val: oomOld.min_free_arena_bytes,
        });
      } else if (oomOld.min_free_arena_bytes !== undefined) {
        checkedDimensions.push(
          `oom.min_free_arena_bytes:${oomNew.min_free_arena_bytes}<=${oomOld.min_free_arena_bytes}`,
        );
      }
    }
  }

  if (violations.length > 0) {
    return {
      ok: false,
      subsumes: false,
      violations,
      checked_dimensions: checkedDimensions,
      diagnostic: makeDiagnostic(
        'E_SUBSUMPTION_VIOLATED',
        `Candidate fails directional subsumption on ${violations.length} dimension(s): ${violations.map((v) => v.dimension).join(', ')}`,
        {
          new_id: cNew.abi_id || cNew.contract_id || null,
          old_id: cOld.abi_id || cOld.contract_id || null,
          violations,
        },
      ),
    };
  }

  const edgePayload = canonicalizeValue({
    from_new: cNew.abi_id || cNew.contract_id || blake3Domain('noble-anon/v1', canonicalJson(cNew)),
    to_old: cOld.abi_id || cOld.contract_id || blake3Domain('noble-anon/v1', canonicalJson(cOld)),
    spec_id: cNew.spec_id,
    checked_dimensions: checkedDimensions.sort(),
  });
  const subsumption_blake3 = blake3Domain(DOMAIN_SUBSUMPTION, JSON.stringify(edgePayload));

  return {
    ok: true,
    subsumes: true,
    subsumption_blake3,
    edge: edgePayload,
    checked_dimensions: edgePayload.checked_dimensions,
  };
}

/* =========================================================================
 * 7. Spec/Impl Separation of Duties Guard
 * ========================================================================= */

export function enforceSpecWriteSeparation({ actor_role, target_field, dossier_frozen, frozen_spec_id }) {
  const protectedFields = new Set([
    'spec_id',
    'pure_spec_ast',
    'spec_sem_id',
    'dossier',
    'oom_success_region',
    'decision_table',
  ]);
  if (dossier_frozen && actor_role === 'impl_agent' && protectedFields.has(target_field)) {
    return {
      ok: false,
      allowed: false,
      diagnostic: makeDiagnostic(
        'E_SPEC_WRITE_FORBIDDEN',
        `Actor "${actor_role}" is forbidden from modifying frozen spec field "${target_field}" (spec_id=${frozen_spec_id}).`,
        { actor_role, target_field, frozen_spec_id, dossier_frozen },
      ),
    };
  }
  return { ok: true, allowed: true };
}

/* =========================================================================
 * 8. Dual-Spec Equivalence & Minimal Distinguishing-Example Engine
 * ========================================================================= */

/**
 * Deterministic xorshift64* PRNG for reproducible differential sweeps.
 */
export function createSeededRng(seed = 0x9e3779b97f4a7c15n) {
  let state = BigInt(seed) & 0xffffffffffffffffn;
  if (state === 0n) state = 0x517cc1b727220a95n;
  return {
    nextU64() {
      state ^= state >> 12n;
      state ^= (state << 25n) & 0xffffffffffffffffn;
      state ^= state >> 27n;
      return (state * 0x2545f4914f6cdd1dn) & 0xffffffffffffffffn;
    },
    nextInt(maxExclusive) {
      if (maxExclusive <= 0) return 0;
      return Number(this.nextU64() % BigInt(maxExclusive));
    },
  };
}

/**
 * Runs exhaustive + seeded randomized differential checking between two
 * independently authored executable specs (`specA`, `specB`).
 *
 * When a discrepancy is found, iteratively applies `shrinkInput(input)` (if provided)
 * to extract the **minimal distinguishing concrete input `(input, out_A, out_B)`**.
 */
export function runDualSpecCheck({
  specA,
  specB,
  exhaustiveInputs = [],
  randomCount = 1000,
  randomInputGenerator = null,
  shrinkInput = null,
  inputMeasure = (inp) => canonicalJson(inp).length,
  seed = 0x4e4f424c45535045n,
}) {
  if (typeof specA !== 'function' || typeof specB !== 'function') {
    throw new Error('runDualSpecCheck requires executable functions specA and specB');
  }

  let checked = 0;
  let exhaustiveChecked = 0;
  let randomChecked = 0;
  const outcomeCounts = {};

  function evalPair(input) {
    const outA = specA(input);
    const outB = specB(input);
    const cA = canonicalJson(outA);
    const cB = canonicalJson(outB);
    return { equal: cA === cB, outA, outB, cA, cB };
  }

  function minimizeDiscrepancy(initialInput, initialRes) {
    let bestInput = initialInput;
    let bestRes = initialRes;
    let bestSize = inputMeasure(bestInput);
    const initialSize = bestSize;

    if (typeof shrinkInput === 'function') {
      let improved = true;
      let rounds = 0;
      while (improved && rounds < 64) {
        improved = false;
        rounds++;
        const candidates = shrinkInput(bestInput);
        for (const cand of candidates) {
          const candSize = inputMeasure(cand);
          if (candSize >= bestSize) continue;
          const res = evalPair(cand);
          if (!res.equal) {
            bestInput = cand;
            bestRes = res;
            bestSize = candSize;
            improved = true;
            break;
          }
        }
      }
    }

    return {
      input: canonicalizeValue(bestInput),
      out_A: canonicalizeValue(bestRes.outA),
      out_B: canonicalizeValue(bestRes.outB),
      minimized_from_size: initialSize,
      minimized_size: bestSize,
    };
  }

  // Phase 1: Exhaustive boundary & edge-case inputs
  for (const input of exhaustiveInputs) {
    const res = evalPair(input);
    checked++;
    exhaustiveChecked++;
    if (!res.equal) {
      const dist = minimizeDiscrepancy(input, res);
      return {
        ok: false,
        agreed: false,
        cases_checked: checked,
        exhaustive_cases: exhaustiveChecked,
        random_cases: randomChecked,
        distinguishing_example: dist,
        diagnostic: makeDiagnostic(
          'E_REFUTED',
          `Dual-spec discrepancy detected during exhaustive check (minimized size ${dist.minimized_from_size} -> ${dist.minimized_size}); human adjudication required.`,
          dist,
        ),
      };
    }
    const tag = String(res.outA?.outcome ?? 'ok');
    outcomeCounts[tag] = (outcomeCounts[tag] || 0) + 1;
  }

  // Phase 2: Seeded randomized differential sweep
  if (typeof randomInputGenerator === 'function' && randomCount > 0) {
    const rng = createSeededRng(seed);
    for (let i = 0; i < randomCount; i++) {
      const input = randomInputGenerator(rng, i);
      const res = evalPair(input);
      checked++;
      randomChecked++;
      if (!res.equal) {
        const dist = minimizeDiscrepancy(input, res);
        return {
          ok: false,
          agreed: false,
          cases_checked: checked,
          exhaustive_cases: exhaustiveChecked,
          random_cases: randomChecked,
          distinguishing_example: dist,
          diagnostic: makeDiagnostic(
            'E_REFUTED',
            `Dual-spec discrepancy detected during randomized check #${i} (minimized size ${dist.minimized_from_size} -> ${dist.minimized_size}); human adjudication required.`,
            dist,
          ),
        };
      }
      const tag = String(res.outA?.outcome ?? 'ok');
      outcomeCounts[tag] = (outcomeCounts[tag] || 0) + 1;
    }
  }

  const summary = canonicalizeValue({
    cases_checked: checked,
    exhaustive_cases: exhaustiveChecked,
    random_cases: randomChecked,
    outcome_counts: outcomeCounts,
    seed: seed.toString(),
  });
  const agreement_blake3 = blake3Domain('noble-dual-spec-agreement/v1', JSON.stringify(summary));

  return {
    ok: true,
    agreed: true,
    cases_checked: checked,
    exhaustive_cases: exhaustiveChecked,
    random_cases: randomChecked,
    outcome_counts: outcomeCounts,
    agreement_blake3,
  };
}

/* =========================================================================
 * 9. Mutation Kill-Rate Harness (Fail-Closed unless 100% Killed)
 * ========================================================================= */

/**
 * Runs deliberately broken mutant implementations against a spec verifier predicate:
 *   specCheck(input, actualOutput, referenceOutput) -> { ok: boolean, violated_clause?: string }
 *
 * Fails closed with `E_SPEC_MUTANT_SURVIVED` unless 100% of required mutants are killed.
 */
export function runMutationKillHarness({
  referenceSpec,
  specCheck,
  mutants,
  testCorpus,
}) {
  if (typeof referenceSpec !== 'function') {
    throw new Error('runMutationKillHarness requires referenceSpec function');
  }
  if (typeof specCheck !== 'function') {
    throw new Error('runMutationKillHarness requires specCheck(input, actual, expected) function');
  }
  if (!Array.isArray(mutants) || mutants.length === 0) {
    throw new Error('runMutationKillHarness requires a non-empty mutants array');
  }
  if (!Array.isArray(testCorpus) || testCorpus.length === 0) {
    throw new Error('runMutationKillHarness requires a non-empty testCorpus array');
  }

  // First sanity-check that the reference implementation itself passes 100% of specCheck!
  const refOutputs = testCorpus.map((tc) => referenceSpec(tc.input));
  for (let i = 0; i < testCorpus.length; i++) {
    const check = specCheck(testCorpus[i].input, refOutputs[i], refOutputs[i]);
    if (!check.ok) {
      return {
        ok: false,
        kill_rate: 0,
        killed_count: 0,
        total_mutants: mutants.length,
        diagnostic: makeDiagnostic(
          'E_REFUTED',
          `Reference spec failed its own specCheck on corpus item "${testCorpus[i].name}": ${check.violated_clause}`,
          { test_name: testCorpus[i].name, violated_clause: check.violated_clause },
        ),
      };
    }
  }

  const results = [];
  const survived = [];

  for (const mutant of mutants) {
    let killedBy = null;
    for (let i = 0; i < testCorpus.length; i++) {
      const tc = testCorpus[i];
      const mutantOut = mutant.fn(tc.input);
      const verdict = specCheck(tc.input, mutantOut, refOutputs[i]);
      if (!verdict.ok) {
        killedBy = {
          test_name: tc.name,
          violated_clause: verdict.violated_clause || 'spec_predicate_failed',
          expected_outcome: refOutputs[i]?.outcome ?? null,
          mutant_outcome: mutantOut?.outcome ?? null,
        };
        break;
      }
    }
    const entry = {
      id: mutant.id,
      description: mutant.description,
      killed: killedBy !== null,
      killed_by: killedBy,
    };
    results.push(entry);
    if (!entry.killed) {
      survived.push(mutant.id);
    }
  }

  const killedCount = mutants.length - survived.length;
  const killRate = killedCount / mutants.length;

  if (survived.length > 0) {
    return {
      ok: false,
      kill_rate: killRate,
      killed_count: killedCount,
      total_mutants: mutants.length,
      survived_mutants: survived,
      results,
      diagnostic: makeDiagnostic(
        'E_SPEC_MUTANT_SURVIVED',
        `Spec failed mutation gate: ${survived.length}/${mutants.length} mutant(s) survived (${survived.join(', ')}).`,
        { survived_mutants: survived, kill_rate: killRate, killed_count: killedCount, total_mutants: mutants.length },
      ),
    };
  }

  return {
    ok: true,
    kill_rate: 1.0,
    killed_count: killedCount,
    total_mutants: mutants.length,
    survived_mutants: [],
    results,
  };
}

/* =========================================================================
 * 10. Human-Signable Spec Dossier Builder & Markdown Renderer
 * ========================================================================= */

export function buildSpecDossier({
  title,
  requirement_id,
  requirement_text,
  spec_layer,
  contract_layer,
  abi_layers = [],
  impl_certs = [],
  decision_table = [],
  satisfiability_witnesses = [],
  dual_spec_result,
  mutation_result,
  oracle_vectors = [],
  capability_manifest = [],
  oom_success_region = null,
  pod_store_invariant = null,
  frozen = true,
  reviewer_signoff = null,
}) {
  if (!dual_spec_result || !dual_spec_result.ok) {
    throw new Error('Cannot sign/build Spec Dossier without passing Dual-Spec agreement');
  }
  if (!mutation_result || !mutation_result.ok || mutation_result.kill_rate !== 1.0) {
    throw new Error('Cannot sign/build Spec Dossier without 100% mutation kill rate');
  }

  const requirement_blake3 = blake3Domain('noble-requirement/v1', requirement_text);
  const hashedVectors = oracle_vectors.map((v) => ({
    ...canonicalizeValue(v),
    vector_blake3: blake3Domain('noble-oracle-vector/v1', canonicalJson(v)),
  }));

  const assumptionLedger = impl_certs.map((c) => {
    const cert = c.impl_cert || c;
    const tierInfo = VERIFICATION_TIERS[cert.verification_tier] || {};
    return {
      abi_id: cert.abi_id,
      verification_tier: cert.verification_tier,
      canonical_tier: cert.canonical_tier || tierInfo.canonical_tier || cert.verification_tier,
      target_sem_id: cert.target_sem_id,
      checker_id: cert.checker_id,
      isa_required: cert.isa_required,
      residual_assumptions: cert.residual_assumptions,
    };
  });

  const dossierCore = canonicalizeValue({
    schema: DOMAIN_DOSSIER,
    title,
    requirement_id,
    requirement_blake3,
    requirement_text,
    frozen,
    identity: {
      spec_id: spec_layer.spec_id,
      spec_sem_id: spec_layer.spec_sem_id,
      contract_id: contract_layer.contract_id,
      abi_ids: abi_layers.map((a) => ({
        abi_id: a.abi_id,
        target: a.target,
        calling_conv: a.calling_conv,
        max_stack_bytes: a.max_stack_bytes,
        fabric: a.fabric?.fabric || classifyTargetFabric(a.target).fabric,
      })),
    },
    decision_table,
    satisfiability_witnesses,
    dual_spec_agreement: {
      agreed: dual_spec_result.agreed,
      cases_checked: dual_spec_result.cases_checked,
      exhaustive_cases: dual_spec_result.exhaustive_cases,
      random_cases: dual_spec_result.random_cases,
      outcome_counts: dual_spec_result.outcome_counts,
      agreement_blake3: dual_spec_result.agreement_blake3,
    },
    mutation_kill_summary: {
      kill_rate: mutation_result.kill_rate,
      killed_count: mutation_result.killed_count,
      total_mutants: mutation_result.total_mutants,
      results: mutation_result.results,
    },
    oracle_vectors: hashedVectors,
    capability_manifest: sortedUniqueStrings(capability_manifest),
    oom_success_region,
    pod_store_invariant,
    assumption_ledger: assumptionLedger,
    reviewer_signoff,
  });

  const canonical_json = JSON.stringify(dossierCore);
  const dossier_blake3 = blake3Domain(DOMAIN_DOSSIER, canonical_json);

  return {
    ...dossierCore,
    dossier_blake3,
  };
}

export function renderSpecDossierMarkdown(dossier) {
  const lines = [];
  lines.push(`# Noble Spec Dossier — ${dossier.title}`);
  lines.push('');
  lines.push(`- **Dossier BLAKE3:** \`${dossier.dossier_blake3}\``);
  lines.push(`- **Status:** ${dossier.frozen ? 'FROZEN (`spec_id` immutable — `E_SPEC_WRITE_FORBIDDEN` active for `impl_agent`)' : 'DRAFT'}`);
  lines.push(`- **Requirement ID:** \`${dossier.requirement_id}\` (\`${dossier.requirement_blake3.slice(0, 16)}…\`)`);
  lines.push(`- **Layer 1 ` + '`spec_id`' + `:** \`${dossier.identity.spec_id}\``);
  lines.push(`- **Layer 2 ` + '`contract_id`' + `:** \`${dossier.identity.contract_id}\``);
  lines.push('');

  lines.push('## 1. Hash-Bound Requirement');
  lines.push('');
  lines.push(`> ${dossier.requirement_text}`);
  lines.push('');

  lines.push('## 2. Ordered Decision Table');
  lines.push('');
  lines.push('| Precedence | Outcome | Tag | Condition | State Mutation |');
  lines.push('|---:|---|---:|---|---|');
  for (const row of dossier.decision_table) {
    lines.push(
      `| ${row.precedence} | \`${row.outcome}\` | \`${row.tag}\` | ${row.condition} | ${row.state_mutation} |`,
    );
  }
  lines.push('');

  lines.push('## 3. Satisfiability Witnesses (Non-Vacuity)');
  lines.push('');
  lines.push('| Outcome | Witness Name | Summary |');
  lines.push('|---|---|---|');
  for (const w of dossier.satisfiability_witnesses) {
    lines.push(`| \`${w.outcome}\` | \`${w.name}\` | ${w.summary} |`);
  }
  lines.push('');

  lines.push('## 4. Dual-Spec Differential Agreement');
  lines.push('');
  lines.push(
    `- **Agreed:** \`${dossier.dual_spec_agreement.agreed}\` across **${dossier.dual_spec_agreement.cases_checked}** checks (${dossier.dual_spec_agreement.exhaustive_cases} exhaustive + ${dossier.dual_spec_agreement.random_cases} seeded random)`,
  );
  lines.push(`- **Agreement BLAKE3:** \`${dossier.dual_spec_agreement.agreement_blake3}\``);
  lines.push('');

  lines.push('## 5. Mutation Kill-Rate Harness');
  lines.push('');
  lines.push(
    `- **Kill Rate:** **${dossier.mutation_kill_summary.killed_count}/${dossier.mutation_kill_summary.total_mutants} (${(dossier.mutation_kill_summary.kill_rate * 100).toFixed(1)}%)** — Fail-Closed Gate PASS`,
  );
  lines.push('');
  lines.push('| Mutant | Description | Status | Killed By (Test / Clause) |');
  lines.push('|---|---|---|---|');
  for (const m of dossier.mutation_kill_summary.results) {
    const kb = m.killed_by ? `\`${m.killed_by.test_name}\` (\`${m.killed_by.violated_clause}\`)` : 'SURVIVED';
    lines.push(`| \`${m.id}\` | ${m.description} | ${m.killed ? 'KILLED' : 'SURVIVED'} | ${kb} |`);
  }
  lines.push('');

  lines.push('## 6. External Oracle Test Vectors');
  lines.push('');
  lines.push('| Vector | Expected Outcome | Return Value | Vector BLAKE3 |');
  lines.push('|---|---|---:|---|');
  for (const v of dossier.oracle_vectors) {
    lines.push(
      `| \`${v.name}\` | \`${v.expected_outcome}\` | \`${v.expected_value}\` | \`${v.vector_blake3.slice(0, 16)}…\` |`,
    );
  }
  lines.push('');

  lines.push('## 7. Capability Manifest, POD Store Invariant & OOM Success Region');
  lines.push('');
  lines.push(
    `- **Capabilities:** ${dossier.capability_manifest.length === 0 ? '`none` (pure memory-region transform)' : dossier.capability_manifest.map((c) => `\`${c}\``).join(', ')}`,
  );
  if (dossier.pod_store_invariant) {
    lines.push(`- **POD-Only Store Invariant:** ${dossier.pod_store_invariant}`);
  }
  if (dossier.oom_success_region) {
    lines.push(`- **OOM / Capacity Success Region:** \`${JSON.stringify(dossier.oom_success_region)}\``);
  }
  lines.push('');

  lines.push('## 8. Multi-Fabric `T1` / `T2` / `T3` Honest Assumption Ledger');
  lines.push('');
  lines.push('| ABI ID | Verification Tier | Target Semantics | ISA / Fabric | Residual TCB Assumptions |');
  lines.push('|---|---|---|---|---|');
  for (const row of dossier.assumption_ledger) {
    const isa = row.isa_required.length ? row.isa_required.join(', ') : 'portable';
    const res = row.residual_assumptions.length ? row.residual_assumptions.join('; ') : 'None beyond Lean 4.35 + hardware ISA';
    lines.push(`| \`${row.abi_id.slice(0, 12)}…\` | \`${row.verification_tier}\` | \`${row.target_sem_id}\` | ${isa} | ${res} |`);
  }
  lines.push('');

  return lines.join('\n');
}
