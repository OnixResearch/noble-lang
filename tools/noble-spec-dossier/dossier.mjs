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

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  blake3Bytes,
  blake3Domain,
  blake3Hex,
  bytesToHex,
  canonicalJson,
  canonicalizeValue,
  domainBlake3Hex,
} from './blake3.mjs';

const DEFAULT_REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..');

export {
  blake3Bytes,
  blake3Domain,
  blake3Hex,
  bytesToHex,
  canonicalJson,
  canonicalizeValue,
  domainBlake3Hex,
};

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
  E_SPEC_MISSING_BEHAVIORAL_BINDING: {
    repair_class: 'spec_weak',
    repair_hint:
      'v2 behavioral spec dossiers MUST include a valid behavioral_spec_binding whose canonical_behavioral_spec_blake3 matches the on-disk canonical Lean spec definitions.',
  },
  E_SUBSUMPTION_VIOLATED: {
    repair_class: 'subsumption_failed',
    repair_hint: 'Candidate contract/ABI violates pointwise grade, effect, clobber, stack, timing, or OOM subsumption.',
  },
  E_SUBSUMPTION_MISSING_PRECONDITION: {
    repair_class: 'subsumption_failed',
    repair_hint:
      'Both baseline and candidate contracts MUST declare a non-empty structured preconditions object; omitting preconditions fails closed.',
  },
  E_SUBSUMPTION_STRONGER_PRECONDITION: {
    repair_class: 'subsumption_failed',
    repair_hint:
      'Candidate contract imposes a stricter precondition than baseline (alignment, buffer floor, input limit, ISA, disjointness, or custom predicate); weaken candidate preconditions or retain baseline.',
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
export const DOMAIN_SPEC_V2 = 'noble-spec/v2';
export const DOMAIN_BEHAVIORAL_SPEC = 'noble-behavioral-spec/v2';
export const DOMAIN_CONTRACT = 'noble-contract/v1';
export const DOMAIN_ABI = 'noble-abi/v1';
export const DOMAIN_REPR = 'noble-repr/v1';
export const DOMAIN_IMPL_CERT = 'noble-impl-cert/v1';
export const DOMAIN_SUBSUMPTION = 'noble-subsumption/v1';
export const DOMAIN_DOSSIER = 'noble-spec-dossier/v1';
export const DOMAIN_DOSSIER_V2 = 'noble-spec-dossier/v2';
export const MUTATION_EVIDENCE_SCOPE = 'test_corpus_discriminating_power_only_not_human_intent';

/**
 * Strip Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`)
 * while preserving string literals (`"..."`) and newline boundaries.
 */
export function stripLeanComments(source) {
  if (typeof source !== 'string') {
    throw new Error('stripLeanComments requires a string');
  }
  const src = source.replace(/\r\n/g, '\n');
  let out = '';
  let i = 0;
  let blockDepth = 0;
  let inLineComment = false;
  let inString = false;

  while (i < src.length) {
    const ch = src[i];
    const next = i + 1 < src.length ? src[i + 1] : '';

    if (inLineComment) {
      if (ch === '\n') {
        inLineComment = false;
        out += '\n';
      }
      i++;
      continue;
    }

    if (blockDepth > 0) {
      if (ch === '/' && next === '-') {
        blockDepth++;
        i += 2;
        continue;
      }
      if (ch === '-' && next === '/') {
        blockDepth--;
        if (blockDepth === 0) out += ' ';
        i += 2;
        continue;
      }
      if (ch === '\n') out += '\n';
      i++;
      continue;
    }

    if (inString) {
      out += ch;
      if (ch === '\\' && i + 1 < src.length) {
        out += src[i + 1];
        i += 2;
        continue;
      }
      if (ch === '"') {
        inString = false;
      }
      i++;
      continue;
    }

    if (ch === '"') {
      inString = true;
      out += ch;
      i++;
      continue;
    }

    if (ch === '-' && next === '-') {
      inLineComment = true;
      i += 2;
      continue;
    }

    if (ch === '/' && next === '-') {
      blockDepth = 1;
      i += 2;
      continue;
    }

    out += ch;
    i++;
  }

  return out;
}

/**
 * Comment-strip and whitespace-canonicalize Lean 4 specification source.
 * Collapses whitespace runs outside string literals to a single ASCII space so
 * comments, docstrings, blank lines, and formatting changes are hash-invariant
 * while any semantic token change mutates the canonical digest.
 */
export function canonicalizeLeanSource(source) {
  const stripped = stripLeanComments(source);
  let out = '';
  let inString = false;
  let prevSpace = true;

  for (let i = 0; i < stripped.length; i++) {
    const ch = stripped[i];
    if (inString) {
      out += ch;
      if (ch === '\\' && i + 1 < stripped.length) {
        out += stripped[i + 1];
        i++;
        continue;
      }
      if (ch === '"') {
        inString = false;
      }
      prevSpace = false;
      continue;
    }

    if (ch === '"') {
      inString = true;
      out += ch;
      prevSpace = false;
      continue;
    }

    if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r') {
      if (!prevSpace) {
        out += ' ';
        prevSpace = true;
      }
      continue;
    }

    out += ch;
    prevSpace = false;
  }

  return out.trim();
}

const LEAN_TOP_LEVEL_DECL_RE =
  /^(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local)\s+)*(?:def|abbrev|structure|inductive|theorem|lemma|axiom|opaque|class|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)/;
const LEAN_TOP_LEVEL_BOUNDARY_RE =
  /^(?:@\[[^\]]+\]|(?:private|protected|noncomputable|partial|unsafe|local)\s+(?:def|abbrev|structure|inductive|theorem|lemma|axiom|opaque|class|instance)\b|(?:def|abbrev|structure|inductive|theorem|lemma|axiom|opaque|class|instance|namespace|end|section|open|import|variable|universe|set_option|attribute)\b|#)/;

/**
 * Extract top-level Lean 4 declarations from a module into a Map<declName, canonicalSource>.
 */
export function extractLeanDeclarations(source) {
  const stripped = stripLeanComments(source);
  const lines = stripped.split('\n');
  const decls = new Map();

  let currentName = null;
  let currentLines = [];

  function flush() {
    if (currentName !== null) {
      const canon = canonicalizeLeanSource(currentLines.join('\n'));
      if (canon.length > 0) {
        decls.set(currentName, canon);
      }
    }
    currentName = null;
    currentLines = [];
  }

  for (const line of lines) {
    // Only column-0 (unindented) lines open or terminate a top-level declaration.
    if (line.length > 0 && line[0] !== ' ' && line[0] !== '\t') {
      const declMatch = line.match(LEAN_TOP_LEVEL_DECL_RE);
      if (declMatch) {
        flush();
        currentName = declMatch[1];
        currentLines = [line];
        continue;
      }
      if (LEAN_TOP_LEVEL_BOUNDARY_RE.test(line)) {
        flush();
        continue;
      }
    }
    if (currentName !== null) {
      currentLines.push(line);
    }
  }
  flush();

  return decls;
}

function validateRelativeLeanModulePath(leanModule) {
  if (typeof leanModule !== 'string' || leanModule.trim().length === 0) {
    throw new Error('behavioral_spec_binding requires a non-empty relative lean_module path');
  }
  if (
    leanModule.startsWith('/') ||
    leanModule.includes('\\') ||
    leanModule.includes('..') ||
    leanModule.includes('/home/') ||
    leanModule.includes('/Users/') ||
    leanModule.includes('/tmp/') ||
    !leanModule.endsWith('.lean')
  ) {
    throw new Error(`Invalid relative lean_module path (must be repo-relative .lean): ${leanModule}`);
  }
}

/**
 * Extract and hash canonical Lean behavioral specification definitions from disk.
 */
export function extractCanonicalLeanBehavioralSpec({ lean_module, lean_defs, repo_root = DEFAULT_REPO_ROOT }) {
  validateRelativeLeanModulePath(lean_module);
  if (!Array.isArray(lean_defs) || lean_defs.length === 0) {
    throw new Error('extractCanonicalLeanBehavioralSpec requires non-empty lean_defs array');
  }
  const sortedDefs = sortedUniqueStrings(lean_defs);
  const resolvedRoot = path.resolve(repo_root);
  const fullPath = path.resolve(resolvedRoot, lean_module);
  if (!fullPath.startsWith(resolvedRoot + path.sep)) {
    throw new Error(`lean_module escapes repo_root: ${lean_module}`);
  }
  if (!fs.existsSync(fullPath)) {
    throw new Error(`Referenced Lean spec module not found: ${lean_module}`);
  }
  const source = fs.readFileSync(fullPath, 'utf8');
  const declMap = extractLeanDeclarations(source);
  const extractedDefs = [];
  const missingDefs = [];
  for (const name of sortedDefs) {
    const canon = declMap.get(name);
    if (!canon) {
      missingDefs.push(name);
    } else {
      extractedDefs.push({ name, canonical_source: canon });
    }
  }
  if (missingDefs.length > 0) {
    throw new Error(
      `Lean spec module "${lean_module}" is missing referenced behavioral definition(s): ${missingDefs.join(', ')}`,
    );
  }
  const canonical_behavioral_spec_source = extractedDefs.map((d) => d.canonical_source).join('\n');
  const canonical_behavioral_spec_blake3 = blake3Domain(
    DOMAIN_BEHAVIORAL_SPEC,
    canonicalJson({ lean_module, defs: extractedDefs }),
  );
  return {
    lean_module,
    lean_defs: sortedDefs,
    canonical_behavioral_spec_blake3,
    canonical_behavioral_spec_source,
    extracted_defs: extractedDefs,
  };
}

/**
 * Canonical `noble-repr/v1` representation & dictionary-coherence identity:
 *   repr_id = BLAKE3("noble-repr/v1", canon{abstraction_relation, dict_op_spec_ids, layout})
 * Matches `crates/noble-ssa/src/identity.rs:compute_repr_id` bit-for-bit!
 */
export function computeReprId({ layout, abstraction_relation, dict_op_spec_ids = {} }) {
  if (!layout || (typeof layout !== 'object' && typeof layout !== 'string')) {
    throw new Error('computeReprId requires layout (object or non-empty string)');
  }
  if (typeof abstraction_relation !== 'string' || abstraction_relation.length === 0) {
    throw new Error('computeReprId requires non-empty abstraction_relation string');
  }
  let normDictOps;
  if (Array.isArray(dict_op_spec_ids)) {
    normDictOps = sortedUniqueStrings(dict_op_spec_ids);
  } else if (dict_op_spec_ids && typeof dict_op_spec_ids === 'object') {
    normDictOps = canonicalizeValue(dict_op_spec_ids);
  } else {
    throw new Error('computeReprId dict_op_spec_ids must be an object map or string array');
  }

  const spec = canonicalizeValue({
    layout,
    abstraction_relation,
    dict_op_spec_ids: normDictOps,
  });
  const canonical_json = JSON.stringify(spec);
  const repr_id = blake3Domain(DOMAIN_REPR, canonical_json);
  return {
    domain: DOMAIN_REPR,
    repr_id,
    spec,
    canonical_json,
  };
}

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
 *
 * - v2 (`noble-spec/v2`, default when `behavioral_spec_source`, `behavioral_spec_binding`,
 *   `lean_module`/`lean_defs`, or `spec_version: 'v2'` is provided):
 *     spec_id = BLAKE3("noble-spec/v2", canon{
 *       pure_spec_ast,
 *       spec_sem_id,
 *       behavioral_spec_binding: { lean_module, lean_defs, canonical_behavioral_spec_blake3 },
 *       canonical_behavioral_spec_source
 *     })
 *   Hashes the actual comment-stripped, whitespace-canonicalized Lean behavioral
 *   specification definitions alongside `pure_spec_ast` and `spec_sem_id`.
 *
 * - Legacy v1 (`noble-spec/v1`, explicitly tagged `"legacy_v1_config_only"`):
 *     spec_id = BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})
 *   Preserved strictly for backward compatibility with existing frozen v1 dossiers.
 */
export function computeSpecId({
  pure_spec_ast,
  spec_sem_id,
  behavioral_spec_source = null,
  behavioral_spec_binding = null,
  lean_module = null,
  lean_defs = null,
  repo_root = DEFAULT_REPO_ROOT,
  spec_version = null,
}) {
  if (!pure_spec_ast || typeof pure_spec_ast !== 'object') {
    throw new Error('computeSpecId requires pure_spec_ast object');
  }
  if (typeof spec_sem_id !== 'string' || spec_sem_id.length === 0) {
    throw new Error('computeSpecId requires non-empty spec_sem_id');
  }

  const wantsV2 =
    spec_version === 'v2' ||
    behavioral_spec_source !== null ||
    behavioral_spec_binding !== null ||
    lean_module !== null ||
    lean_defs !== null;

  if (!wantsV2) {
    const canonical = canonicalizeValue({
      pure_spec_ast,
      spec_sem_id,
    });
    const canonical_json = JSON.stringify(canonical);
    const spec_id = blake3Domain(DOMAIN_SPEC, canonical_json);
    return {
      layer: 1,
      domain: DOMAIN_SPEC,
      spec_version: 'v1',
      spec_binding_kind: 'legacy_v1_config_only',
      behavioral_spec_binding: null,
      spec_id,
      spec_sem_id,
      canonical_json,
    };
  }

  const resolvedLeanModule = lean_module ?? behavioral_spec_binding?.lean_module ?? null;
  const resolvedLeanDefs = lean_defs ?? behavioral_spec_binding?.lean_defs ?? null;

  let canonicalBehavioralSource = null;
  let binding = null;

  if (resolvedLeanModule !== null || resolvedLeanDefs !== null) {
    if (!resolvedLeanModule || !Array.isArray(resolvedLeanDefs) || resolvedLeanDefs.length === 0) {
      const err = new Error(
        'E_SPEC_MISSING_BEHAVIORAL_BINDING: v2 behavioral spec requires both non-empty lean_module and non-empty lean_defs',
      );
      err.code = 'E_SPEC_MISSING_BEHAVIORAL_BINDING';
      throw err;
    }
    const extracted = extractCanonicalLeanBehavioralSpec({
      lean_module: resolvedLeanModule,
      lean_defs: resolvedLeanDefs,
      repo_root,
    });
    if (
      behavioral_spec_binding?.canonical_behavioral_spec_blake3 &&
      behavioral_spec_binding.canonical_behavioral_spec_blake3 !== extracted.canonical_behavioral_spec_blake3
    ) {
      const err = new Error(
        `E_SPEC_MISSING_BEHAVIORAL_BINDING: provided canonical_behavioral_spec_blake3 (${behavioral_spec_binding.canonical_behavioral_spec_blake3}) does not match on-disk Lean definitions (${extracted.canonical_behavioral_spec_blake3})`,
      );
      err.code = 'E_SPEC_MISSING_BEHAVIORAL_BINDING';
      throw err;
    }
    canonicalBehavioralSource = extracted.canonical_behavioral_spec_source;
    binding = {
      lean_module: extracted.lean_module,
      lean_defs: extracted.lean_defs,
      canonical_behavioral_spec_blake3: extracted.canonical_behavioral_spec_blake3,
    };
  } else if (typeof behavioral_spec_source === 'string' && behavioral_spec_source.trim().length > 0) {
    canonicalBehavioralSource = canonicalizeLeanSource(behavioral_spec_source);
    if (canonicalBehavioralSource.length === 0) {
      const err = new Error(
        'E_SPEC_MISSING_BEHAVIORAL_BINDING: behavioral_spec_source is empty after stripping comments and whitespace',
      );
      err.code = 'E_SPEC_MISSING_BEHAVIORAL_BINDING';
      throw err;
    }
    const canonicalHash = blake3Domain(DOMAIN_BEHAVIORAL_SPEC, canonicalBehavioralSource);
    if (
      behavioral_spec_binding?.canonical_behavioral_spec_blake3 &&
      behavioral_spec_binding.canonical_behavioral_spec_blake3 !== canonicalHash
    ) {
      const err = new Error(
        `E_SPEC_MISSING_BEHAVIORAL_BINDING: provided canonical_behavioral_spec_blake3 (${behavioral_spec_binding.canonical_behavioral_spec_blake3}) does not match behavioral_spec_source (${canonicalHash})`,
      );
      err.code = 'E_SPEC_MISSING_BEHAVIORAL_BINDING';
      throw err;
    }
    binding = {
      lean_module: null,
      lean_defs: [],
      canonical_behavioral_spec_blake3: canonicalHash,
    };
  } else {
    const err = new Error(
      'E_SPEC_MISSING_BEHAVIORAL_BINDING: v2 computeSpecId requires behavioral_spec_source or { lean_module, lean_defs }',
    );
    err.code = 'E_SPEC_MISSING_BEHAVIORAL_BINDING';
    throw err;
  }

  const canonical = canonicalizeValue({
    pure_spec_ast,
    spec_sem_id,
    behavioral_spec_binding: binding,
    canonical_behavioral_spec_source: canonicalBehavioralSource,
  });
  const canonical_json = JSON.stringify(canonical);
  const spec_id = blake3Domain(DOMAIN_SPEC_V2, canonical_json);
  return {
    layer: 1,
    domain: DOMAIN_SPEC_V2,
    spec_version: 'v2',
    spec_binding_kind: 'behavioral_lean_v2',
    behavioral_spec_binding: binding,
    canonical_behavioral_spec_source: canonicalBehavioralSource,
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

const PRECONDITION_FIELDS = new Set([
  'min_buffer_bytes',
  'max_input_bytes',
  'required_alignment_bytes',
  'required_isa',
  'disjoint_buffers',
  'custom_predicates',
]);

function unwrapPreconditionsInput(obj) {
  if (!obj || typeof obj !== 'object' || Array.isArray(obj)) return null;
  if (Object.prototype.hasOwnProperty.call(obj, 'preconditions')) {
    return obj.preconditions;
  }
  if (
    'spec_id' in obj ||
    'contract_id' in obj ||
    'abi_id' in obj ||
    'capabilities' in obj ||
    'precondition_strength' in obj
  ) {
    return null;
  }
  return obj;
}

function validateStructuredPreconditions(pre, roleLabel) {
  if (!pre || typeof pre !== 'object' || Array.isArray(pre)) {
    return {
      ok: false,
      reason: `${roleLabel}.preconditions is missing or not a structured object`,
    };
  }
  const keys = Object.keys(pre);
  if (keys.length === 0) {
    return {
      ok: false,
      reason: `${roleLabel}.preconditions is empty; explicit structured preconditions are mandatory`,
    };
  }
  for (const k of keys) {
    if (!PRECONDITION_FIELDS.has(k)) {
      return {
        ok: false,
        reason: `${roleLabel}.preconditions contains unrecognized field "${k}" (fail-closed)`,
      };
    }
  }
  if (pre.min_buffer_bytes !== undefined) {
    if (!pre.min_buffer_bytes || typeof pre.min_buffer_bytes !== 'object' || Array.isArray(pre.min_buffer_bytes)) {
      return { ok: false, reason: `${roleLabel}.preconditions.min_buffer_bytes must be a plain object` };
    }
    for (const [buf, bytes] of Object.entries(pre.min_buffer_bytes)) {
      if (!Number.isInteger(bytes) || bytes < 0) {
        return {
          ok: false,
          reason: `${roleLabel}.preconditions.min_buffer_bytes.${buf} must be a non-negative integer`,
        };
      }
    }
  }
  if (pre.max_input_bytes !== undefined && pre.max_input_bytes !== null) {
    if (!Number.isInteger(pre.max_input_bytes) || pre.max_input_bytes < 0) {
      return {
        ok: false,
        reason: `${roleLabel}.preconditions.max_input_bytes must be null (unbounded) or a non-negative integer`,
      };
    }
  }
  if (pre.required_alignment_bytes !== undefined) {
    if (!Number.isInteger(pre.required_alignment_bytes) || pre.required_alignment_bytes < 1) {
      return {
        ok: false,
        reason: `${roleLabel}.preconditions.required_alignment_bytes must be a positive integer >= 1`,
      };
    }
  }
  if (pre.required_isa !== undefined) {
    if (!Array.isArray(pre.required_isa) || pre.required_isa.some((x) => typeof x !== 'string' || x.length === 0)) {
      return {
        ok: false,
        reason: `${roleLabel}.preconditions.required_isa must be an array of non-empty strings`,
      };
    }
  }
  if (pre.disjoint_buffers !== undefined && typeof pre.disjoint_buffers !== 'boolean') {
    return {
      ok: false,
      reason: `${roleLabel}.preconditions.disjoint_buffers must be a boolean`,
    };
  }
  if (pre.custom_predicates !== undefined) {
    if (
      !Array.isArray(pre.custom_predicates) ||
      pre.custom_predicates.some((x) => typeof x !== 'string' || x.length === 0)
    ) {
      return {
        ok: false,
        reason: `${roleLabel}.preconditions.custom_predicates must be an array of non-empty strings`,
      };
    }
  }
  return { ok: true, preconditions: pre };
}

/**
 * Mathematical implication check over the structured precondition lattice:
 *   `baseline.preconditions => candidate.preconditions`
 *
 * Returns `ok: true, implies: true` iff `candidate` is AT MOST AS RESTRICTIVE as `baseline`
 * on EVERY precondition dimension:
 *  - `candidate.required_alignment_bytes <= baseline.required_alignment_bytes` AND divides it
 *  - For every buffer `b`: `candidate.min_buffer_bytes[b] <= baseline.min_buffer_bytes[b]`
 *  - `candidate.max_input_bytes >= baseline.max_input_bytes` (`null` = unbounded)
 *  - `candidate.required_isa ⊆ baseline.required_isa`
 *  - `candidate.disjoint_buffers => baseline.disjoint_buffers`
 *  - `candidate.custom_predicates ⊆ baseline.custom_predicates`
 *
 * FAILS CLOSED with `E_SUBSUMPTION_MISSING_PRECONDITION` if either side omits or empties `preconditions`.
 */
export function preconditionImplies(baseline, candidate) {
  const baseRaw = unwrapPreconditionsInput(baseline);
  const candRaw = unwrapPreconditionsInput(candidate);
  const baseCheck = validateStructuredPreconditions(baseRaw, 'baseline');
  const candCheck = validateStructuredPreconditions(candRaw, 'candidate');

  if (!baseCheck.ok || !candCheck.ok) {
    const missingViolations = [];
    if (!baseCheck.ok) {
      missingViolations.push({
        dimension: 'preconditions',
        code: 'E_SUBSUMPTION_MISSING_PRECONDITION',
        reason: baseCheck.reason,
        new_val: candRaw ?? null,
        old_val: baseRaw ?? null,
      });
    }
    if (!candCheck.ok) {
      missingViolations.push({
        dimension: 'preconditions',
        code: 'E_SUBSUMPTION_MISSING_PRECONDITION',
        reason: candCheck.reason,
        new_val: candRaw ?? null,
        old_val: baseRaw ?? null,
      });
    }
    return {
      ok: false,
      implies: false,
      code: 'E_SUBSUMPTION_MISSING_PRECONDITION',
      violations: missingViolations,
      checked_dimensions: [],
      diagnostic: makeDiagnostic(
        'E_SUBSUMPTION_MISSING_PRECONDITION',
        missingViolations.map((v) => v.reason).join('; '),
        { violations: missingViolations },
      ),
    };
  }

  const basePre = baseCheck.preconditions;
  const candPre = candCheck.preconditions;
  const violations = [];
  const checkedDimensions = [];

  // 1. Required alignment: candAlign <= baseAlign AND (baseAlign % candAlign === 0)
  const baseAlign = basePre.required_alignment_bytes ?? 1;
  const candAlign = candPre.required_alignment_bytes ?? 1;
  if (candAlign > baseAlign || baseAlign % candAlign !== 0) {
    violations.push({
      dimension: 'preconditions.required_alignment_bytes',
      code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
      reason: `Candidate requires stricter or non-dividing alignment (${candAlign} B) than baseline (${baseAlign} B)`,
      new_val: candAlign,
      old_val: baseAlign,
    });
  } else {
    checkedDimensions.push(`preconditions.required_alignment_bytes:${candAlign}|${baseAlign}`);
  }

  // 2. Minimum buffer byte floors: candidate must require <= baseline for every buffer
  const baseBufs = basePre.min_buffer_bytes || {};
  const candBufs = candPre.min_buffer_bytes || {};
  const candBufKeys = Object.keys(candBufs).sort();
  for (const buf of candBufKeys) {
    const candMin = candBufs[buf];
    const baseMin = Object.prototype.hasOwnProperty.call(baseBufs, buf) ? baseBufs[buf] : 0;
    if (candMin > baseMin) {
      violations.push({
        dimension: `preconditions.min_buffer_bytes.${buf}`,
        code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
        reason: `Candidate requires larger minimum buffer "${buf}" (${candMin} B) than baseline (${baseMin} B)`,
        new_val: candMin,
        old_val: baseMin,
      });
    } else {
      checkedDimensions.push(`preconditions.min_buffer_bytes.${buf}:${candMin}<=${baseMin}`);
    }
  }

  // 3. Max input bytes: candidate must accept >= baseline (`null` = unbounded)
  const baseHasMax = Object.prototype.hasOwnProperty.call(basePre, 'max_input_bytes');
  const candHasMax = Object.prototype.hasOwnProperty.call(candPre, 'max_input_bytes');
  const baseMax = baseHasMax ? basePre.max_input_bytes : null;
  const candMax = candHasMax ? candPre.max_input_bytes : null;
  if (candMax !== null) {
    if (baseMax === null) {
      violations.push({
        dimension: 'preconditions.max_input_bytes',
        code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
        reason: `Candidate caps input length at ${candMax} B where baseline accepts unbounded input`,
        new_val: candMax,
        old_val: null,
      });
    } else if (candMax < baseMax) {
      violations.push({
        dimension: 'preconditions.max_input_bytes',
        code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
        reason: `Candidate max_input_bytes (${candMax}) is smaller than baseline (${baseMax})`,
        new_val: candMax,
        old_val: baseMax,
      });
    } else {
      checkedDimensions.push(`preconditions.max_input_bytes:${candMax}>=${baseMax}`);
    }
  } else {
    checkedDimensions.push(`preconditions.max_input_bytes:unbounded>=${baseMax ?? 'unbounded'}`);
  }

  // 4. Required ISA subset: candIsa ⊆ baseIsa
  const baseIsa = sortedUniqueStrings(basePre.required_isa || []);
  const baseIsaSet = new Set(baseIsa);
  const candIsa = sortedUniqueStrings(candPre.required_isa || []);
  const extraIsa = candIsa.filter((x) => !baseIsaSet.has(x));
  if (extraIsa.length > 0) {
    violations.push({
      dimension: 'preconditions.required_isa',
      code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
      reason: `Candidate requires ISA feature(s) not required by baseline: ${extraIsa.join(', ')}`,
      extra_isa: extraIsa,
      new_val: candIsa,
      old_val: baseIsa,
    });
  } else {
    checkedDimensions.push('preconditions.required_isa:subset');
  }

  // 5. Disjoint buffers implication: candDisjoint => baseDisjoint
  const baseDisjoint = basePre.disjoint_buffers === true;
  const candDisjoint = candPre.disjoint_buffers === true;
  if (candDisjoint && !baseDisjoint) {
    violations.push({
      dimension: 'preconditions.disjoint_buffers',
      code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
      reason: 'Candidate requires disjoint_buffers=true whereas baseline allows aliased buffers (disjoint_buffers=false)',
      new_val: candDisjoint,
      old_val: baseDisjoint,
    });
  } else {
    checkedDimensions.push(`preconditions.disjoint_buffers:${candDisjoint}=>${baseDisjoint}`);
  }

  // 6. Custom predicates subset: candPreds ⊆ basePreds
  const basePreds = sortedUniqueStrings(basePre.custom_predicates || []);
  const basePredSet = new Set(basePreds);
  const candPreds = sortedUniqueStrings(candPre.custom_predicates || []);
  const extraPreds = candPreds.filter((p) => !basePredSet.has(p));
  if (extraPreds.length > 0) {
    violations.push({
      dimension: 'preconditions.custom_predicates',
      code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
      reason: `Candidate introduces extra precondition predicate(s) not assumed by baseline: ${extraPreds.join(', ')}`,
      extra_predicates: extraPreds,
      new_val: candPreds,
      old_val: basePreds,
    });
  } else {
    checkedDimensions.push('preconditions.custom_predicates:subset');
  }

  if (violations.length > 0) {
    return {
      ok: false,
      implies: false,
      code: 'E_SUBSUMPTION_STRONGER_PRECONDITION',
      violations,
      checked_dimensions: checkedDimensions,
      diagnostic: makeDiagnostic(
        'E_SUBSUMPTION_STRONGER_PRECONDITION',
        `Candidate imposes stronger precondition(s) than baseline on ${violations.length} dimension(s): ${violations.map((v) => v.dimension).join(', ')}`,
        { violations },
      ),
    };
  }

  return {
    ok: true,
    implies: true,
    violations: [],
    checked_dimensions: checkedDimensions,
  };
}

/**
 * Checks directional subsumption `c_new ⊑ c_old` (can `c_new` safely replace `c_old`?).
 *
 * Accepts either contract-level objects or combined contract+ABI objects:
 *  - Same `spec_id`
 *  - Mathematical precondition implication `preconditionImplies(c_old, c_new)` over structured
 *    `preconditions` (FAILS CLOSED with `E_SUBSUMPTION_MISSING_PRECONDITION` if omitted/empty,
 *    or `E_SUBSUMPTION_STRONGER_PRECONDITION` if candidate is stricter on any dimension)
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

  // 2. Structured Precondition Implication Lattice (`baseline.preconditions => candidate.preconditions`)
  const preResult = preconditionImplies(cOld, cNew);
  if (!preResult.ok) {
    for (const v of preResult.violations) {
      violations.push(v);
    }
  } else {
    for (const d of preResult.checked_dimensions) {
      checkedDimensions.push(d);
    }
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
    let diagCode = 'E_SUBSUMPTION_VIOLATED';
    const hasMissingPre = violations.some((v) => v.code === 'E_SUBSUMPTION_MISSING_PRECONDITION');
    const hasStrongerPre = violations.some((v) => v.code === 'E_SUBSUMPTION_STRONGER_PRECONDITION');
    const hasSpecMismatch = violations.some((v) => v.dimension === 'spec_id');
    if (hasMissingPre) {
      diagCode = 'E_SUBSUMPTION_MISSING_PRECONDITION';
    } else if (hasStrongerPre && !hasSpecMismatch) {
      diagCode = 'E_SUBSUMPTION_STRONGER_PRECONDITION';
    }
    return {
      ok: false,
      subsumes: false,
      code: diagCode,
      violations,
      checked_dimensions: checkedDimensions,
      diagnostic: makeDiagnostic(
        diagCode,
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
    'behavioral_spec_binding',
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
        corpus_mutation_kill_rate: 0,
        mutation_kill_rate: 0,
        kill_rate: 0,
        killed_count: 0,
        total_mutants: mutants.length,
        mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
        independent_human_review_required: true,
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
      corpus_mutation_kill_rate: killRate,
      mutation_kill_rate: killRate,
      kill_rate: killRate,
      killed_count: killedCount,
      total_mutants: mutants.length,
      survived_mutants: survived,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      results,
      diagnostic: makeDiagnostic(
        'E_SPEC_MUTANT_SURVIVED',
        `Spec failed mutation gate: ${survived.length}/${mutants.length} mutant(s) survived (${survived.join(', ')}).`,
        {
          survived_mutants: survived,
          corpus_mutation_kill_rate: killRate,
          kill_rate: killRate,
          killed_count: killedCount,
          total_mutants: mutants.length,
          mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
          independent_human_review_required: true,
        },
      ),
    };
  }

  return {
    ok: true,
    corpus_mutation_kill_rate: 1.0,
    mutation_kill_rate: 1.0,
    kill_rate: 1.0,
    killed_count: killedCount,
    total_mutants: mutants.length,
    survived_mutants: [],
    mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
    independent_human_review_required: true,
    results,
  };
}

/* =========================================================================
 * 10. Human-Signable Spec Dossier Builder, Verifier & Markdown Renderer
 * ========================================================================= */

const NON_HUMAN_REVIEWER_RE =
  /\b(agent|bot|verifier|front[_-]?gate|self|auto|synthetic|script|harness|ci|pipeline|llm|ai)\b/i;

function isPlausibleHumanReviewerName(name) {
  if (typeof name !== 'string') return false;
  const trimmed = name.trim();
  if (trimmed.length === 0) return false;
  return !NON_HUMAN_REVIEWER_RE.test(trimmed);
}

/**
 * Honestly evaluate whether a spec dossier has independent human approval.
 * NEVER treats `self_generated_not_cryptographic_signature: true`, agent/front-gate
 * signoffs, or missing approvals as `human_approved: true`.
 */
export function evaluateHumanApproval(dossier, approvalRecord = null) {
  const CRYPTO_VERIFY_NOTE =
    'JS dossier check validates schema/hash/hex-format bindings only; run Rust `noble-human-signer verify-approval` for SP 800-208 HSS/LMS cryptographic verification.';
  const HEX_SIG_RE = /^[0-9a-f]{64,}$/i;

  if (approvalRecord && typeof approvalRecord === 'object') {
    if (approvalRecord.self_generated_not_cryptographic_signature === true) {
      return {
        human_approved: false,
        cryptographic_signature_verified: false,
        approved_by: null,
        reason: 'approval_record_marked_self_generated_not_cryptographic_signature',
      };
    }
    const validSchema =
      approvalRecord.schema === 'noble-spec-dossier-human-approval/v1' ||
      approvalRecord.schema === 'noble-spec-dossier-lms-approval/v1';
    const hashBound =
      approvalRecord.dossier_blake3 === dossier?.dossier_blake3 &&
      approvalRecord.spec_id === dossier?.identity?.spec_id;
    const humanReviewer = isPlausibleHumanReviewerName(approvalRecord.approved_by);
    const sigHexCandidate =
      approvalRecord.hss_signature_hex ??
      approvalRecord.lms_signature_hex ??
      approvalRecord.signature_hex ??
      null;
    const requiresHexSig = approvalRecord.schema === 'noble-spec-dossier-lms-approval/v1';
    const sigFormatValid =
      !requiresHexSig || (typeof sigHexCandidate === 'string' && HEX_SIG_RE.test(sigHexCandidate));
    if (validSchema && hashBound && humanReviewer && sigFormatValid) {
      return {
        human_approved: true,
        cryptographic_signature_verified: false,
        crypto_verification_note: CRYPTO_VERIFY_NOTE,
        approved_by: approvalRecord.approved_by.trim(),
        approved_at_utc: approvalRecord.approved_at_utc ?? null,
        approval_schema: approvalRecord.schema,
        signature_kind: approvalRecord.signature_kind ?? approvalRecord.schema,
      };
    }
    return {
      human_approved: false,
      cryptographic_signature_verified: false,
      approved_by: null,
      reason: !validSchema
        ? 'unrecognized_approval_record_schema'
        : !hashBound
          ? 'approval_record_hash_binding_mismatch'
          : !sigFormatValid
            ? 'approval_record_missing_valid_hex_signature'
            : 'approval_record_missing_human_reviewer',
    };
  }

  const signoff = dossier?.reviewer_signoff;
  if (!signoff || typeof signoff !== 'object') {
    return {
      human_approved: false,
      cryptographic_signature_verified: false,
      approved_by: null,
      reason: 'missing_reviewer_signoff',
    };
  }
  if (signoff.self_generated_not_cryptographic_signature === true) {
    return {
      human_approved: false,
      cryptographic_signature_verified: false,
      approved_by: null,
      reason: 'self_generated_not_cryptographic_signature',
    };
  }
  const embeddedSig =
    typeof signoff.lms_signature === 'string'
      ? signoff.lms_signature
      : typeof signoff.approval_signature === 'string'
        ? signoff.approval_signature
        : null;
  if (
    signoff.human_approved === true &&
    isPlausibleHumanReviewerName(signoff.approved_by) &&
    typeof signoff.approved_at_utc === 'string' &&
    signoff.approved_at_utc.length > 0 &&
    embeddedSig !== null &&
    HEX_SIG_RE.test(embeddedSig)
  ) {
    return {
      human_approved: true,
      cryptographic_signature_verified: false,
      crypto_verification_note: CRYPTO_VERIFY_NOTE,
      approved_by: signoff.approved_by.trim(),
      approved_at_utc: signoff.approved_at_utc,
      approval_schema: 'embedded_human_signoff',
      signature_kind: signoff.lms_signature ? 'lms_signature' : 'approval_signature',
    };
  }
  return {
    human_approved: false,
    cryptographic_signature_verified: false,
    approved_by: null,
    reason: 'no_independent_human_approval',
  };
}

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
  preconditions = null,
  behavioral_spec_binding = null,
  dossier_version = null,
  frozen = true,
  reviewer_signoff = null,
}) {
  if (!dual_spec_result || !dual_spec_result.ok) {
    throw new Error('Cannot sign/build Spec Dossier without passing Dual-Spec agreement');
  }
  const effectiveKillRate = mutation_result?.corpus_mutation_kill_rate ?? mutation_result?.kill_rate;
  if (!mutation_result || !mutation_result.ok || effectiveKillRate !== 1.0) {
    throw new Error('Cannot sign/build Spec Dossier without 100% corpus mutation kill rate');
  }

  const resolvedBinding = behavioral_spec_binding ?? spec_layer?.behavioral_spec_binding ?? null;
  const isV2 =
    dossier_version === 'v2' ||
    spec_layer?.domain === DOMAIN_SPEC_V2 ||
    spec_layer?.spec_version === 'v2' ||
    resolvedBinding !== null;

  if (isV2 && (!resolvedBinding || typeof resolvedBinding !== 'object' || !resolvedBinding.canonical_behavioral_spec_blake3)) {
    const err = new Error(
      'E_SPEC_MISSING_BEHAVIORAL_BINDING: v2 Spec Dossier requires behavioral_spec_binding with canonical_behavioral_spec_blake3',
    );
    err.code = 'E_SPEC_MISSING_BEHAVIORAL_BINDING';
    throw err;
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

  if (!isV2) {
    // Legacy v1 dossier shape preserved byte-for-byte for committed v1 frozen dossiers
    // (`verify-release-claims.mjs --check-only`). `verifyDossier` explicitly labels these
    // as `legacy_v1_config_only`.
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

  // v2 Behavioral-Spec-Bound Dossier (`noble-spec-dossier/v2`)
  const resolvedPreconditions = preconditions ?? contract_layer?.preconditions ?? null;
  if (resolvedPreconditions !== null) {
    const preCheck = validateStructuredPreconditions(resolvedPreconditions, 'dossier');
    if (!preCheck.ok) {
      const err = new Error(`E_SUBSUMPTION_MISSING_PRECONDITION: ${preCheck.reason}`);
      err.code = 'E_SUBSUMPTION_MISSING_PRECONDITION';
      throw err;
    }
  }

  const dossierCore = canonicalizeValue({
    schema: DOMAIN_DOSSIER_V2,
    title,
    requirement_id,
    requirement_blake3,
    requirement_text,
    frozen,
    spec_binding_kind: 'behavioral_lean_v2',
    behavioral_spec_binding: {
      lean_module: resolvedBinding.lean_module ?? null,
      lean_defs: Array.isArray(resolvedBinding.lean_defs) ? sortedUniqueStrings(resolvedBinding.lean_defs) : [],
      canonical_behavioral_spec_blake3: resolvedBinding.canonical_behavioral_spec_blake3,
    },
    identity: {
      spec_id: spec_layer.spec_id,
      spec_domain: DOMAIN_SPEC_V2,
      spec_binding_kind: 'behavioral_lean_v2',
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
    preconditions: resolvedPreconditions,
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
      corpus_mutation_kill_rate: effectiveKillRate,
      kill_rate: effectiveKillRate,
      killed_count: mutation_result.killed_count,
      total_mutants: mutation_result.total_mutants,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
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
  const dossier_blake3 = blake3Domain(DOMAIN_DOSSIER_V2, canonical_json);

  return {
    ...dossierCore,
    dossier_blake3,
  };
}

/**
 * Fail-closed verifier for Noble Spec Dossiers (v2 behavioral-spec-bound or legacy v1).
 *
 * By default (`allow_legacy_v1 = false`), REQUIRES a valid `behavioral_spec_binding`
 * whose on-disk canonical Lean definitions match `canonical_behavioral_spec_blake3`
 * (`E_SPEC_MISSING_BEHAVIORAL_BINDING` if absent or diverged).
 *
 * Always explicitly reports:
 *  - `spec_binding_kind`: `'behavioral_lean_v2'` | `'legacy_v1_config_only'`
 *  - `human_approved`: `true | false` (NEVER treats `self_generated_not_cryptographic_signature` as true)
 *  - `corpus_mutation_kill_rate`, `mutation_evidence_scope`, `independent_human_review_required: true`
 */
export function verifyDossier(dossierOrArtifact, options = {}) {
  const { repo_root = DEFAULT_REPO_ROOT, allow_legacy_v1 = false, approval_record = null } = options;

  if (!dossierOrArtifact || typeof dossierOrArtifact !== 'object') {
    return {
      ok: false,
      code: 'E_CERT_INVALID_STEP',
      human_approved: false,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      diagnostic: makeDiagnostic('E_CERT_INVALID_STEP', 'verifyDossier requires a dossier or frozen artifact object', {}),
    };
  }

  const outer = dossierOrArtifact.dossier ? dossierOrArtifact : null;
  const dossier = outer ? outer.dossier : dossierOrArtifact;
  if (!dossier || typeof dossier !== 'object') {
    return {
      ok: false,
      code: 'E_CERT_INVALID_STEP',
      human_approved: false,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      diagnostic: makeDiagnostic('E_CERT_INVALID_STEP', 'Artifact is missing inner dossier object', {}),
    };
  }

  const humanApproval = evaluateHumanApproval(dossier, approval_record);
  const mutSummary = dossier.mutation_kill_summary || {};
  const corpusKillRate = mutSummary.corpus_mutation_kill_rate ?? mutSummary.kill_rate ?? null;

  // 1. Recompute dossier_blake3 integrity
  const schemaDomain = dossier.schema === DOMAIN_DOSSIER_V2 ? DOMAIN_DOSSIER_V2 : DOMAIN_DOSSIER;
  const { dossier_blake3: declaredDossierHash, ...core } = dossier;
  const recomputedDossierHash = blake3Domain(schemaDomain, canonicalJson(core));
  if (typeof declaredDossierHash !== 'string' || recomputedDossierHash !== declaredDossierHash.toLowerCase()) {
    return {
      ok: false,
      code: 'E_CERT_INVALID_STEP',
      spec_binding_kind: dossier.behavioral_spec_binding ? 'behavioral_lean_v2' : 'legacy_v1_config_only',
      behavioral_spec_verified: false,
      human_approved: humanApproval.human_approved,
      human_approval: humanApproval,
      corpus_mutation_kill_rate: corpusKillRate,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      diagnostic: makeDiagnostic('E_CERT_INVALID_STEP', 'Dossier BLAKE3 mismatch: dossier contents were tampered', {
        declared: declaredDossierHash ?? null,
        recomputed: recomputedDossierHash,
      }),
    };
  }

  // 2. Check behavioral_spec_binding presence
  const binding = dossier.behavioral_spec_binding ?? null;
  if (!binding || typeof binding !== 'object') {
    if (allow_legacy_v1 && dossier.schema === DOMAIN_DOSSIER) {
      if (typeof outer?.spec_canonical_json === 'string') {
        const recomputedV1 = blake3Domain(DOMAIN_SPEC, outer.spec_canonical_json);
        if (recomputedV1 !== String(dossier.identity?.spec_id || '').toLowerCase()) {
          return {
            ok: false,
            code: 'E_CERT_INVALID_STEP',
            spec_binding_kind: 'legacy_v1_config_only',
            behavioral_spec_verified: false,
            human_approved: humanApproval.human_approved,
            human_approval: humanApproval,
            corpus_mutation_kill_rate: corpusKillRate,
            mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
            independent_human_review_required: true,
            diagnostic: makeDiagnostic('E_CERT_INVALID_STEP', 'Legacy v1 spec_id does not match spec_canonical_json', {
              declared: dossier.identity?.spec_id ?? null,
              recomputed: recomputedV1,
            }),
          };
        }
      }
      return {
        ok: true,
        dossier_blake3: dossier.dossier_blake3,
        spec_id: dossier.identity?.spec_id ?? null,
        contract_id: dossier.identity?.contract_id ?? null,
        spec_binding_kind: 'legacy_v1_config_only',
        behavioral_spec_verified: false,
        human_approved: humanApproval.human_approved,
        human_approval: humanApproval,
        corpus_mutation_kill_rate: corpusKillRate,
        mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
        independent_human_review_required: true,
      };
    }

    return {
      ok: false,
      code: 'E_SPEC_MISSING_BEHAVIORAL_BINDING',
      spec_binding_kind: 'legacy_v1_config_only',
      behavioral_spec_verified: false,
      human_approved: humanApproval.human_approved,
      human_approval: humanApproval,
      corpus_mutation_kill_rate: corpusKillRate,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      diagnostic: makeDiagnostic(
        'E_SPEC_MISSING_BEHAVIORAL_BINDING',
        'Dossier omits behavioral_spec_binding (legacy_v1_config_only dossiers fail closed unless allow_legacy_v1=true).',
        { reason: 'missing_behavioral_spec_binding', dossier_blake3: dossier.dossier_blake3 },
      ),
    };
  }

  // 3. Validate behavioral_spec_binding fields & re-verify on-disk Lean definitions
  if (
    typeof binding.lean_module !== 'string' ||
    binding.lean_module.length === 0 ||
    !Array.isArray(binding.lean_defs) ||
    binding.lean_defs.length === 0 ||
    typeof binding.canonical_behavioral_spec_blake3 !== 'string' ||
    !/^[0-9a-f]{64}$/.test(binding.canonical_behavioral_spec_blake3)
  ) {
    return {
      ok: false,
      code: 'E_SPEC_MISSING_BEHAVIORAL_BINDING',
      spec_binding_kind: 'behavioral_lean_v2',
      behavioral_spec_verified: false,
      human_approved: humanApproval.human_approved,
      human_approval: humanApproval,
      corpus_mutation_kill_rate: corpusKillRate,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      diagnostic: makeDiagnostic(
        'E_SPEC_MISSING_BEHAVIORAL_BINDING',
        'Dossier behavioral_spec_binding is malformed (requires non-empty lean_module, lean_defs, and 64-hex canonical_behavioral_spec_blake3).',
        { reason: 'malformed_behavioral_spec_binding', behavioral_spec_binding: binding },
      ),
    };
  }

  let extracted;
  try {
    extracted = extractCanonicalLeanBehavioralSpec({
      lean_module: binding.lean_module,
      lean_defs: binding.lean_defs,
      repo_root,
    });
  } catch (err) {
    return {
      ok: false,
      code: 'E_SPEC_MISSING_BEHAVIORAL_BINDING',
      spec_binding_kind: 'behavioral_lean_v2',
      behavioral_spec_verified: false,
      human_approved: humanApproval.human_approved,
      human_approval: humanApproval,
      corpus_mutation_kill_rate: corpusKillRate,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      diagnostic: makeDiagnostic(
        'E_SPEC_MISSING_BEHAVIORAL_BINDING',
        `Failed to load canonical Lean behavioral spec definitions: ${err.message}`,
        {
          reason: 'lean_spec_extraction_failed',
          lean_module: binding.lean_module,
          lean_defs: binding.lean_defs,
        },
      ),
    };
  }

  if (extracted.canonical_behavioral_spec_blake3 !== binding.canonical_behavioral_spec_blake3) {
    return {
      ok: false,
      code: 'E_SPEC_MISSING_BEHAVIORAL_BINDING',
      spec_binding_kind: 'behavioral_lean_v2',
      behavioral_spec_verified: false,
      human_approved: humanApproval.human_approved,
      human_approval: humanApproval,
      corpus_mutation_kill_rate: corpusKillRate,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      diagnostic: makeDiagnostic(
        'E_SPEC_MISSING_BEHAVIORAL_BINDING',
        `On-disk Lean spec definitions in "${binding.lean_module}" diverged from dossier canonical_behavioral_spec_blake3.`,
        {
          reason: 'lean_spec_definition_hash_mismatch',
          lean_module: binding.lean_module,
          lean_defs: binding.lean_defs,
          expected_blake3: binding.canonical_behavioral_spec_blake3,
          actual_blake3: extracted.canonical_behavioral_spec_blake3,
        },
      ),
    };
  }

  // 4. Verify outer spec_canonical_json, contract_canonical_json, abi_canonical_json if present
  if (typeof outer?.spec_canonical_json === 'string') {
    const recomputedSpecId = blake3Domain(DOMAIN_SPEC_V2, outer.spec_canonical_json);
    if (recomputedSpecId !== String(dossier.identity?.spec_id || '').toLowerCase()) {
      return {
        ok: false,
        code: 'E_SPEC_MISSING_BEHAVIORAL_BINDING',
        spec_binding_kind: 'behavioral_lean_v2',
        behavioral_spec_verified: false,
        human_approved: humanApproval.human_approved,
        human_approval: humanApproval,
        corpus_mutation_kill_rate: corpusKillRate,
        mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
        independent_human_review_required: true,
        diagnostic: makeDiagnostic(
          'E_SPEC_MISSING_BEHAVIORAL_BINDING',
          'v2 spec_id does not match BLAKE3("noble-spec/v2", spec_canonical_json).',
          {
            reason: 'spec_id_v2_mismatch',
            declared: dossier.identity?.spec_id ?? null,
            recomputed: recomputedSpecId,
          },
        ),
      };
    }
    let parsedSpec = null;
    try {
      parsedSpec = JSON.parse(outer.spec_canonical_json);
    } catch {
      parsedSpec = null;
    }
    if (
      !parsedSpec ||
      parsedSpec.behavioral_spec_binding?.canonical_behavioral_spec_blake3 !== extracted.canonical_behavioral_spec_blake3 ||
      parsedSpec.canonical_behavioral_spec_source !== extracted.canonical_behavioral_spec_source
    ) {
      return {
        ok: false,
        code: 'E_SPEC_MISSING_BEHAVIORAL_BINDING',
        spec_binding_kind: 'behavioral_lean_v2',
        behavioral_spec_verified: false,
        human_approved: humanApproval.human_approved,
        human_approval: humanApproval,
        corpus_mutation_kill_rate: corpusKillRate,
        mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
        independent_human_review_required: true,
        diagnostic: makeDiagnostic(
          'E_SPEC_MISSING_BEHAVIORAL_BINDING',
          'Outer spec_canonical_json behavioral spec payload does not match on-disk canonical Lean definitions.',
          { reason: 'spec_canonical_json_behavioral_mismatch' },
        ),
      };
    }
  }

  if (typeof outer?.contract_canonical_json === 'string') {
    const recomputedContractId = blake3Domain(DOMAIN_CONTRACT, outer.contract_canonical_json);
    if (recomputedContractId !== String(dossier.identity?.contract_id || '').toLowerCase()) {
      return {
        ok: false,
        code: 'E_CERT_INVALID_STEP',
        spec_binding_kind: 'behavioral_lean_v2',
        behavioral_spec_verified: true,
        human_approved: humanApproval.human_approved,
        human_approval: humanApproval,
        corpus_mutation_kill_rate: corpusKillRate,
        mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
        independent_human_review_required: true,
        diagnostic: makeDiagnostic('E_CERT_INVALID_STEP', 'contract_id mismatch against contract_canonical_json', {
          declared: dossier.identity?.contract_id ?? null,
          recomputed: recomputedContractId,
        }),
      };
    }
  }

  if (typeof outer?.abi_canonical_json === 'string' && Array.isArray(dossier.identity?.abi_ids) && dossier.identity.abi_ids.length > 0) {
    const recomputedAbiId = blake3Domain(DOMAIN_ABI, outer.abi_canonical_json);
    if (recomputedAbiId !== String(dossier.identity.abi_ids[0]?.abi_id || '').toLowerCase()) {
      return {
        ok: false,
        code: 'E_CERT_INVALID_STEP',
        spec_binding_kind: 'behavioral_lean_v2',
        behavioral_spec_verified: true,
        human_approved: humanApproval.human_approved,
        human_approval: humanApproval,
        corpus_mutation_kill_rate: corpusKillRate,
        mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
        independent_human_review_required: true,
        diagnostic: makeDiagnostic('E_CERT_INVALID_STEP', 'abi_id mismatch against abi_canonical_json', {
          declared: dossier.identity.abi_ids[0]?.abi_id ?? null,
          recomputed: recomputedAbiId,
        }),
      };
    }
  }

  // 5. Verify honest M2 mutation disclosure on v2 dossiers
  if (
    corpusKillRate !== 1.0 ||
    mutSummary.mutation_evidence_scope !== MUTATION_EVIDENCE_SCOPE ||
    mutSummary.independent_human_review_required !== true
  ) {
    return {
      ok: false,
      code: 'E_SPEC_MUTANT_SURVIVED',
      spec_binding_kind: 'behavioral_lean_v2',
      behavioral_spec_verified: true,
      human_approved: humanApproval.human_approved,
      human_approval: humanApproval,
      corpus_mutation_kill_rate: corpusKillRate,
      mutation_evidence_scope: mutSummary.mutation_evidence_scope ?? null,
      independent_human_review_required: mutSummary.independent_human_review_required === true,
      diagnostic: makeDiagnostic(
        'E_SPEC_MUTANT_SURVIVED',
        'v2 dossier mutation_kill_summary must report corpus_mutation_kill_rate=1.0, mutation_evidence_scope, and independent_human_review_required=true.',
        {
          corpus_mutation_kill_rate: corpusKillRate,
          mutation_evidence_scope: mutSummary.mutation_evidence_scope ?? null,
          independent_human_review_required: mutSummary.independent_human_review_required ?? null,
        },
      ),
    };
  }

  return {
    ok: true,
    dossier_blake3: dossier.dossier_blake3,
    spec_id: dossier.identity.spec_id,
    contract_id: dossier.identity.contract_id,
    abi_id: dossier.identity?.abi_ids?.[0]?.abi_id ?? null,
    spec_binding_kind: 'behavioral_lean_v2',
    behavioral_spec_verified: true,
    behavioral_spec_binding: {
      lean_module: extracted.lean_module,
      lean_defs: extracted.lean_defs,
      canonical_behavioral_spec_blake3: extracted.canonical_behavioral_spec_blake3,
    },
    human_approved: humanApproval.human_approved,
    human_approval: humanApproval,
    corpus_mutation_kill_rate: corpusKillRate,
    mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
    independent_human_review_required: true,
  };
}

export function renderSpecDossierMarkdown(dossier) {
  const lines = [];
  const humanApproval = evaluateHumanApproval(dossier);
  const corpusKillRate = dossier.mutation_kill_summary.corpus_mutation_kill_rate ?? dossier.mutation_kill_summary.kill_rate;
  lines.push(`# Noble Spec Dossier — ${dossier.title}`);
  lines.push('');
  lines.push(`- **Dossier BLAKE3:** \`${dossier.dossier_blake3}\``);
  lines.push(`- **Status:** ${dossier.frozen ? 'FROZEN (`spec_id` immutable — `E_SPEC_WRITE_FORBIDDEN` active for `impl_agent`)' : 'DRAFT'}`);
  lines.push(`- **Spec Binding Kind:** \`${dossier.behavioral_spec_binding ? 'behavioral_lean_v2' : 'legacy_v1_config_only'}\``);
  if (dossier.behavioral_spec_binding) {
    lines.push(
      `- **Behavioral Spec Binding:** \`${dossier.behavioral_spec_binding.lean_module}\` (${dossier.behavioral_spec_binding.lean_defs.length} defs, \`canonical_behavioral_spec_blake3=${dossier.behavioral_spec_binding.canonical_behavioral_spec_blake3.slice(0, 16)}…\`)`,
    );
  }
  lines.push(`- **Human Approved:** \`${humanApproval.human_approved}\`${humanApproval.approved_by ? ` (\`${humanApproval.approved_by}\`)` : ` (\`${humanApproval.reason}\`)`}`);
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
    `- **Corpus Mutation Kill Rate:** **${dossier.mutation_kill_summary.killed_count}/${dossier.mutation_kill_summary.total_mutants} (${(corpusKillRate * 100).toFixed(1)}%)** — Fail-Closed Gate PASS`,
  );
  lines.push(
    `- **Mutation Evidence Scope:** \`${MUTATION_EVIDENCE_SCOPE}\` (\`independent_human_review_required: true\`)`,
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
