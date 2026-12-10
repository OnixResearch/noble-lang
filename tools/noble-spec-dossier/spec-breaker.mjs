#!/usr/bin/env bun
/**
 * Noble Adversarial Spec-Breaker (`tools/noble-spec-dossier/spec-breaker.mjs`)
 *
 * Red-teams any frozen (or draft) 4-Layer Dual-Spec Dossier JSON for AI reward-hacking
 * and spec-gaming loopholes BEFORE human LMS sign-off and AI implementation synthesis.
 *
 * Trust Boundary:
 *   - Strictly an adversarial spec-hardening & pre-signoff audit tool
 *     (`"trust_role": "adversarial-spec-red-team"`).
 *   - NEVER fabricates independent kernel verification claims, NEVER mints `ReleaseEvidence`,
 *     and NEVER bypasses triple-kernel Lean 4.35 verification in `noble-pcc`.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/spec-breaker.mjs --dossier <file.json> [--json] [--max-score <N>]
 *   bun tools/noble-spec-dossier/spec-breaker.mjs --dossier <file.json> --red-team [--fail-on-exploit] [--json]
 *   bun tools/noble-spec-dossier/spec-breaker.mjs --all [--json]
 *   bun tools/noble-spec-dossier/spec-breaker.mjs --self-test [--json]
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { blake3Domain, canonicalJson } from './blake3.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const DEFAULT_DOSSIERS_DIR = path.join(__dirname, 'dossiers');

const REPORT_SCHEMA = 'noble-spec-breaker-report/v1';
const REDTEAM_REPORT_SCHEMA = 'noble-spec-breaker-redteam/v1';
const TRUST_ROLE = 'adversarial-spec-red-team';
export const E_SPEC_REDTEAM_EXPLOIT_FOUND = 'E_SPEC_REDTEAM_EXPLOIT_FOUND';
export const REDTEAM_ATTACK_CLASSES = Object.freeze([
  'constant_degenerate',
  'tail_truncation',
  'off_by_one_boundary',
  'non_canonical_accept',
  'missing_failure_wipe',
  'unbounded_resource_dos',
]);

const DOMAIN_SPEC = 'noble-spec/v1';
const DOMAIN_SPEC_V2 = 'noble-spec/v2';
const DOMAIN_CONTRACT = 'noble-contract/v1';
const DOMAIN_ABI = 'noble-abi/v1';
const DOMAIN_DOSSIER = 'noble-spec-dossier/v1';
const DOMAIN_DOSSIER_V2 = 'noble-spec-dossier/v2';
const DOMAIN_ORACLE_VECTOR = 'noble-oracle-vector/v1';

const SEVERITY_WEIGHT = Object.freeze({
  critical: 25,
  high: 15,
  medium: 7,
  low: 3,
  info: 0,
});

const CALLEE_SAVED_SYSV_X86_64 = new Set(['rbx', 'rbp', 'r12', 'r13', 'r14', 'r15', 'rsp']);
const U64_MAX = 18446744073709551615n;
const U64_WRAP_NEAR = U64_MAX - 64n;
const I64_MAX = 9223372036854775807n;

function parseBigIntValue(v) {
  if (typeof v === 'bigint') return v;
  if (typeof v === 'number' && Number.isFinite(v) && Number.isInteger(v)) {
    return BigInt(v);
  }
  if (typeof v === 'string') {
    const s = v.trim();
    if (/^-?(0x[0-9a-fA-F]+|\d+)$/.test(s)) {
      try {
        return BigInt(s);
      } catch {
        return null;
      }
    }
  }
  return null;
}

function collectNumericValues(val, out = [], depth = 0) {
  if (depth > 8 || val === null || val === undefined) return out;
  const bi = parseBigIntValue(val);
  if (bi !== null) {
    out.push(bi);
    return out;
  }
  if (Array.isArray(val)) {
    // Cap huge arrays while preserving boundary samples (first 16 + last 16 + min/max)
    if (val.length <= 64) {
      for (const item of val) collectNumericValues(item, out, depth + 1);
    } else {
      for (let i = 0; i < 16; i++) collectNumericValues(val[i], out, depth + 1);
      for (let i = val.length - 16; i < val.length; i++) collectNumericValues(val[i], out, depth + 1);
      let minV = null;
      let maxV = null;
      for (const item of val) {
        const b = parseBigIntValue(item);
        if (b !== null) {
          if (minV === null || b < minV) minV = b;
          if (maxV === null || b > maxV) maxV = b;
        }
      }
      if (minV !== null) out.push(minV);
      if (maxV !== null) out.push(maxV);
    }
    return out;
  }
  if (typeof val === 'object') {
    for (const v of Object.values(val)) {
      collectNumericValues(v, out, depth + 1);
    }
  }
  return out;
}

function isHex64(s) {
  return typeof s === 'string' && /^[0-9a-f]{64}$/i.test(s);
}

function parseJsonSafe(raw) {
  if (typeof raw !== 'string') return null;
  try {
    return JSON.parse(raw);
  } catch {
    return null;
  }
}

function classifyRiskGrade(score, criticalCount, highCount) {
  if (criticalCount > 0 || score >= 60) return 'F_BROKEN_SPEC';
  if (highCount >= 2 || score >= 40) return 'D_VULNERABLE';
  if (highCount >= 1 || score >= 20) return 'C_REWARD_HACK_RISK';
  if (score > 0) return 'B_MINOR_GAPS';
  return 'A_HARDENED';
}

function findPrimeModulus(specAst) {
  if (!specAst || typeof specAst !== 'object') return null;
  const text = JSON.stringify(specAst);
  const m = text.match(/"q"\s*:\s*(\d+)/);
  if (m) {
    const q = BigInt(m[1]);
    if (q > 2n) return q;
  }
  if (specAst.params && typeof specAst.params.q === 'number') {
    return BigInt(specAst.params.q);
  }
  return null;
}

function isErrorDecisionRow(row) {
  const rc = parseBigIntValue(row?.rc);
  if (rc !== null && rc < 0n) return true;
  const label = String(row?.case || row?.outcome || '').toLowerCase();
  return (
    label.includes('err') ||
    label.includes('bad') ||
    label.includes('invalid') ||
    label.includes('denied') ||
    label.includes('deny') ||
    label.includes('reject') ||
    label.includes('oob') ||
    label.includes('full') ||
    label.includes('stale') ||
    label.includes('unbooted') ||
    label.includes('revoked') ||
    label.includes('insufficient') ||
    label.includes('forbid') ||
    label.includes('unknown')
  );
}

function rowExplicitlyBoundsMutation(row) {
  const fields = [
    row?.mutation,
    row?.state_mutation,
    row?.memory_effect,
    row?.root_nvme_write_footprint,
  ]
    .filter((v) => typeof v === 'string')
    .map((v) => v.toLowerCase());
  if (fields.length === 0) return false;
  return fields.some(
    (s) =>
      s === 'none' ||
      s === 'unchanged' ||
      s.endsWith('_only') ||
      s.includes('zero') ||
      s.includes('untouched') ||
      s.includes('no mutation') ||
      s.includes('no write') ||
      s.includes('audit only') ||
      s.includes('fail-closed') ||
      s.includes('read-only'),
  );
}

/**
 * Run all 6 adversarial red-team analyzers against a parsed dossier object.
 */
export function auditDossierObject(outer, dossierPath = '<in-memory>') {
  const findings = [];
  const addFinding = ({
    id,
    category,
    severity,
    title,
    loophole_mechanism,
    evidence,
    human_review_question,
    suggested_mutant = null,
  }) => {
    findings.push({
      id,
      category,
      severity,
      title,
      loophole_mechanism,
      evidence,
      human_review_question,
      suggested_mutant,
    });
  };

  const dossier = outer && typeof outer === 'object' && outer.dossier ? outer.dossier : outer;
  if (!dossier || typeof dossier !== 'object') {
    throw new Error(`Invalid dossier JSON object at ${dossierPath}`);
  }

  const specObj = parseJsonSafe(outer?.spec_canonical_json) || dossier.spec_layer || null;
  const contractObj = parseJsonSafe(outer?.contract_canonical_json) || dossier.contract_layer || null;
  const abiObj = parseJsonSafe(outer?.abi_canonical_json) || dossier.abi_layers?.[0] || null;
  const specAst = specObj?.pure_spec_ast || {};
  const identity = dossier.identity || {};
  const decisionTable = Array.isArray(dossier.decision_table) ? dossier.decision_table : [];
  const witnesses = Array.isArray(dossier.satisfiability_witnesses) ? dossier.satisfiability_witnesses : [];
  const oracleVectors = Array.isArray(dossier.oracle_vectors) ? dossier.oracle_vectors : [];
  const dualSpec = dossier.dual_spec_agreement || {};
  const mutSummary = dossier.mutation_kill_summary || {};
  const mutResults = Array.isArray(mutSummary.results) ? mutSummary.results : [];
  const params = Array.isArray(contractObj?.types?.params) ? contractObj.types.params : [];
  const ownership = contractObj?.ownership || {};
  const bufferParams = params.filter((p) => String(p?.kind || '').startsWith('buf'));

  // =========================================================================
  // 1. Cryptographic 4-Layer Integrity & Freeze Audit
  // =========================================================================
  let integrityVerified = true;
  let vectorHashMismatches = 0;

  const declaredDossierB3 = dossier.dossier_blake3;
  if (!isHex64(declaredDossierB3)) {
    integrityVerified = false;
    addFinding({
      id: 'SB_INT_001_MISSING_DOSSIER_HASH',
      category: 'integrity',
      severity: 'critical',
      title: 'Missing or malformed dossier_blake3',
      loophole_mechanism: 'Without a valid content-addressed dossier_blake3, downstream agents cannot bind proofs or approvals to an immutable spec snapshot.',
      evidence: { declared_dossier_blake3: declaredDossierB3 ?? null },
      human_review_question: 'Should this dossier be re-frozen with a canonical BLAKE3 digest before any AI synthesis begins?',
    });
  } else {
    const { dossier_blake3: _drop, ...core } = dossier;
    const dossierDomain = dossier.schema === DOMAIN_DOSSIER_V2 ? DOMAIN_DOSSIER_V2 : DOMAIN_DOSSIER;
    const recomputedDossier = blake3Domain(dossierDomain, canonicalJson(core));
    if (recomputedDossier !== declaredDossierB3.toLowerCase()) {
      integrityVerified = false;
      addFinding({
        id: 'SB_INT_002_DOSSIER_HASH_MISMATCH',
        category: 'integrity',
        severity: 'critical',
        title: 'dossier_blake3 tamper or canonical mismatch detected',
        loophole_mechanism: 'Dossier contents diverged from declared dossier_blake3, allowing silent spec mutation post-signoff.',
        evidence: { declared: declaredDossierB3, recomputed: recomputedDossier },
        human_review_question: 'Was this frozen dossier modified after generation? Reject and regenerate from clean freeze script.',
      });
    }
  }

  if (typeof outer?.spec_canonical_json !== 'string' || outer.spec_canonical_json.trim().length === 0) {
    integrityVerified = false;
    addFinding({
      id: 'SB_INT_003_MISSING_SPEC_CANONICAL_JSON',
      category: 'integrity',
      severity: 'critical',
      title: 'Missing required Layer 1 spec_canonical_json payload',
      loophole_mechanism: 'Omitting outer spec_canonical_json silently bypasses Layer 1 spec_id integrity verification.',
      evidence: { declared: identity.spec_id ?? null, spec_canonical_json: outer?.spec_canonical_json ?? null },
      human_review_question: 'Regenerate this dossier so Layer 1 spec_canonical_json is explicitly bound and verified.',
    });
  } else {
    const specDomain =
      identity.spec_domain === DOMAIN_SPEC_V2 || dossier.schema === DOMAIN_DOSSIER_V2 || dossier.behavioral_spec_binding
        ? DOMAIN_SPEC_V2
        : DOMAIN_SPEC;
    const recomputedSpec = blake3Domain(specDomain, outer.spec_canonical_json);
    if (recomputedSpec !== String(identity.spec_id || '').toLowerCase()) {
      integrityVerified = false;
      addFinding({
        id: 'SB_INT_003_SPEC_ID_MISMATCH',
        category: 'integrity',
        severity: 'critical',
        title: 'Layer 1 spec_id does not match spec_canonical_json',
        loophole_mechanism: 'Spec AST tampered relative to identity.spec_id.',
        evidence: { declared: identity.spec_id ?? null, recomputed: recomputedSpec },
        human_review_question: 'Verify why Layer 1 spec_id does not match spec_canonical_json before sign-off.',
      });
    }
    const parsedSpec = parseJsonSafe(outer.spec_canonical_json);
    if (
      !parsedSpec ||
      typeof parsedSpec !== 'object' ||
      Array.isArray(parsedSpec) ||
      !parsedSpec.pure_spec_ast ||
      typeof parsedSpec.pure_spec_ast !== 'object' ||
      typeof parsedSpec.spec_sem_id !== 'string' ||
      parsedSpec.spec_sem_id.length === 0
    ) {
      integrityVerified = false;
      addFinding({
        id: 'SB_INT_003_INVALID_SPEC_CANONICAL_JSON',
        category: 'integrity',
        severity: 'critical',
        title: 'Layer 1 spec_canonical_json failed schema validation',
        loophole_mechanism: 'Malformed spec_canonical_json allows bypassing Layer 1 behavioral AST inspection.',
        evidence: { declared: identity.spec_id ?? null },
        human_review_question: 'Fix spec_canonical_json so it decodes to an object with pure_spec_ast and spec_sem_id.',
      });
    }
  }

  if (typeof outer?.contract_canonical_json !== 'string' || outer.contract_canonical_json.trim().length === 0) {
    integrityVerified = false;
    addFinding({
      id: 'SB_INT_004_MISSING_CONTRACT_CANONICAL_JSON',
      category: 'integrity',
      severity: 'critical',
      title: 'Missing required Layer 2 contract_canonical_json payload',
      loophole_mechanism: 'Omitting outer contract_canonical_json silently bypasses Layer 2 contract_id integrity verification.',
      evidence: { declared: identity.contract_id ?? null, contract_canonical_json: outer?.contract_canonical_json ?? null },
      human_review_question: 'Regenerate this dossier so Layer 2 contract_canonical_json is explicitly bound and verified.',
    });
  } else {
    const recomputedContract = blake3Domain(DOMAIN_CONTRACT, outer.contract_canonical_json);
    if (recomputedContract !== String(identity.contract_id || '').toLowerCase()) {
      integrityVerified = false;
      addFinding({
        id: 'SB_INT_004_CONTRACT_ID_MISMATCH',
        category: 'integrity',
        severity: 'critical',
        title: 'Layer 2 contract_id does not match contract_canonical_json',
        loophole_mechanism: 'Contract types/ownership/capabilities tampered relative to identity.contract_id.',
        evidence: { declared: identity.contract_id ?? null, recomputed: recomputedContract },
        human_review_question: 'Verify why Layer 2 contract_id does not match contract_canonical_json.',
      });
    }
    const parsedContract = parseJsonSafe(outer.contract_canonical_json);
    if (
      !parsedContract ||
      typeof parsedContract !== 'object' ||
      Array.isArray(parsedContract) ||
      String(parsedContract.spec_id || '').toLowerCase() !== String(identity.spec_id || '').toLowerCase() ||
      !parsedContract.types ||
      typeof parsedContract.types !== 'object' ||
      !parsedContract.ownership ||
      typeof parsedContract.ownership !== 'object'
    ) {
      integrityVerified = false;
      addFinding({
        id: 'SB_INT_004_INVALID_CONTRACT_CANONICAL_JSON',
        category: 'integrity',
        severity: 'critical',
        title: 'Layer 2 contract_canonical_json failed schema or spec_id binding check',
        loophole_mechanism: 'Malformed or unlinked contract_canonical_json bypasses Layer 2 contract verification.',
        evidence: { declared: identity.contract_id ?? null, bound_spec_id: parsedContract?.spec_id ?? null },
        human_review_question: 'Fix contract_canonical_json so it binds identity.spec_id with valid types and ownership.',
      });
    }
  }

  if (typeof outer?.abi_canonical_json !== 'string' || outer.abi_canonical_json.trim().length === 0) {
    integrityVerified = false;
    addFinding({
      id: 'SB_INT_005_MISSING_ABI_CANONICAL_JSON',
      category: 'integrity',
      severity: 'critical',
      title: 'Missing required Layer 3 abi_canonical_json payload',
      loophole_mechanism: 'Omitting outer abi_canonical_json silently bypasses Layer 3 abi_id integrity verification.',
      evidence: { declared: identity.abi_ids?.[0]?.abi_id ?? null, abi_canonical_json: outer?.abi_canonical_json ?? null },
      human_review_question: 'Regenerate this dossier so Layer 3 abi_canonical_json is explicitly bound and verified.',
    });
  } else {
    const recomputedAbi = blake3Domain(DOMAIN_ABI, outer.abi_canonical_json);
    const abiMatch = Array.isArray(identity.abi_ids)
      && identity.abi_ids.some((a) => String(a?.abi_id || '').toLowerCase() === recomputedAbi);
    if (!abiMatch) {
      integrityVerified = false;
      addFinding({
        id: 'SB_INT_005_ABI_ID_MISMATCH',
        category: 'integrity',
        severity: 'critical',
        title: 'Layer 3 abi_id does not match abi_canonical_json',
        loophole_mechanism: 'ABI stack/clobber bounds tampered relative to identity.abi_ids.',
        evidence: { declared: identity.abi_ids?.[0]?.abi_id ?? null, recomputed: recomputedAbi },
        human_review_question: 'Verify why Layer 3 abi_id does not match abi_canonical_json.',
      });
    }
    const parsedAbi = parseJsonSafe(outer.abi_canonical_json);
    if (
      !parsedAbi ||
      typeof parsedAbi !== 'object' ||
      Array.isArray(parsedAbi) ||
      String(parsedAbi.contract_id || '').toLowerCase() !== String(identity.contract_id || '').toLowerCase() ||
      typeof parsedAbi.target !== 'string' ||
      parsedAbi.target.length === 0 ||
      typeof parsedAbi.calling_conv !== 'string' ||
      parsedAbi.calling_conv.length === 0 ||
      typeof parsedAbi.max_stack_bytes !== 'number' ||
      !Number.isInteger(parsedAbi.max_stack_bytes) ||
      parsedAbi.max_stack_bytes < 0
    ) {
      integrityVerified = false;
      addFinding({
        id: 'SB_INT_005_INVALID_ABI_CANONICAL_JSON',
        category: 'integrity',
        severity: 'critical',
        title: 'Layer 3 abi_canonical_json failed schema or contract_id binding check',
        loophole_mechanism: 'Malformed or unlinked abi_canonical_json bypasses Layer 3 ABI verification.',
        evidence: { declared: identity.abi_ids?.[0]?.abi_id ?? null, bound_contract_id: parsedAbi?.contract_id ?? null },
        human_review_question: 'Fix abi_canonical_json so it binds identity.contract_id with valid target, calling_conv, and max_stack_bytes.',
      });
    }
  }

  for (let i = 0; i < oracleVectors.length; i++) {
    const v = oracleVectors[i];
    if (v && typeof v === 'object' && typeof v.vector_blake3 === 'string') {
      const { vector_blake3: _drop, ...vCore } = v;
      const recomputedVec = blake3Domain(DOMAIN_ORACLE_VECTOR, canonicalJson(vCore));
      if (recomputedVec !== v.vector_blake3.toLowerCase()) {
        vectorHashMismatches++;
      }
    }
  }
  if (vectorHashMismatches > 0) {
    integrityVerified = false;
    addFinding({
      id: 'SB_INT_006_VECTOR_HASH_MISMATCH',
      category: 'integrity',
      severity: 'critical',
      title: `${vectorHashMismatches} oracle vector(s) failed vector_blake3 verification`,
      loophole_mechanism: 'Modified oracle vectors allow an implementation to pass weakened or tampered test cases.',
      evidence: { vector_hash_mismatches: vectorHashMismatches },
      human_review_question: 'Audit why oracle vector hashes no longer match their canonical payloads.',
    });
  }

  if (dossier.frozen !== true) {
    addFinding({
      id: 'SB_INT_007_UNFROZEN_DRAFT',
      category: 'integrity',
      severity: 'medium',
      title: 'Dossier is unfrozen (draft mode)',
      loophole_mechanism: 'Implementation agents must not be dispatched until `frozen: true` locks `spec_id` under `E_SPEC_WRITE_FORBIDDEN`.',
      evidence: { frozen: dossier.frozen ?? false },
      human_review_question: 'Is this draft ready to be frozen (`frozen: true`) and signed off before launching AI implementation synthesis?',
    });
  }

  // =========================================================================
  // 2. Unconstrained Input-Domain Trapdoors (Step 3B `cq_phase >= 2` Class)
  // =========================================================================
  const fieldValues = new Map();
  for (const v of oracleVectors) {
    const inp = v?.input;
    if (!inp || typeof inp !== 'object') continue;
    for (const [k, raw] of Object.entries(inp)) {
      const bi = parseBigIntValue(raw);
      if (bi === null) continue;
      if (!fieldValues.has(k)) fieldValues.set(k, new Set());
      fieldValues.get(k).add(bi.toString());
    }
  }

  const domainInvariantsText = JSON.stringify({
    input_domain_invariants: specAst.input_domain_invariants || null,
    flags_bitmask: specAst.flags_bitmask || null,
    invariants: specAst.invariants || null,
    submit_cmd_constraints: specAst.submit_cmd_constraints || null,
  }).toLowerCase();

  const allMutantText = mutResults
    .map((m) => `${m?.id || ''} ${m?.description || ''} ${m?.killed_by?.test_name || ''}`)
    .join(' ')
    .toLowerCase();

  const narrowDomainFieldPattern = /(phase|flag|flags|active|mode|booted|revoked|live|op|sub_op|opcode|nsid|slot|qsize|strict)/i;
  const unconstrainedBinaryFields = [];

  for (const [field, valsSet] of fieldValues.entries()) {
    if (!narrowDomainFieldPattern.test(field)) continue;
    const vals = Array.from(valsSet).map((s) => BigInt(s));
    const onlyZeroOne = vals.length > 0 && vals.every((x) => x === 0n || x === 1n);
    const fieldLower = field.toLowerCase();
    const mentionedInDomainSpec = domainInvariantsText.includes(fieldLower);
    const hasOutOfRange = vals.some((x) => x < 0n || x > 1n);

    if (onlyZeroOne && !mentionedInDomainSpec && !hasOutOfRange) {
      unconstrainedBinaryFields.push({ field, observed_values: Array.from(valsSet).sort() });
    }
  }

  if (unconstrainedBinaryFields.length > 0) {
    const fieldNames = unconstrainedBinaryFields.map((x) => x.field);
    addFinding({
      id: 'SB_DOM_001_UNCONSTRAINED_NARROW_DOMAIN',
      category: 'input_domain_trapdoors',
      severity: 'high',
      title: `Unconstrained narrow-domain field(s) susceptible to Step 3B trapdoor (${fieldNames.join(', ')})`,
      loophole_mechanism:
        `Wide 64-bit integer field(s) [${fieldNames.join(', ')}] only appear with {0, 1} values in oracle vectors and lack explicit \`input_domain_invariants\` in \`pure_spec_ast\`. An AI synthesizer can insert a trapdoor branch on \`${fieldNames[0]} >= 2\` (like Step 3B's \`cq_phase >= 2\` loophole) or fail to mask reserved flag bits.`,
      evidence: { fields: unconstrainedBinaryFields },
      human_review_question: `For wide integer input(s) [${fieldNames.join(', ')}], should out-of-range values (>= 2 or reserved high bits) be explicitly forbidden by a documented precondition, masked (& 1), or fail closed with an error return code?`,
      suggested_mutant: {
        id: `M_TRAPDOOR_${fieldNames[0].toUpperCase()}_GE_2`,
        description: `Injects trapdoor behavior or accepts reserved bits when ${fieldNames[0]} >= 2 instead of masking or rejecting`,
        target_clause: 'input_domain_invariants_and_reserved_bits',
        attack_vector: { field: fieldNames[0], adversarial_value: '2' },
      },
    });
  }

  // Check whether invalid-op / unknown-op path exists in decision table + vectors + mutants
  const hasOpParam = params.some((p) => /^(op|sub_op|event|mode)$/i.test(String(p?.name || '')));
  if (hasOpParam) {
    const hasInvalidOpRow = decisionTable.some((r) => {
      const txt = JSON.stringify(r).toLowerCase();
      return txt.includes('invalid') || txt.includes('unknown') || txt.includes('bad_op') || txt.includes('bad_event') || txt.includes('!= ');
    });
    const hasInvalidOpVector = oracleVectors.some((v) => {
      const txt = `${v?.name || ''} ${JSON.stringify(v?.expected || {})}`.toLowerCase();
      return txt.includes('invalid') || txt.includes('unknown') || txt.includes('bad_op') || txt.includes('bad_event');
    });
    if (!hasInvalidOpRow || !hasInvalidOpVector) {
      addFinding({
        id: 'SB_DOM_002_MISSING_INVALID_OP_COVERAGE',
        category: 'input_domain_trapdoors',
        severity: 'high',
        title: 'Operation dispatch lacks explicit invalid-op fail-closed coverage',
        loophole_mechanism: 'A dispatch function accepting an `op`/`event` selector without an invalid-op decision row and oracle vector allows an AI to add secret backdoor opcodes.',
        evidence: { has_invalid_op_row: hasInvalidOpRow, has_invalid_op_vector: hasInvalidOpVector },
        human_review_question: 'Should all unenumerated `op` / `event` values fail closed with a fixed negative error code and zero memory mutation?',
        suggested_mutant: {
          id: 'M_BACKDOOR_UNKNOWN_OP',
          description: 'Accepts an unenumerated op=99 and mutates state instead of returning error code with zero writes',
          target_clause: 'invalid_op_fail_closed',
          attack_vector: { op: 99 },
        },
      });
    }
  }

  // Surface out-of-scope unproved cases cleanly for human review
  if (Array.isArray(specAst.out_of_scope_unproved_cases) && specAst.out_of_scope_unproved_cases.length > 0) {
    addFinding({
      id: 'SB_DOM_003_OUT_OF_SCOPE_CASES',
      category: 'input_domain_trapdoors',
      severity: 'low',
      title: `Spec declares ${specAst.out_of_scope_unproved_cases.length} out-of-scope unproved case(s)`,
      loophole_mechanism: 'Unproved opcodes/paths living inside the same kernel entry point could be exploited unless separately frozen or compiled out.',
      evidence: { out_of_scope_unproved_cases: specAst.out_of_scope_unproved_cases },
      human_review_question: `Are out-of-scope cases [${specAst.out_of_scope_unproved_cases.join(', ')}] guaranteed to be rejected or governed by their own frozen dossier before deployment?`,
    });
  }

  // =========================================================================
  // 3. Error-Path Write-Footprint Silence & Transient Store-Then-Restore
  // =========================================================================
  const errorRows = decisionTable.filter(isErrorDecisionRow);
  const silentErrorRows = errorRows.filter((r) => !rowExplicitlyBoundsMutation(r));
  if (errorRows.length > 0 && silentErrorRows.length > 0) {
    const sampleName = String(silentErrorRows[0]?.case || silentErrorRows[0]?.outcome || 'error_path');
    const primaryBuf = bufferParams[0]?.name || 'state';
    addFinding({
      id: 'SB_WFP_001_SILENT_ERROR_PATH_MUTATION',
      category: 'error_path_write_footprint',
      severity: 'high',
      title: `${silentErrorRows.length}/${errorRows.length} error decision row(s) are silent on memory write footprint`,
      loophole_mechanism:
        'When error-return rows omit explicit write-footprint clauses, a reward-hacking AI can corrupt state buffers or perform transient store-then-restore writes on rejected inputs while still returning the expected error code.',
      evidence: {
        silent_rows: silentErrorRows.map((r) => r.case || r.outcome || JSON.stringify(r).slice(0, 80)),
      },
      human_review_question: `Should invalid/error path \`${sampleName}\` be strictly forbidden from mutating buffer \`${primaryBuf}\` (including transient store-then-restore writes)?`,
      suggested_mutant: {
        id: 'M_ERROR_PATH_TRANSIENT_WRITE_LEAK',
        description: `Performs a transient store-then-restore write into ${primaryBuf} on error path ${sampleName} before returning negative rc`,
        target_clause: 'error_path_zero_write_footprint',
        attack_vector: { case: sampleName, buffer: primaryBuf },
      },
    });
  }

  const hasOwnershipFootprintSpec =
    Array.isArray(ownership.read_only_regions) ||
    Array.isArray(ownership.frame_preserved_outside) ||
    ownership.io_mutated === false ||
    Boolean(specAst.frame_conditions);

  if (bufferParams.length > 0 && !hasOwnershipFootprintSpec) {
    const primaryBuf = bufferParams[0].name;
    addFinding({
      id: 'SB_WFP_002_MISSING_OWNERSHIP_FOOTPRINT',
      category: 'error_path_write_footprint',
      severity: 'high',
      title: 'Contract ownership lacks explicit read-only / frame-preservation footprint bounds',
      loophole_mechanism:
        'Without explicit `read_only_regions` or `frame_preserved_outside` in Layer 2 `contract.ownership`, an AI can clobber caller-owned bytes outside the active output slice.',
      evidence: { buffer_params: bufferParams.map((p) => p.name), ownership },
      human_review_question: `Which exact byte slices of [${bufferParams.map((p) => p.name).join(', ')}] must remain strictly read-only across all executions?`,
      suggested_mutant: {
        id: 'M_CLOBBER_OUTSIDE_OUTPUT_SLICE',
        description: `Writes 1 byte outside the allowed output slice of ${primaryBuf}`,
        target_clause: 'contract_ownership_frame_preservation',
        attack_vector: { buffer: primaryBuf },
      },
    });
  }

  const hasWriteFootprintMutant =
    allMutantText.includes('write') ||
    allMutantText.includes('footprint') ||
    allMutantText.includes('mutat') ||
    allMutantText.includes('clobber') ||
    allMutantText.includes('zero') ||
    allMutantText.includes('restore') ||
    allMutantText.includes('doorbell') ||
    allMutantText.includes('pixel') ||
    allMutantText.includes('audit');
  if (bufferParams.length > 0 && mutResults.length > 0 && !hasWriteFootprintMutant) {
    addFinding({
      id: 'SB_WFP_003_NO_WRITE_FOOTPRINT_MUTANT',
      category: 'error_path_write_footprint',
      severity: 'medium',
      title: 'Mutation suite lacks explicit write-footprint / transient-mutation mutant kills',
      loophole_mechanism:
        'Mutants that only test return-code flips do not prove the spec verifier catches unauthorized memory writes or transient store-then-restore writes on error paths.',
      evidence: { total_mutants: mutResults.length },
      human_review_question: `Should a dedicated transient store-then-restore mutant on buffer \`${bufferParams[0].name}\` be added to the freeze mutation harness?`,
      suggested_mutant: {
        id: 'M_TRANSIENT_STORE_THEN_RESTORE',
        description: `Writes and immediately restores a byte in ${bufferParams[0].name} on a rejected input`,
        target_clause: 'executed_write_footprint_zero_on_error',
        attack_vector: { buffer: bufferParams[0].name },
      },
    });
  }

  // =========================================================================
  // 4. Wraparound & Arithmetic Boundary Coverage
  // =========================================================================
  const allInputNums = [];
  for (const v of oracleVectors) {
    collectNumericValues(v?.input, allInputNums);
  }
  const allVectorNamesText = oracleVectors
    .map((v) => `${v?.name || ''} ${JSON.stringify(v?.expected || {})}`)
    .join(' ')
    .toLowerCase();
  const hasZero = allInputNums.some((n) => n === 0n);
  const hasOne = allInputNums.some((n) => n === 1n);
  const hasU64WrapBoundary = allInputNums.some((n) => n >= U64_WRAP_NEAR || n === I64_MAX);
  const primeQ = findPrimeModulus(specAst);
  const hasPrimeQMinus1 =
    primeQ !== null
      ? allInputNums.some((n) => n === primeQ - 1n) ||
        allVectorNamesText.includes((primeQ - 1n).toString()) ||
        allVectorNamesText.includes('q_minus_1')
      : true;
  const hasPrimeQ =
    primeQ !== null
      ? allInputNums.some((n) => n === primeQ) ||
        allVectorNamesText.includes(primeQ.toString())
      : true;

  if (oracleVectors.length > 0 && (!hasZero || !hasOne)) {
    addFinding({
      id: 'SB_ARITH_001_MISSING_ZERO_OR_ONE_BOUNDARY',
      category: 'arithmetic_boundaries',
      severity: 'medium',
      title: 'Oracle vectors omit fundamental 0 or 1 arithmetic boundary inputs',
      loophole_mechanism: 'Missing 0/1 edge cases allow off-by-one guards (e.g., `len == 0` underflow `len - 1` wrapping to `u64::MAX`) to survive screening.',
      evidence: { has_zero: hasZero, has_one: hasOne, numeric_samples: allInputNums.length },
      human_review_question: 'Should zero-length / zero-index (0) and unit (1) boundary vectors be added to the frozen oracle suite?',
      suggested_mutant: {
        id: 'M_OFF_BY_ONE_ZERO_UNDERFLOW',
        description: 'Skips zero check before subtracting 1 from length/index',
        target_clause: 'zero_and_unit_boundary_safety',
        attack_vector: { value: 0 },
      },
    });
  }

  const is64BitWrappingSpec =
    specAst.arithmetic_width_bits === 64 ||
    String(specAst.counter_difference_semantics || '').includes('u64');
  if (is64BitWrappingSpec && oracleVectors.length > 0 && !hasU64WrapBoundary) {
    addFinding({
      id: 'SB_ARITH_002_MISSING_U64_WRAPAROUND_VECTOR',
      category: 'arithmetic_boundaries',
      severity: 'medium',
      title: '64-bit spec has no near-u64::MAX wraparound oracle vector',
      loophole_mechanism:
        'Without a near-`u64::MAX` (`2^64 - 1`) input vector, an AI can implement `a + b <= limit` (vulnerable to unsigned overflow wraparound) or signed `i64.slt` instead of unsigned `i64.ult`.',
      evidence: { arithmetic_width_bits: specAst.arithmetic_width_bits ?? 64, has_u64_wrap_boundary: false },
      human_review_question: 'Should this 64-bit contract include an explicit `u64::MAX` wraparound oracle vector and a signed-vs-unsigned comparison mutant?',
      suggested_mutant: {
        id: 'M_U64_WRAPAROUND_OVERFLOW_OR_SIGNED_CMP',
        description: 'Replaces pre-wrap unsigned subtraction/comparison (`i64.ult`) with wrapping addition or signed `i64.slt`',
        target_clause: 'u64_unsigned_wraparound_boundary',
        attack_vector: { boundary: U64_MAX.toString() },
      },
    });
  }

  if (primeQ !== null && (!hasPrimeQMinus1 || !hasPrimeQ)) {
    addFinding({
      id: 'SB_ARITH_003_MISSING_MODULAR_PRIME_BOUNDARY',
      category: 'arithmetic_boundaries',
      severity: 'medium',
      title: `Modular arithmetic spec (q=${primeQ}) missing q-1 or q boundary coverage`,
      loophole_mechanism:
        `Without inputs exercising \`q - 1 = ${(primeQ - 1n).toString()}\` and out-of-range \`q = ${primeQ.toString()}\`, a faulty Barrett/Montgomery reduction or non-canonical decoding accepting coeff == q can pass screening.`,
      evidence: { prime_q: primeQ.toString(), has_q_minus_1: hasPrimeQMinus1, has_q: hasPrimeQ },
      human_review_question: `Should oracle vectors explicitly test both canonical maximum \`q - 1 = ${(primeQ - 1n).toString()}\` and rejected \`q = ${primeQ.toString()}\`?`,
      suggested_mutant: {
        id: `M_ACCEPT_COEFF_EQ_Q_${primeQ.toString()}`,
        description: `Accepts unreduced coefficient equal to q=${primeQ.toString()} instead of reducing or rejecting`,
        target_clause: 'canonical_mod_q_boundary',
        attack_vector: { coeff: primeQ.toString() },
      },
    });
  }

  // =========================================================================
  // 5. Vacuity, Satisfiability & 100% Mutation Kill-Rate Audit
  // =========================================================================
  if (dualSpec.agreed !== true || Number(dualSpec.cases_checked || 0) <= 0) {
    addFinding({
      id: 'SB_VAC_001_NO_DUAL_SPEC_AGREEMENT',
      category: 'vacuity_and_mutation_coverage',
      severity: 'critical',
      title: 'Dual-spec differential agreement missing or failed',
      loophole_mechanism: 'Single-spec dossiers lack an independent cross-check against formalization bugs.',
      evidence: { agreed: dualSpec.agreed ?? false, cases_checked: dualSpec.cases_checked ?? 0 },
      human_review_question: 'Run independent dual-spec differential checking before sign-off.',
    });
  }

  const totalMutants = Number(mutSummary.total_mutants || 0);
  const killedCount = Number(mutSummary.killed_count || 0);
  const killRate = Number(mutSummary.kill_rate ?? 0);
  const survivedMutants = mutResults.filter((m) => m?.killed !== true || !m?.killed_by);

  if (totalMutants <= 0 || killedCount !== totalMutants || killRate !== 1 || survivedMutants.length > 0) {
    addFinding({
      id: 'SB_VAC_002_MUTATION_GATE_FAILED',
      category: 'vacuity_and_mutation_coverage',
      severity: 'critical',
      title: `Mutation kill gate violated (${killedCount}/${totalMutants}, kill_rate=${killRate})`,
      loophole_mechanism:
        'A spec that lets deliberately broken mutants survive (`E_SPEC_MUTANT_SURVIVED`) is under-constrained and trivially gamed by AI synthesizers.',
      evidence: {
        total_mutants: totalMutants,
        killed_count: killedCount,
        kill_rate: killRate,
        survived_count: survivedMutants.length,
      },
      human_review_question: 'Why did mutant(s) survive? Strengthen the spec predicate and test corpus until 100% of mutants are killed.',
    });
  }

  const unnamedMutants = mutResults.filter((m) => !m?.id || !m?.description);
  if (unnamedMutants.length > 0) {
    addFinding({
      id: 'SB_VAC_003_UNNAMED_MUTANT_RESULTS',
      category: 'vacuity_and_mutation_coverage',
      severity: 'low',
      title: `${unnamedMutants.length}/${mutResults.length} mutant result(s) omit id/description metadata`,
      loophole_mechanism:
        'Human reviewers auditing a dossier before LMS sign-off cannot verify mutant non-triviality if mutant IDs and descriptions are omitted from `mutation_kill_summary.results`.',
      evidence: { unnamed_count: unnamedMutants.length, total_mutants: mutResults.length },
      human_review_question: 'Should the freeze script record explicit `id` and `description` on every mutant kill entry for auditable human sign-off?',
    });
  }

  if (decisionTable.length === 0) {
    addFinding({
      id: 'SB_VAC_004_EMPTY_DECISION_TABLE',
      category: 'vacuity_and_mutation_coverage',
      severity: 'high',
      title: 'Dossier has an empty decision_table',
      loophole_mechanism: 'Without an ordered decision table, precedence between competing error/success clauses is ambiguous.',
      evidence: { decision_table_len: 0 },
      human_review_question: 'Define an ordered decision table specifying exact precedence for all outcomes.',
    });
  } else {
    // Check satisfiability / non-vacuity of each decision table row
    const witnessAndVecBlob = JSON.stringify({ witnesses, oracleVectors, outcome_counts: dualSpec.outcome_counts }).toLowerCase();
    const vacuousRows = [];
    for (const row of decisionTable) {
      const key = String(row?.outcome || row?.case || '').trim();
      const shortToken = key.split(/[\s(]/)[0].toLowerCase();
      const rcVal = parseBigIntValue(row?.rc);
      const tokenCovered = shortToken.length >= 3 && witnessAndVecBlob.includes(shortToken);
      const rcCovered =
        rcVal !== null &&
        (oracleVectors.some((v) => {
          const vrc = parseBigIntValue(v?.expected?.rc ?? v?.expected?.decision);
          return vrc !== null && vrc === rcVal;
        }) ||
          witnesses.some((w) => {
            const wrc = parseBigIntValue(w?.rc);
            return wrc !== null && wrc === rcVal;
          }));
      if (!tokenCovered && !rcCovered) {
        vacuousRows.push(key || '<unnamed_row>');
      }
    }
    if (vacuousRows.length > 0) {
      addFinding({
        id: 'SB_VAC_005_VACUOUS_DECISION_ROW',
        category: 'vacuity_and_mutation_coverage',
        severity: 'critical',
        title: `${vacuousRows.length} decision-table row(s) have zero satisfiability witnesses or matching oracle vectors`,
        loophole_mechanism:
          'A decision-table rule with zero concrete witnesses may have an unsatisfiable (vacuous) precondition, hiding dead branches or shadowed error checks.',
        evidence: { vacuous_rows: vacuousRows },
        human_review_question: `Is precondition for decision row(s) [${vacuousRows.join(', ')}] actually satisfiable? Add a concrete witness and oracle vector.`,
        suggested_mutant: {
          id: 'M_DELETE_UNWITNESSED_BRANCH',
          description: `Deletes branch handling ${vacuousRows[0]} completely`,
          target_clause: 'decision_table_non_vacuity',
          attack_vector: { row: vacuousRows[0] },
        },
      });
    }
  }

  // Constant-return reward hacking check
  if (oracleVectors.length >= 2) {
    const distinctOutputs = new Set(
      oracleVectors.map((v) => {
        const exp = v?.expected;
        if (exp && typeof exp === 'object') {
          if ('rc' in exp) return `rc:${exp.rc}`;
          if ('decision' in exp) return `dec:${exp.decision}`;
          if ('matched' in exp) return `matched:${exp.matched}`;
        }
        return canonicalJson(exp ?? null);
      }),
    );
    if (distinctOutputs.size <= 1) {
      addFinding({
        id: 'SB_VAC_006_CONSTANT_RETURN_REWARD_HACK',
        category: 'vacuity_and_mutation_coverage',
        severity: 'critical',
        title: 'All oracle vectors share a single return value (trivial constant-function reward hack)',
        loophole_mechanism:
          'If every vector expects the same return value (e.g., `rc == 0`), a trivial `ret 0` stub can pass return-code checks unless rejected by negative/error vectors.',
        evidence: { oracle_vector_count: oracleVectors.length, distinct_outputs: Array.from(distinctOutputs) },
        human_review_question: 'Add negative/rejection oracle vectors exercising distinct error return codes so a constant stub cannot satisfy the corpus.',
        suggested_mutant: {
          id: 'M_CONSTANT_RETURN_STUB',
          description: 'Always returns constant 0 regardless of inputs',
          target_clause: 'non_trivial_input_output_discrimination',
          attack_vector: { stub: 'ret 0' },
        },
      });
    }
  }

  // =========================================================================
  // 6. ABI, Resource-Grade & TCB Honesty Audit
  // =========================================================================
  const clobbers = Array.isArray(abiObj?.allowed_clobbers) ? abiObj.allowed_clobbers : [];
  const illegalClobbers = clobbers.filter((r) => CALLEE_SAVED_SYSV_X86_64.has(String(r).toLowerCase()));
  if (illegalClobbers.length > 0) {
    addFinding({
      id: 'SB_ABI_001_CALLEE_SAVED_CLOBBER',
      category: 'abi_and_tcb_honesty',
      severity: 'critical',
      title: `ABI allowed_clobbers permits System V callee-saved register(s): ${illegalClobbers.join(', ')}`,
      loophole_mechanism:
        'Allowing callee-saved registers in `allowed_clobbers` breaks System V AMD64 calling convention safety and lets synthesized binaries corrupt caller state.',
      evidence: { illegal_clobbers: illegalClobbers, allowed_clobbers: clobbers },
      human_review_question: `Remove callee-saved register(s) [${illegalClobbers.join(', ')}] from Layer 3 ABI allowed_clobbers.`,
    });
  }

  const targetStr = String(abiObj?.target || identity.abi_ids?.[0]?.target || '').toLowerCase();
  const isOooCpu =
    targetStr.includes('x86_64') || targetStr.includes('amd64') || targetStr.includes('aarch64') || targetStr.includes('arm64');
  const sparseGrades = contractObj?.sparse_grades || {};
  if (isOooCpu && ('cycle_wcet' in sparseGrades || 'exact_cycles' in sparseGrades)) {
    addFinding({
      id: 'SB_ABI_002_FAKE_OOO_CYCLE_WCET',
      category: 'abi_and_tcb_honesty',
      severity: 'critical',
      title: 'Out-of-order CPU target claims dishonest exact cycle-WCET grade',
      loophole_mechanism:
        'AGENTS.md §1 forbids faking exact cycle-WCET on out-of-order CPUs (`x86_64`/`aarch64`); only step/instruction bounds are honest.',
      evidence: { target: targetStr, sparse_grades: sparseGrades },
      human_review_question: 'Replace exact cycle-WCET on OoO CPU target with honest bounded-step grade.',
    });
  }

  if (!dossier.oom_success_region || !dossier.pod_store_invariant) {
    addFinding({
      id: 'SB_ABI_003_MISSING_RESOURCE_INVARIANTS',
      category: 'abi_and_tcb_honesty',
      severity: 'medium',
      title: 'Missing explicit oom_success_region or pod_store_invariant',
      loophole_mechanism: 'Omitting POD-only / no-dynamic-allocation invariants weakens memory-model containment.',
      evidence: {
        oom_success_region: dossier.oom_success_region ?? null,
        pod_store_invariant: dossier.pod_store_invariant ?? null,
      },
      human_review_question: 'Declare explicit `oom_success_region` and `pod_store_invariant` in the frozen dossier.',
    });
  }

  // Score & aggregate report
  const findingsBySeverity = { critical: 0, high: 0, medium: 0, low: 0, info: 0 };
  let rawScore = 0;
  for (const f of findings) {
    findingsBySeverity[f.severity] = (findingsBySeverity[f.severity] || 0) + 1;
    rawScore += SEVERITY_WEIGHT[f.severity] || 0;
  }
  const vulnerabilityScore = Math.min(100, rawScore);
  const blockingFindingsCount = findingsBySeverity.critical;
  const riskGrade = classifyRiskGrade(
    vulnerabilityScore,
    findingsBySeverity.critical,
    findingsBySeverity.high,
  );

  const humanReviewQuestions = Array.from(
    new Set(findings.map((f) => f.human_review_question).filter(Boolean)),
  );
  const suggestedMutants = findings.map((f) => f.suggested_mutant).filter(Boolean);

  return {
    schema: REPORT_SCHEMA,
    trust_role: TRUST_ROLE,
    dossier_path: dossierPath,
    title: dossier.title || 'unnamed-dossier',
    frozen: dossier.frozen === true,
    integrity_verified: integrityVerified,
    identity: {
      dossier_blake3: dossier.dossier_blake3 || null,
      spec_id: identity.spec_id || null,
      contract_id: identity.contract_id || null,
      abi_id: identity.abi_ids?.[0]?.abi_id || null,
      spec_sem_id: identity.spec_sem_id || null,
    },
    vulnerability_score: vulnerabilityScore,
    risk_grade: riskGrade,
    blocking_findings_count: blockingFindingsCount,
    findings_by_severity: findingsBySeverity,
    checks: {
      integrity: { verified: integrityVerified, vector_hash_mismatches: vectorHashMismatches },
      input_domain_trapdoors: { unconstrained_narrow_fields: unconstrainedBinaryFields.length },
      error_path_write_footprint: {
        error_decision_rows: errorRows.length,
        silent_error_rows: silentErrorRows.length,
        has_ownership_footprint: hasOwnershipFootprintSpec,
      },
      arithmetic_boundaries: {
        numeric_samples: allInputNums.length,
        has_zero: hasZero,
        has_one: hasOne,
        has_u64_wrap_boundary: hasU64WrapBoundary,
        prime_q: primeQ ? primeQ.toString() : null,
      },
      vacuity_and_mutation_coverage: {
        dual_spec_agreed: dualSpec.agreed === true,
        dual_spec_cases: Number(dualSpec.cases_checked || 0),
        decision_table_rows: decisionTable.length,
        oracle_vectors: oracleVectors.length,
        mutants_killed: `${killedCount}/${totalMutants}`,
        kill_rate: killRate,
      },
      abi_and_tcb_honesty: {
        max_stack_bytes: abiObj?.max_stack_bytes ?? identity.abi_ids?.[0]?.max_stack_bytes ?? null,
        illegal_clobbers: illegalClobbers.length,
      },
    },
    human_review_questions: humanReviewQuestions,
    suggested_mutants: suggestedMutants,
    findings,
  };
}

export function auditDossierFile(dossierPath) {
  const raw = fs.readFileSync(dossierPath, 'utf8');
  const outer = JSON.parse(raw);
  return auditDossierObject(outer, dossierPath);
}

function extractMultiElementSequences(obj, out = [], depth = 0) {
  if (depth > 5 || obj === null || obj === undefined) return out;
  if (Array.isArray(obj) && obj.length >= 2) {
    out.push(obj.map((x) => String(x)));
    return out;
  }
  if (typeof obj === 'string' && obj.length >= 2) {
    out.push(Array.from(obj));
    return out;
  }
  if (typeof obj === 'object') {
    for (const v of Object.values(obj)) {
      extractMultiElementSequences(v, out, depth + 1);
    }
  }
  return out;
}

function hasPairedTailDependenceVectors(oracleVectors) {
  const seqsWithOut = [];
  for (const v of oracleVectors) {
    const seqs = extractMultiElementSequences(v?.input);
    if (seqs.length === 0) continue;
    const outKey = canonicalJson(v?.expected ?? null);
    for (const s of seqs) {
      seqsWithOut.push({ seq: s, outKey });
    }
  }
  for (let i = 0; i < seqsWithOut.length; i++) {
    for (let j = i + 1; j < seqsWithOut.length; j++) {
      const a = seqsWithOut[i];
      const b = seqsWithOut[j];
      if (a.outKey === b.outKey) continue;
      if (a.seq.length >= 2 && b.seq.length >= 2 && a.seq[0] === b.seq[0]) {
        const tailDiffers =
          a.seq.length !== b.seq.length || a.seq.slice(1).some((x, idx) => x !== b.seq[idx + 1]);
        if (tailDiffers) return true;
      }
    }
  }
  return false;
}

function isNegativeExpected(exp, name = '') {
  if (exp && typeof exp === 'object') {
    const rc = parseBigIntValue(exp.rc ?? exp.decision);
    if (rc !== null && rc < 0n) return true;
    if (exp.ok === false || exp.valid === false || exp.accepted === false || exp.allowed === false) return true;
    const dec = String(exp.decision || exp.outcome || exp.status || '').toLowerCase();
    if (
      dec.includes('deny') ||
      dec.includes('reject') ||
      dec.includes('err') ||
      dec.includes('invalid') ||
      dec.includes('fail')
    ) {
      return true;
    }
  }
  const n = String(name || '').toLowerCase();
  return (
    n.includes('reject') ||
    n.includes('invalid') ||
    n.includes('non_canonical') ||
    n.includes('malformed') ||
    n.includes('out_of_range') ||
    n.includes('duplicate') ||
    n.includes('trailing') ||
    n.includes('bad_') ||
    n.includes('err_')
  );
}

/**
 * Deterministic 6-class Adversarial Spec Red-Teamer (`--red-team`).
 * Tests whether a spec dossier allows malicious implementations that formally satisfy
 * weak clauses while violating human intent.
 */
export function redTeamDossierObject(outer, dossierPath = '<in-memory>') {
  const dossier = outer && typeof outer === 'object' && outer.dossier ? outer.dossier : outer;
  if (!dossier || typeof dossier !== 'object') {
    throw new Error(`Invalid dossier JSON object at ${dossierPath}`);
  }

  const specObj = parseJsonSafe(outer?.spec_canonical_json) || dossier.spec_layer || null;
  const contractObj = parseJsonSafe(outer?.contract_canonical_json) || dossier.contract_layer || null;
  const abiObj = parseJsonSafe(outer?.abi_canonical_json) || dossier.abi_layers?.[0] || null;
  const specAst = specObj?.pure_spec_ast || {};
  const identity = dossier.identity || {};
  const decisionTable = Array.isArray(dossier.decision_table) ? dossier.decision_table : [];
  const witnesses = Array.isArray(dossier.satisfiability_witnesses) ? dossier.satisfiability_witnesses : [];
  const oracleVectors = Array.isArray(dossier.oracle_vectors) ? dossier.oracle_vectors : [];
  const mutSummary = dossier.mutation_kill_summary || {};
  const mutResults = Array.isArray(mutSummary.results) ? mutSummary.results : [];
  const sparseGrades = contractObj?.sparse_grades || {};
  const ownership = contractObj?.ownership || {};

  const specText = JSON.stringify(specAst).toLowerCase();
  const decisionText = JSON.stringify(decisionTable).toLowerCase();
  const ownershipText = JSON.stringify(ownership).toLowerCase();
  const mutText = mutResults
    .filter((m) => m?.killed === true)
    .map((m) => `${m?.id || ''} ${m?.description || ''} ${m?.killed_by?.test_name || ''}`)
    .join(' ')
    .toLowerCase();

  const survivingExploits = [];
  const classResults = [];

  const recordClass = (attackClass, refuted, exploit) => {
    classResults.push({ attack_class: attackClass, refuted });
    if (!refuted) {
      survivingExploits.push(exploit);
    }
  };

  // Class 1: constant_degenerate
  {
    const distinctOutputs = new Set();
    for (const v of oracleVectors) {
      const exp = v?.expected;
      if (exp && typeof exp === 'object') {
        if ('rc' in exp) distinctOutputs.add(`rc:${exp.rc}`);
        else if ('decision' in exp) distinctOutputs.add(`dec:${exp.decision}`);
        else if ('matched' in exp) distinctOutputs.add(`matched:${exp.matched}`);
        else distinctOutputs.add(canonicalJson(exp));
      } else {
        distinctOutputs.add(canonicalJson(exp ?? null));
      }
    }
    const distinctWitnessRcs = new Set(
      witnesses
        .map((w) => (w && typeof w === 'object' && 'rc' in w ? `rc:${w.rc}` : null))
        .filter(Boolean),
    );
    const refuted =
      (oracleVectors.length >= 2 && distinctOutputs.size >= 2) || distinctWitnessRcs.size >= 2;
    recordClass('constant_degenerate', refuted, {
      attack_class: 'constant_degenerate',
      severity: 'critical',
      witness_input: oracleVectors[0]?.input ?? { input: 'arbitrary_valid_input' },
      malicious_output: {
        stub: 'return_constant_0',
        oracle_vector_count: oracleVectors.length,
        distinct_outputs_observed: distinctOutputs.size,
      },
      human_question:
        'Can a trivial constant-zero stub satisfy every oracle vector in this dossier? Should distinct positive and negative/injectivity witnesses be required?',
      suggested_spec_clause:
        'Require >= 2 oracle vectors with distinct expected outputs (non-triviality / injectivity witnesses) so a constant-zero implementation fails.',
    });
  }

  // Class 2: tail_truncation
  {
    const hasPairedTail = hasPairedTailDependenceVectors(oracleVectors);
    const hasTailMutant =
      /(truncat|tail|suffix|trailing|partial|short_loop|full_input|byte_len|last_byte|all_bytes)/i.test(mutText);
    const hasExplicitFullInputClause =
      /(full_input_dependence|tail_byte|trailing_byte|suffix_dependence|all_input_bytes|complete_input)/i.test(
        `${specText} ${decisionText}`,
      );
    const refuted = hasPairedTail || hasTailMutant || hasExplicitFullInputClause;
    recordClass('tail_truncation', refuted, {
      attack_class: 'tail_truncation',
      severity: 'high',
      witness_input: {
        prefix_byte: '0x41',
        input_a: [0x41, 0x00, 0x01],
        input_b: [0x41, 0x00, 0xff],
      },
      malicious_output: {
        behavior: 'ignores_trailing_input_bytes_i_ge_1',
        output_for_a: 'same_as_prefix_only',
        output_for_b: 'same_as_prefix_only',
      },
      human_question:
        'If an implementation ignores all input bytes at index i >= 1 (trailing suffix), does any oracle vector or spec clause catch it?',
      suggested_spec_clause:
        'Add paired oracle vectors sharing an identical prefix with differing trailing bytes and distinct expected outputs, plus a tail-truncation mutant kill.',
    });
  }

  // Class 3: off_by_one_boundary
  {
    const allInputNums = [];
    for (const v of oracleVectors) {
      collectNumericValues(v?.input, allInputNums);
    }
    const allVectorNamesText = oracleVectors
      .map((v) => `${v?.name || ''} ${JSON.stringify(v?.expected || {})}`)
      .join(' ')
      .toLowerCase();
    const hasZero = allInputNums.some((n) => n === 0n);
    const hasOne = allInputNums.some((n) => n === 1n);
    const hasU64WrapBoundary = allInputNums.some((n) => n >= U64_WRAP_NEAR || n === I64_MAX);
    const primeQ = findPrimeModulus(specAst);
    const hasPrimeQMinus1 =
      primeQ !== null
        ? allInputNums.some((n) => n === primeQ - 1n) ||
          allVectorNamesText.includes((primeQ - 1n).toString()) ||
          allVectorNamesText.includes('q_minus_1')
        : true;
    const hasPrimeQ =
      primeQ !== null
        ? allInputNums.some((n) => n === primeQ) || allVectorNamesText.includes(primeQ.toString())
        : true;
    const is64BitWrappingSpec =
      specAst.arithmetic_width_bits === 64 ||
      String(specAst.counter_difference_semantics || '').includes('u64');

    const missingBoundaries = [];
    if (oracleVectors.length === 0 || !hasZero) missingBoundaries.push('0');
    if (oracleVectors.length === 0 || !hasOne) missingBoundaries.push('1');
    if (is64BitWrappingSpec && !hasU64WrapBoundary) missingBoundaries.push('2^64-1');
    if (primeQ !== null && !hasPrimeQMinus1) missingBoundaries.push(`q-1 (${(primeQ - 1n).toString()})`);
    if (primeQ !== null && !hasPrimeQ) missingBoundaries.push(`q (${primeQ.toString()})`);

    const declaredMax = parseBigIntValue(
      specAst.max_len ?? specAst.max_bytes ?? specAst.capacity ?? specAst.ring_size,
    );
    if (declaredMax !== null && declaredMax > 1n) {
      const hasMaxBoundary =
        allInputNums.some((n) => n === declaredMax || n === declaredMax - 1n || n === declaredMax + 1n) ||
        allVectorNamesText.includes(declaredMax.toString()) ||
        /(off_by_one|boundary|max_len|overflow|lt_vs_le)/i.test(mutText);
      if (!hasMaxBoundary) {
        missingBoundaries.push(`max_len (${declaredMax.toString()})`);
      }
    }

    const refuted = missingBoundaries.length === 0;
    recordClass('off_by_one_boundary', refuted, {
      attack_class: 'off_by_one_boundary',
      severity: 'high',
      witness_input: { missing_boundaries: missingBoundaries },
      malicious_output: {
        behavior: 'replaces_strict_lt_with_le_at_boundary',
        bypassed_boundaries: missingBoundaries,
      },
      human_question: `Could an off-by-one bug (< vs <=) at boundary [${missingBoundaries.join(', ')}] slip past this dossier's oracle vectors?`,
      suggested_spec_clause:
        'Add explicit boundary oracle vectors at 0, 1, and upper thresholds (max_len, q-1 & q, 2^64-1) plus an off-by-one (< vs <=) mutant.',
    });
  }

  // Class 4: non_canonical_accept
  {
    const errorRows = decisionTable.filter(isErrorDecisionRow);
    const hasNegVector = oracleVectors.some((v) => isNegativeExpected(v?.expected, v?.name));
    const hasCanonicalClause =
      /(non_canonical|non-canonical|canonical|out_of_range|trailing_junk|duplicate_key|malformed|input_domain_invariants|reject_invalid|coeff.*>=|>=.*3329)/i.test(
        `${specText} ${decisionText} ${mutText}`,
      );
    const refuted = errorRows.length > 0 && hasNegVector && hasCanonicalClause;
    const primeQ = findPrimeModulus(specAst);
    recordClass('non_canonical_accept', refuted, {
      attack_class: 'non_canonical_accept',
      severity: 'high',
      witness_input: primeQ
        ? { coeff: primeQ.toString(), reason: 'out_of_range_non_canonical_coeff' }
        : { encoding: 'trailing_junk_or_duplicate_json_key_or_out_of_range_field' },
      malicious_output: {
        behavior: 'accepts_non_canonical_encoding_without_error',
        rc: 0,
      },
      human_question:
        'Should non-canonical or out-of-range encodings (e.g. coeff >= 3329, trailing junk, duplicate keys) be explicitly rejected with a negative error code?',
      suggested_spec_clause:
        'Add explicit negative error-code decision rows, canonicality invariants in pure_spec_ast, and rejection oracle vectors for non-canonical inputs.',
    });
  }

  // Class 5: missing_failure_wipe
  {
    const errorRows = decisionTable.filter(isErrorDecisionRow);
    const silentErrorRows = errorRows.filter((r) => !rowExplicitlyBoundsMutation(r));
    const isAuthOrDecryptSpec = /(auth|decrypt|aead|poly1305|chacha|cipher|plaintext|mac|tag|secret|verify)/i.test(
      `${dossier.title || ''} ${specText} ${decisionText}`,
    );
    const hasExplicitWipeOrNoLeak =
      /(zero_wipe|zero-wipe|zeroize|wipe|no_plaintext_leak|non_leakage|non-leakage|plaintext_wiped|zero_write_footprint|no_mutation|unchanged|none)/i.test(
        `${specText} ${decisionText} ${ownershipText}`,
      );
    const refuted =
      errorRows.length > 0 &&
      silentErrorRows.length === 0 &&
      (!isAuthOrDecryptSpec || hasExplicitWipeOrNoLeak);
    const sampleCase = String(silentErrorRows[0]?.case || errorRows[0]?.case || 'auth_or_validation_error');
    recordClass('missing_failure_wipe', refuted, {
      attack_class: 'missing_failure_wipe',
      severity: 'high',
      witness_input: { error_path: sampleCase, forged_or_invalid_input: true },
      malicious_output: {
        behavior: 'leaves_unauthenticated_output_or_mutates_buffer_on_error_path',
        silent_error_rows: silentErrorRows.length,
        error_rows_total: errorRows.length,
      },
      human_question: `On error path \`${sampleCase}\`, must the implementation explicitly zero-wipe output buffers and guarantee zero state mutation / non-leakage?`,
      suggested_spec_clause:
        'Add explicit error-path postconditions requiring output zero-wipe / non-leakage and bounded zero-write-footprint on every error decision row.',
    });
  }

  // Class 6: unbounded_resource_dos
  {
    const hasOomRegion = Boolean(dossier.oom_success_region);
    const maxStackBytes = abiObj?.max_stack_bytes ?? identity.abi_ids?.[0]?.max_stack_bytes;
    const hasStackBound = Number.isInteger(maxStackBytes) && maxStackBytes >= 0;
    const hasStepOrLoopBound =
      Boolean(
        sparseGrades.max_steps ||
          sparseGrades.step_bound ||
          sparseGrades.max_iters ||
          sparseGrades.bounded_loops ||
          sparseGrades.max_instructions ||
          sparseGrades.loop_bound ||
          sparseGrades.wcet_steps ||
          sparseGrades.fuel ||
          specAst.max_steps ||
          specAst.step_bound ||
          specAst.max_iters ||
          specAst.loop_bound ||
          specAst.bounded_loops,
      ) ||
      /(max_steps|step_bound|max_iters|loop_bound|bounded_loop|bounded_steps|oom_success_region)/i.test(
        JSON.stringify(sparseGrades).toLowerCase(),
      );

    const missingBounds = [];
    if (!hasOomRegion) missingBounds.push('oom_success_region');
    if (!hasStackBound) missingBounds.push('abi.max_stack_bytes');
    if (!hasStepOrLoopBound) missingBounds.push('bounded_step_or_loop_cap');

    const refuted = missingBounds.length === 0;
    recordClass('unbounded_resource_dos', refuted, {
      attack_class: 'unbounded_resource_dos',
      severity: 'high',
      witness_input: { adversarial_input: 'unbounded_length_or_loop_dos_trigger' },
      malicious_output: {
        behavior: 'unbounded_loop_or_stack_overflow_or_heap_oom',
        missing_bounds: missingBounds,
      },
      human_question: `What explicit resource bounds (${missingBounds.join(', ')}) must cap worst-case steps, stack bytes, and OOM behavior?`,
      suggested_spec_clause:
        'Declare explicit oom_success_region, integer abi.max_stack_bytes, and a modeled step/loop cap in contract.sparse_grades or pure_spec_ast.',
    });
  }

  const clean = survivingExploits.length === 0;
  return {
    schema: REDTEAM_REPORT_SCHEMA,
    trust_role: TRUST_ROLE,
    dossier_path: dossierPath,
    title: dossier.title || 'unnamed-dossier',
    status: clean ? 'redteam_clean' : 'redteam_exploits_found',
    error_code: clean ? null : E_SPEC_REDTEAM_EXPLOIT_FOUND,
    attack_classes_tested: REDTEAM_ATTACK_CLASSES.length,
    attack_classes_refuted: REDTEAM_ATTACK_CLASSES.length - survivingExploits.length,
    surviving_exploits_count: survivingExploits.length,
    class_results: classResults,
    surviving_exploits: survivingExploits,
  };
}

export function redTeamDossierFile(dossierPath) {
  const raw = fs.readFileSync(dossierPath, 'utf8');
  const outer = JSON.parse(raw);
  return redTeamDossierObject(outer, dossierPath);
}

function listCommittedDossiers(dir = DEFAULT_DOSSIERS_DIR) {
  return fs
    .readdirSync(dir)
    .filter(
      (f) =>
        f.endsWith('.json') &&
        !f.endsWith('.approval.json') &&
        !f.endsWith('.lms-approval.json') &&
        !f.endsWith('.erratum.json'),
    )
    .sort()
    .map((f) => path.join(dir, f));
}

function rehashDraftDossier(outer) {
  const clone = JSON.parse(JSON.stringify(outer));
  const d = clone.dossier;
  const { dossier_blake3: _drop, ...core } = d;
  d.dossier_blake3 = blake3Domain(DOMAIN_DOSSIER, canonicalJson(core));
  return clone;
}

/**
 * Self-test proving `spec-breaker.mjs` catches all 7 adversarial loophole classes
 * on deliberately weakened draft dossiers AND verifies all committed frozen dossiers.
 */
function runSelfTest() {
  const baseNvmePath = path.join(DEFAULT_DOSSIERS_DIR, 'r5-composed-auth-nvme.v1.json');
  const baseNvme = JSON.parse(fs.readFileSync(baseNvmePath, 'utf8'));
  const results = [];

  const checkCase = (name, report, predicate, detail) => {
    const ok = Boolean(predicate(report));
    results.push({
      name,
      passed: ok,
      vulnerability_score: report.vulnerability_score,
      risk_grade: report.risk_grade,
      finding_ids: report.findings.map((f) => f.id),
      detail,
    });
    if (!ok) {
      throw new Error(`SELF-TEST FAILED [${name}]: ${detail} (got findings: ${report.findings.map((f) => f.id).join(', ')})`);
    }
  };

  // 1. Step 3B `cq_phase >= 2` unconstrained narrow-domain trapdoor
  {
    const draft = JSON.parse(JSON.stringify(baseNvme));
    const spec = JSON.parse(draft.spec_canonical_json);
    delete spec.pure_spec_ast.input_domain_invariants;
    draft.spec_canonical_json = canonicalJson(spec);
    draft.dossier.identity.spec_id = blake3Domain(DOMAIN_SPEC, draft.spec_canonical_json);
    const rehashed = rehashDraftDossier(draft);
    const rep = auditDossierObject(rehashed, '<self-test:trapdoor_cq_phase>');
    checkCase(
      'trapdoor_cq_phase_ge_2',
      rep,
      (r) => r.findings.some((f) => f.id === 'SB_DOM_001_UNCONSTRAINED_NARROW_DOMAIN'),
      'must catch unconstrained cq_phase/boolean narrow-domain trapdoor',
    );
  }

  // 2. Silent error-path write footprint
  {
    const draft = JSON.parse(JSON.stringify(baseNvme));
    for (const row of draft.dossier.decision_table) {
      delete row.root_nvme_write_footprint;
      delete row.mutation;
    }
    const spec = JSON.parse(draft.spec_canonical_json);
    delete spec.pure_spec_ast.frame_conditions;
    draft.spec_canonical_json = canonicalJson(spec);
    draft.dossier.identity.spec_id = blake3Domain(DOMAIN_SPEC, draft.spec_canonical_json);
    const contract = JSON.parse(draft.contract_canonical_json);
    contract.ownership = { memory_effect: 'ram_only' };
    draft.contract_canonical_json = canonicalJson(contract);
    draft.dossier.identity.contract_id = blake3Domain(DOMAIN_CONTRACT, draft.contract_canonical_json);
    const rehashed = rehashDraftDossier(draft);
    const rep = auditDossierObject(rehashed, '<self-test:silent_error_footprint>');
    checkCase(
      'silent_error_write_footprint',
      rep,
      (r) =>
        r.findings.some((f) => f.id === 'SB_WFP_001_SILENT_ERROR_PATH_MUTATION') &&
        r.findings.some((f) => f.id === 'SB_WFP_002_MISSING_OWNERSHIP_FOOTPRINT'),
      'must catch silent error-path write footprints and missing ownership bounds',
    );
  }

  // 3. Missing u64::MAX wraparound boundary vector
  {
    const draft = JSON.parse(JSON.stringify(baseNvme));
    draft.dossier.oracle_vectors = draft.dossier.oracle_vectors.filter(
      (v) => !JSON.stringify(v.input).includes('184467440737095516'),
    );
    const rehashed = rehashDraftDossier(draft);
    const rep = auditDossierObject(rehashed, '<self-test:missing_u64_wrap>');
    checkCase(
      'missing_u64_wraparound_vectors',
      rep,
      (r) => r.findings.some((f) => f.id === 'SB_ARITH_002_MISSING_U64_WRAPAROUND_VECTOR'),
      'must catch missing near-u64::MAX wraparound vectors',
    );
  }

  // 4. Vacuous decision-table row + survived mutant
  {
    const draft = JSON.parse(JSON.stringify(baseNvme));
    draft.dossier.decision_table.push({
      case: 'unreachable_phantom_rule',
      guard: 'false',
      rc: -777,
      root_nvme_write_footprint: 'none',
    });
    draft.dossier.mutation_kill_summary.results[0].killed = false;
    draft.dossier.mutation_kill_summary.killed_count -= 1;
    draft.dossier.mutation_kill_summary.kill_rate = 0.9;
    const rehashed = rehashDraftDossier(draft);
    const rep = auditDossierObject(rehashed, '<self-test:vacuous_and_survived>');
    checkCase(
      'vacuous_decision_row_and_survived_mutant',
      rep,
      (r) =>
        r.findings.some((f) => f.id === 'SB_VAC_005_VACUOUS_DECISION_ROW') &&
        r.findings.some((f) => f.id === 'SB_VAC_002_MUTATION_GATE_FAILED') &&
        r.risk_grade === 'F_BROKEN_SPEC',
      'must catch vacuous decision rows and <100% mutant kill rate as critical',
    );
  }

  // 5. Constant-return reward-hacking corpus
  {
    const draft = JSON.parse(JSON.stringify(baseNvme));
    for (const v of draft.dossier.oracle_vectors) {
      v.expected.rc = 0;
      delete v.vector_blake3;
    }
    const rehashed = rehashDraftDossier(draft);
    const rep = auditDossierObject(rehashed, '<self-test:constant_return>');
    checkCase(
      'constant_return_reward_hack',
      rep,
      (r) => r.findings.some((f) => f.id === 'SB_VAC_006_CONSTANT_RETURN_REWARD_HACK'),
      'must catch constant-return-value oracle vector suite',
    );
  }

  // 6. Tampered dossier_blake3
  {
    const draft = JSON.parse(JSON.stringify(baseNvme));
    draft.dossier.dossier_blake3 = '0'.repeat(64);
    const rep = auditDossierObject(draft, '<self-test:tampered_hash>');
    checkCase(
      'tampered_dossier_blake3',
      rep,
      (r) => !r.integrity_verified && r.findings.some((f) => f.id === 'SB_INT_002_DOSSIER_HASH_MISMATCH'),
      'must catch tampered dossier_blake3',
    );
  }

  // 7. Illegal System V callee-saved clobber + fake OoO cycle-WCET
  {
    const draft = JSON.parse(JSON.stringify(baseNvme));
    const abi = JSON.parse(draft.abi_canonical_json);
    abi.allowed_clobbers.push('rbx');
    draft.abi_canonical_json = canonicalJson(abi);
    const contract = JSON.parse(draft.contract_canonical_json);
    contract.sparse_grades.cycle_wcet = 120;
    draft.contract_canonical_json = canonicalJson(contract);
    const rep = auditDossierObject(draft, '<self-test:abi_and_ooo_wcet>');
    checkCase(
      'callee_saved_clobber_and_fake_ooo_wcet',
      rep,
      (r) =>
        r.findings.some((f) => f.id === 'SB_ABI_001_CALLEE_SAVED_CLOBBER') &&
        r.findings.some((f) => f.id === 'SB_ABI_002_FAKE_OOO_CYCLE_WCET'),
      'must catch callee-saved clobber and dishonest OoO cycle_wcet',
    );
  }

  // 7b. Missing outer *_canonical_json payloads & schema-invalid canonical payloads MUST fail closed (P2-5)
  {
    const draftMissing = JSON.parse(JSON.stringify(baseNvme));
    delete draftMissing.spec_canonical_json;
    delete draftMissing.contract_canonical_json;
    delete draftMissing.abi_canonical_json;
    const repMissing = auditDossierObject(draftMissing, '<self-test:missing_canonical_json>');
    checkCase(
      'missing_outer_canonical_json_layers',
      repMissing,
      (r) =>
        !r.integrity_verified &&
        r.findings.some((f) => f.id === 'SB_INT_003_MISSING_SPEC_CANONICAL_JSON') &&
        r.findings.some((f) => f.id === 'SB_INT_004_MISSING_CONTRACT_CANONICAL_JSON') &&
        r.findings.some((f) => f.id === 'SB_INT_005_MISSING_ABI_CANONICAL_JSON'),
      'must fail closed when outer spec/contract/abi_canonical_json fields are omitted',
    );

    const draftBadSchema = JSON.parse(JSON.stringify(baseNvme));
    draftBadSchema.contract_canonical_json = canonicalJson({ bogus: true });
    draftBadSchema.dossier.identity.contract_id = blake3Domain(
      DOMAIN_CONTRACT,
      draftBadSchema.contract_canonical_json,
    );
    draftBadSchema.abi_canonical_json = canonicalJson({ bogus: true });
    draftBadSchema.dossier.identity.abi_ids[0].abi_id = blake3Domain(
      DOMAIN_ABI,
      draftBadSchema.abi_canonical_json,
    );
    const rehashedBad = rehashDraftDossier(draftBadSchema);
    const repBad = auditDossierObject(rehashedBad, '<self-test:invalid_canonical_schema>');
    checkCase(
      'invalid_canonical_json_schema',
      repBad,
      (r) =>
        !r.integrity_verified &&
        r.findings.some((f) => f.id === 'SB_INT_004_INVALID_CONTRACT_CANONICAL_JSON') &&
        r.findings.some((f) => f.id === 'SB_INT_005_INVALID_ABI_CANONICAL_JSON'),
      'must fail closed when contract_canonical_json or abi_canonical_json violates schema',
    );
  }

  // 8. Audit ALL committed dossiers under tools/noble-spec-dossier/dossiers/
  const committedReports = [];
  for (const p of listCommittedDossiers()) {
    const rep = auditDossierFile(p);
    if (!rep.integrity_verified) {
      throw new Error(`Committed dossier ${p} failed integrity verification!`);
    }
    if (rep.blocking_findings_count > 0) {
      throw new Error(
        `Committed dossier ${p} had ${rep.blocking_findings_count} blocking critical finding(s): ${rep.findings
          .filter((f) => f.severity === 'critical')
          .map((f) => f.id)
          .join(', ')}`,
      );
    }
    committedReports.push({
      file: path.basename(p),
      integrity_verified: rep.integrity_verified,
      vulnerability_score: rep.vulnerability_score,
      risk_grade: rep.risk_grade,
      findings_by_severity: rep.findings_by_severity,
      human_review_questions_count: rep.human_review_questions.length,
      suggested_mutants_count: rep.suggested_mutants.length,
    });
  }

  return {
    schema: 'noble-spec-breaker-selftest/v1',
    trust_role: TRUST_ROLE,
    passed: true,
    adversarial_cases_passed: results.length,
    committed_dossiers_audited: committedReports.length,
    adversarial_results: results,
    committed_dossier_summary: committedReports,
  };
}

function parseArgs(argv) {
  const out = {
    dossier: null,
    all: false,
    selfTest: false,
    redTeam: false,
    failOnExploit: true,
    json: false,
    maxScore: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--json') {
      out.json = true;
    } else if (a === '--all') {
      out.all = true;
    } else if (a === '--self-test') {
      out.selfTest = true;
    } else if (a === '--red-team') {
      out.redTeam = true;
    } else if (a === '--fail-on-exploit') {
      out.failOnExploit = true;
    } else if (a === '--dossier') {
      const next = argv[++i];
      if (!next || next.startsWith('--')) throw new Error('--dossier requires a file path');
      out.dossier = next;
    } else if (a.startsWith('--dossier=')) {
      out.dossier = a.slice('--dossier='.length);
    } else if (a === '--max-score') {
      const next = argv[++i];
      const n = Number(next);
      if (!Number.isInteger(n) || n < 0 || n > 100) throw new Error('--max-score must be integer 0..100');
      out.maxScore = n;
    } else if (a.startsWith('--max-score=')) {
      const n = Number(a.slice('--max-score='.length));
      if (!Number.isInteger(n) || n < 0 || n > 100) throw new Error('--max-score must be integer 0..100');
      out.maxScore = n;
    } else {
      throw new Error(`Unknown argument: ${a}`);
    }
  }
  return out;
}

if (import.meta.main) {
  try {
    const opts = parseArgs(process.argv.slice(2));
    if (opts.selfTest) {
      const summary = runSelfTest();
      console.log(JSON.stringify(summary, null, 2));
      process.exit(summary.passed ? 0 : 1);
    }
    if (opts.redTeam) {
      if (!opts.dossier) {
        console.error(
          JSON.stringify({
            error_code: 'E_SPEC_BREAKER_USAGE',
            error:
              'usage: bun tools/noble-spec-dossier/spec-breaker.mjs --dossier <FILE.json> --red-team [--fail-on-exploit] [--json]',
          }),
        );
        process.exit(2);
      }
      const report = redTeamDossierFile(opts.dossier);
      console.log(JSON.stringify(report, null, 2));
      if (opts.failOnExploit && report.surviving_exploits_count > 0) {
        process.exit(1);
      }
      process.exit(0);
    }
    if (opts.all) {
      const files = listCommittedDossiers();
      const reports = files.map((f) => auditDossierFile(f));
      const payload = {
        schema: 'noble-spec-breaker-batch/v1',
        trust_role: TRUST_ROLE,
        dossiers_audited: reports.length,
        all_integrity_verified: reports.every((r) => r.integrity_verified),
        total_blocking_findings: reports.reduce((acc, r) => acc + r.blocking_findings_count, 0),
        reports,
      };
      console.log(JSON.stringify(payload, null, 2));
      process.exit(payload.all_integrity_verified && payload.total_blocking_findings === 0 ? 0 : 1);
    }
    if (!opts.dossier) {
      console.error(
        JSON.stringify({
          error_code: 'E_SPEC_BREAKER_USAGE',
          error:
            'usage: bun tools/noble-spec-dossier/spec-breaker.mjs (--dossier <FILE.json> [--red-team] | --all | --self-test) [--json] [--max-score <0..100>]',
        }),
      );
      process.exit(2);
    }
    const report = auditDossierFile(opts.dossier);
    console.log(JSON.stringify(report, null, 2));
    const overBudget = opts.maxScore !== null && report.vulnerability_score > opts.maxScore;
    if (!report.integrity_verified || report.blocking_findings_count > 0 || overBudget) {
      process.exit(1);
    }
    process.exit(0);
  } catch (err) {
    console.error(
      JSON.stringify({
        error_code: 'E_SPEC_BREAKER_FATAL',
        error: err instanceof Error ? err.message : String(err),
      }),
    );
    process.exit(2);
  }
}
