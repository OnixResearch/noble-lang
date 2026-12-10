#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate (v2 Behavioral-Spec-Bound) for
 * CNSA 2.0 NIST FIPS 204 ML-DSA-87 (`pqc-mldsa87-cnsa2.v2`).
 *
 * Upgrades `pqc-mldsa87-cnsa2.v1` (preserved untouched for backward compatibility)
 * with Soundness Fixes C3 + M1 + M2:
 *  - Layer 1 `spec_id` (`noble-spec/v2`) binds directly to the canonical comment-stripped,
 *    whitespace-canonicalized Lean 4 definitions in `verification/gpu-lower/proofs/NobleMlDsa87Sem.lean`.
 *  - Explicit structured `preconditions` object for mathematical subsumption (`preconditionImplies`).
 *  - Reuses the full ML-DSA-87 dual-spec differential suite & 10-mutant corpus harness with
 *    non-omittable M2 scope disclosures (`test_corpus_discriminating_power_only_not_human_intent`).
 *  - Honest `reviewer_signoff` (`self_generated_not_cryptographic_signature: true` ->
 *    `verifyDossier` reports `human_approved: false` until independent human sign-off).
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-mldsa87-dossier-v2.mjs
 *   bun tools/noble-spec-dossier/freeze-mldsa87-dossier-v2.mjs --check-only
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {
  MUTATION_EVIDENCE_SCOPE,
  buildSpecDossier,
  computeAbiId,
  computeContractId,
  computeSpecId,
  verifyDossier,
} from './dossier.mjs';
import {
  MLDSA87_BEHAVIORAL_SPEC_INPUT,
  MLDSA87_PORTABLE_CONTRACT_INPUT,
  MLDSA87_X86_64_SYSV_PVH_ABI_INPUT,
  generateFrozenMlDsa87Dossier,
} from './freeze-mldsa87-dossier.mjs';

const REPO_ROOT = path.resolve(import.meta.dir, '..', '..');
const DOSSIER_PATH = path.join(
  REPO_ROOT,
  'tools',
  'noble-spec-dossier',
  'dossiers',
  'pqc-mldsa87-cnsa2.v2.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

export const MLDSA87_V2_LEAN_MODULE = 'verification/gpu-lower/proofs/NobleMlDsa87Sem.lean';
export const MLDSA87_V2_LEAN_DEFS = [
  'Challenge64',
  'barrettM54',
  'barrettReduce',
  'beta',
  'ctChallengeDiff',
  'decompM44',
  'decomposeExact',
  'decomposeFast',
  'gamma1',
  'gamma2',
  'highBits',
  'inv256',
  'lowBits',
  'makeHint',
  'montQInv',
  'montReduce',
  'normBound',
  'nttFwdButterfly',
  'nttInvButterfly',
  'omegaBound',
  'powModQ',
  'power2Round',
  'q',
  'twoGamma2',
  'useHint',
  'verifyGateSpec',
  'zeta',
];

export const MLDSA87_V2_BEHAVIORAL_SPEC_INPUT = {
  spec_version: 'v2',
  spec_sem_id: 'noble-pqc-mldsa87-cnsa2-sem/v2',
  lean_module: MLDSA87_V2_LEAN_MODULE,
  lean_defs: MLDSA87_V2_LEAN_DEFS,
  pure_spec_ast: MLDSA87_BEHAVIORAL_SPEC_INPUT.pure_spec_ast,
};

export const MLDSA87_V2_PRECONDITIONS = {
  min_buffer_bytes: { ctx: 8192, io: 8192 },
  max_input_bytes: 4627,
  required_alignment_bytes: 1,
  required_isa: ['x86_64'],
  disjoint_buffers: true,
  custom_predicates: ['q_eq_8380417', 'n_eq_256'],
};

export function generateFrozenMlDsa87V2Dossier() {
  const v1 = generateFrozenMlDsa87Dossier();
  assert.equal(v1.dossier.dual_spec_agreement.agreed, true);
  assert.equal(v1.dossier.mutation_kill_summary.kill_rate, 1.0);

  const specLayer = computeSpecId({
    ...MLDSA87_V2_BEHAVIORAL_SPEC_INPUT,
    repo_root: REPO_ROOT,
  });
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...MLDSA87_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...MLDSA87_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const cleanVectors = v1.dossier.oracle_vectors.map(({ vector_blake3: _drop, ...rest }) => rest);

  const dossier = buildSpecDossier({
    dossier_version: 'v2',
    title: 'CNSA 2.0 NIST FIPS 204 ML-DSA-87 Behavioral Spec v2 (ml_dsa87_*)',
    requirement_id: 'NOBLE-PQC-MLDSA87-CNSA2-V2',
    requirement_text:
      'Content-addressed behavioral specification bound directly to canonical Lean 4 FIPS 204 ML-DSA-87 definitions in verification/gpu-lower/proofs/NobleMlDsa87Sem.lean (montReduce, barrettReduce, nttFwdButterfly, nttInvButterfly, power2Round, decomposeExact, highBits, lowBits, makeHint, useHint, verifyGateSpec).',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...MLDSA87_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    preconditions: MLDSA87_V2_PRECONDITIONS,
    decision_table: v1.dossier.decision_table,
    satisfiability_witnesses: v1.dossier.satisfiability_witnesses,
    dual_spec_result: {
      ok: true,
      ...v1.dossier.dual_spec_agreement,
    },
    mutation_result: {
      ok: true,
      corpus_mutation_kill_rate: v1.dossier.mutation_kill_summary.kill_rate,
      kill_rate: v1.dossier.mutation_kill_summary.kill_rate,
      killed_count: v1.dossier.mutation_kill_summary.killed_count,
      total_mutants: v1.dossier.mutation_kill_summary.total_mutants,
      mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
      independent_human_review_required: true,
      results: v1.dossier.mutation_kill_summary.results,
    },
    oracle_vectors: cleanVectors,
    capability_manifest: MLDSA87_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: MLDSA87_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: v1.dossier.pod_store_invariant,
    frozen: true,
    reviewer_signoff: {
      status: 'front_gate_checked_pending_independent_human_approval',
      self_generated_not_cryptographic_signature: true,
      supersedes: 'tools/noble-spec-dossier/dossiers/pqc-mldsa87-cnsa2.v1.json',
      spec_impl_separation_enforced: true,
      note: 'Bound to canonical Lean 4 definitions in NobleMlDsa87Sem.lean; requires independent human approval before release admission.',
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
  const { spec_layer, contract_layer, abi_layer, dossier, payload, verified } = generateFrozenMlDsa87V2Dossier();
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
          path: 'tools/noble-spec-dossier/dossiers/pqc-mldsa87-cnsa2.v2.json',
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
