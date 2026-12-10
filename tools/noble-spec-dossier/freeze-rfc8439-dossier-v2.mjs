#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate (v2 Behavioral-Spec-Bound) for
 * IETF RFC 8439 ChaCha20-Poly1305 AEAD (`rfc8439-chacha20-poly1305.v2`).
 *
 * Upgrades `rfc8439-chacha20-poly1305.v1` (which remains untouched for backward
 * compatibility with `verify-release-claims.mjs`) with Soundness Fixes C3 + M1 + M2:
 *  - Layer 1 `spec_id` (`noble-spec/v2`) binds directly to the canonical comment-stripped,
 *    whitespace-canonicalized Lean 4 definitions in `verification/gpu-lower/proofs/NobleRfc8439Sem.lean`.
 *  - Explicit structured `preconditions` object for mathematical subsumption (`preconditionImplies`).
 *  - Reuses the full RFC 8439 dual-spec differential suite & 10-mutant corpus harness with
 *    non-omittable M2 scope disclosures (`test_corpus_discriminating_power_only_not_human_intent`).
 *  - Honest `reviewer_signoff` (`self_generated_not_cryptographic_signature: true` ->
 *    `verifyDossier` reports `human_approved: false` until independent human sign-off).
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-rfc8439-dossier-v2.mjs
 *   bun tools/noble-spec-dossier/freeze-rfc8439-dossier-v2.mjs --check-only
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
  RFC8439_BEHAVIORAL_SPEC_INPUT,
  RFC8439_PORTABLE_CONTRACT_INPUT,
  RFC8439_X86_64_SYSV_PVH_ABI_INPUT,
  generateFrozenRfc8439Dossier,
} from './freeze-rfc8439-dossier.mjs';

const REPO_ROOT = path.resolve(import.meta.dir, '..', '..');
const DOSSIER_PATH = path.join(
  REPO_ROOT,
  'tools',
  'noble-spec-dossier',
  'dossiers',
  'rfc8439-chacha20-poly1305.v2.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

export const RFC8439_V2_LEAN_MODULE = 'verification/gpu-lower/proofs/NobleRfc8439Sem.lean';
export const RFC8439_V2_LEAN_DEFS = [
  'AeadOpenResult',
  'ChaChaState',
  'add32',
  'aeadMacData',
  'aeadOpen',
  'aeadPoly1305Otk',
  'aeadSeal',
  'aeadTag',
  'byteAt',
  'chacha20Block',
  'chacha20Keystream',
  'chacha20KeystreamAux',
  'chacha20Rounds',
  'chacha20Xor',
  'chachaAddState',
  'chachaDoubleRound',
  'chachaInitState',
  'chachaQuarterRound',
  'chachaSerialize',
  'clampR',
  'ctTagEq',
  'ctXorOr',
  'leBytesToNat',
  'mask32',
  'natToLeBytes',
  'pad16',
  'poly1305Blocks',
  'poly1305ClampMask',
  'poly1305Loop',
  'poly1305Mac',
  'poly1305Prime',
  'readLe32',
  'rotl32',
  'writeLe32',
  'writeLe64',
  'xorByteLists',
];

export const RFC8439_V2_BEHAVIORAL_SPEC_INPUT = {
  spec_version: 'v2',
  spec_sem_id: 'noble-rfc8439-chacha20-poly1305-sem/v2',
  lean_module: RFC8439_V2_LEAN_MODULE,
  lean_defs: RFC8439_V2_LEAN_DEFS,
  pure_spec_ast: RFC8439_BEHAVIORAL_SPEC_INPUT.pure_spec_ast,
};

export const RFC8439_V2_PRECONDITIONS = {
  min_buffer_bytes: { ctx: 512, io: 2048 },
  max_input_bytes: 896,
  required_alignment_bytes: 1,
  required_isa: ['x86_64'],
  disjoint_buffers: true,
  custom_predicates: ['aad_len_le_256'],
};

export function generateFrozenRfc8439V2Dossier() {
  // Run the existing dual-spec differential check + 10-mutant corpus harness
  const v1 = generateFrozenRfc8439Dossier();
  assert.equal(v1.dossier.dual_spec_agreement.agreed, true);
  assert.equal(v1.dossier.mutation_kill_summary.kill_rate, 1.0);

  const specLayer = computeSpecId({
    ...RFC8439_V2_BEHAVIORAL_SPEC_INPUT,
    repo_root: REPO_ROOT,
  });
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...RFC8439_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...RFC8439_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const cleanVectors = v1.dossier.oracle_vectors.map(({ vector_blake3: _drop, ...rest }) => rest);

  const dossier = buildSpecDossier({
    dossier_version: 'v2',
    title: 'RFC 8439 ChaCha20-Poly1305 AEAD Behavioral Spec v2 (rfc8439_aead_exec)',
    requirement_id: 'NOBLE-RFC8439-CHACHA20-POLY1305-V2',
    requirement_text:
      'Content-addressed behavioral specification bound directly to canonical Lean 4 RFC 8439 definitions in verification/gpu-lower/proofs/NobleRfc8439Sem.lean (chacha20Block, chacha20Xor, poly1305Mac, aeadSeal, aeadOpen, ctTagEq). Fail-closed zeroing of output plaintext on tag mismatch.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...RFC8439_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    preconditions: RFC8439_V2_PRECONDITIONS,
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
    capability_manifest: RFC8439_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: RFC8439_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: v1.dossier.pod_store_invariant,
    frozen: true,
    reviewer_signoff: {
      status: 'front_gate_checked_pending_independent_human_approval',
      self_generated_not_cryptographic_signature: true,
      supersedes: 'tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v1.json',
      spec_impl_separation_enforced: true,
      note: 'Bound to canonical Lean 4 definitions in NobleRfc8439Sem.lean; requires independent human approval before release admission.',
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
  const { spec_layer, contract_layer, abi_layer, dossier, payload, verified } = generateFrozenRfc8439V2Dossier();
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
          path: 'tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v2.json',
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
