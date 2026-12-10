#!/usr/bin/env bun
/**
 * Soundness Audit Closure Regression Suite — Track #2 (C3 + M1 + M2)
 *
 * Verifies every attack scenario & invariant for:
 *  - C3: True content-addressed behavioral `spec_id` (`noble-spec/v2`) bound to
 *        comment-stripped, whitespace-canonicalized Lean 4 behavioral definitions,
 *        fail-closed `E_SPEC_MISSING_BEHAVIORAL_BINDING` on missing/diverged Lean defs,
 *        legacy v1 `"legacy_v1_config_only"` labeling, and all 4 v2 crypto dossiers.
 *  - M1: Mathematical structured precondition implication lattice (`preconditionImplies`
 *        inside `checkSubsumption`), deletion of self-declared `precondition_strength`,
 *        fail-closed `E_SUBSUMPTION_MISSING_PRECONDITION` and `E_SUBSUMPTION_STRONGER_PRECONDITION`.
 *  - M2: Honest `corpus_mutation_kill_rate`, mandatory non-omittable disclosure
 *        `mutation_evidence_scope: "test_corpus_discriminating_power_only_not_human_intent"`,
 *        `independent_human_review_required: true`, and truthful `human_approved: true | false`.
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  DOMAIN_SPEC,
  DOMAIN_SPEC_V2,
  MUTATION_EVIDENCE_SCOPE,
  buildSpecDossier,
  canonicalizeLeanSource,
  checkSubsumption,
  computeAbiId,
  computeContractId,
  computeSpecId,
  extractCanonicalLeanBehavioralSpec,
  preconditionImplies,
  renderSpecDossierMarkdown,
  runDualSpecCheck,
  runMutationKillHarness,
  verifyDossier,
} from './dossier.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');
const DOSSIERS_DIR = path.join(__dirname, 'dossiers');

let passed = 0;
function test(name, fn) {
  fn();
  passed++;
  console.log(`[PASS] ${name}`);
}

// ============================================================================
// C3: Behavioral Spec Content Addressing & Fail-Closed Lean Binding
// ============================================================================

test('C3.1 Attack Regression: identical param block & name with distinct behavioral defs -> distinct spec_ids & cross-link rejected', () => {
  const sharedPureSpecAst = {
    standard: 'TEST-CRYPTO-V2',
    entry_symbol: 'mix_u64_exec',
    params: { lanes: 25, rounds: 24, block_bytes: 64 },
  };
  const sharedSemId = 'noble-test-behavioral-sem/v2';

  const specA = computeSpecId({
    spec_version: 'v2',
    spec_sem_id: sharedSemId,
    pure_spec_ast: sharedPureSpecAst,
    behavioral_spec_source: `
      def mixWord (x y : Nat) : Nat :=
        (x ^^^ y) + 1
    `,
  });
  const specB = computeSpecId({
    spec_version: 'v2',
    spec_sem_id: sharedSemId,
    pure_spec_ast: sharedPureSpecAst,
    behavioral_spec_source: `
      def mixWord (x y : Nat) : Nat :=
        (x ^^^ y) + 2
    `,
  });

  assert.equal(specA.domain, DOMAIN_SPEC_V2);
  assert.equal(specB.domain, DOMAIN_SPEC_V2);
  assert.equal(specA.spec_binding_kind, 'behavioral_lean_v2');
  assert.notEqual(
    specA.behavioral_spec_binding.canonical_behavioral_spec_blake3,
    specB.behavioral_spec_binding.canonical_behavioral_spec_blake3,
    'Distinct behavioral definitions must hash to distinct canonical_behavioral_spec_blake3',
  );
  assert.notEqual(
    specA.spec_id,
    specB.spec_id,
    'Two distinct behavioral specs sharing identical parameter block and name MUST produce distinct spec_ids!',
  );

  // Cross-linking them via checkSubsumption MUST be rejected!
  const sharedPre = {
    min_buffer_bytes: { state: 200 },
    max_input_bytes: 1024,
    required_alignment_bytes: 1,
    required_isa: ['x86_64'],
    disjoint_buffers: true,
    custom_predicates: [],
  };
  const crossLink = checkSubsumption(
    { spec_id: specB.spec_id, preconditions: sharedPre, capabilities: [] },
    { spec_id: specA.spec_id, preconditions: sharedPre, capabilities: [] },
  );
  assert.equal(crossLink.ok, false, 'Cross-linking distinct behavioral specs must fail closed');
  assert.equal(crossLink.subsumes, false);
  assert.equal(crossLink.diagnostic.code, 'E_SUBSUMPTION_VIOLATED');
  assert.ok(crossLink.violations.some((v) => v.dimension === 'spec_id'));
});

test('C3.2 Comment-stripping & whitespace-canonicalization invariance', () => {
  const sharedAst = { name: 'keccak_round', rounds: 24 };
  const s1 = computeSpecId({
    spec_sem_id: 'noble-sem/v2',
    pure_spec_ast: sharedAst,
    behavioral_spec_source: `
      -- Leading line comment
      def step (x : Nat) : Nat :=
        /- outer /- nested comment -/ comment -/
        (x + 1) % 3329 -- trailing comment
    `,
  });
  const s2 = computeSpecId({
    spec_sem_id: 'noble-sem/v2',
    pure_spec_ast: sharedAst,
    behavioral_spec_source: 'def step (x : Nat) : Nat := (x + 1) % 3329',
  });
  assert.equal(s1.spec_id, s2.spec_id, 'Comments and whitespace must not alter v2 spec_id');
  assert.equal(
    s1.behavioral_spec_binding.canonical_behavioral_spec_blake3,
    s2.behavioral_spec_binding.canonical_behavioral_spec_blake3,
  );
  assert.equal(canonicalizeLeanSource('def x := "keep  spaces  and -- not a comment" -- strip me'), 'def x := "keep  spaces  and -- not a comment"');
});

test('C3.3 On-disk Lean spec divergence & missing behavioral_spec_binding fail closed with E_SPEC_MISSING_BEHAVIORAL_BINDING', () => {
  const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-c3-test-'));
  try {
    const leanRel = 'verification/gpu-lower/proofs/ToyBehavioralSpec.lean';
    const leanAbs = path.join(tmpRoot, leanRel);
    fs.mkdirSync(path.dirname(leanAbs), { recursive: true });
    fs.writeFileSync(
      leanAbs,
      [
        'namespace ToyBehavioralSpec',
        '/-- Toy pure spec -/',
        'def toyMod : Nat := 3329',
        'def toyReduce (x : Nat) : Nat := x % toyMod',
        'end ToyBehavioralSpec',
        '',
      ].join('\n'),
      'utf8',
    );

    const specLayer = computeSpecId({
      spec_version: 'v2',
      spec_sem_id: 'noble-toy-sem/v2',
      pure_spec_ast: { name: 'toy_reduce', q: 3329 },
      lean_module: leanRel,
      lean_defs: ['toyMod', 'toyReduce'],
      repo_root: tmpRoot,
    });
    const contractLayer = computeContractId({
      spec_id: specLayer.spec_id,
      types: { x: 'u64', ret: 'u64' },
      ownership: { memory_effect: 'pure' },
      capabilities: [],
    });
    const abiLayer = computeAbiId({
      contract_id: contractLayer.contract_id,
      target: 'x86_64-linux-sysv',
      calling_conv: 'sysv64',
      max_stack_bytes: 0,
      allowed_clobbers: ['rax'],
    });
    const refSpec = (x) => ({ ok: true, out: x % 3329 });
    const dual = runDualSpecCheck({
      specA: refSpec,
      specB: (x) => ({ ok: true, out: x - Math.floor(x / 3329) * 3329 }),
      exhaustiveInputs: [0, 1, 3328, 3329, 6658],
      randomCount: 0,
    });
    const mut = runMutationKillHarness({
      referenceSpec: refSpec,
      specCheck: (_inp, act, exp) => ({ ok: act.out === exp.out, violated_clause: 'exact_mod' }),
      mutants: [{ id: 'm_plus1', description: 'adds 1', fn: (x) => ({ ok: true, out: (x + 1) % 3329 }) }],
      testCorpus: [{ name: 'zero', input: 0 }],
    });
    const dossier = buildSpecDossier({
      dossier_version: 'v2',
      title: 'Toy Behavioral Spec v2',
      requirement_id: 'REQ-TOY-V2',
      requirement_text: 'Reduce x mod 3329',
      spec_layer: specLayer,
      contract_layer: contractLayer,
      abi_layers: [abiLayer],
      preconditions: { required_alignment_bytes: 1, max_input_bytes: 8 },
      dual_spec_result: dual,
      mutation_result: mut,
      reviewer_signoff: { self_generated_not_cryptographic_signature: true },
    });
    const artifact = {
      schema: 'noble-frozen-spec-dossier-artifact/v2',
      spec_canonical_json: specLayer.canonical_json,
      contract_canonical_json: contractLayer.canonical_json,
      abi_canonical_json: abiLayer.canonical_json,
      dossier,
    };

    // 1. Clean on-disk Lean spec -> PASS
    const okRes = verifyDossier(artifact, { repo_root: tmpRoot });
    assert.equal(okRes.ok, true);
    assert.equal(okRes.spec_binding_kind, 'behavioral_lean_v2');
    assert.equal(okRes.behavioral_spec_verified, true);
    assert.equal(okRes.human_approved, false);

    // 2. Comment-only edit on disk -> STILL PASSES!
    fs.writeFileSync(
      leanAbs,
      [
        'namespace ToyBehavioralSpec',
        '-- Added harmless comment',
        'def toyMod : Nat :=   3329',
        'def toyReduce (x : Nat) : Nat := x % toyMod /- inline comment -/',
        'end ToyBehavioralSpec',
        '',
      ].join('\n'),
      'utf8',
    );
    const commentRes = verifyDossier(artifact, { repo_root: tmpRoot });
    assert.equal(commentRes.ok, true, 'Comment/whitespace-only Lean edit should stay hash-invariant');

    // 3. Semantic mutation on disk (`3329` -> `3328`) -> FAIL CLOSED!
    fs.writeFileSync(
      leanAbs,
      [
        'namespace ToyBehavioralSpec',
        'def toyMod : Nat := 3328',
        'def toyReduce (x : Nat) : Nat := x % toyMod',
        'end ToyBehavioralSpec',
        '',
      ].join('\n'),
      'utf8',
    );
    const divergeRes = verifyDossier(artifact, { repo_root: tmpRoot });
    assert.equal(divergeRes.ok, false, 'Diverged on-disk Lean spec MUST fail closed');
    assert.equal(divergeRes.code, 'E_SPEC_MISSING_BEHAVIORAL_BINDING');
    assert.equal(divergeRes.diagnostic.code, 'E_SPEC_MISSING_BEHAVIORAL_BINDING');
    assert.equal(divergeRes.diagnostic.payload.reason, 'lean_spec_definition_hash_mismatch');

    // 4. Stripped behavioral_spec_binding -> FAIL CLOSED!
    const { behavioral_spec_binding: _drop, ...strippedCore } = dossier;
    const missingBindingRes = verifyDossier(strippedCore, { repo_root: tmpRoot });
    assert.equal(missingBindingRes.ok, false);
    // Note: without re-hashing dossier_blake3 it catches tamper; let's also test an untampered v1 dossier without binding:
    const v1Spec = computeSpecId({ pure_spec_ast: { name: 'legacy' }, spec_sem_id: 'legacy/v1' });
    assert.equal(v1Spec.domain, DOMAIN_SPEC);
    assert.equal(v1Spec.spec_binding_kind, 'legacy_v1_config_only');
    const v1Contract = computeContractId({
      spec_id: v1Spec.spec_id,
      types: { x: 'u64' },
      ownership: { memory_effect: 'pure' },
    });
    const v1Dossier = buildSpecDossier({
      title: 'Legacy v1 Dossier',
      requirement_id: 'REQ-LEGACY',
      requirement_text: 'Legacy config-only dossier',
      spec_layer: v1Spec,
      contract_layer: v1Contract,
      dual_spec_result: dual,
      mutation_result: mut,
    });
    const strictV1 = verifyDossier(v1Dossier, { repo_root: tmpRoot });
    assert.equal(strictV1.ok, false, 'Legacy v1 dossier without behavioral_spec_binding MUST fail closed by default');
    assert.equal(strictV1.code, 'E_SPEC_MISSING_BEHAVIORAL_BINDING');
    assert.equal(strictV1.spec_binding_kind, 'legacy_v1_config_only');

    const legacyV1Allowed = verifyDossier(v1Dossier, { repo_root: tmpRoot, allow_legacy_v1: true });
    assert.equal(legacyV1Allowed.ok, true);
    assert.equal(legacyV1Allowed.spec_binding_kind, 'legacy_v1_config_only');
    assert.equal(legacyV1Allowed.behavioral_spec_verified, false);
  } finally {
    fs.rmSync(tmpRoot, { recursive: true, force: true });
  }
});

test('C3.4 All 4 frozen v2 crypto behavioral-spec dossiers pass strict verifyDossier against on-disk Lean modules', () => {
  const v2Files = [
    { file: 'keccak-sha3-fips202.v2.json', module: 'verification/gpu-lower/proofs/NoblePqcLmsSem.lean', legacyFile: 'pqc-lms-cnsa2.v1.json' },
    { file: 'rfc8439-chacha20-poly1305.v2.json', module: 'verification/gpu-lower/proofs/NobleRfc8439Sem.lean', legacyFile: 'rfc8439-chacha20-poly1305.v1.json' },
    { file: 'pqc-mlkem1024-cnsa2.v2.json', module: 'verification/gpu-lower/proofs/NobleMlKem1024Sem.lean', legacyFile: 'pqc-mlkem1024-cnsa2.v1.json' },
    { file: 'pqc-mldsa87-cnsa2.v2.json', module: 'verification/gpu-lower/proofs/NobleMlDsa87Sem.lean', legacyFile: 'pqc-mldsa87-cnsa2.v1.json' },
  ];

  for (const entry of v2Files) {
    const art = JSON.parse(fs.readFileSync(path.join(DOSSIERS_DIR, entry.file), 'utf8'));
    const res = verifyDossier(art, { repo_root: REPO_ROOT });
    assert.equal(res.ok, true, `${entry.file} failed verifyDossier: ${JSON.stringify(res)}`);
    assert.equal(res.spec_binding_kind, 'behavioral_lean_v2');
    assert.equal(res.behavioral_spec_verified, true);
    assert.equal(res.behavioral_spec_binding.lean_module, entry.module);
    assert.ok(res.behavioral_spec_binding.lean_defs.length >= 20, `${entry.file} should bind >= 20 Lean defs`);
    assert.equal(res.human_approved, false, `${entry.file} must report human_approved=false until independent human sign-off`);
    assert.equal(res.corpus_mutation_kill_rate, 1.0);
    assert.equal(res.mutation_evidence_scope, MUTATION_EVIDENCE_SCOPE);
    assert.equal(res.independent_human_review_required, true);

    // Ensure v2 spec_id differs from legacy v1 config-only spec_id
    const legacyArt = JSON.parse(fs.readFileSync(path.join(DOSSIERS_DIR, entry.legacyFile), 'utf8'));
    assert.notEqual(res.spec_id, legacyArt.dossier.identity.spec_id, `${entry.file} v2 spec_id must differ from legacy v1`);

    // Ensure on-disk extraction directly matches recorded binding
    const reextracted = extractCanonicalLeanBehavioralSpec({
      lean_module: res.behavioral_spec_binding.lean_module,
      lean_defs: res.behavioral_spec_binding.lean_defs,
      repo_root: REPO_ROOT,
    });
    assert.equal(reextracted.canonical_behavioral_spec_blake3, res.behavioral_spec_binding.canonical_behavioral_spec_blake3);
  }
});

// ============================================================================
// M1: Structured Precondition Implication Lattice (`preconditionImplies`)
// ============================================================================

test('M1.1 Exact audit failure scenario: candidate requiring 64B alignment replacing 1B baseline -> REJECTED (E_SUBSUMPTION_STRONGER_PRECONDITION)', () => {
  const specId = computeSpecId({
    spec_version: 'v2',
    spec_sem_id: 'noble-m1-sem/v2',
    pure_spec_ast: { name: 'buf_kernel' },
    behavioral_spec_source: 'def bufKernel (x : Nat) : Nat := x',
  }).spec_id;

  const baseline = {
    spec_id: specId,
    preconditions: {
      min_buffer_bytes: { dst: 64, src: 64 },
      max_input_bytes: 1024,
      required_alignment_bytes: 1,
      required_isa: ['x86_64'],
      disjoint_buffers: true,
      custom_predicates: ['len_even'],
    },
    capabilities: ['mem.region.rw'],
  };
  const candidate64B = {
    spec_id: specId,
    preconditions: {
      min_buffer_bytes: { dst: 64, src: 64 },
      max_input_bytes: 1024,
      required_alignment_bytes: 64, // STRONGER than baseline 1B!
      required_isa: ['x86_64'],
      disjoint_buffers: true,
      custom_predicates: ['len_even'],
    },
    capabilities: ['mem.region.rw'],
  };

  const preOnly = preconditionImplies(baseline, candidate64B);
  assert.equal(preOnly.ok, false);
  assert.equal(preOnly.implies, false);
  assert.equal(preOnly.code, 'E_SUBSUMPTION_STRONGER_PRECONDITION');

  const subRes = checkSubsumption(candidate64B, baseline);
  assert.equal(subRes.ok, false);
  assert.equal(subRes.subsumes, false);
  assert.equal(subRes.diagnostic.code, 'E_SUBSUMPTION_STRONGER_PRECONDITION');
  assert.ok(subRes.violations.some((v) => v.dimension === 'preconditions.required_alignment_bytes'));

  // Non-dividing alignment (6 does not divide 8 even though 6 <= 8) must ALSO be rejected!
  const nonDiv = preconditionImplies(
    { required_alignment_bytes: 8 },
    { required_alignment_bytes: 6 },
  );
  assert.equal(nonDiv.ok, false);
  assert.equal(nonDiv.code, 'E_SUBSUMPTION_STRONGER_PRECONDITION');
});

test('M1.2 Missing or empty preconditions (or legacy precondition_strength=0) -> FAIL CLOSED (E_SUBSUMPTION_MISSING_PRECONDITION)', () => {
  const specId = computeSpecId({
    spec_version: 'v2',
    spec_sem_id: 'noble-m1-sem/v2',
    pure_spec_ast: { name: 'buf_kernel' },
    behavioral_spec_source: 'def bufKernel (x : Nat) : Nat := x',
  }).spec_id;

  const validBaseline = {
    spec_id: specId,
    preconditions: { required_alignment_bytes: 64, max_input_bytes: 1024 },
    capabilities: [],
  };

  // Candidate omits preconditions entirely
  const r1 = checkSubsumption({ spec_id: specId, capabilities: [] }, validBaseline);
  assert.equal(r1.ok, false);
  assert.equal(r1.diagnostic.code, 'E_SUBSUMPTION_MISSING_PRECONDITION');

  // Candidate tries legacy integer precondition_strength: 0 cheat
  const r2 = checkSubsumption({ spec_id: specId, precondition_strength: 0, capabilities: [] }, validBaseline);
  assert.equal(r2.ok, false);
  assert.equal(r2.diagnostic.code, 'E_SUBSUMPTION_MISSING_PRECONDITION');

  // Baseline omits preconditions
  const r3 = checkSubsumption(validBaseline, { spec_id: specId, capabilities: [] });
  assert.equal(r3.ok, false);
  assert.equal(r3.diagnostic.code, 'E_SUBSUMPTION_MISSING_PRECONDITION');

  // Candidate passes empty preconditions {}
  const r4 = checkSubsumption({ spec_id: specId, preconditions: {}, capabilities: [] }, validBaseline);
  assert.equal(r4.ok, false);
  assert.equal(r4.diagnostic.code, 'E_SUBSUMPTION_MISSING_PRECONDITION');

  // Unknown precondition field fails closed
  const r5 = preconditionImplies(
    { required_alignment_bytes: 1 },
    { required_alignment_bytes: 1, hidden_backdoor: true },
  );
  assert.equal(r5.ok, false);
  assert.equal(r5.code, 'E_SUBSUMPTION_MISSING_PRECONDITION');
});

test('M1.3 Full precondition lattice: weakening accepted, strengthening on every dimension rejected', () => {
  const specId = computeSpecId({
    spec_version: 'v2',
    spec_sem_id: 'noble-m1-sem/v2',
    pure_spec_ast: { name: 'buf_kernel' },
    behavioral_spec_source: 'def bufKernel (x : Nat) : Nat := x',
  }).spec_id;

  const baseline = {
    spec_id: specId,
    preconditions: {
      min_buffer_bytes: { state: 256, io: 2048 },
      max_input_bytes: 1024,
      required_alignment_bytes: 64,
      required_isa: ['x86_64', 'avx2'],
      disjoint_buffers: true,
      custom_predicates: ['p1', 'p2'],
    },
    capabilities: ['mem.region.rw'],
  };

  // Weakening alignment 64 -> 1, larger max_input_bytes 1024 -> 4096, smaller buffer min, subset ISA, disjoint false, subset predicates -> ACCEPTED
  const weakerCandidate = {
    spec_id: specId,
    preconditions: {
      min_buffer_bytes: { state: 200, io: 1024 },
      max_input_bytes: 4096,
      required_alignment_bytes: 1,
      required_isa: ['x86_64'],
      disjoint_buffers: false,
      custom_predicates: ['p1'],
    },
    capabilities: ['mem.region.rw'],
  };
  const acceptRes = checkSubsumption(weakerCandidate, baseline);
  assert.equal(acceptRes.ok, true, `Weaker candidate should be accepted: ${JSON.stringify(acceptRes)}`);
  assert.equal(acceptRes.subsumes, true);

  // Unbounded max_input_bytes (null) replacing bounded 1024 -> ACCEPTED
  const unboundedRes = checkSubsumption(
    { ...weakerCandidate, preconditions: { ...weakerCandidate.preconditions, max_input_bytes: null } },
    baseline,
  );
  assert.equal(unboundedRes.ok, true);

  // Strengthening each dimension individually -> REJECTED with E_SUBSUMPTION_STRONGER_PRECONDITION
  const strongerCases = [
    ['larger_min_buffer', { ...weakerCandidate.preconditions, min_buffer_bytes: { state: 512, io: 1024 } }],
    ['new_required_buffer', { ...weakerCandidate.preconditions, min_buffer_bytes: { state: 200, extra_buf: 16 } }],
    ['smaller_max_input', { ...weakerCandidate.preconditions, max_input_bytes: 512 }],
    ['extra_isa', { ...weakerCandidate.preconditions, required_isa: ['x86_64', 'avx512f'] }],
    ['extra_custom_predicate', { ...weakerCandidate.preconditions, custom_predicates: ['p1', 'p3'] }],
  ];
  for (const [label, pre] of strongerCases) {
    const r = checkSubsumption({ ...weakerCandidate, preconditions: pre }, baseline);
    assert.equal(r.ok, false, `Stronger case ${label} MUST fail closed`);
    assert.equal(r.diagnostic.code, 'E_SUBSUMPTION_STRONGER_PRECONDITION', `Case ${label} wrong error code`);
  }

  // disjoint_buffers: true replacing disjoint_buffers: false -> REJECTED
  const disjointStrengthen = checkSubsumption(
    { ...weakerCandidate, preconditions: { ...weakerCandidate.preconditions, disjoint_buffers: true } },
    { ...baseline, preconditions: { ...baseline.preconditions, disjoint_buffers: false } },
  );
  assert.equal(disjointStrengthen.ok, false);
  assert.equal(disjointStrengthen.diagnostic.code, 'E_SUBSUMPTION_STRONGER_PRECONDITION');

  // Bounded max_input_bytes replacing unbounded (null) -> REJECTED
  const boundOnUnbounded = checkSubsumption(
    { ...weakerCandidate, preconditions: { ...weakerCandidate.preconditions, max_input_bytes: 4096 } },
    { ...baseline, preconditions: { ...baseline.preconditions, max_input_bytes: null } },
  );
  assert.equal(boundOnUnbounded.ok, false);
  assert.equal(boundOnUnbounded.diagnostic.code, 'E_SUBSUMPTION_STRONGER_PRECONDITION');
});

// ============================================================================
// M2: Honest Corpus Mutation Kill-Rate & Human Approval Reporting
// ============================================================================

test('M2.1 Mutation harness emits corpus_mutation_kill_rate & non-omittable scope disclosure on pass and fail', () => {
  const ref = (x) => ({ outcome: 'ok', y: x * 2 });
  const passRes = runMutationKillHarness({
    referenceSpec: ref,
    specCheck: (_inp, a, e) => ({ ok: a.y === e.y, violated_clause: 'double' }),
    mutants: [{ id: 'm1', description: 'returns x', fn: (x) => ({ outcome: 'ok', y: x }) }],
    testCorpus: [{ name: 'five', input: 5 }],
  });
  assert.equal(passRes.ok, true);
  assert.equal(passRes.corpus_mutation_kill_rate, 1.0);
  assert.equal(passRes.mutation_kill_rate, 1.0);
  assert.equal(passRes.kill_rate, 1.0);
  assert.equal(passRes.mutation_evidence_scope, 'test_corpus_discriminating_power_only_not_human_intent');
  assert.equal(passRes.independent_human_review_required, true);

  const failRes = runMutationKillHarness({
    referenceSpec: ref,
    specCheck: () => ({ ok: true }),
    mutants: [{ id: 'm1', description: 'returns 0', fn: () => ({ outcome: 'ok', y: 0 }) }],
    testCorpus: [{ name: 'five', input: 5 }],
  });
  assert.equal(failRes.ok, false);
  assert.equal(failRes.corpus_mutation_kill_rate, 0);
  assert.equal(failRes.mutation_evidence_scope, 'test_corpus_discriminating_power_only_not_human_intent');
  assert.equal(failRes.independent_human_review_required, true);
  assert.equal(failRes.diagnostic.code, 'E_SPEC_MUTANT_SURVIVED');
  assert.equal(failRes.diagnostic.payload.mutation_evidence_scope, 'test_corpus_discriminating_power_only_not_human_intent');
});

test('M2.2 verifyDossier never treats self_generated_not_cryptographic_signature as human_approved, and validates real detached approval', () => {
  // 1. Self-generated v2 dossier -> human_approved: false
  const keccakV2 = JSON.parse(fs.readFileSync(path.join(DOSSIERS_DIR, 'keccak-sha3-fips202.v2.json'), 'utf8'));
  const v2Check = verifyDossier(keccakV2, { repo_root: REPO_ROOT });
  assert.equal(v2Check.ok, true);
  assert.equal(v2Check.human_approved, false);
  assert.equal(v2Check.human_approval.reason, 'self_generated_not_cryptographic_signature');

  // 2. Even if someone passes an approval_record marked self_generated_not_cryptographic_signature -> STILL false!
  const fakeSelfApproval = verifyDossier(keccakV2, {
    repo_root: REPO_ROOT,
    approval_record: {
      schema: 'noble-spec-dossier-human-approval/v1',
      dossier_blake3: keccakV2.dossier.dossier_blake3,
      spec_id: keccakV2.dossier.identity.spec_id,
      approved_by: 'Britton',
      self_generated_not_cryptographic_signature: true,
    },
  });
  assert.equal(fakeSelfApproval.ok, true);
  assert.equal(fakeSelfApproval.human_approved, false);

  // 3. Real detached human approval bound to exact dossier_blake3 + spec_id (r5-composed-auth-nvme.v1) -> human_approved: true!
  const composedV1 = JSON.parse(fs.readFileSync(path.join(DOSSIERS_DIR, 'r5-composed-auth-nvme.v1.json'), 'utf8'));
  const composedApproval = JSON.parse(
    fs.readFileSync(path.join(DOSSIERS_DIR, 'r5-composed-auth-nvme.v1.approval.json'), 'utf8'),
  );
  const composedVerified = verifyDossier(composedV1, {
    repo_root: REPO_ROOT,
    allow_legacy_v1: true,
    approval_record: composedApproval,
  });
  assert.equal(composedVerified.ok, true);
  assert.equal(composedVerified.spec_binding_kind, 'legacy_v1_config_only');
  assert.equal(composedVerified.human_approved, true);
  assert.equal(composedVerified.human_approval.approved_by, 'Britton');

  // 4. Detached approval with mismatched dossier_blake3 -> human_approved: false!
  const mismatchedApproval = verifyDossier(composedV1, {
    repo_root: REPO_ROOT,
    allow_legacy_v1: true,
    approval_record: { ...composedApproval, dossier_blake3: '0'.repeat(64) },
  });
  assert.equal(mismatchedApproval.ok, true);
  assert.equal(mismatchedApproval.human_approved, false);

  // 5. Rendered markdown includes honest M2 scope disclosure and behavioral binding
  const md = renderSpecDossierMarkdown(keccakV2.dossier);
  assert.ok(md.includes('Corpus Mutation Kill Rate'), 'Markdown must label Corpus Mutation Kill Rate');
  assert.ok(md.includes(MUTATION_EVIDENCE_SCOPE), 'Markdown must disclose mutation_evidence_scope');
  assert.ok(md.includes('behavioral_lean_v2'), 'Markdown must show behavioral_lean_v2 binding kind');
  assert.ok(md.includes('Human Approved:** `false`'), 'Markdown must honestly report Human Approved: false');
});

console.log(`\n[ALL PASS] Soundness C3 + M1 + M2 regression suite: ${passed}/${passed} tests passed.`);
