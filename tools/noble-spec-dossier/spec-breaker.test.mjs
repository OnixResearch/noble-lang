#!/usr/bin/env bun
/**
 * Adversarial Multi-Attack Spec Red-Teamer Test Suite
 * (`tools/noble-spec-dossier/spec-breaker.test.mjs`)
 *
 * Verifies:
 *  1. Hardened dossier refutes all 6 attack classes (`status: "redteam_clean"`, exit 0).
 *  2. 6 targeted intentionally weakened dossiers — each omitting ONE defense —
 *     are each caught fail-closed with `E_SPEC_REDTEAM_EXPLOIT_FOUND`, exit code 1,
 *     and structured counterexample fields for the exact expected `attack_class`.
 *  3. Existing `spec-breaker.mjs --self-test --json` remains 100% green.
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { blake3Domain, canonicalJson } from './blake3.mjs';
import {
  E_SPEC_REDTEAM_EXPLOIT_FOUND,
  REDTEAM_ATTACK_CLASSES,
  redTeamDossierObject,
} from './spec-breaker.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SPEC_BREAKER_PATH = path.join(__dirname, 'spec-breaker.mjs');

const DOMAIN_SPEC = 'noble-spec/v1';
const DOMAIN_CONTRACT = 'noble-contract/v1';
const DOMAIN_ABI = 'noble-abi/v1';
const DOMAIN_DOSSIER = 'noble-spec-dossier/v1';

function buildHardenedDossier() {
  const specObj = {
    spec_sem_id: 'noble-aead-canonical-spec/v1',
    pure_spec_ast: {
      name: 'hardened_aead_verify_and_decode',
      arithmetic_width_bits: 64,
      params: { q: 3329 },
      max_len: 1024,
      bounded_loops: true,
      max_steps: 4096,
      input_domain_invariants: [
        'every coefficient must satisfy 0 <= coeff < 3329 (non-canonical >= 3329 rejected)',
        'full_input_dependence: every byte of input[0..len] affects tag verification',
        'error paths zero_wipe plaintext buffer and guarantee non_leakage',
      ],
    },
  };
  const specCanonical = canonicalJson(specObj);
  const specId = blake3Domain(DOMAIN_SPEC, specCanonical);

  const contractObj = {
    spec_id: specId,
    types: {
      params: [
        { name: 'input', kind: 'buf_ro' },
        { name: 'out_pt', kind: 'buf_rw' },
        { name: 'len', kind: 'u64' },
      ],
    },
    ownership: {
      read_only_regions: ['input[0..len]'],
      error_path_postcondition: 'zero_wipe out_pt on auth failure (no_plaintext_leak)',
    },
    sparse_grades: {
      max_steps: 4096,
      bounded_loops: true,
    },
  };
  const contractCanonical = canonicalJson(contractObj);
  const contractId = blake3Domain(DOMAIN_CONTRACT, contractCanonical);

  const abiObj = {
    contract_id: contractId,
    target: 'x86_64-unknown-none',
    calling_conv: 'sysv64',
    max_stack_bytes: 512,
    allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11'],
  };
  const abiCanonical = canonicalJson(abiObj);
  const abiId = blake3Domain(DOMAIN_ABI, abiCanonical);

  const coreDossier = {
    title: 'hardened-aead-canonical-decoder',
    frozen: true,
    identity: {
      spec_id: specId,
      contract_id: contractId,
      spec_sem_id: specObj.spec_sem_id,
      abi_ids: [{ abi_id: abiId, target: abiObj.target, max_stack_bytes: abiObj.max_stack_bytes }],
    },
    oom_success_region: 'stack_only_no_heap_alloc_max_512B',
    pod_store_invariant: 'pod_only_zero_raw_pointers',
    decision_table: [
      { case: 'valid_auth_and_canonical', rc: 0, mutation: 'out_pt_only' },
      { case: 'reject_non_canonical_coeff_ge_3329', rc: -1, mutation: 'zero_wipe_out_pt_no_leak' },
      { case: 'reject_auth_tag_mismatch', rc: -2, mutation: 'zero_wipe_out_pt_no_leak' },
    ],
    satisfiability_witnesses: [
      { case: 'valid_auth_and_canonical', rc: 0 },
      { case: 'reject_non_canonical_coeff_ge_3329', rc: -1 },
      { case: 'reject_auth_tag_mismatch', rc: -2 },
    ],
    oracle_vectors: [
      {
        name: 'valid_min_zero_and_one',
        input: { bytes: [0x41, 0x00, 0x01], coeff: 0, len: 1, max_check: 1024 },
        expected: { rc: 0, tag_ok: true },
      },
      {
        name: 'reject_tail_modified_suffix',
        input: { bytes: [0x41, 0x00, 0xff], coeff: 3328, len: 1024, wrap_probe: '18446744073709551615' },
        expected: { rc: -2, tag_ok: false },
      },
      {
        name: 'reject_non_canonical_coeff_eq_q_3329',
        input: { bytes: [0x41, 0x01, 0x02], coeff: 3329, len: 3 },
        expected: { rc: -1, tag_ok: false },
      },
    ],
    dual_spec_agreement: { agreed: true, cases_checked: 64 },
    mutation_kill_summary: {
      total_mutants: 3,
      killed_count: 3,
      kill_rate: 1,
      results: [
        { id: 'M_TAIL_TRUNC', description: 'ignores trailing bytes i >= 1', killed: true, killed_by: { test_name: 'reject_tail_modified_suffix' } },
        { id: 'M_OFF_BY_ONE_Q', description: 'accepts coeff <= 3329 instead of < 3329', killed: true, killed_by: { test_name: 'reject_non_canonical_coeff_eq_q_3329' } },
        { id: 'M_SKIP_WIPE', description: 'omits zero-wipe on auth failure', killed: true, killed_by: { test_name: 'reject_auth_tag_mismatch' } },
      ],
    },
  };

  const dossierBlake3 = blake3Domain(DOMAIN_DOSSIER, canonicalJson(coreDossier));
  return {
    spec_canonical_json: specCanonical,
    contract_canonical_json: contractCanonical,
    abi_canonical_json: abiCanonical,
    dossier: {
      ...coreDossier,
      dossier_blake3: dossierBlake3,
    },
  };
}

function runRedTeamCli(dossierObj, tmpDir, name) {
  const filePath = path.join(tmpDir, `${name}.json`);
  fs.writeFileSync(filePath, JSON.stringify(dossierObj, null, 2));
  const res = spawnSync(
    process.execPath,
    [SPEC_BREAKER_PATH, '--dossier', filePath, '--red-team', '--fail-on-exploit', '--json'],
    { encoding: 'utf8' },
  );
  assert.ok(res.stdout && res.stdout.trim().length > 0, `Expected JSON stdout for ${name}, stderr=${res.stderr}`);
  const parsed = JSON.parse(res.stdout);
  return { status: res.status, report: parsed };
}

function assertCounterexampleShape(exploit, expectedClass) {
  assert.equal(exploit.attack_class, expectedClass);
  assert.ok(typeof exploit.severity === 'string' && exploit.severity.length > 0);
  assert.ok(exploit.witness_input !== undefined && exploit.witness_input !== null);
  assert.ok(exploit.malicious_output !== undefined && exploit.malicious_output !== null);
  assert.ok(typeof exploit.human_question === 'string' && exploit.human_question.length > 10);
  assert.ok(typeof exploit.suggested_spec_clause === 'string' && exploit.suggested_spec_clause.length > 10);
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-spec-redteam-'));
let testsPassed = 0;

try {
  // 1. Hardened dossier refutes all 6 attack classes
  {
    const hardened = buildHardenedDossier();
    const inMem = redTeamDossierObject(hardened, '<test:hardened>');
    assert.equal(inMem.status, 'redteam_clean');
    assert.equal(inMem.error_code, null);
    assert.equal(inMem.attack_classes_tested, 6);
    assert.equal(inMem.attack_classes_refuted, 6);
    assert.equal(inMem.surviving_exploits_count, 0);
    assert.deepEqual(
      inMem.class_results.map((c) => c.attack_class),
      [...REDTEAM_ATTACK_CLASSES],
    );

    const cli = runRedTeamCli(hardened, tmpDir, 'hardened');
    assert.equal(cli.status, 0, 'Hardened dossier must exit 0');
    assert.equal(cli.report.status, 'redteam_clean');
    assert.equal(cli.report.surviving_exploits_count, 0);
    testsPassed++;
  }

  // 2. Targeted weakened dossier #1: constant_degenerate
  {
    const d = buildHardenedDossier();
    for (const v of d.dossier.oracle_vectors) {
      v.expected = { rc: 0, tag_ok: true };
    }
    d.dossier.satisfiability_witnesses = [{ case: 'valid_auth_and_canonical', rc: 0 }];
    const cli = runRedTeamCli(d, tmpDir, 'weak_constant_degenerate');
    assert.equal(cli.status, 1);
    assert.equal(cli.report.error_code, E_SPEC_REDTEAM_EXPLOIT_FOUND);
    const hit = cli.report.surviving_exploits.find((e) => e.attack_class === 'constant_degenerate');
    assert.ok(hit, 'Expected constant_degenerate exploit to survive');
    assertCounterexampleShape(hit, 'constant_degenerate');
    testsPassed++;
  }

  // 3. Targeted weakened dossier #2: tail_truncation
  {
    const d = buildHardenedDossier();
    const spec = JSON.parse(d.spec_canonical_json);
    spec.pure_spec_ast.input_domain_invariants = [
      'every coefficient must satisfy 0 <= coeff < 3329 (non-canonical >= 3329 rejected)',
      'error paths zero_wipe plaintext buffer and guarantee non_leakage',
    ];
    d.spec_canonical_json = canonicalJson(spec);
    d.dossier.oracle_vectors = d.dossier.oracle_vectors.map((v, idx) => ({
      ...v,
      name: v.name.replace('tail', 'vec'),
      input: { ...v.input, bytes: [idx] },
    }));
    d.dossier.mutation_kill_summary.results = d.dossier.mutation_kill_summary.results.filter(
      (m) => m.id !== 'M_TAIL_TRUNC',
    );
    const cli = runRedTeamCli(d, tmpDir, 'weak_tail_truncation');
    assert.equal(cli.status, 1);
    assert.equal(cli.report.error_code, E_SPEC_REDTEAM_EXPLOIT_FOUND);
    const hit = cli.report.surviving_exploits.find((e) => e.attack_class === 'tail_truncation');
    assert.ok(hit, 'Expected tail_truncation exploit to survive');
    assertCounterexampleShape(hit, 'tail_truncation');
    testsPassed++;
  }

  // 4. Targeted weakened dossier #3: off_by_one_boundary
  {
    const d = buildHardenedDossier();
    d.dossier.oracle_vectors = [
      {
        name: 'mid_range_valid',
        input: { bytes: [0x41, 0x02, 0x03], coeff: 100, len: 5 },
        expected: { rc: 0, tag_ok: true },
      },
      {
        name: 'mid_range_invalid',
        input: { bytes: [0x41, 0x02, 0xff], coeff: 200, len: 5 },
        expected: { rc: -2, tag_ok: false },
      },
    ];
    d.dossier.mutation_kill_summary.results = d.dossier.mutation_kill_summary.results.filter(
      (m) => m.id !== 'M_OFF_BY_ONE_Q',
    );
    const cli = runRedTeamCli(d, tmpDir, 'weak_off_by_one_boundary');
    assert.equal(cli.status, 1);
    assert.equal(cli.report.error_code, E_SPEC_REDTEAM_EXPLOIT_FOUND);
    const hit = cli.report.surviving_exploits.find((e) => e.attack_class === 'off_by_one_boundary');
    assert.ok(hit, 'Expected off_by_one_boundary exploit to survive');
    assertCounterexampleShape(hit, 'off_by_one_boundary');
    testsPassed++;
  }

  // 5. Targeted weakened dossier #4: non_canonical_accept
  {
    const d = buildHardenedDossier();
    const spec = JSON.parse(d.spec_canonical_json);
    delete spec.pure_spec_ast.input_domain_invariants;
    d.spec_canonical_json = canonicalJson(spec);
    d.dossier.decision_table = [{ case: 'valid_only', rc: 0, mutation: 'out_pt_only' }];
    d.dossier.mutation_kill_summary.results = d.dossier.mutation_kill_summary.results.filter(
      (m) => m.id !== 'M_OFF_BY_ONE_Q',
    );
    const cli = runRedTeamCli(d, tmpDir, 'weak_non_canonical_accept');
    assert.equal(cli.status, 1);
    assert.equal(cli.report.error_code, E_SPEC_REDTEAM_EXPLOIT_FOUND);
    const hit = cli.report.surviving_exploits.find((e) => e.attack_class === 'non_canonical_accept');
    assert.ok(hit, 'Expected non_canonical_accept exploit to survive');
    assertCounterexampleShape(hit, 'non_canonical_accept');
    testsPassed++;
  }

  // 6. Targeted weakened dossier #5: missing_failure_wipe
  {
    const d = buildHardenedDossier();
    for (const row of d.dossier.decision_table) {
      if (row.rc < 0) {
        delete row.mutation;
      }
    }
    const cli = runRedTeamCli(d, tmpDir, 'weak_missing_failure_wipe');
    assert.equal(cli.status, 1);
    assert.equal(cli.report.error_code, E_SPEC_REDTEAM_EXPLOIT_FOUND);
    const hit = cli.report.surviving_exploits.find((e) => e.attack_class === 'missing_failure_wipe');
    assert.ok(hit, 'Expected missing_failure_wipe exploit to survive');
    assertCounterexampleShape(hit, 'missing_failure_wipe');
    testsPassed++;
  }

  // 7. Targeted weakened dossier #6: unbounded_resource_dos
  {
    const d = buildHardenedDossier();
    delete d.dossier.oom_success_region;
    const spec = JSON.parse(d.spec_canonical_json);
    delete spec.pure_spec_ast.max_steps;
    delete spec.pure_spec_ast.bounded_loops;
    d.spec_canonical_json = canonicalJson(spec);
    const contract = JSON.parse(d.contract_canonical_json);
    contract.sparse_grades = {};
    d.contract_canonical_json = canonicalJson(contract);
    const cli = runRedTeamCli(d, tmpDir, 'weak_unbounded_resource_dos');
    assert.equal(cli.status, 1);
    assert.equal(cli.report.error_code, E_SPEC_REDTEAM_EXPLOIT_FOUND);
    const hit = cli.report.surviving_exploits.find((e) => e.attack_class === 'unbounded_resource_dos');
    assert.ok(hit, 'Expected unbounded_resource_dos exploit to survive');
    assertCounterexampleShape(hit, 'unbounded_resource_dos');
    testsPassed++;
  }

  // 8. Existing --self-test --json remains 100% green
  {
    const res = spawnSync(process.execPath, [SPEC_BREAKER_PATH, '--self-test', '--json'], {
      encoding: 'utf8',
    });
    assert.equal(res.status, 0, `spec-breaker --self-test failed: ${res.stderr}`);
    const parsed = JSON.parse(res.stdout);
    assert.equal(parsed.passed, true);
    assert.ok(parsed.adversarial_cases_passed >= 9);
    testsPassed++;
  }

  console.log(
    JSON.stringify(
      {
        schema: 'noble-spec-breaker-redteam-test/v1',
        passed: true,
        tests_passed: testsPassed,
        attack_classes_verified: REDTEAM_ATTACK_CLASSES,
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
