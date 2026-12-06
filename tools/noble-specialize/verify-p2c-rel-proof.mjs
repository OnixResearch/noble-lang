#!/usr/bin/env bun
/**
 * Phase 2C Track B Verification Harness (`tools/noble-specialize/verify-p2c-rel-proof.mjs`)
 *
 * Verifies the formal relational equivalence theorem between specialized and generic
 * firewall SSA under explicit `SpecializationGuard` (`NobleSpecializerRelSem.lean`):
 *   - Stage 1: Compile `verification/gpu-lower/proofs/NobleSpecializerRelSem.lean` in private `/tmp`,
 *       audit `#print axioms` on ALL exported theorems (`["Classical.choice", "Quot.sound", "propext"]` only),
 *       run `leanexport` -> `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack), and
 *       run `leanchecker-paranoid --fresh`.
 *   - Stage 2: Hash `tools/noble-specialize/specialize.mjs` and
 *       `tools/noble-specialize/receipts/r6-specialize-receipt.json`, confirming Policy v1 & v2
 *       satisfy all proved `SpecializationGuard` bounds and match the R6 receipt hashes.
 *   - Stage 3: Write clean receipt `tools/noble-specialize/receipts/p2c-specializer-rel-proof-receipt.json`
 *       (zero host-local paths, zero `.olean`s in `proofs/`, explicit residual boundary).
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import {
  ACTION,
  MAX_RULES,
  POLICY_V1,
  POLICY_V2,
  computePolicyBlake3,
} from './specialize.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_BIN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_BIN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_BIN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_BIN_DIR, 'leanchecker-paranoid');

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const REL_PROOF_PATH = path.join(PROOF_DIR, 'NobleSpecializerRelSem.lean');
const SPECIALIZE_MJS_PATH = path.join(REPO_ROOT, 'tools', 'noble-specialize', 'specialize.mjs');
const R6_RECEIPT_PATH = path.join(
  REPO_ROOT,
  'tools',
  'noble-specialize',
  'receipts',
  'r6-specialize-receipt.json',
);
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'tools',
  'noble-specialize',
  'receipts',
  'p2c-specializer-rel-proof-receipt.json',
);

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const EXPORTED_THEOREMS = [
  'NobleSpecializerRelSem.policy_v1_satisfies_guard',
  'NobleSpecializerRelSem.policy_v2_satisfies_guard',
  'NobleSpecializerRelSem.specializer_relational_equiv',
  'NobleSpecializerRelSem.specializer_preserves_drop_invariants',
  'NobleSpecializerRelSem.policy_hotswap_v1_to_v2_sound',
  'NobleSpecializerRelSem.neg_unguarded_policy_diverges',
];

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900000,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
}

function assertNoOleansInProofDir() {
  const oleans = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(oleans.length, 0, `Forbidden .olean files in proof dir: ${oleans.join(', ')}`);
}

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(ALLOWED_AXIOMS.has(ax), `${label}: forbidden axiom '${ax}'`);
  }
}

function parseAxioms(stdout) {
  const result = {};
  const depRe = /'([^']+)' depends on axioms: \[([\s\S]*?)\]/g;
  for (const m of stdout.matchAll(depRe)) {
    const thm = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    assertPureAxioms(axs, thm);
    result[thm] = axs;
  }
  const noneRe = /'([^']+)' does not depend on any axioms/g;
  for (const m of stdout.matchAll(noneRe)) {
    result[m[1]] = [];
  }
  return result;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m =
    combined.match(/checked\s+(\d+)\s+declarations/i) ||
    combined.match(/verified\s+(\d+)\s+declarations/i) ||
    combined.match(/(\d+)\s+declarations/i);
  return m ? Number(m[1]) : null;
}

function runStage1LeanProof(oleanDir) {
  console.log('\n=== [Stage 1] Relational Proof (`NobleSpecializerRelSem.lean`) ===');
  assert.ok(fs.existsSync(REL_PROOF_PATH), `Missing ${REL_PROOF_PATH}`);
  const leanSrc = fs.readFileSync(REL_PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const proofSha256 = sha256File(REL_PROOF_PATH);

  // Guard against sorry/admit/axiom/native_decide/bv_decide outside comments
  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom|native_decide|bv_decide)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in proof: ${forbidden.join(', ')}`);

  const oleanPath = path.join(oleanDir, 'NobleSpecializerRelSem.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: oleanDir,
  };

  const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, REL_PROOF_PATH], { env: leanEnv });
  assert.equal(
    compileRes.status,
    0,
    `NobleSpecializerRelSem.lean compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`,
  );
  const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
  const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
  assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);

  // Axiom audit on EVERY exported theorem
  const auditPath = path.join(oleanDir, 'AuditSpecializerRelAxioms.lean');
  fs.writeFileSync(
    auditPath,
    ['import NobleSpecializerRelSem', ...EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n'),
  );
  const auditRes = runCmd(LEAN_BIN, [auditPath], { env: leanEnv });
  assert.equal(auditRes.status, 0, `Axiom audit failed:\n${auditRes.stderr}\n${auditRes.stdout}`);
  const theoremAxioms = parseAxioms(auditRes.stdout);
  const observedSet = new Set();
  for (const thm of EXPORTED_THEOREMS) {
    assert.ok(Object.prototype.hasOwnProperty.call(theoremAxioms, thm), `Missing axiom report for ${thm}`);
    for (const ax of theoremAxioms[thm]) observedSet.add(ax);
  }
  const observedAxioms = [...observedSet].sort();

  // Export & check with nanoda_bin (strict 8 MiB stack)
  const exportPath = path.join(oleanDir, 'NobleSpecializerRelSem.export');
  const expRes = runCmd(LEANEXPORT_BIN, ['NobleSpecializerRelSem', '--', ...EXPORTED_THEOREMS], {
    env: leanEnv,
  });
  assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
  fs.writeFileSync(exportPath, expRes.stdout);

  const nanodaCfgPath = path.join(oleanDir, 'spec-rel-nanoda.json');
  fs.writeFileSync(
    nanodaCfgPath,
    JSON.stringify(
      {
        export_file_path: exportPath,
        use_stdin: false,
        num_threads: 1,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        unpermitted_axiom_hard_error: true,
        unsafe_permit_all_axioms: false,
        nat_extension: true,
        string_extension: true,
        print_success_message: true,
        stack_size_bytes: 8388608,
      },
      null,
      2,
    ),
  );
  const nanodaRes = runCmd('bash', ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaCfgPath}"`], {
    env: leanEnv,
  });
  assert.equal(
    nanodaRes.status,
    0,
    `nanoda_bin (8 MiB) FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`,
  );
  const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
  assert.ok(nanodaDecls !== null && nanodaDecls > 0, `Expected positive nanoda decl count: ${nanodaRes.stdout}`);

  // Check with leanchecker-paranoid --fresh
  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NobleSpecializerRelSem'], { env: leanEnv });
  assert.equal(
    paranoidRes.status,
    0,
    `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`,
  );

  assertNoOleansInProofDir();
  console.log(
    `[Stage 1 PASS] NobleSpecializerRelSem.lean (${leanLines} lines, ${EXPORTED_THEOREMS.length} theorems) VERIFIED | axioms=${JSON.stringify(observedAxioms)} | nanoda_8MiB=${nanodaDecls} decls (${nanodaRes.wall_ms} ms) | paranoid=${paranoidRes.wall_ms} ms`,
  );

  return {
    verified: true,
    proof_relpath: 'verification/gpu-lower/proofs/NobleSpecializerRelSem.lean',
    proof_sha256: proofSha256,
    line_count: leanLines,
    exported_theorem_count: EXPORTED_THEOREMS.length,
    exported_theorems: EXPORTED_THEOREMS,
    theorem_axioms: theoremAxioms,
    observed_axioms: observedAxioms,
    sorry_count: 0,
    lean_warnings: warningCount,
    lean_compile_ms: compileRes.wall_ms,
    nanoda_8mb_passed: true,
    nanoda_stack_size_bytes: 8388608,
    nanoda_declarations_checked: nanodaDecls,
    nanoda_ms: nanodaRes.wall_ms,
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: paranoidRes.wall_ms,
  };
}

function checkPolicySatisfiesGuard(policy) {
  const validActions = new Set([ACTION.ALLOW, ACTION.DROP, ACTION.RATE_LIMIT]);
  assert.ok(Array.isArray(policy.rules), `${policy.name}: rules must be array`);
  assert.ok(policy.rules.length > 0, `${policy.name}: rules must be non-empty`);
  assert.ok(
    policy.rules.length <= MAX_RULES,
    `${policy.name}: rule count ${policy.rules.length} exceeds MAX_RULES=${MAX_RULES}`,
  );
  assert.ok(validActions.has(policy.default_action), `${policy.name}: invalid default_action`);
  for (const r of policy.rules) {
    assert.ok(Number.isInteger(r.id) && r.id > 0, `${policy.name}: rule id must be > 0`);
    assert.ok(validActions.has(r.action), `${policy.name}: rule ${r.id} invalid action`);
    const masked = (r.src_prefix & r.src_mask) >>> 0;
    assert.equal(
      masked,
      r.src_prefix >>> 0,
      `${policy.name}: rule ${r.id} src_prefix not canonical under src_mask`,
    );
  }
  return {
    name: policy.name,
    version: policy.version,
    rule_count: policy.rules.length,
    max_rules_bound: MAX_RULES,
    satisfies_specialization_guard: true,
    policy_blake3: computePolicyBlake3(policy),
  };
}

function runStage2PolicyAndReceiptBinding() {
  console.log('\n=== [Stage 2] Specializer & R6 Receipt Binding ===');
  assert.ok(fs.existsSync(SPECIALIZE_MJS_PATH), `Missing ${SPECIALIZE_MJS_PATH}`);
  assert.ok(fs.existsSync(R6_RECEIPT_PATH), `Missing ${R6_RECEIPT_PATH}`);

  const specializeSha256 = sha256File(SPECIALIZE_MJS_PATH);
  const r6ReceiptSha256 = sha256File(R6_RECEIPT_PATH);
  const r6Receipt = JSON.parse(fs.readFileSync(R6_RECEIPT_PATH, 'utf8'));

  const v1Check = checkPolicySatisfiesGuard(POLICY_V1);
  const v2Check = checkPolicySatisfiesGuard(POLICY_V2);

  assert.equal(
    v1Check.policy_blake3,
    r6Receipt.stage1_specialized_v1.policy_blake3,
    'POLICY_V1 BLAKE3 mismatch vs r6-specialize-receipt.json',
  );
  assert.equal(
    v2Check.policy_blake3,
    r6Receipt.stage5_live_hotswap_v1_to_v2.policy_v2_blake3,
    'POLICY_V2 BLAKE3 mismatch vs r6-specialize-receipt.json',
  );
  assert.equal(r6Receipt.stage1_specialized_v1.partial_eval_metrics.rules_in, POLICY_V1.rules.length);
  assert.equal(r6Receipt.stage5_live_hotswap_v1_to_v2.partial_eval_metrics.rules_in, POLICY_V2.rules.length);

  console.log(
    `[Stage 2 PASS] Policy v1 (${v1Check.rule_count}/${MAX_RULES}) & Policy v2 (${v2Check.rule_count}/${MAX_RULES}) match SpecializationGuard & R6 receipt BLAKE3 hashes`,
  );

  return {
    specialize_mjs_relpath: 'tools/noble-specialize/specialize.mjs',
    specialize_mjs_sha256: specializeSha256,
    r6_receipt_relpath: 'tools/noble-specialize/receipts/r6-specialize-receipt.json',
    r6_receipt_sha256: r6ReceiptSha256,
    policy_v1: v1Check,
    policy_v2: v2Check,
  };
}

function main() {
  const tStart = performance.now();
  const oleanDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-p2c-spec-rel-'));
  try {
    const stage1 = runStage1LeanProof(oleanDir);
    const stage2 = runStage2PolicyAndReceiptBinding();
    assertNoOleansInProofDir();

    const receipt = {
      schema: 'noble-p2c-specializer-rel-proof-receipt/v1',
      status: 'verified',
      total_elapsed_ms: Number((performance.now() - tStart).toFixed(3)),
      stage1_lean_relational_proof: stage1,
      stage2_policy_and_receipt_binding: stage2,
      residual_boundary: {
        covered_by_relational_ssa_proof:
          'Universal equivalence of specialized loop-free constant-folded decision-tree evaluation (`evalSpecializedFirewall (specializePolicy policy) pkt`) against generic table-driven rule evaluation (`evalGenericFirewall policy pkt`) for all packets and all policies satisfying `SpecializationGuard`, drop-invariant preservation, atomic v1->v2 hot-swap soundness, and fail-closed divergence counterexample when `SpecializationGuard` is violated.',
        covered_separately_by_per_artifact_pcc:
          'Per-artifact x86-64 machine-code byte refinement of `spec_firewall_exec` and `generic_firewall_exec` against their respective `.nssa` StoreWorld IRs (independently verified by `noble-pcc verify-store-world-pcc --independent-kernel` in `tools/noble-specialize/receipts/r6-specialize-receipt.json`).',
        not_yet_mechanized:
          'Direct AST-level extraction proof from the JavaScript partial-evaluator emitter (`tools/noble-specialize/specialize.mjs`) into `NobleSpecializerRelSem.specializePolicy` remains a trusted correspondence audited by Stage 2 hash binding.',
      },
      hygiene: {
        leaked_proofs_oleans: 0,
        host_local_paths_in_receipt: 0,
      },
    };

    const serialized = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !/(\/home\/|\/Users\/|\/tmp\/)/.test(serialized),
      'Host-local path detected in receipt JSON!',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, serialized, 'utf8');
      console.log(`\n[Stage 3 PASS] Wrote clean receipt to tools/noble-specialize/receipts/p2c-specializer-rel-proof-receipt.json`);
    }
  } finally {
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
}

main();
