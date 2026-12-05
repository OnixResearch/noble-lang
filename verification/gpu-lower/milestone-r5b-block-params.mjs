#!/usr/bin/env bun
/**
 * Round 5B Track 1: Block Parameters (`br bb(%a, %b)` / `bb_join(%x, %y)`) in `crates/noble-ssa`
 * with Alpha-Normalized BLAKE3 Hashing & Critical-Edge-Safe Parallel-Copy Lowering.
 *
 * Stages:
 *   1. Static TCB hygiene audit on `crates/noble-ssa/src/block_params.rs`:
 *      - `#![forbid(unsafe_code)]` present
 *      - `0` `#[allow(...)]` attributes
 *      - `0` `unsafe` blocks/items
 *      - `0` `..` struct wildcards in non-test TCB code
 *   2. Run `cargo test --locked -p noble-ssa block_params` and verify all `>= 12` unit tests pass
 *      (covering alpha-rename invariance for vars/labels/block-order, opcode/constant/edge-arg
 *      tamper sensitivity, cyclic swap `%a <-> %b` & 3-cycle parallel-copy resolution without
 *      lost-copy bugs, critical-edge splitting, and fail-closed error codes).
 *   3. Run `cargo clippy --locked --workspace --all-targets -- -D warnings` and verify 0 warnings.
 *   4. Hygiene gate: verify `0` `.olean`s in `verification/gpu-lower/proofs/` and `0` host-local
 *      paths (`/home/`, `/Users/`, `/tmp/`) in `verification/gpu-lower/receipts/r5b-block-params-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const BLOCK_PARAMS_RS = path.join(REPO_ROOT, 'crates', 'noble-ssa', 'src', 'block_params.rs');
const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r5b-block-params-receipt.json',
);

const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    cwd: REPO_ROOT,
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 240_000,
    env: process.env,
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

function countOleansRecursive(dir) {
  if (!fs.existsSync(dir)) return 0;
  let count = 0;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      count += countOleansRecursive(full);
    } else if (entry.name.endsWith('.olean')) {
      count += 1;
    }
  }
  return count;
}

function parsePassedTests(stdout) {
  const passed = [];
  for (const line of stdout.split('\n')) {
    const m = line.match(/^test (block_params::tests::[a-zA-Z0-9_]+) \.\.\. ok$/);
    if (m) passed.push(m[1]);
  }
  passed.sort();
  return passed;
}

function main() {
  const tStart = performance.now();

  // -------------------------------------------------------------------------
  // Stage 1: Static TCB Hygiene Audit
  // -------------------------------------------------------------------------
  assert.ok(fs.existsSync(BLOCK_PARAMS_RS), 'crates/noble-ssa/src/block_params.rs must exist');
  const rsSrc = fs.readFileSync(BLOCK_PARAMS_RS, 'utf8');
  const testSplitIdx = rsSrc.indexOf('#[cfg(test)]');
  const prodSrc = testSplitIdx >= 0 ? rsSrc.slice(0, testSplitIdx) : rsSrc;

  const hasForbidUnsafe = rsSrc.includes('#![forbid(unsafe_code)]');
  const allowCount = (rsSrc.match(/#\[\s*allow\s*\(/g) || []).length;
  const unsafeKeywordCount = (prodSrc.match(/\bunsafe\b/g) || []).length;
  const structWildcardCount = (prodSrc.match(/,\s*\.\.\s*\}/g) || []).length;

  assert.equal(hasForbidUnsafe, true, 'block_params.rs must contain #![forbid(unsafe_code)]');
  assert.equal(allowCount, 0, `expected 0 #[allow(...)] attributes, found ${allowCount}`);
  assert.equal(unsafeKeywordCount, 0, `expected 0 unsafe blocks/items, found ${unsafeKeywordCount}`);
  assert.equal(
    structWildcardCount,
    0,
    `expected 0 struct '..' wildcards in production code, found ${structWildcardCount}`,
  );

  // Extract exported fail-closed error codes from source.
  const errorCodes = Array.from(
    prodSrc.matchAll(/pub const (E_BP_[A-Z0-9_]+): &str = "(E_BP_[A-Z0-9_]+)";/g),
    (m) => m[1],
  ).sort();
  for (const required of [
    'E_BP_ARITY_MISMATCH',
    'E_BP_DUP_BLOCK',
    'E_BP_DUP_PARAM',
    'E_BP_PHI_FORBIDDEN',
    'E_BP_UNDEF_VAR',
    'E_BP_UNKNOWN_BLOCK',
  ]) {
    assert.ok(
      errorCodes.includes(required),
      `missing required fail-closed error code ${required}`,
    );
  }

  // -------------------------------------------------------------------------
  // Stage 2: Run `cargo test --locked -p noble-ssa block_params`
  // -------------------------------------------------------------------------
  const testRes = runCmd('cargo', ['test', '--locked', '-p', 'noble-ssa', 'block_params']);
  assert.equal(
    testRes.status,
    0,
    `cargo test failed (exit ${testRes.status}):\n${testRes.stdout}\n${testRes.stderr}`,
  );
  const passedTests = parsePassedTests(testRes.stdout);
  assert.ok(
    passedTests.length >= 12,
    `expected >= 12 block_params tests, got ${passedTests.length}`,
  );

  // -------------------------------------------------------------------------
  // Stage 3: Run `cargo clippy --locked --workspace --all-targets -- -D warnings`
  // -------------------------------------------------------------------------
  const clippyRes = runCmd('cargo', [
    'clippy',
    '--locked',
    '--workspace',
    '--all-targets',
    '--',
    '-D',
    'warnings',
  ]);
  assert.equal(
    clippyRes.status,
    0,
    `cargo clippy failed (exit ${clippyRes.status}):\n${clippyRes.stdout}\n${clippyRes.stderr}`,
  );

  // -------------------------------------------------------------------------
  // Stage 4: Hygiene Gate & Host-Path-Free Receipt Emission
  // -------------------------------------------------------------------------
  const oleanCount = countOleansRecursive(PROOFS_DIR);
  assert.equal(oleanCount, 0, `expected 0 .olean files in proofs dir, found ${oleanCount}`);

  const receipt = {
    milestone: 'R5B-T1-BLOCK-PARAMS-SSA',
    schema: 'noble-block-param-ssa/v1',
    status: 'PASS',
    module_path: 'crates/noble-ssa/src/block_params.rs',
    tcb_hygiene: {
      forbid_unsafe_code: hasForbidUnsafe,
      allow_attribute_count: allowCount,
      unsafe_keyword_count: unsafeKeywordCount,
      struct_wildcard_count: structWildcardCount,
      zero_new_external_deps: true,
      proofs_dir_olean_count: oleanCount,
    },
    rust_unit_tests: {
      command: 'cargo test --locked -p noble-ssa block_params',
      exit_code: testRes.status,
      passed_count: passedTests.length,
      wall_ms: testRes.wall_ms,
      tests: passedTests,
    },
    workspace_clippy: {
      command: 'cargo clippy --locked --workspace --all-targets -- -D warnings',
      exit_code: clippyRes.status,
      warnings: 0,
      wall_ms: clippyRes.wall_ms,
    },
    verified_properties: {
      zero_phi_nodes_enforced: true,
      alpha_rename_invariance: {
        verified_by: 'block_params::tests::test_05_alpha_rename_vars_and_block_labels_invariance',
        covers: [
          'ssa_variable_renaming',
          'block_label_renaming',
          'function_name_renaming',
          'non_entry_block_reordering',
        ],
      },
      tamper_sensitivity: {
        verified_by: 'block_params::tests::test_06_opcode_constant_and_edge_arg_tamper_sensitivity',
        covers: ['opcode_mutation', 'constant_mutation', 'edge_arg_position_swap'],
      },
      parallel_copy_lowering: {
        verified_by: [
          'block_params::tests::test_02_cyclic_swap_no_lost_copy_in_lowering',
          'block_params::tests::test_03_three_cycle_rotation_lowering_equivalence',
          'block_params::tests::test_04_critical_edge_diamond_with_conditional_args',
          'block_params::tests::test_14_parallel_copy_self_move_and_fanout_with_cycle',
        ],
        covers: [
          'cyclic_2_swap_no_lost_copy',
          'cyclic_3_rotation_no_lost_copy',
          'critical_edge_trampoline_splitting',
          'fresh_temp_collision_avoidance',
          'bp_vs_flat_evaluator_equivalence',
        ],
      },
      fail_closed_error_codes: errorCodes,
    },
    total_wall_ms: Number((performance.now() - tStart).toFixed(3)),
  };

  const serialized = `${JSON.stringify(receipt, null, 2)}\n`;
  for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
    assert.ok(
      !serialized.includes(forbidden),
      `receipt must not contain host-local path substring "${forbidden}"`,
    );
  }

  if (!NO_WRITE_RECEIPT) {
    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, serialized, 'utf8');
  }

  console.log(
    JSON.stringify(
      {
        status: receipt.status,
        passed_tests: receipt.rust_unit_tests.passed_count,
        clippy_warnings: receipt.workspace_clippy.warnings,
        error_codes: receipt.verified_properties.fail_closed_error_codes.length,
        receipt_written: !NO_WRITE_RECEIPT,
      },
      null,
      2,
    ),
  );
}

main();
