#!/usr/bin/env bun
/**
 * Phase 2C Track D: Crash-Safe AEAD + Durable Nonce Reservation Specification for PDDB
 * (`verification/gpu-lower/proofs/NoblePddbAeadSpec.lean`).
 *
 * Verification Pipeline:
 *   1. Compile `NoblePddbAeadSpec.lean` into a private temp directory (0 `.olean`s in `proofs/`).
 *   2. Audit `#print axioms` on ALL 9 exported theorems (must be a subset of
 *      `["Classical.choice", "Quot.sound", "propext"]` — 0 `sorryAx`, 0 `native_decide`,
 *      0 `bv_decide`, 0 `admit`).
 *   3. Export via `leanexport` and independently check with `nanoda_bin` under strict
 *      `ulimit -s 8192` (8 MiB stack) AND `leanchecker-paranoid --fresh`.
 *   4. Write clean committed receipt (zero host-local paths):
 *      `verification/gpu-lower/receipts/p2c-pddb-aead-spec-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const SPEC_LEAN_PATH = path.join(PROOF_DIR, 'NoblePddbAeadSpec.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'p2c-pddb-aead-spec-receipt.json',
);

const LEAN_BIN_DIR = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_BIN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_BIN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_BIN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_BIN_DIR, 'leanchecker-paranoid');

const PERMITTED_AXIOMS = new Set(['Classical.choice', 'Quot.sound', 'propext']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const EXPORTED_THEOREMS = [
  'NoblePddbAeadSpec.pddb_init_satisfies_inv',
  'NoblePddbAeadSpec.pddb_step_preserves_inv',
  'NoblePddbAeadSpec.pddb_trace_preserves_inv',
  'NoblePddbAeadSpec.pddb_crash_recovery_never_reuses_nonce',
  'NoblePddbAeadSpec.pddb_exhaustion_blocks_seal_until_rotate',
  'NoblePddbAeadSpec.pddb_unreserved_blocks_seal',
  'NoblePddbAeadSpec.pddb_aead_tamper_fails_closed',
  'NoblePddbAeadSpec.pddb_aead_aad_tamper_fails_closed',
  'NoblePddbAeadSpec.neg_ram_only_counter_reuses_nonce_on_crash',
];

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 300000,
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

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function parseAxiomsOutput(stdout) {
  const result = {};
  for (const line of stdout.split('\n')) {
    const trimmed = line.trim();
    if (!trimmed) continue;
    const mDep = trimmed.match(/^'([^']+)' depends on axioms: \[(.*)\]$/);
    if (mDep) {
      const thm = mDep[1];
      const raw = mDep[2].trim();
      result[thm] = raw ? raw.split(',').map((s) => s.trim()).filter(Boolean) : [];
      continue;
    }
    const mNone = trimmed.match(/^'([^']+)' does not depend on any axioms$/);
    if (mNone) {
      result[mNone[1]] = [];
    }
  }
  return result;
}

function assertNoOleansInProofDir() {
  const oleans = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(oleans.length, 0, `Forbidden .olean files in proof dir: ${oleans.join(', ')}`);
}

function assertNoHostPaths(jsonText) {
  for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
    assert.ok(!jsonText.includes(forbidden), `Forbidden host-local path \`${forbidden}\` in receipt`);
  }
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-p2c-pddb-aead-spec-'));

try {
  assert.ok(fs.existsSync(SPEC_LEAN_PATH), `Missing ${SPEC_LEAN_PATH}`);
  const oleanPath = path.join(tmpDir, 'NoblePddbAeadSpec.olean');

  // 1. Compile NoblePddbAeadSpec.lean into private temp dir
  console.log('[1/4] Compiling NoblePddbAeadSpec.lean with Lean 4.35...');
  const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, SPEC_LEAN_PATH]);
  if (compileRes.status !== 0) {
    throw new Error(
      `Lean compilation failed (exit ${compileRes.status}):\n${compileRes.stdout}\n${compileRes.stderr}`,
    );
  }
  console.log(`      OK (${compileRes.wall_ms} ms)`);

  // 2. Audit `#print axioms` on all exported theorems
  console.log('[2/4] Auditing #print axioms on all exported theorems...');
  const auditFile = path.join(tmpDir, 'AuditAxioms.lean');
  const auditSrc = [
    'import NoblePddbAeadSpec',
    ...EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`),
    '',
  ].join('\n');
  fs.writeFileSync(auditFile, auditSrc, 'utf8');

  const envWithLeanPath = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: process.env.LEAN_PATH ? `${tmpDir}:${process.env.LEAN_PATH}` : tmpDir,
  };
  const auditRes = runCmd(LEAN_BIN, [auditFile], { env: envWithLeanPath });
  if (auditRes.status !== 0) {
    throw new Error(
      `Axiom audit failed (exit ${auditRes.status}):\n${auditRes.stdout}\n${auditRes.stderr}`,
    );
  }
  const axiomMap = parseAxiomsOutput(auditRes.stdout);
  for (const thm of EXPORTED_THEOREMS) {
    assert.ok(thm in axiomMap, `Missing #print axioms output for ${thm}`);
    for (const ax of axiomMap[thm]) {
      assert.ok(PERMITTED_AXIOMS.has(ax), `Forbidden axiom \`${ax}\` in ${thm}`);
    }
  }
  console.log(`      OK (${EXPORTED_THEOREMS.length} theorems, 0 forbidden axioms, ${auditRes.wall_ms} ms)`);

  // 3. Export via `leanexport` and check with `nanoda_bin` under strict 8 MiB stack
  console.log('[3/4] Running leanexport + nanoda_bin (strict ulimit -s 8192)...');
  const exportPath = path.join(tmpDir, 'NoblePddbAeadSpec.export');
  const exportFd = fs.openSync(exportPath, 'w');
  let exportRes;
  try {
    exportRes = runCmd(LEANEXPORT_BIN, ['NoblePddbAeadSpec', '--', ...EXPORTED_THEOREMS], {
      env: envWithLeanPath,
      stdio: ['ignore', exportFd, 'pipe'],
    });
  } finally {
    fs.closeSync(exportFd);
  }
  if (exportRes.status !== 0) {
    throw new Error(
      `leanexport failed (exit ${exportRes.status}):\n${exportRes.stderr}`,
    );
  }

  const nanodaConfigPath = path.join(tmpDir, 'nanoda_config.json');
  fs.writeFileSync(
    nanodaConfigPath,
    JSON.stringify({
      export_file_path: exportPath,
      use_stdin: false,
      permitted_axioms: ['Classical.choice', 'Quot.sound', 'propext'],
      unpermitted_axiom_hard_error: true,
      nat_extension: true,
      string_extension: true,
      pp_decl_names: false,
      print_success_message: true,
    }),
    'utf8',
  );

  const nanodaRes = runCmd(
    'bash',
    ['-lc', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaConfigPath}"`],
    { env: envWithLeanPath },
  );
  if (nanodaRes.status !== 0) {
    throw new Error(
      `nanoda_bin failed (exit ${nanodaRes.status}):\n${nanodaRes.stdout}\n${nanodaRes.stderr}`,
    );
  }
  console.log(`      OK (leanexport ${exportRes.wall_ms} ms, nanoda_bin ${nanodaRes.wall_ms} ms)`);

  // 4. Independent check with `leanchecker-paranoid --fresh`
  console.log('[4/4] Running leanchecker-paranoid --fresh...');
  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NoblePddbAeadSpec'], {
    env: envWithLeanPath,
  });
  if (paranoidRes.status !== 0) {
    throw new Error(
      `leanchecker-paranoid failed (exit ${paranoidRes.status}):\n${paranoidRes.stdout}\n${paranoidRes.stderr}`,
    );
  }
  console.log(`      OK (${paranoidRes.wall_ms} ms)`);

  assertNoOleansInProofDir();

  const receipt = {
    milestone: 'p2c-pddb-aead-spec',
    track: 'Phase 2C Track D — Crash-Safe AEAD + Durable Nonce Reservation Specification for PDDB',
    spec_status: 'frozen_production_spec_model',
    disclosure:
      'This receipt certifies the frozen production crash-safe AEAD + durable nonce-reservation specification model in verification/gpu-lower/proofs/NoblePddbAeadSpec.lean. kernels/os/os_pddb_basis.nssa remains fixture-only until wired to a reviewed AEAD implementation and durable NVMe reservation journal.',
    source: {
      path: 'verification/gpu-lower/proofs/NoblePddbAeadSpec.lean',
      sha256: sha256File(SPEC_LEAN_PATH),
    },
    verification: {
      lean_version: '4.35.0',
      compile_wall_ms: compileRes.wall_ms,
      axiom_audit_wall_ms: auditRes.wall_ms,
      leanexport_wall_ms: exportRes.wall_ms,
      nanoda_bin_8mib_stack: {
        passed: true,
        stack_limit_kib: 8192,
        unpermitted_axiom_hard_error: true,
        wall_ms: nanodaRes.wall_ms,
      },
      leanchecker_paranoid_fresh: {
        passed: true,
        wall_ms: paranoidRes.wall_ms,
      },
      oleans_in_proofs_dir: 0,
      permitted_axioms: ['Classical.choice', 'Quot.sound', 'propext'],
      theorems: EXPORTED_THEOREMS.map((name) => ({
        name,
        axioms: axiomMap[name],
      })),
    },
  };

  const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
  assertNoHostPaths(receiptJson);

  if (!NO_WRITE_RECEIPT) {
    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson, 'utf8');
    console.log(`Receipt written to verification/gpu-lower/receipts/p2c-pddb-aead-spec-receipt.json`);
  }
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
