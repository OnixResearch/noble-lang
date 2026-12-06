#!/usr/bin/env bun
/**
 * tools/noble-rtl/verify-p2c-rtl-equiv.mjs
 *
 * Phase 2C Track C Verification Harness:
 *   Stage 1: Compile `verification/gpu-lower/proofs/NobleRtlRecurrenceEquivSem.lean` in private `/tmp`,
 *            audit `#print axioms` on ALL exported theorems (`subset of ["Classical.choice","Quot.sound","propext"]`),
 *            run `leanexport`, `nanoda_bin` under `ulimit -s 8192` (8 MiB), and `leanchecker-paranoid --fresh`.
 *   Stage 2: Invoke `lowerNssaToVerilog` on a synthetic `.nssa` with `i64.mul %x, 0` and verify
 *            it FAILS CLOSED with `E_RTL_UNSUPPORTED_RECURRENCE`, and verify the emitted Verilog
 *            for `fnv1a_hash_u8` contains the exact proved zero-DSP shift-add prime decomposition.
 *   Stage 3: Write clean receipt `tools/noble-rtl/receipts/p2c-rtl-equiv-receipt.json`
 *            (0 host-local paths, 0 `.olean`s in `verification/gpu-lower/proofs/`).
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import { blake3Hex } from '../noble-spec-dossier/dossier.mjs';
import { lowerNssaToVerilog } from './nssa-to-verilog.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const PINNED_LEAN_BIN = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_PROOF_REL = 'verification/gpu-lower/proofs/NobleRtlRecurrenceEquivSem.lean';
const LEAN_PROOF_PATH = path.join(REPO_ROOT, LEAN_PROOF_REL);
const FNV1A_NSSA_REL = 'tools/noble-wasm-unikernel/kernels/fnv1a_hash_u8.nssa';
const FNV1A_NSSA_PATH = path.join(REPO_ROOT, FNV1A_NSSA_REL);
const RECEIPT_REL = 'tools/noble-rtl/receipts/p2c-rtl-equiv-receipt.json';
const RECEIPT_PATH = path.join(REPO_ROOT, RECEIPT_REL);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const AUDITED_THEOREMS = [
  'NobleRtlRecurrenceEquivSem.fnv1a_shift_add_eq_mul_u64',
  'NobleRtlRecurrenceEquivSem.fnv1aShiftAddBv_eq_mul',
  'NobleRtlRecurrenceEquivSem.rtl_reset_restores_fnv1a_init',
  'NobleRtlRecurrenceEquivSem.rtl_reset_restores_rfc1071_init',
  'NobleRtlRecurrenceEquivSem.rtl_stall_freezes_fnv1a_state',
  'NobleRtlRecurrenceEquivSem.fnv1a_rtl_trace_refines_recurrence_with_bubbles_and_stalls',
  'NobleRtlRecurrenceEquivSem.rfc1071_rtl_trace_refines_recurrence_with_bubbles',
  'NobleRtlRecurrenceEquivSem.neg_zero_prime_collapses_hash',
  'NobleRtlRecurrenceEquivSem.p2c_rtl_recurrence_equiv_master_certificate',
];

const EXPECTED_SHIFT_ADD_EXPR =
  '(xored_w << 40) + (xored_w << 8) + (xored_w << 7) + (xored_w << 5) + (xored_w << 4) + (xored_w << 1) + xored_w';

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  const elapsed_ms = Math.round((performance.now() - t0) * 100) / 100;
  return {
    status: res.status,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error || null,
    elapsed_ms,
  };
}

function main() {
  const tStart = performance.now();
  console.log('=== Phase 2C Track C: RTL Recurrence-to-Emitted-Verilog Equivalence Verification ===');

  /* -------------------------------------------------------------------------
   * Stage 1: Pure Lean 4.35 + `#print axioms` + `leanexport` + `nanoda_bin` (8 MiB) + `leanchecker-paranoid --fresh`
   * ------------------------------------------------------------------------- */
  const leanSource = fs.readFileSync(LEAN_PROOF_PATH, 'utf8');
  const leanSourceBlake3 = blake3Hex(leanSource);

  const tmpDir = `/tmp/noble-p2c-rtl-equiv-${process.pid}`;
  fs.rmSync(tmpDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });

  let stage1;
  try {
    const leanEnv = {
      ...process.env,
      PATH: `${PINNED_LEAN_BIN}:${process.env.PATH || ''}`,
      LEAN_PATH: tmpDir,
    };

    const oleanPath = path.join(tmpDir, 'NobleRtlRecurrenceEquivSem.olean');
    const compileRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), ['-o', oleanPath, LEAN_PROOF_PATH], {
      env: leanEnv,
    });
    assert.equal(
      compileRes.status,
      0,
      `Lean compile failed:\n${compileRes.stdout}\n${compileRes.stderr}`,
    );

    // Audit #print axioms on ALL exported theorems
    const axiomCheckFile = path.join(tmpDir, 'axioms_check.lean');
    fs.writeFileSync(
      axiomCheckFile,
      `import NobleRtlRecurrenceEquivSem\n${AUDITED_THEOREMS.map((t) => `#print axioms ${t}`).join('\n')}\n`,
    );
    const axiomRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), [axiomCheckFile], { env: leanEnv });
    assert.equal(
      axiomRes.status,
      0,
      `Axiom audit failed:\n${axiomRes.stdout}\n${axiomRes.stderr}`,
    );

    const normalizedOut = axiomRes.stdout.replace(/\r?\n\s+/g, ' ');
    const axiomsByTheorem = {};
    for (const line of normalizedOut.split(/\r?\n/)) {
      const m1 = line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]/);
      const m2 = line.match(/^'([^']+)' does not depend on any axioms/);
      if (m1) {
        const axList = m1[2].trim() ? m1[2].split(',').map((s) => s.trim()) : [];
        for (const ax of axList) {
          assert.ok(PERMITTED_AXIOMS.has(ax), `Forbidden axiom '${ax}' in ${m1[1]}!`);
        }
        axiomsByTheorem[m1[1]] = axList;
      } else if (m2) {
        axiomsByTheorem[m2[1]] = [];
      }
    }
    assert.equal(
      Object.keys(axiomsByTheorem).length,
      AUDITED_THEOREMS.length,
      `Expected ${AUDITED_THEOREMS.length} audited theorems, parsed ${Object.keys(axiomsByTheorem).length}:\n${axiomRes.stdout}`,
    );

    // leanexport all audited theorems
    const exportPath = path.join(tmpDir, 'NobleRtlRecurrenceEquivSem.export.ndjson');
    const exportRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanexport'),
      ['NobleRtlRecurrenceEquivSem', '--', ...AUDITED_THEOREMS],
      { env: leanEnv },
    );
    assert.equal(exportRes.status, 0, `leanexport failed:\n${exportRes.stderr}`);
    fs.writeFileSync(exportPath, exportRes.stdout);
    const exportBytes = Buffer.byteLength(exportRes.stdout, 'utf8');
    const exportBlake3 = blake3Hex(exportRes.stdout);

    // nanoda_bin under strict 8 MiB stack (`ulimit -s 8192`)
    const nanodaCfgPath = path.join(tmpDir, 'nanoda_8mb.json');
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
          use_stdin: false,
          num_threads: 1,
          stack_size_bytes: 8388608,
          permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          pp_to_stdout: true,
        },
        null,
        2,
      ),
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${path.join(PINNED_LEAN_BIN, 'nanoda_bin')}" "${nanodaCfgPath}"`],
      { env: leanEnv },
    );
    assert.equal(
      nanodaRes.status,
      0,
      `nanoda_bin (8 MiB) failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`,
    );
    const declMatch = nanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
    assert.ok(declMatch, `nanoda_bin missing checked sentinel:\n${nanodaRes.stdout}`);
    const nanodaDeclarations = Number.parseInt(declMatch[1], 10);

    // leanchecker-paranoid --fresh
    const paranoidRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanchecker-paranoid'),
      ['--fresh', 'NobleRtlRecurrenceEquivSem'],
      { env: leanEnv },
    );
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`,
    );

    stage1 = {
      lean_module: 'NobleRtlRecurrenceEquivSem',
      lean_source_path: LEAN_PROOF_REL,
      lean_source_blake3: leanSourceBlake3,
      compile_ms: compileRes.elapsed_ms,
      audited_theorem_count: AUDITED_THEOREMS.length,
      axioms_by_theorem: axiomsByTheorem,
      permitted_axioms: ['Classical.choice', 'Quot.sound', 'propext'],
      zero_sorry_ax: true,
      zero_native_axioms: true,
      leanexport_bytes: exportBytes,
      leanexport_blake3: exportBlake3,
      nanoda_8mb_passed: true,
      nanoda_stack_bytes: 8388608,
      nanoda_declarations_checked: nanodaDeclarations,
      nanoda_ms: nanodaRes.elapsed_ms,
      leanchecker_paranoid_fresh_passed: true,
      leanchecker_paranoid_ms: paranoidRes.elapsed_ms,
    };

    console.log(
      `[PASS] Stage 1: Lean 4.35 (${compileRes.elapsed_ms} ms) + ${AUDITED_THEOREMS.length} theorems axiom-clean + nanoda_bin 8 MiB (${nanodaDeclarations} decls, ${nanodaRes.elapsed_ms} ms) + leanchecker-paranoid --fresh (${paranoidRes.elapsed_ms} ms)`,
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  /* -------------------------------------------------------------------------
   * Stage 2: Zero-Prime Fail-Closed Negative Control & Shift-Add Verilog Check
   * ------------------------------------------------------------------------- */
  const fnv1aNssa = fs.readFileSync(FNV1A_NSSA_PATH, 'utf8');
  const zeroPrimeNssa = fnv1aNssa.replace('i64.mul %x, 0x100000001b3', 'i64.mul %x, 0');
  assert.notEqual(zeroPrimeNssa, fnv1aNssa, 'Zero-prime mutation must modify fnv1a_hash_u8.nssa');

  let zeroPrimeRejected = false;
  let zeroPrimeError = '';
  try {
    lowerNssaToVerilog(zeroPrimeNssa);
  } catch (err) {
    zeroPrimeError = String(err?.message || err);
    zeroPrimeRejected = zeroPrimeError.includes('E_RTL_UNSUPPORTED_RECURRENCE');
  }
  assert.ok(
    zeroPrimeRejected,
    `Expected zero-prime .nssa to fail closed with E_RTL_UNSUPPORTED_RECURRENCE, got: ${zeroPrimeError || 'NO ERROR'}`,
  );

  const loweredFnv1a = lowerNssaToVerilog(fnv1aNssa);
  assert.equal(loweredFnv1a.kind, 'streaming_fnv1a', 'Expected streaming_fnv1a lowering kind');
  assert.ok(
    loweredFnv1a.verilog.includes(`assign next_hash_w = ${EXPECTED_SHIFT_ADD_EXPR};`),
    `Emitted Verilog for fnv1a_hash_u8 missing exact proved shift-add expression: ${EXPECTED_SHIFT_ADD_EXPR}`,
  );
  assert.equal(
    loweredFnv1a.constants.shift_add_terms,
    7,
    'Expected exactly 7 shift-add terms for FNV-1a prime 0x00000100000001b3',
  );

  const stage2 = {
    zero_prime_fail_closed: {
      rejected: zeroPrimeRejected,
      error_code: 'E_RTL_UNSUPPORTED_RECURRENCE',
      error_message: zeroPrimeError,
    },
    fnv1a_emitted_verilog_check: {
      source_path: FNV1A_NSSA_REL,
      module_name: loweredFnv1a.module_name,
      prime: loweredFnv1a.constants.prime,
      shift_add_terms: loweredFnv1a.constants.shift_add_terms,
      shift_add_expr_matched: true,
      rtl_blake3: loweredFnv1a.identity.artifact_blake3,
      spec_id: loweredFnv1a.identity.spec_id,
    },
  };

  console.log(
    `[PASS] Stage 2: zero-prime rejected (E_RTL_UNSUPPORTED_RECURRENCE) + fnv1a_hash_u8 Verilog shift-add decomposition matched`,
  );

  /* -------------------------------------------------------------------------
   * Stage 3: Emit Clean Receipt (0 host-local paths, 0 .olean files)
   * ------------------------------------------------------------------------- */
  const receipt = {
    schema: 'noble-p2c-rtl-recurrence-equiv-receipt/v1',
    phase: 'P2C_TRACK_C',
    verification_tier: 'T1_RTL_HARDWARE',
    status: 'PASS',
    total_elapsed_ms: Math.round((performance.now() - tStart) * 100) / 100,
    stage1_lean_dual_kernel: stage1,
    stage2_nssa_to_verilog_checks: stage2,
  };

  const receiptJson = JSON.stringify(receipt, null, 2) + '\n';
  assert.ok(!receiptJson.includes('/home/'), 'Receipt must not contain /home/ host-local paths');
  assert.ok(!receiptJson.includes('/Users/'), 'Receipt must not contain /Users/ host-local paths');
  assert.ok(!receiptJson.includes('/tmp/'), 'Receipt must not contain /tmp/ host-local paths');

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, receiptJson);
  console.log(`[PASS] Stage 3: Wrote clean receipt to ${RECEIPT_REL}`);
}

main();
