#!/usr/bin/env bun
/**
 * Astra 6.2 Phase 2C Track A:
 *   Total 64-Bit Bitvector Semantics & Decoded x86-64 Machine-Byte Validator
 *   for Block-Parameter Arithmetic (`NobleBlockParamBvSem.lean`)
 *
 * 3-Stage Verification Harness:
 *   - Stage 1 (Pure Lean 4.35 + Dual Independent Kernel Verification):
 *       Compile `verification/gpu-lower/proofs/NobleBlockParamBvSem.lean` in a private `/tmp`
 *       directory (0 warnings, 0 sorry/admit/axiom), audit `#print axioms` on ALL 9 exported
 *       theorems (`["Classical.choice", "Quot.sound", "propext"]` only), run `leanexport` ->
 *       `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack), and run
 *       `leanchecker-paranoid --fresh`.
 *   - Stage 2 (Source Opcode Inspection + Live Rust `bp_o1_dispatch` Test Suite):
 *       Inspect `crates/noble-lower/src/bp_o1_dispatch.rs` confirming the exact emitted
 *       x86-64 opcodes (`test rcx, rcx`, `cqo`, `idiv rcx`, `mov rax, rdx`, `shr rax, cl`
 *       = `0x48 0xD3 0xE8`, and absence of `0xF8` `sar` on `BpBinOp::Shr`), and execute
 *       `cargo test --locked -p noble-lower bp_o1_dispatch` confirming 16/16 tests pass.
 *   - Stage 3 (Clean Receipt):
 *       Write `verification/gpu-lower/receipts/p2c-bp-bv-validator-receipt.json`
 *       (zero host-local paths, zero `.olean`s in `proofs/`).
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

const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_BIN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_BIN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_BIN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_BIN_DIR, 'leanchecker-paranoid');

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const SPEC_PROOF_PATH = path.join(PROOF_DIR, 'NobleBlockParamBvSem.lean');
const BP_DISPATCH_RS_PATH = path.join(REPO_ROOT, 'crates', 'noble-lower', 'src', 'bp_o1_dispatch.rs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'p2c-bp-bv-validator-receipt.json',
);

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const EXPORTED_THEOREMS = [
  'NobleBlockParamBvSem.bp_sdiv_by_zero_is_zero',
  'NobleBlockParamBvSem.bp_sdiv_min_neg1_is_min',
  'NobleBlockParamBvSem.bp_srem_by_zero_is_zero',
  'NobleBlockParamBvSem.bp_srem_min_neg1_is_zero',
  'NobleBlockParamBvSem.bp_shr_masked_count_logical',
  'NobleBlockParamBvSem.decoded_sdiv_bytes_refine_bpSdiv',
  'NobleBlockParamBvSem.decoded_srem_bytes_refine_bpSrem',
  'NobleBlockParamBvSem.decoded_shr_bytes_refine_bpShrLogical',
  'NobleBlockParamBvSem.neg_sar_opcode_0xF8_rejected_by_shr_validator',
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

function sha256Buf(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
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

// ============================================================================
// Stage 1: Pure Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh
// ============================================================================
function runStage1LeanProof(oleanDir) {
  console.log('\n=== [Stage 1] Pure Lean 4.35 Bitvector & Decoded-Byte Validator (`NobleBlockParamBvSem.lean`) ===');
  assert.ok(fs.existsSync(SPEC_PROOF_PATH), `Missing ${SPEC_PROOF_PATH}`);
  const leanSrc = fs.readFileSync(SPEC_PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const specSha256 = sha256Buf(Buffer.from(leanSrc, 'utf8'));

  // Guard against sorry/admit/axiom/bv_decide/native_decide outside comments
  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom|bv_decide|native_decide)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in proof: ${forbidden.join(', ')}`);

  const oleanPath = path.join(oleanDir, 'NobleBlockParamBvSem.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: oleanDir,
  };

  const t0 = performance.now();
  const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, SPEC_PROOF_PATH], { env: leanEnv });
  assert.equal(
    compileRes.status,
    0,
    `NobleBlockParamBvSem.lean compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`,
  );
  const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
  const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
  assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);

  // Axiom audit on EVERY exported theorem
  const auditPath = path.join(oleanDir, 'AuditBpBvAxioms.lean');
  fs.writeFileSync(
    auditPath,
    ['import NobleBlockParamBvSem', ...EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n'),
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
  const exportPath = path.join(oleanDir, 'NobleBlockParamBvSem.export');
  const expRes = runCmd(LEANEXPORT_BIN, ['NobleBlockParamBvSem', '--', ...EXPORTED_THEOREMS], {
    env: leanEnv,
  });
  assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
  fs.writeFileSync(exportPath, expRes.stdout);

  const nanodaCfgPath = path.join(oleanDir, 'bp-bv-nanoda.json');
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
  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NobleBlockParamBvSem'], { env: leanEnv });
  assert.equal(
    paranoidRes.status,
    0,
    `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`,
  );

  assertNoOleansInProofDir();
  const totalMs = Number((performance.now() - t0).toFixed(3));
  console.log(
    `[Stage 1 PASS] NobleBlockParamBvSem.lean (${leanLines} lines, ${EXPORTED_THEOREMS.length} theorems) VERIFIED | axioms=${JSON.stringify(observedAxioms)} | nanoda_8MiB=${nanodaDecls} decls (${nanodaRes.wall_ms} ms) | paranoid=${paranoidRes.wall_ms} ms`,
  );

  return {
    verified: true,
    spec_relpath: 'verification/gpu-lower/proofs/NobleBlockParamBvSem.lean',
    spec_sha256: specSha256,
    line_count: leanLines,
    exported_theorem_count: EXPORTED_THEOREMS.length,
    exported_theorems: EXPORTED_THEOREMS,
    sorry_count: 0,
    lean_warnings: warningCount,
    observed_axioms: observedAxioms,
    per_theorem_axioms: theoremAxioms,
    lean_compile_ms: compileRes.wall_ms,
    nanoda_8mb_decls: nanodaDecls,
    nanoda_8mb_ms: nanodaRes.wall_ms,
    leanchecker_paranoid_ms: paranoidRes.wall_ms,
    stage_wall_ms: totalMs,
  };
}

// ============================================================================
// Stage 2: Opcode Inspection & Rust `bp_o1_dispatch` Test Suite
// ============================================================================
function runStage2RustOpcodeAndTests() {
  console.log('\n=== [Stage 2] Opcode Inspection & `cargo test --locked -p noble-lower bp_o1_dispatch` ===');
  assert.ok(fs.existsSync(BP_DISPATCH_RS_PATH), `Missing ${BP_DISPATCH_RS_PATH}`);
  const rsSrc = fs.readFileSync(BP_DISPATCH_RS_PATH, 'utf8');
  const rsSha256 = sha256Buf(Buffer.from(rsSrc, 'utf8'));

  const requiredOpcodeSnippets = [
    { name: 'test_rcx_rcx', pattern: '[0x48, 0x85, 0xC9]' },
    { name: 'cmp_rcx_rdx', pattern: '[0x48, 0x39, 0xD1]' },
    { name: 'cmp_rax_rdx', pattern: '[0x48, 0x39, 0xD0]' },
    { name: 'cqo', pattern: '[0x48, 0x99]' },
    { name: 'idiv_rcx', pattern: '[0x48, 0xF7, 0xF9]' },
    { name: 'mov_rax_rdx', pattern: '[0x48, 0x89, 0xD0]' },
    { name: 'shr_rax_cl_logical', pattern: 'BpBinOp::Shr => em.emit_bytes(&[0x48, 0xD3, 0xE8])' },
    { name: 'shl_rax_cl', pattern: 'BpBinOp::Shl => em.emit_bytes(&[0x48, 0xD3, 0xE0])' },
  ];
  for (const s of requiredOpcodeSnippets) {
    assert.ok(
      rsSrc.includes(s.pattern),
      `bp_o1_dispatch.rs missing expected opcode snippet '${s.name}': ${s.pattern}`,
    );
  }
  assert.ok(
    !rsSrc.includes('BpBinOp::Shr => em.emit_bytes(&[0x48, 0xD3, 0xF8])'),
    'bp_o1_dispatch.rs must NOT emit arithmetic sar (0xF8) for BpBinOp::Shr',
  );

  const cargoRes = runCmd('cargo', ['test', '--locked', '-p', 'noble-lower', 'bp_o1_dispatch'], {
    cwd: REPO_ROOT,
  });
  assert.equal(
    cargoRes.status,
    0,
    `cargo test bp_o1_dispatch failed:\n${cargoRes.stderr}\n${cargoRes.stdout}`,
  );
  const combined = `${cargoRes.stdout}\n${cargoRes.stderr}`;
  const m = combined.match(/test result: ok\. (\d+) passed; (\d+) failed;/);
  assert.ok(m, `Could not parse cargo test summary:\n${combined}`);
  const passed = Number(m[1]);
  const failed = Number(m[2]);
  assert.equal(failed, 0, `Expected 0 failed tests, got ${failed}`);
  assert.ok(passed >= 16, `Expected >= 16 bp_o1_dispatch tests passed, got ${passed}`);

  console.log(
    `[Stage 2 PASS] bp_o1_dispatch.rs opcodes verified (8/8 snippets, 0xE8 shr confirmed, 0xF8 sar absent) | cargo test: ${passed} passed, ${failed} failed (${cargoRes.wall_ms} ms)`,
  );

  return {
    verified: true,
    emitter_relpath: 'crates/noble-lower/src/bp_o1_dispatch.rs',
    emitter_sha256: rsSha256,
    verified_opcode_snippets: requiredOpcodeSnippets.map((s) => s.name),
    shr_opcode_hex: '48 d3 e8',
    rejected_sar_opcode_hex: '48 d3 f8',
    cargo_test_passed: passed,
    cargo_test_failed: failed,
    cargo_test_ms: cargoRes.wall_ms,
  };
}

// ============================================================================
// Main
// ============================================================================
function main() {
  const oleanDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-p2c-bp-bv-'));
  try {
    const stage1 = runStage1LeanProof(oleanDir);
    const stage2 = runStage2RustOpcodeAndTests();

    const receipt = {
      milestone: 'p2c-bp-bv-validator',
      title: 'Astra 6.2 Phase 2C Track A: Total 64-Bit Bitvector Semantics & Decoded x86-64 Machine-Byte Validator for Block-Parameter Arithmetic',
      timestamp_utc: new Date().toISOString(),
      status: 'PASS',
      stage1_lean_proof: stage1,
      stage2_rust_emitter_and_tests: stage2,
      invariants: {
        pure_lean_4_35: true,
        zero_sorry_admit_axiom: true,
        zero_bv_decide_native_decide: true,
        nanoda_8mb_stack_verified: true,
        leanchecker_paranoid_fresh_verified: true,
        zero_oleans_in_proof_dir: true,
        zero_host_local_paths: true,
      },
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !/(\/home\/|\/Users\/|\/tmp\/)/.test(receiptJson),
      'Receipt must not contain host-local paths',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson, 'utf8');
      console.log(`\n[Stage 3 PASS] Wrote clean receipt: verification/gpu-lower/receipts/p2c-bp-bv-validator-receipt.json`);
    }
  } finally {
    fs.rmSync(oleanDir, { recursive: true, force: true });
    assertNoOleansInProofDir();
  }
}

main();
