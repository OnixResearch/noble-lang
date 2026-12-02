#!/usr/bin/env bun
/**
 * Noble Theories #4 + #6 + Region-Linear Interaction-Net Bridge Verification Harness
 *
 * Verifies `verification/gpu-lower/proofs/NobleOmniActorsSem.lean` end-to-end:
 *   1. Compiles into isolated `/tmp/noble-omni-olean-*` with pinned Lean 4.35.0
 *      (asserting 0 errors, 0 warnings, 0 `sorry` tokens in source).
 *   2. Audits `#print axioms` on EVERY exported theorem — strictly a subset of
 *      `["propext", "Classical.choice", "Quot.sound"]` (0 `sorryAx`, 0 native axioms).
 *   3. Exports full theorem closure with `leanexport` and re-checks independently in
 *      Rust Lean kernel `nanoda_bin` under strict `ulimit -s 8192`
 *      (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`).
 *   4. Re-checks the entire module independently with `leanchecker-paranoid --fresh`.
 *   5. Verifies `0` `.olean` files exist inside `verification/gpu-lower/proofs/`.
 *   6. Writes `verification/gpu-lower/receipts/omni-actors-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const LEAN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOFS_DIR, 'NobleOmniActorsSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'omni-actors-receipt.json'
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const THEOREM_GROUPS = {
  theory_4a_omnisemantics: [
    'NobleOmniActorsSem.omni_conseq',
    'NobleOmniActorsSem.omni_seq',
    'NobleOmniActorsSem.omni_if',
    'NobleOmniActorsSem.omni_loop',
    'NobleOmniActorsSem.omni_sound_for_concrete',
    'NobleOmniActorsSem.omni_refinement_sound',
    'NobleOmniActorsSem.omni_refinement_seq',
    'NobleOmniActorsSem.omni_refinement_if',
    'NobleOmniActorsSem.omni_refinement_extRead',
    'NobleOmniActorsSem.omni_refinement_loop',
    'NobleOmniActorsSem.omni_dma_rx_cycle_sound',
  ],
  theory_4b_linear_typestate_tokens: [
    'NobleOmniActorsSem.token_ledger_conservation',
    'NobleOmniActorsSem.dma_token_conservation',
    'NobleOmniActorsSem.dma_trace_conservation',
    'NobleOmniActorsSem.double_fetch_disallowed',
    'NobleOmniActorsSem.host_init_inv',
    'NobleOmniActorsSem.host_handle_lifecycle_sound',
    'NobleOmniActorsSem.host_trace_lifecycle_sound',
    'NobleOmniActorsSem.use_after_close_refuted',
  ],
  theory_6a_reactive_services: [
    'NobleOmniActorsSem.service_trace_invariant',
    'NobleOmniActorsSem.service_stream_append',
  ],
  theory_6b_linear_actors: [
    'NobleOmniActorsSem.owner_transfer_sound',
    'NobleOmniActorsSem.mailbox_conservation',
    'NobleOmniActorsSem.actor_trace_conservation',
    'NobleOmniActorsSem.actor_race_freedom',
    'NobleOmniActorsSem.use_after_send_refuted',
    'NobleOmniActorsSem.mailbox_leak_refuted',
  ],
  theory_6c_disjoint_par_for: [
    'NobleOmniActorsSem.Span.disjointBool_sound',
    'NobleOmniActorsSem.BernsteinDisjoint.symm',
    'NobleOmniActorsSem.par_task_commute',
    'NobleOmniActorsSem.par_for_schedule_independent',
    'NobleOmniActorsSem.overlapping_par_for_rejected',
  ],
  inet_region_linear_bridge: [
    'NobleOmniActorsSem.dup_writable_region_refuted',
    'NobleOmniActorsSem.ActivePairsDisjoint.symm',
    'NobleOmniActorsSem.inet_region_active_pair_confluent',
    'NobleOmniActorsSem.inet_region_strong_confluent',
    'NobleOmniActorsSem.inet_batch_schedule_confluent',
  ],
};

const FAIL_CLOSED_NEGATIVE_CONTROLS = [
  'NobleOmniActorsSem.use_after_send_refuted',
  'NobleOmniActorsSem.use_after_close_refuted',
  'NobleOmniActorsSem.overlapping_par_for_rejected',
  'NobleOmniActorsSem.mailbox_leak_refuted',
  'NobleOmniActorsSem.double_fetch_disallowed',
  'NobleOmniActorsSem.dup_writable_region_refuted',
];

const ALL_THEOREMS = Object.values(THEOREM_GROUPS).flat();

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 600000,
    ...opts,
  });
  const elapsedMs = performance.now() - t0;
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    elapsedMs,
  };
}

function sha256File(filePath) {
  const data = fs.readFileSync(filePath);
  return crypto.createHash('sha256').update(data).digest('hex');
}

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function parseAxioms(stdout) {
  const results = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(
        PERMITTED_AXIOMS.has(ax),
        `UNAUTHORIZED AXIOM '${ax}' in theorem '${name}'!`
      );
    }
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m =
    combined.match(/checked\s+(\d+)\s+declarations/i) ||
    combined.match(/(\d+)\s+declarations/i) ||
    combined.match(/num_decls["']?\s*[:=]\s*(\d+)/i);
  return m ? Number(m[1]) : null;
}

function main() {
  console.log('=== Noble Theories #4 + #6 + Region-Linear Interaction-Net Bridge ===');

  assert.ok(fs.existsSync(PROOF_PATH), `Missing proof file: ${PROOF_PATH}`);
  const sourceText = fs.readFileSync(PROOF_PATH, 'utf8');
  const sourceLines = sourceText.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);

  // Verify no sorry / admit in non-comment code lines (strip comments conservatively)
  const stripped = sourceText
    .replace(/\/-[\s\S]*?-\//g, '')
    .replace(/--.*$/gm, '');
  const sorryMatches = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(
    sorryMatches.length,
    0,
    `Forbidden sorry/admit/axiom tokens found in ${PROOF_PATH}: ${sorryMatches.join(', ')}`
  );

  // Version check
  const verRes = runCmd(LEAN_BIN, ['--version']);
  assert.equal(verRes.status, 0, `lean --version failed: ${verRes.stderr}`);
  const leanVersion = verRes.stdout.trim();
  console.log(`Toolchain: ${leanVersion}`);

  const tmpDir = fs.mkdtempSync(path.join('/tmp', 'noble-omni-olean-'));
  const oleanPath = path.join(tmpDir, 'NobleOmniActorsSem.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: tmpDir,
  };

  try {
    // 1. Compile NobleOmniActorsSem.lean -> /tmp/noble-omni-olean-*/NobleOmniActorsSem.olean
    console.log(`\n[1/5] Compiling NobleOmniActorsSem.lean into ${tmpDir} ...`);
    const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
    assert.equal(
      compileRes.status,
      0,
      `Lean compilation failed:\n${compileRes.stderr}\n${compileRes.stdout}`
    );
    const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
    const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
    assert.equal(
      warningCount,
      0,
      `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`
    );
    console.log(
      `  PASS: ${compileRes.elapsedMs.toFixed(1)} ms, 0 warnings, ${sourceLines} lines, sha256=${proofSha256.slice(0, 16)}...`
    );

    // 2. Audit #print axioms on EVERY exported theorem
    console.log(`\n[2/5] Auditing #print axioms on ${ALL_THEOREMS.length} exported theorems ...`);
    const auditLeanPath = path.join(tmpDir, 'AuditAxioms.lean');
    const auditSrc = [
      'import NobleOmniActorsSem',
      ...ALL_THEOREMS.map((t) => `#print axioms ${t}`),
      '',
    ].join('\n');
    fs.writeFileSync(auditLeanPath, auditSrc);
    const auditRes = runCmd(LEAN_BIN, [auditLeanPath], { env: leanEnv });
    assert.equal(
      auditRes.status,
      0,
      `Axiom audit Lean run failed:\n${auditRes.stderr}\n${auditRes.stdout}`
    );
    const theoremAxioms = parseAxioms(auditRes.stdout);
    const observedSet = new Set();
    for (const thm of ALL_THEOREMS) {
      assert.ok(
        Object.prototype.hasOwnProperty.call(theoremAxioms, thm),
        `Missing #print axioms output for theorem ${thm}`
      );
      for (const ax of theoremAxioms[thm]) {
        observedSet.add(ax);
      }
    }
    const observedAxioms = [...observedSet].sort();
    console.log(
      `  PASS: ${ALL_THEOREMS.length}/${ALL_THEOREMS.length} theorems audited in ${auditRes.elapsedMs.toFixed(1)} ms; observed axioms = ${JSON.stringify(observedAxioms)}`
    );

    // 3. Export via leanexport
    console.log(`\n[3/5] Running leanexport on ${ALL_THEOREMS.length} theorems ...`);
    const exportPath = path.join(tmpDir, 'NobleOmniActorsSem.export');
    const expRes = runCmd(LEANEXPORT_BIN, ['NobleOmniActorsSem', '--', ...ALL_THEOREMS], {
      env: leanEnv,
    });
    assert.equal(
      expRes.status,
      0,
      `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`
    );
    fs.writeFileSync(exportPath, expRes.stdout);
    const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
    const exportLines = expRes.stdout.split('\n').filter(Boolean).length;
    console.log(
      `  PASS: ${expRes.elapsedMs.toFixed(1)} ms, ${exportLines} lines, ${exportBytes} bytes`
    );

    // 4. Independent Rust kernel nanoda_bin (strict 8 MB stack)
    console.log(`\n[4/5] Running nanoda_bin under strict ulimit -s 8192 (8 MB stack) ...`);
    const nanodaCfgPath = path.join(tmpDir, 'nanoda.json');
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
        2
      )
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaCfgPath}"`],
      { env: leanEnv, timeoutMs: 240000 }
    );
    assert.equal(
      nanodaRes.status,
      0,
      `nanoda_bin (8 MB stack) FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`
    );
    const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
    assert.ok(
      nanodaDecls !== null && nanodaDecls > 0,
      `Expected positive nanoda_bin declaration count, got stdout="${nanodaRes.stdout}" stderr="${nanodaRes.stderr}"`
    );
    console.log(
      `  PASS: ${nanodaRes.elapsedMs.toFixed(1)} ms, declarations_checked=${nanodaDecls}, stdout="${nanodaRes.stdout.trim()}"`
    );

    // 5. Independent kernel leanchecker-paranoid --fresh
    console.log(`\n[5/5] Running leanchecker-paranoid --fresh NobleOmniActorsSem ...`);
    const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NobleOmniActorsSem'], {
      env: leanEnv,
      timeoutMs: 600000,
    });
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`
    );
    console.log(`  PASS: ${paranoidRes.elapsedMs.toFixed(1)} ms`);

    // 6. Verify 0 .olean files inside verification/gpu-lower/proofs/
    const proofDirFiles = fs.readdirSync(PROOFS_DIR);
    const strayOleans = proofDirFiles.filter((f) => f.endsWith('.olean'));
    assert.equal(
      strayOleans.length,
      0,
      `Stray .olean files found in ${PROOFS_DIR}: ${strayOleans.join(', ')}`
    );

    // 7. Write receipt JSON
    const receipt = {
      milestone: 'NOBLE-THEORIES-4-6-INET',
      title:
        'Omnisemantics + Unified Linear Typestate Tokens (DMA & Host I/O) + Total Reactive Services + Linear Actors + Disjoint par_for + Region-Linear Interaction-Net Bridge',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      status: 'PASS',
      proof_module: {
        path: 'verification/gpu-lower/proofs/NobleOmniActorsSem.lean',
        sha256: proofSha256,
        line_count: sourceLines,
        exported_theorem_count: ALL_THEOREMS.length,
        theorem_groups: THEOREM_GROUPS,
        fail_closed_negative_controls: FAIL_CLOSED_NEGATIVE_CONTROLS,
      },
      formal_verification: {
        lean_version: leanVersion,
        lean_bin_dir: LEAN_DIR,
        lean_compile_ms: Number(compileRes.elapsedMs.toFixed(1)),
        lean_warnings: warningCount,
        sorry_count: 0,
        native_axioms: 0,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        observed_axioms: observedAxioms,
        axiom_audit_ms: Number(auditRes.elapsedMs.toFixed(1)),
        theorem_axioms: theoremAxioms,
        leanexport: {
          status: 'PASS',
          wall_ms: Number(expRes.elapsedMs.toFixed(1)),
          export_lines: exportLines,
          export_bytes: exportBytes,
          exported_roots: ALL_THEOREMS.length,
        },
        nanoda_bin: {
          status: 'PASS',
          ulimit_s_kb: 8192,
          stack_size_bytes: 8388608,
          unpermitted_axiom_hard_error: true,
          declarations_checked: nanodaDecls,
          wall_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
          stdout: nanodaRes.stdout.trim(),
        },
        leanchecker_paranoid_fresh: {
          status: 'PASS',
          wall_ms: Number(paranoidRes.elapsedMs.toFixed(1)),
        },
        proofs_dir_olean_count: strayOleans.length,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log(`\nReceipt written to: ${RECEIPT_PATH}`);
    console.log('=== ALL CHECKS PASSED (0 errors, 0 warnings, 0 sorry, 0 stray .oleans) ===');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
