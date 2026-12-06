#!/usr/bin/env bun
/**
 * milestone-nx-comp-lean-iface.mjs — Astra Mandatory Composition Track 1B Verification Harness
 * (`verification/gpu-lower/proofs/NobleAuthorityInterfaceSem.lean`)
 *
 * Verifies:
 *   1. Operational Protected-Event Semantics + Erasure Lemma (`evalWithEvents_erases_to_evalStoreWorldProg`)
 *      and transient unauthorized read/write detection — BOTH source-level
 *      (`neg_transient_unauthorized_write_detected`, `neg_transient_unauthorized_read_detected`)
 *      AND concrete x86_64 machine-level (`neg_machine_transient_unauthorized_write_detected`),
 *      plus general instruction-derived machine-trace refinement
 *      (`validateStoreWorldLinked_inclusive_events_sound`) proving `machEvs = rEv.2.2`,
 *      and universal machine-trace determinism & prefix authorization
 *      (`stepStoreWorldLinkedWithEvents_det`, `execStoreWorldLinkedWithEvents_halted_det`,
 *      `execStoreWorldLinkedWithEvents_prefix_of_halting`,
 *      `execStoreWorldLinkedWithEvents_all_traces_authorized`).
 *   2. Three-Fact Reusable Child Interface (`ChildSourceFact` + `ChildByteFact` + `ChildContractBinding`
 *      -> `ChildInterface` via constructive `derive_child_interface`, ZERO axioms!) and
 *      Parametric Caller Composition (`parametric_caller_composition`, `parametric_caller_composition_single`)
 *      WITHOUT unfolding child instructions, proving `machEvs = rEv.2.2` and
 *      `EventTraceAuthorized ... machEvs` directly on the instruction-derived machine trace.
 *   3. Astra's First Acceptance Test End-to-End (`os_step` -> `@cap_authority` -> `DrawPermit` ->
 *      GPU Framebuffer Commit), including `osStepGpuDraw_certified` (direct machine-trace
 *      authorization + universal prefix/halting determinism) and ALL 5 acceptance-test theorems
 *      upgraded with direct concrete x86_64 machine-trace authorization / rogue-machine rejection
 *      + constructive non-vacuity witnesses (`gpu_draw_approved_path_succeeds`,
 *      `gpu_draw_missing_permit_rejected`, `gpu_draw_stale_generation_permit_rejected`,
 *      `gpu_draw_wrong_surface_permit_rejected`, `gpu_draw_dummy_call_ignored_denial_rejected`,
 *      `gpu_draw_acceptance_nonvacuous_witnesses`).
 *
 * Independent Kernel Gates:
 *   - Pure Lean 4.35 compile of the full `X86_64StoreWorldSem` closure + `NobleAuthorityInterfaceSem.lean`
 *     in a private temporary directory (unconditionally deleted on exit; 0 `.olean` files in `proofs/`).
 *   - 0 Lean warnings, 0 forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `sorryAx`).
 *   - `#print axioms` audit on ALL 44 exported declarations (`subset of ["Classical.choice","Quot.sound","propext"]`).
 *   - `leanexport` -> `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`,
 *     `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`).
 *   - `leanchecker-paranoid --fresh NobleAuthorityInterfaceSem`.
 *   - Clean receipt written to `verification/gpu-lower/receipts/nx-comp-lean-iface-receipt.json`
 *     with programmatic zero-host-path assertion (`/home/`, `/Users/`, `/tmp/`).
 */

import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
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
const PROOF_PATH = path.join(PROOF_DIR, 'NobleAuthorityInterfaceSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nx-comp-lean-iface-receipt.json',
);

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

// Parallel topological DAG for `X86_64StoreWorldSem` transitive closure
const BASE_MODULE_LAYERS = [
  ['NobleMemSem'],
  ['X86_64MemSem'],
  ['X86_64LoopInv'],
  ['X86_64Avx2Sem', 'X86_64Fnv1aSem', 'X86_64CksumSem'],
  ['X86_64MemEqSem', 'X86_64RespIndexSem'],
  ['X86_64CallLinkSem'],
  ['X86_64StoreWorldSem'],
];

const EXPORTED_THEOREMS = [
  'NobleAuthorityInterfaceSem.evalWithEvents_erases_to_evalStoreWorldProg',
  'NobleAuthorityInterfaceSem.checkEventTraceAuthFrom_append',
  'NobleAuthorityInterfaceSem.eventTraceAuthorized_prefix',
  'NobleAuthorityInterfaceSem.execStoreWorldLinked_to_logged',
  'NobleAuthorityInterfaceSem.execStoreWorldLinkedLogged_erases_to_linked',
  'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_trans',
  'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_single',
  'NobleAuthorityInterfaceSem.runSWLinkedConcreteDetInclusiveState_fuel_det',
  'NobleAuthorityInterfaceSem.execSWLinkedCalleeInclusiveFn_fuel_det',
  'NobleAuthorityInterfaceSem.stepStoreWorldNonCall_det',
  'NobleAuthorityInterfaceSem.stepStoreWorldLinkedWithEvents_det',
  'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_halted_det',
  'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_prefix_of_halting',
  'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_all_traces_authorized',
  'NobleAuthorityInterfaceSem.validateStoreWorldLinked_inclusive_events_sound',
  'NobleAuthorityInterfaceSem.execStoreWorldLinkedLogged_composite_no_direct_protected_access',
  'NobleAuthorityInterfaceSem.neg_transient_unauthorized_write_detected',
  'NobleAuthorityInterfaceSem.neg_transient_unauthorized_read_detected',
  'NobleAuthorityInterfaceSem.neg_machine_transient_unauthorized_write_detected',
  'NobleAuthorityInterfaceSem.childByteFact_of_validateStoreWorldLinked',
  'NobleAuthorityInterfaceSem.derive_child_interface',
  'NobleAuthorityInterfaceSem.parametric_caller_composition',
  'NobleAuthorityInterfaceSem.parametric_caller_composition_single',
  'NobleAuthorityInterfaceSem.gpuCapAuthority_arity_ok',
  'NobleAuthorityInterfaceSem.gpuCapAuthority_validated',
  'NobleAuthorityInterfaceSem.gpuCapAuthority_safe',
  'NobleAuthorityInterfaceSem.gpuCapAuthority_nonvacuous',
  'NobleAuthorityInterfaceSem.gpuCapAuthority_source_fact',
  'NobleAuthorityInterfaceSem.gpuCapAuthority_byte_fact',
  'NobleAuthorityInterfaceSem.gpuFbCommit_arity_ok',
  'NobleAuthorityInterfaceSem.gpuFbCommit_validated',
  'NobleAuthorityInterfaceSem.gpuFbCommit_safe',
  'NobleAuthorityInterfaceSem.gpuFbCommit_nonvacuous',
  'NobleAuthorityInterfaceSem.gpuFbCommit_source_fact',
  'NobleAuthorityInterfaceSem.gpuFbCommit_byte_fact',
  'NobleAuthorityInterfaceSem.osStepGpuDraw_parametric_source_ok',
  'NobleAuthorityInterfaceSem.osStepGpuDraw_validated',
  'NobleAuthorityInterfaceSem.osStepGpuDraw_certified',
  'NobleAuthorityInterfaceSem.gpu_draw_approved_path_succeeds',
  'NobleAuthorityInterfaceSem.gpu_draw_missing_permit_rejected',
  'NobleAuthorityInterfaceSem.gpu_draw_stale_generation_permit_rejected',
  'NobleAuthorityInterfaceSem.gpu_draw_wrong_surface_permit_rejected',
  'NobleAuthorityInterfaceSem.gpu_draw_dummy_call_ignored_denial_rejected',
  'NobleAuthorityInterfaceSem.gpu_draw_acceptance_nonvacuous_witnesses',
];

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    ...opts,
  });
  const wall_ms = Number((performance.now() - t0).toFixed(3));
  return { ...res, wall_ms };
}

function runCmdAsync(cmd, args, opts = {}) {
  const t0 = performance.now();
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, { ...opts });
    let stdout = '';
    let stderr = '';
    child.stdout?.on('data', (d) => {
      stdout += d.toString('utf8');
    });
    child.stderr?.on('data', (d) => {
      stderr += d.toString('utf8');
    });
    child.on('error', reject);
    child.on('close', (status) => {
      const wall_ms = Number((performance.now() - t0).toFixed(3));
      resolve({ status, stdout, stderr, wall_ms });
    });
  });
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function gitHeadCommit() {
  const res = runCmd('git', ['rev-parse', 'HEAD'], { cwd: REPO_ROOT });
  return res.status === 0 ? res.stdout.trim() : 'unknown';
}

function assertNoOleansInProofDir() {
  const found = [];
  function walk(dir) {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
      const full = path.join(dir, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.name.endsWith('.olean')) found.push(path.relative(REPO_ROOT, full));
    }
  }
  walk(PROOF_DIR);
  assert.equal(found.length, 0, `Forbidden .olean files in proof dir: ${found.join(', ')}`);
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
    for (const ax of axs) {
      assert.ok(ALLOWED_AXIOMS.has(ax), `Forbidden axiom '${ax}' in ${thm}`);
    }
    result[thm] = axs.sort();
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

async function buildBaseClosure(oleanDir, leanEnv) {
  const t0 = performance.now();
  const timings = {};
  for (const layer of BASE_MODULE_LAYERS) {
    await Promise.all(
      layer.map(async (modName) => {
        const src = path.join(PROOF_DIR, `${modName}.lean`);
        const out = path.join(oleanDir, `${modName}.olean`);
        assert.ok(fs.existsSync(src), `Missing base module ${src}`);
        const res = await runCmdAsync(LEAN_BIN, ['-o', out, src], { env: leanEnv });
        assert.equal(
          res.status,
          0,
          `Base module ${modName}.lean failed to compile:\n${res.stdout}\n${res.stderr}`,
        );
        timings[modName] = res.wall_ms;
      }),
    );
  }
  return {
    base_closure_ms: Number((performance.now() - t0).toFixed(3)),
    module_ms: timings,
  };
}

async function main() {
  const tStart = performance.now();
  assert.ok(fs.existsSync(PROOF_PATH), `Missing ${PROOF_PATH}`);
  assertNoOleansInProofDir();

  // Static source audit on NobleAuthorityInterfaceSem.lean
  const leanSrc = fs.readFileSync(PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);
  const storeWorldSha256 = sha256File(path.join(PROOF_DIR, 'X86_64StoreWorldSem.lean'));

  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom|native_decide|bv_decide|sorryAx)\b/g) || [];
  assert.equal(
    forbidden.length,
    0,
    `Forbidden tokens found in NobleAuthorityInterfaceSem.lean: ${forbidden.join(', ')}`,
  );

  // Confirm all public `theorem` declarations in the file are audited
  const declaredPublicTheorems = [...leanSrc.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(
    (m) => `NobleAuthorityInterfaceSem.${m[1]}`,
  );
  for (const t of declaredPublicTheorems) {
    assert.ok(
      EXPORTED_THEOREMS.includes(t),
      `Public theorem ${t} missing from EXPORTED_THEOREMS audit list`,
    );
  }

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-nx-comp-lean-iface-'));
  try {
    const leanEnv = {
      ...process.env,
      PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
      LEAN_PATH: workDir,
    };

    console.log('[Stage 1/5] Compiling X86_64StoreWorldSem transitive closure (parallel DAG)...');
    const baseBuild = await buildBaseClosure(workDir, leanEnv);
    console.log(`  Base closure compiled cleanly in ${baseBuild.base_closure_ms} ms`);

    console.log('[Stage 2/5] Compiling NobleAuthorityInterfaceSem.lean (strict 0 warnings)...');
    const oleanPath = path.join(workDir, 'NobleAuthorityInterfaceSem.olean');
    const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
    assert.equal(
      compileRes.status,
      0,
      `NobleAuthorityInterfaceSem.lean compile failed:\n${compileRes.stdout}\n${compileRes.stderr}`,
    );
    const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
    const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
    assert.equal(
      warningCount,
      0,
      `Expected 0 Lean warnings in NobleAuthorityInterfaceSem.lean, found ${warningCount}:\n${compileOut}`,
    );
    console.log(
      `  Compiled NobleAuthorityInterfaceSem.lean (${leanLines} lines, 0 warnings) in ${compileRes.wall_ms} ms`,
    );

    console.log(
      `[Stage 3/5] Auditing #print axioms on all ${EXPORTED_THEOREMS.length} exported declarations...`,
    );
    const auditLeanPath = path.join(workDir, 'AuditAuthorityInterfaceAxioms.lean');
    fs.writeFileSync(
      auditLeanPath,
      [
        'import NobleAuthorityInterfaceSem',
        ...EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`),
        '',
      ].join('\n'),
    );
    const auditRes = runCmd(LEAN_BIN, [auditLeanPath], { env: leanEnv });
    assert.equal(
      auditRes.status,
      0,
      `Axiom audit failed:\n${auditRes.stdout}\n${auditRes.stderr}`,
    );
    assert.ok(!auditRes.stdout.includes('sorryAx'), `sorryAx in axiom output:\n${auditRes.stdout}`);
    assert.ok(
      !auditRes.stdout.includes('ofReduceBool'),
      `Lean.ofReduceBool in axiom output:\n${auditRes.stdout}`,
    );
    assert.ok(
      !auditRes.stdout.includes('trustCompiler'),
      `Lean.trustCompiler in axiom output:\n${auditRes.stdout}`,
    );

    const theoremAxioms = parseAxioms(auditRes.stdout);
    const observedSet = new Set();
    for (const thm of EXPORTED_THEOREMS) {
      assert.ok(
        Object.prototype.hasOwnProperty.call(theoremAxioms, thm),
        `Missing #print axioms output for ${thm}`,
      );
      for (const ax of theoremAxioms[thm]) observedSet.add(ax);
    }
    const observedAxioms = [...observedSet].sort();
    console.log(
      `  Axiom audit PASSED (${EXPORTED_THEOREMS.length}/${EXPORTED_THEOREMS.length}): [${observedAxioms.join(', ')}]`,
    );

    console.log(
      '[Stage 4/5] Running leanexport -> nanoda_bin (strict ulimit -s 8192 / 8 MiB stack)...',
    );
    const exportPath = path.join(workDir, 'NobleAuthorityInterfaceSem.export');
    const expRes = runCmd(
      LEANEXPORT_BIN,
      ['NobleAuthorityInterfaceSem', '--', ...EXPORTED_THEOREMS],
      { env: leanEnv },
    );
    assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
    fs.writeFileSync(exportPath, expRes.stdout);
    const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
    const exportLines = expRes.stdout.split('\n').filter(Boolean).length;
    console.log(`  leanexport wrote ${exportLines} lines (${exportBytes} B) in ${expRes.wall_ms} ms`);

    const nanodaCfgPath = path.join(workDir, 'nx-comp-lean-iface-nanoda.json');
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
    const nanodaRes = runCmd('bash', ['-c', `ulimit -s 8192 && exec "${NANODA_BIN}" "${nanodaCfgPath}"`], {
      env: leanEnv,
    });
    assert.equal(
      nanodaRes.status,
      0,
      `nanoda_bin (8 MiB stack) FAILED:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`,
    );
    const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
    assert.ok(
      nanodaDecls !== null && nanodaDecls > 0,
      `Expected positive nanoda declaration count:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`,
    );
    console.log(`  nanoda_bin (8 MiB) PASSED: ${nanodaDecls} declarations in ${nanodaRes.wall_ms} ms`);

    console.log('[Stage 5/5] Running leanchecker-paranoid --fresh NobleAuthorityInterfaceSem...');
    const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NobleAuthorityInterfaceSem'], {
      env: leanEnv,
    });
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`,
    );
    console.log(`  leanchecker-paranoid --fresh PASSED in ${paranoidRes.wall_ms} ms`);

    assertNoOleansInProofDir();

    const receipt = {
      schema: 'noble.nx_comp_lean_iface_receipt.v1',
      milestone: 'nx-comp-lean-iface',
      track: 'Astra 6.2 Mandatory Composition Track 1B',
      git_commit: gitHeadCommit(),
      verified: true,
      proof_relpath: 'verification/gpu-lower/proofs/NobleAuthorityInterfaceSem.lean',
      proof_sha256: proofSha256,
      imported_store_world_relpath: 'verification/gpu-lower/proofs/X86_64StoreWorldSem.lean',
      imported_store_world_sha256: storeWorldSha256,
      line_count: leanLines,
      public_theorem_count: declaredPublicTheorems.length,
      exported_declaration_count: EXPORTED_THEOREMS.length,
      exported_declarations: EXPORTED_THEOREMS,
      axioms: observedAxioms,
      theorem_axioms: theoremAxioms,
      sorry_count: 0,
      forbidden_token_count: 0,
      lean_warnings: warningCount,
      independent_kernels: {
        lean_version: '4.35.0',
        base_closure_ms: baseBuild.base_closure_ms,
        lean_compile_ms: compileRes.wall_ms,
        axiom_audit_ms: auditRes.wall_ms,
        leanexport_ms: expRes.wall_ms,
        export_lines: exportLines,
        export_bytes: exportBytes,
        nanoda_passed: true,
        nanoda_ms: nanodaRes.wall_ms,
        nanoda_declarations_checked: nanodaDecls,
        nanoda_stack_size_bytes: 8388608,
        nanoda_unpermitted_axiom_hard_error: true,
        nanoda_unsafe_permit_all_axioms: false,
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms: paranoidRes.wall_ms,
      },
      architectural_guarantees: {
        operational_event_erasure: 'NobleAuthorityInterfaceSem.evalWithEvents_erases_to_evalStoreWorldProg',
        event_trace_prefix_closed: 'NobleAuthorityInterfaceSem.eventTraceAuthorized_prefix',
        machine_logged_event_erasure: 'NobleAuthorityInterfaceSem.execStoreWorldLinkedLogged_erases_to_linked',
        machine_trace_step_determinism: 'NobleAuthorityInterfaceSem.stepStoreWorldLinkedWithEvents_det',
        machine_trace_halting_determinism:
          'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_halted_det',
        machine_trace_prefix_determinism:
          'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_prefix_of_halting',
        machine_trace_universal_prefix_and_halting_authorization:
          'NobleAuthorityInterfaceSem.execStoreWorldLinkedWithEvents_all_traces_authorized',
        machine_trace_general_refinement:
          'NobleAuthorityInterfaceSem.validateStoreWorldLinked_inclusive_events_sound',
        composite_no_direct_protected_access:
          'NobleAuthorityInterfaceSem.execStoreWorldLinkedLogged_composite_no_direct_protected_access',
        transient_unauthorized_write_detected:
          'NobleAuthorityInterfaceSem.neg_transient_unauthorized_write_detected',
        transient_unauthorized_read_detected:
          'NobleAuthorityInterfaceSem.neg_transient_unauthorized_read_detected',
        machine_transient_unauthorized_write_detected:
          'NobleAuthorityInterfaceSem.neg_machine_transient_unauthorized_write_detected',
        three_fact_interface_derivation: 'NobleAuthorityInterfaceSem.derive_child_interface',
        child_byte_fact_from_validator: 'NobleAuthorityInterfaceSem.childByteFact_of_validateStoreWorldLinked',
        parametric_caller_composition: 'NobleAuthorityInterfaceSem.parametric_caller_composition',
        parametric_caller_composition_single: 'NobleAuthorityInterfaceSem.parametric_caller_composition_single',
        os_step_parametric_source_proof: 'NobleAuthorityInterfaceSem.osStepGpuDraw_parametric_source_ok',
        os_step_linked_binary_validated: 'NobleAuthorityInterfaceSem.osStepGpuDraw_validated',
        os_step_end_to_end_certified: 'NobleAuthorityInterfaceSem.osStepGpuDraw_certified',
      },
      acceptance_tests: {
        test_1_approved_path_succeeds: 'NobleAuthorityInterfaceSem.gpu_draw_approved_path_succeeds',
        test_2_missing_permit_rejected: 'NobleAuthorityInterfaceSem.gpu_draw_missing_permit_rejected',
        test_3_stale_generation_permit_rejected:
          'NobleAuthorityInterfaceSem.gpu_draw_stale_generation_permit_rejected',
        test_4_wrong_surface_permit_rejected:
          'NobleAuthorityInterfaceSem.gpu_draw_wrong_surface_permit_rejected',
        test_5_dummy_call_ignored_denial_rejected:
          'NobleAuthorityInterfaceSem.gpu_draw_dummy_call_ignored_denial_rejected',
        constructive_nonvacuity_witnesses:
          'NobleAuthorityInterfaceSem.gpu_draw_acceptance_nonvacuous_witnesses',
      },
      wall_ms: Number((performance.now() - tStart).toFixed(3)),
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    for (const forbiddenPath of ['/home/', '/Users/', '/tmp/']) {
      assert.ok(
        !receiptJson.includes(forbiddenPath),
        `Host-local path '${forbiddenPath}' leaked into receipt JSON`,
      );
    }

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson);
    assertNoOleansInProofDir();

    console.log(
      `PASS: nx-comp-lean-iface verified (${EXPORTED_THEOREMS.length} decls, axioms=[${observedAxioms.join(', ')}], nanoda_8MiB=${nanodaDecls} decls, paranoid=PASS, receipt=${path.relative(REPO_ROOT, RECEIPT_PATH)})`,
    );
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

await main();
