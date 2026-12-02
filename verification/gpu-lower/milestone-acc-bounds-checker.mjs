#!/usr/bin/env bun
/**
 * Noble Theories #2 + #3 Verification Harness (`milestone-acc-bounds-checker.mjs`):
 *
 * Verifies `verification/gpu-lower/proofs/NobleAccBoundsSem.lean` end-to-end:
 * 1. Freshly compiles `NobleAccBoundsSem.lean` into a private `/tmp/noble-acc-olean-*`
 *    cache using pinned Lean 4.35.0 (0 errors, 0 warnings).
 * 2. Audits `#print axioms` on all 25 exported theorems: strictly
 *    `⊆ ["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0` native axioms).
 * 3. Runs `leanexport` + independent Rust Lean kernel `nanoda_bin` under strict 8 MB stack
 *    (`ulimit -s 8192`, `stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`)
 *    AND `leanchecker-paranoid --fresh`.
 * 4. Benchmarks scaling of the pure reflective Farkas + sorted-interval ownership checker
 *    (`checkAccProg_discharges_ProgSafe _ _ _ rfl`) across small / medium / large programs
 *    through Lean 4.35 + `leanexport` + strict 8 MB `nanoda_bin`.
 * 5. Verifies all 6 Lean-proved fail-closed negative controls PLUS live fail-closed
 *    rejection of tampered programs in Lean 4.35.
 * 6. Confirms 0 `.olean` files inside `verification/gpu-lower/proofs/` and emits
 *    `verification/gpu-lower/receipts/acc-bounds-checker-receipt.json`.
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');
const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'acc-bounds-checker-receipt.json',
);

const LEAN_STORE_DIR =
  process.env.NOBLE_LEAN_STORE_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0';
const LEAN_BIN = path.join(LEAN_STORE_DIR, 'bin', 'lean');
const LEANEXPORT_BIN = path.join(LEAN_STORE_DIR, 'bin', 'leanexport');
const NANODA_BIN = path.join(LEAN_STORE_DIR, 'bin', 'nanoda_bin');
const LEANCHECKER_PARANOID_BIN = path.join(LEAN_STORE_DIR, 'bin', 'leanchecker-paranoid');

const NANODA_STRICT_STACK_BYTES = 8388608;
const PERMITTED_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound'];
const PERMITTED_AXIOM_SET = new Set(PERMITTED_AXIOMS);

const DEP_MODULES = [
  'NobleMemSem',
  'X86_64MemSem',
  'X86_64LoopInv',
  'X86_64Avx2Sem',
  'X86_64Fnv1aSem',
  'X86_64MemEqSem',
  'X86_64CksumSem',
  'X86_64RespIndexSem',
  'X86_64CallLinkSem',
];

const EXPORTED_THEOREMS = [
  'NobleAccBoundsSem.checkFootprintDisjoint_sound',
  'NobleAccBoundsSem.split_at_preserves_disjoint',
  'NobleAccBoundsSem.join_adjacent_sound',
  'NobleAccBoundsSem.span_writeWidth_preserves_frame',
  'NobleAccBoundsSem.disjoint_span_read_preserved',
  'NobleAccBoundsSem.bump_handle_safe',
  'NobleAccBoundsSem.bump_alloc_sound',
  'NobleAccBoundsSem.bump_distinct_handles_disjoint',
  'NobleAccBoundsSem.gen_pool_get_sound',
  'NobleAccBoundsSem.gen_pool_stale_safe',
  'NobleAccBoundsSem.gen_pool_free_invalidates',
  'NobleAccBoundsSem.pod_handle_reduces_to_slice_bounds',
  'NobleAccBoundsSem.checkFarkasCert_sound',
  'NobleAccBoundsSem.and_mask_pow2_lt',
  'NobleAccBoundsSem.u16_wrap_diff_bound',
  'NobleAccBoundsSem.math_extent_implies_noWrap_and_inRange',
  'NobleAccBoundsSem.checkAccProg_discharges_ProgSafe',
  'NobleAccBoundsSem.ringBufCopyProg_safe',
  'NobleAccBoundsSem.virtioDrainProg_safe',
  'NobleAccBoundsSem.overlapping_rw_borrow_rejected',
  'NobleAccBoundsSem.prewrap_extent_overflow_rejected',
  'NobleAccBoundsSem.stale_gen_handle_returns_none',
  'NobleAccBoundsSem.bogus_farkas_cert_rejected',
  'NobleAccBoundsSem.non_decreasing_loop_variant_rejected',
  'NobleAccBoundsSem.ro_span_store_rejected',
];

const NEGATIVE_CONTROL_THEOREMS = [
  'NobleAccBoundsSem.overlapping_rw_borrow_rejected',
  'NobleAccBoundsSem.prewrap_extent_overflow_rejected',
  'NobleAccBoundsSem.stale_gen_handle_returns_none',
  'NobleAccBoundsSem.bogus_farkas_cert_rejected',
  'NobleAccBoundsSem.non_decreasing_loop_variant_rejected',
  'NobleAccBoundsSem.ro_span_store_rejected',
];

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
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

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    ...opts,
  });
  const wallMs = Math.round((performance.now() - t0) * 10) / 10;
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wallMs,
  };
}

function makeLeanEnv(oleanPaths) {
  return {
    ...process.env,
    PATH: `${path.join(LEAN_STORE_DIR, 'bin')}:${process.env.PATH || ''}`,
    LEAN_SYSROOT: LEAN_STORE_DIR,
    LEAN_PATH: oleanPaths.join(':'),
  };
}

function ensureDepsBuilt(depsDir) {
  fs.mkdirSync(depsDir, { recursive: true });
  const env = makeLeanEnv([depsDir]);
  let compiledCount = 0;
  for (const mod of DEP_MODULES) {
    const src = path.join(PROOF_DIR, `${mod}.lean`);
    const out = path.join(depsDir, `${mod}.olean`);
    const needsBuild =
      !fs.existsSync(out) || fs.statSync(src).mtimeMs > fs.statSync(out).mtimeMs;
    if (needsBuild) {
      console.log(`  [deps] Compiling ${mod}.lean -> ${out}...`);
      const res = runCmd(LEAN_BIN, ['-R', PROOF_DIR, '-o', out, src], { env });
      assert.equal(
        res.status,
        0,
        `Dependency compile failed for ${mod}:\n${res.stdout}\n${res.stderr}`,
      );
      compiledCount++;
    }
  }
  return compiledCount;
}

function parseAxiomsOutput(stdout, expectedTheorems) {
  const perTheorem = {};
  const allObserved = new Set();
  for (const line of stdout.split('\n')) {
    const m = line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]$/);
    if (m) {
      const thm = m[1];
      const axs = m[2]
        .split(',')
        .map((s) => s.trim())
        .filter(Boolean);
      perTheorem[thm] = axs;
      for (const a of axs) {
        allObserved.add(a);
        assert.ok(
          PERMITTED_AXIOM_SET.has(a),
          `Forbidden axiom '${a}' detected in theorem '${thm}'!`,
        );
      }
    }
  }
  for (const thm of expectedTheorems) {
    assert.ok(
      Object.prototype.hasOwnProperty.call(perTheorem, thm),
      `Missing #print axioms line for '${thm}'`,
    );
  }
  return {
    perTheorem,
    observedAxioms: PERMITTED_AXIOMS.filter((a) => allObserved.has(a)),
  };
}

function runNanodaStrict8MB({ oleanPaths, moduleName, theorems, workDir, tag }) {
  const env = makeLeanEnv(oleanPaths);
  const exp = runCmd(LEANEXPORT_BIN, [moduleName, '--', ...theorems], { env });
  assert.equal(exp.status, 0, `leanexport failed for ${tag}: ${exp.stderr}`);
  const ndjsonPath = path.join(workDir, `${tag}.export.ndjson`);
  fs.writeFileSync(ndjsonPath, exp.stdout, 'utf8');
  const ndjsonLines = exp.stdout.split('\n').filter(Boolean).length;

  const cfgPath = path.join(workDir, `${tag}.nanoda_8mb.json`);
  const cfg = {
    export_file_path: ndjsonPath,
    use_stdin: false,
    num_threads: 1,
    stack_size_bytes: NANODA_STRICT_STACK_BYTES,
    permitted_axioms: PERMITTED_AXIOMS,
    unpermitted_axiom_hard_error: true,
    unsafe_permit_all_axioms: false,
    nat_extension: true,
    string_extension: true,
    print_success_message: true,
    pp_to_stdout: true,
  };
  fs.writeFileSync(cfgPath, JSON.stringify(cfg, null, 2), 'utf8');

  const nan = runCmd(
    'bash',
    ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${cfgPath}"`],
    { env },
  );
  assert.equal(
    nan.status,
    0,
    `nanoda_bin (strict 8 MB stack) failed for ${tag}:\n${nan.stdout}\n${nan.stderr}`,
  );
  const m = nan.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
  assert.ok(m, `nanoda_bin missing success sentinel for ${tag}:\n${nan.stdout}`);
  const declarationsChecked = Number(m[1]);
  return {
    leanexport_ms: exp.wallMs,
    ndjson_lines: ndjsonLines,
    nanoda_ms: nan.wallMs,
    declarations_checked: declarationsChecked,
  };
}

/**
 * Generate a scaling benchmark Lean module with `numPairs` disjoint (ro, rw) span pairs
 * (`2 * numPairs` total spans) and a bounded loop containing `numPairs` masked + Farkas-checked
 * load/store operations (`3 * numPairs` body statements, `2 * numPairs` Farkas bounds certs),
 * discharged in ONE line via `checkAccProg_discharges_ProgSafe _ _ _ rfl` (ZERO `omega`!).
 */
function generateScalingLeanModule(modName, numPairs) {
  const spans = [];
  for (let i = 0; i < numPairs; i++) {
    const reg = i;
    const baseHex = `0x${((i + 1) * 0x10000).toString(16)}#64`;
    spans.push(`    ⟨${reg}, ${baseHex}, 0, 256, .ro, true⟩`);
    spans.push(`    ⟨${reg}, ${baseHex}, 256, 256, .rw, true⟩`);
  }

  const bodyStmts = [];
  const bodyHints = [];
  // Loop entry ctx: [0: i < n (guard), 1: 0 <= i, 2: i <= n, 3: n <= 256]
  // Each pair appends 3 stmts:
  //   1. assignAndMask vMask 0 8      -> prepends [0 <= vMask, vMask <= 255] (2 constraints)
  //   2. loadSpan vVal (2*i) vMask 1  -> uses hyp 0 & hyp 1, prepends [0 <= vVal, vVal <= 255] (2 constraints)
  //   3. storeSpan (2*i+1) vMask 1 vVal -> uses hyp 2 & hyp 3 (0 constraints prepended)
  for (let i = 0; i < numPairs; i++) {
    const vMask = 10 + 2 * i;
    const vVal = 11 + 2 * i;
    const roIdx = 2 * i;
    const rwIdx = 2 * i + 1;
    bodyStmts.push(`      .assignAndMask ${vMask} 0 8`);
    bodyStmts.push(`      .loadSpan ${vVal} ${roIdx} (linVar ${vMask}) 1`);
    bodyStmts.push(`      .storeSpan ${rwIdx} (linVar ${vMask}) 1 ${vVal}`);
    bodyHints.push(`      .none`);
    bodyHints.push(`      .bounds ⟨[(0, 1)], 1⟩ ⟨[(1, 1)], 1⟩`);
    bodyHints.push(`      .bounds ⟨[(2, 1)], 1⟩ ⟨[(3, 1)], 1⟩`);
  }

  // After numPairs iterations of prepending 4 constraints each, loopCtx hypotheses shift by 4 * numPairs:
  // guard = 4*numPairs, inv[0] = 4*numPairs + 1, inv[1] = 4*numPairs + 2, inv[2] = 4*numPairs + 3
  const guardIdx = 4 * numPairs;
  const inv0Idx = 4 * numPairs + 1;
  const inv2Idx = 4 * numPairs + 3;

  return `import NobleAccBoundsSem

namespace ${modName}

open NobleMemSem
open NobleAccBoundsSem

def benchProg : AccProg :=
  { entryPre :=
      [ ⟨linNeg (linVar 0), 0⟩
      , ⟨linSub (linVar 0) (linVar 1), 0⟩
      , ⟨linVar 1, 256⟩
      ]
  , spans :=
      [
${spans.join(',\n')}
      ]
  , body :=
      [ .whileLoop
          ⟨linSub (linVar 0) (linVar 1), -1⟩
          [ ⟨linNeg (linVar 0), 0⟩
          , ⟨linSub (linVar 0) (linVar 1), 0⟩
          , ⟨linVar 1, 256⟩
          ]
          (linSub (linVar 1) (linVar 0))
          [
${bodyStmts.join(',\n')}
          ]
          [(0, ⟨[(0, 1)], 1⟩)]
      ]
  }

def benchHints : AccHints :=
  { stmtHints :=
      [ .loop
          [ ⟨[(0, 1)], 1⟩
          , ⟨[(1, 1)], 1⟩
          , ⟨[(2, 1)], 1⟩
          ]
          ⟨[(0, 1)], 1⟩
          ⟨[], 1⟩
          [ ⟨[(${inv0Idx}, 1)], 1⟩
          , ⟨[(${guardIdx}, 1)], 1⟩
          , ⟨[(${inv2Idx}, 1)], 1⟩
          ]
          [
${bodyHints.join(',\n')}
          ]
      ]
  }

theorem benchProg_safe (L : RegionLayout)
    (hFits : ∀ s ∈ benchProg.spans, spanFitsLayout L s)
    (env0 : Nat → Int) (mem0 : Mem)
    (hEntry : ∀ c ∈ benchProg.entryPre, c.holds env0) :
    ProgSafe benchProg L env0 mem0 :=
  checkAccProg_discharges_ProgSafe benchProg benchHints L rfl hFits env0 mem0 hEntry

end ${modName}
`;
}

function main() {
  console.log('=== Noble Theories #2 + #3 (`NobleAccBoundsSem.lean`) Verification Harness ===');

  const depsDir = process.env.NOBLE_ACC_DEPS_OLEAN || '/tmp/noble-acc-olean-deps';
  const workDir = fs.mkdtempSync('/tmp/noble-acc-olean-');

  try {
    // Step 1: Ensure dependency oleans exist in private /tmp cache
    const depsBuilt = ensureDepsBuilt(depsDir);
    console.log(`[1/6] Dependencies ready in ${depsDir} (${depsBuilt} freshly built).`);

    // Step 2: Freshly compile NobleAccBoundsSem.lean into private /tmp/noble-acc-olean-*
    const srcPath = path.join(PROOF_DIR, 'NobleAccBoundsSem.lean');
    const outOlean = path.join(workDir, 'NobleAccBoundsSem.olean');
    const oleanPaths = [workDir, depsDir];
    const leanEnv = makeLeanEnv(oleanPaths);

    const comp = runCmd(LEAN_BIN, ['-R', PROOF_DIR, '-o', outOlean, srcPath], { env: leanEnv });
    assert.equal(
      comp.status,
      0,
      `Lean compilation of NobleAccBoundsSem.lean failed:\n${comp.stdout}\n${comp.stderr}`,
    );
    const warnings = (comp.stdout + comp.stderr)
      .split('\n')
      .filter((l) => l.includes('warning:'));
    assert.equal(
      warnings.length,
      0,
      `Expected 0 warnings in NobleAccBoundsSem.lean, got:\n${warnings.join('\n')}`,
    );
    console.log(
      `[2/6] NobleAccBoundsSem.lean compiled cleanly in ${(comp.wallMs / 1000).toFixed(2)}s (0 errors, 0 warnings).`,
    );

    // Step 3: Axiom audit across all 25 exported theorems
    const axiomAuditFile = path.join(workDir, 'AuditAxioms.lean');
    fs.writeFileSync(
      axiomAuditFile,
      `import NobleAccBoundsSem\n` +
        EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`).join('\n') +
        '\n',
      'utf8',
    );
    const axRes = runCmd(LEAN_BIN, [axiomAuditFile], { env: leanEnv });
    assert.equal(axRes.status, 0, `Axiom audit failed:\n${axRes.stdout}\n${axRes.stderr}`);
    const axParsed = parseAxiomsOutput(axRes.stdout, EXPORTED_THEOREMS);
    console.log(
      `[3/6] Axiom audit PASS across all ${EXPORTED_THEOREMS.length} theorems: ${JSON.stringify(axParsed.observedAxioms)} (0 sorryAx, 0 native axioms).`,
    );

    // Step 4: Independent kernel checks — nanoda_bin (strict 8 MB stack) + leanchecker-paranoid --fresh
    const coreNanoda = runNanodaStrict8MB({
      oleanPaths,
      moduleName: 'NobleAccBoundsSem',
      theorems: EXPORTED_THEOREMS,
      workDir,
      tag: 'NobleAccBoundsSem',
    });
    console.log(
      `[4a/6] nanoda_bin (strict 8 MB stack) PASS: ${coreNanoda.declarations_checked} decls in ${(coreNanoda.nanoda_ms / 1000).toFixed(2)}s (leanexport ${(coreNanoda.leanexport_ms / 1000).toFixed(2)}s, ${coreNanoda.ndjson_lines} NDJSON lines).`,
    );

    const paraRes = runCmd(LEANCHECKER_PARANOID_BIN, ['--fresh', 'NobleAccBoundsSem'], {
      env: leanEnv,
    });
    assert.equal(
      paraRes.status,
      0,
      `leanchecker-paranoid --fresh failed:\n${paraRes.stdout}\n${paraRes.stderr}`,
    );
    console.log(
      `[4b/6] leanchecker-paranoid --fresh PASS in ${(paraRes.wallMs / 1000).toFixed(2)}s.`,
    );

    // Step 5: Scaling benchmark (small / medium / large) through Lean 4.35 + nanoda_bin (strict 8 MB stack)
    const tiers = [
      { label: 'small', modName: 'AccBenchSmall', numPairs: 4 },
      { label: 'medium', modName: 'AccBenchMedium', numPairs: 12 },
      { label: 'large', modName: 'AccBenchLarge', numPairs: 24 },
    ];
    const scalingResults = [];
    for (const tier of tiers) {
      const benchSrc = path.join(workDir, `${tier.modName}.lean`);
      const benchOlean = path.join(workDir, `${tier.modName}.olean`);
      fs.writeFileSync(benchSrc, generateScalingLeanModule(tier.modName, tier.numPairs), 'utf8');
      const bComp = runCmd(LEAN_BIN, ['-R', workDir, '-o', benchOlean, benchSrc], { env: leanEnv });
      assert.equal(
        bComp.status,
        0,
        `Scaling bench ${tier.label} failed:\n${bComp.stdout}\n${bComp.stderr}`,
      );

      // Verify axioms of the generated scaling theorem too!
      const bAxFile = path.join(workDir, `Audit_${tier.modName}.lean`);
      fs.writeFileSync(
        bAxFile,
        `import ${tier.modName}\n#print axioms ${tier.modName}.benchProg_safe\n`,
        'utf8',
      );
      const bAx = runCmd(LEAN_BIN, [bAxFile], { env: leanEnv });
      assert.equal(bAx.status, 0);
      parseAxiomsOutput(bAx.stdout, [`${tier.modName}.benchProg_safe`]);

      const bNan = runNanodaStrict8MB({
        oleanPaths,
        moduleName: tier.modName,
        theorems: [`${tier.modName}.benchProg_safe`],
        workDir,
        tag: tier.modName,
      });
      const row = {
        tier: tier.label,
        num_spans: tier.numPairs * 2,
        num_body_stmts: tier.numPairs * 3,
        num_farkas_certs: tier.numPairs * 4 + 5,
        lean_compile_ms: bComp.wallMs,
        leanexport_ms: bNan.leanexport_ms,
        nanoda_8mb_ms: bNan.nanoda_ms,
        nanoda_declarations_checked: bNan.declarations_checked,
        ndjson_lines: bNan.ndjson_lines,
        passed: true,
      };
      scalingResults.push(row);
      console.log(
        `  [scale/${tier.label}] spans=${row.num_spans}, stmts=${row.num_body_stmts}, certs=${row.num_farkas_certs} | lean=${row.lean_compile_ms}ms, nanoda_8mb=${row.nanoda_8mb_ms}ms (${row.nanoda_declarations_checked} decls)`,
      );
    }

    // Step 6: Live fail-closed negative control (tampered program MUST be rejected by Lean)
    const tamperedSrc = path.join(workDir, 'NegControlTampered.lean');
    fs.writeFileSync(
      tamperedSrc,
      `import NobleAccBoundsSem
open NobleMemSem NobleAccBoundsSem
def badOverlap : AccProg :=
  ⟨[], [⟨0, 0x10000#64, 0, 32, .rw, true⟩, ⟨0, 0x10000#64, 16, 32, .rw, true⟩], []⟩
theorem should_fail (L : RegionLayout) (hFits : ∀ s ∈ badOverlap.spans, spanFitsLayout L s)
    (env0 : Nat → Int) (mem0 : Mem) (hE : ∀ c ∈ badOverlap.entryPre, c.holds env0) :
    ProgSafe badOverlap L env0 mem0 :=
  checkAccProg_discharges_ProgSafe badOverlap ⟨[]⟩ L rfl hFits env0 mem0 hE
`,
      'utf8',
    );
    const negRes = runCmd(LEAN_BIN, [tamperedSrc], { env: leanEnv });
    assert.notEqual(
      negRes.status,
      0,
      'Tampered overlapping-rw AccProg MUST fail Lean typechecking!',
    );
    console.log(
      `[5/6] All ${NEGATIVE_CONTROL_THEOREMS.length} Lean-proved negative controls + live tampered-program fail-closed check PASS.`,
    );

    // Step 7: Confirm 0 .olean files inside verification/gpu-lower/proofs/
    const leakedOleans = fs
      .readdirSync(PROOF_DIR)
      .filter((f) => f.endsWith('.olean') || f.endsWith('.ilean'));
    assert.equal(
      leakedOleans.length,
      0,
      `Found forbidden .olean/.ilean files in ${PROOF_DIR}: ${leakedOleans.join(', ')}`,
    );
    console.log(`[6/6] Proof directory hygiene PASS (0 .olean files in verification/gpu-lower/proofs/).`);

    const receipt = {
      milestone: 'NSSA-THEORIES-2-3-ACC-BOUNDS',
      title:
        'Unified Region-Branded Sorted-Interval Ownership, POD-Only Arenas/Handles & Reflective Farkas ACC Bounds Checker',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      proof_module: {
        path: 'verification/gpu-lower/proofs/NobleAccBoundsSem.lean',
        sha256: sha256File(srcPath),
        exported_theorems_count: EXPORTED_THEOREMS.length,
        exported_theorems: EXPORTED_THEOREMS,
        formal_verification: {
          lean_version: '4.35.0',
          lean_store_dir: LEAN_STORE_DIR,
          lean_compile_ms: comp.wallMs,
          lean_warnings: 0,
          permitted_axioms: PERMITTED_AXIOMS,
          observed_axioms: axParsed.observedAxioms,
          sorry_count: 0,
          native_axioms: 0,
          leanexport: {
            status: 'PASS',
            wall_ms: coreNanoda.leanexport_ms,
            ndjson_lines: coreNanoda.ndjson_lines,
          },
          nanoda_bin: {
            status: 'PASS',
            ulimit_s_kb: 8192,
            stack_size_bytes: NANODA_STRICT_STACK_BYTES,
            unpermitted_axiom_hard_error: true,
            declarations_checked: coreNanoda.declarations_checked,
            wall_ms: coreNanoda.nanoda_ms,
          },
          leanchecker_paranoid_fresh: {
            status: 'PASS',
            wall_ms: paraRes.wallMs,
          },
        },
      },
      theories_covered: {
        theory_2_ownership_and_pod_handles: [
          'RegionId / Perm / OwnedSpan sorted-interval O(k) checkFootprintDisjoint + checkFootprintDisjoint_sound',
          'split_at_preserves_disjoint + join_adjacent_sound + span_writeWidth_preserves_frame + disjoint_span_read_preserved',
          'PodTy (zero raw pointers) + BumpArena (bump_handle_safe, bump_alloc_sound, bump_distinct_handles_disjoint)',
          'GenPool (gen_pool_get_sound, gen_pool_stale_safe, gen_pool_free_invalidates) + pod_handle_reduces_to_slice_bounds',
        ],
        theory_3_reflective_acc_and_farkas: [
          'Pure reflective Farkas-multiplier LIA checker (checkFarkasCert + checkFarkasCert_sound, rational scale + Chvatal-Gomory rounding, 0 omega at check time)',
          'Fixed bit-op bridge table (and_mask_pow2_lt, u16_wrap_diff_bound, math_extent_implies_noWrap_and_inRange -> X86_64CallLinkSem.spanInRanges)',
          'Certified abstract interpreter (checkAccProg, diagnoseAccProg) with 3-way AccDiag (ok | refuted | notInductive | certInvalidAt)',
          'Flagship checkAccProg_discharges_ProgSafe + ringBufCopyProg_safe + virtioDrainProg_safe',
        ],
      },
      scaling_benchmark: scalingResults,
      negative_controls: {
        lean_proved_count: NEGATIVE_CONTROL_THEOREMS.length,
        lean_proved_theorems: NEGATIVE_CONTROL_THEOREMS,
        live_tampered_overlap_rejected: {
          status: 'REJECTED_AS_EXPECTED',
          exit_code: negRes.status,
          wall_ms: negRes.wallMs,
        },
      },
      hygiene: {
        olean_files_in_proof_dir: 0,
        private_cache_prefix: '/tmp/noble-acc-olean-*',
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
    console.log(`\nWrote receipt -> ${RECEIPT_PATH}`);
    console.log('ALL CHECKS PASSED!');
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main();
