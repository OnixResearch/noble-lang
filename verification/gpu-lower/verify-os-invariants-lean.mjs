#!/usr/bin/env bun
/**
 * Track 2: Pure Noble OS End-to-End Lean 4.35 OS Security Invariants Verification Harness
 *
 * Verifies `verification/gpu-lower/proofs/NobleOsInvariantsSem.lean` end-to-end:
 *   1. Audits source for 0 `sorry`/`admit`/`axiom`/`bv_decide` tokens.
 *   2. Stages `X86_64StoreWorldSem` dependency `.olean` closure into `/tmp/noble-os-inv-oleans`
 *      (reusing a verified matching cache if present, else compiling from source), then compiles
 *      `NobleOsInvariantsSem.lean` fresh with pinned Lean 4.35.0 (0 errors, 0 warnings).
 *   3. Audits `#print axioms` on EVERY exported theorem (all 27) — strictly a subset of
 *      `["propext", "Classical.choice", "Quot.sound"]` (0 `sorryAx`, 0 native axioms).
 *   4. Exports full theorem closure with `leanexport` (including `X86_64StoreWorldSem` bridge!).
 *   5. Re-checks independently in Rust Lean kernel `nanoda_bin` under strict `ulimit -s 8192`
 *      (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`).
 *   6. Re-checks the full module closure independently with `leanchecker-paranoid --fresh`.
 *   7. Cleans up `/tmp/noble-os-inv-*`, asserts 0 `.olean` files in `verification/gpu-lower/proofs/`,
 *      and writes `verification/gpu-lower/receipts/nos-lean-os-invariants-receipt.json`
 *      (asserting zero host-local paths in the committed receipt).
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

const LEAN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOFS_DIR, 'NobleOsInvariantsSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nos-lean-os-invariants-receipt.json'
);

const OLEAN_DIR = '/tmp/noble-os-inv-oleans';
const EXPORT_DIR = '/tmp/noble-os-inv-export';

const BASE_MODULES = [
  'NobleMemSem',
  'X86_64MemSem',
  'X86_64LoopInv',
  'X86_64Avx2Sem',
  'X86_64Fnv1aSem',
  'X86_64MemEqSem',
  'X86_64CksumSem',
  'X86_64RespIndexSem',
  'X86_64CallLinkSem',
  'X86_64StoreWorldSem',
];

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const THEOREM_GROUPS = {
  cap_arena_non_escalation_and_epoch_isolation: [
    'NobleOsInvariantsSem.os_cap_attenuate_monotone',
    'NobleOsInvariantsSem.os_cap_attenuate_step_no_escalation',
    'NobleOsInvariantsSem.os_cap_revoke_invalidates_stale',
    'NobleOsInvariantsSem.os_cap_check_read_only',
  ],
  linear_ipc_ring_16_slot_ownership_conservation: [
    'NobleOsInvariantsSem.os_linear_ring_slot_states_disjoint',
    'NobleOsInvariantsSem.os_linear_ring_init_inv',
    'NobleOsInvariantsSem.os_linear_ring_step_preserves_invariant',
    'NobleOsInvariantsSem.os_linear_ring_no_double_consume',
    'NobleOsInvariantsSem.os_linear_ring_fail_no_mutation',
  ],
  cafs_crash_safe_geometry_and_tamper_rejection: [
    'NobleOsInvariantsSem.os_cafs_folded_cksum_const_exact',
    'NobleOsInvariantsSem.os_cafs_alloc_within_bounds',
    'NobleOsInvariantsSem.os_cafs_tamper_fails_closed',
    'NobleOsInvariantsSem.os_cafs_corrupt_sb_fails_closed',
  ],
  sip_hotswap_subsumption_and_no_split_brain_migration: [
    'NobleOsInvariantsSem.os_sip_hotswap_subsumption_refl',
    'NobleOsInvariantsSem.os_sip_hotswap_subsumption_trans',
    'NobleOsInvariantsSem.os_sip_hotswap_escalation_rejected',
    'NobleOsInvariantsSem.os_sip_hotswap_preserves_world',
    'NobleOsInvariantsSem.os_sip_no_split_brain_trace',
    'NobleOsInvariantsSem.os_sip_no_split_brain_any_op_trace',
  ],
  mesh_nmsh_v1_roundtrip_and_hop_bounded_delegation: [
    'NobleOsInvariantsSem.os_mesh_hdr_encode_len',
    'NobleOsInvariantsSem.os_mesh_hdr_roundtrip',
    'NobleOsInvariantsSem.os_mesh_delegate_attenuated_and_bounded',
    'NobleOsInvariantsSem.os_mesh_decode_truncated_fails_closed',
  ],
  store_world_pcc_machine_code_bridge: [
    'NobleOsInvariantsSem.store_world_pcc_preserves_os_invariant',
    'NobleOsInvariantsSem.store_world_pcc_refines_abstract_os_step',
    'NobleOsInvariantsSem.store_world_pcc_inclusive_preserves_os_invariant',
    'NobleOsInvariantsSem.store_world_pcc_preserves_os_invariant_trace',
  ],
};

const FAIL_CLOSED_NEGATIVE_CONTROLS = [
  'NobleOsInvariantsSem.os_cap_revoke_invalidates_stale',
  'NobleOsInvariantsSem.os_linear_ring_no_double_consume',
  'NobleOsInvariantsSem.os_linear_ring_fail_no_mutation',
  'NobleOsInvariantsSem.os_cafs_tamper_fails_closed',
  'NobleOsInvariantsSem.os_cafs_corrupt_sb_fails_closed',
  'NobleOsInvariantsSem.os_sip_hotswap_escalation_rejected',
  'NobleOsInvariantsSem.os_sip_no_split_brain_trace',
  'NobleOsInvariantsSem.os_mesh_delegate_attenuated_and_bounded',
  'NobleOsInvariantsSem.os_mesh_decode_truncated_fails_closed',
];

const ALL_THEOREMS = Object.values(THEOREM_GROUPS).flat();

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 512 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900000,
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
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/gs;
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

function findMatchingBaseOleanCache(leanBinSha256) {
  const candidates = [];
  if (process.env.NOBLE_SW_OLEAN_CACHE) {
    candidates.push(process.env.NOBLE_SW_OLEAN_CACHE);
  }
  const cacheRoot = path.join(os.homedir(), '.cache', 'noble-pcc-olean');
  if (fs.existsSync(cacheRoot)) {
    for (const entry of fs.readdirSync(cacheRoot)) {
      if (entry.startsWith('storeworld_v2_') && entry.endsWith(leanBinSha256.slice(0, 12))) {
        candidates.push(path.join(cacheRoot, entry));
      }
    }
  }
  for (const dir of candidates) {
    if (!fs.existsSync(dir)) continue;
    const manifestPath = path.join(dir, 'base-oleans-manifest.json');
    if (fs.existsSync(manifestPath)) {
      try {
        const man = JSON.parse(fs.readFileSync(manifestPath, 'utf8'));
        if (man.lean_binary_sha256 && man.lean_binary_sha256 !== leanBinSha256) {
          continue;
        }
      } catch {
        continue;
      }
    }
    const allPresent = BASE_MODULES.every((mod) =>
      fs.existsSync(path.join(dir, `${mod}.olean`))
    );
    if (!allPresent) continue;
    return dir;
  }
  return null;
}

function stageBaseOleans(leanEnv, leanBinSha256) {
  fs.mkdirSync(OLEAN_DIR, { recursive: true });
  const cacheDir = findMatchingBaseOleanCache(leanBinSha256);
  if (cacheDir) {
    let copied = 0;
    for (const mod of BASE_MODULES) {
      const src = path.join(cacheDir, `${mod}.olean`);
      const dst = path.join(OLEAN_DIR, `${mod}.olean`);
      fs.copyFileSync(src, dst);
      copied += 1;
    }
    return { reusedCache: true, modulesStaged: copied, buildMs: 0 };
  }

  let totalMs = 0;
  for (const mod of BASE_MODULES) {
    const src = path.join(PROOFS_DIR, `${mod}.lean`);
    const dst = path.join(OLEAN_DIR, `${mod}.olean`);
    const res = runCmd(LEAN_BIN, ['-o', dst, src], { env: leanEnv, timeoutMs: 900000 });
    assert.equal(
      res.status,
      0,
      `Failed compiling base dependency ${mod}.lean:\n${res.stderr}\n${res.stdout}`
    );
    totalMs += res.elapsedMs;
  }
  return { reusedCache: false, modulesStaged: BASE_MODULES.length, buildMs: totalMs };
}

function main() {
  console.log('=== Track 2: Pure Noble OS End-to-End Lean 4.35 Security Invariants ===');

  assert.ok(fs.existsSync(PROOF_PATH), `Missing proof file: ${PROOF_PATH}`);
  const sourceText = fs.readFileSync(PROOF_PATH, 'utf8');
  const sourceLines = sourceText.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);

  // Strip block and line comments and assert 0 forbidden tokens
  const stripped = sourceText
    .replace(/\/-[\s\S]*?-\//g, '')
    .replace(/--.*$/gm, '');
  const forbiddenMatches = stripped.match(/\b(sorry|admit|axiom|bv_decide)\b/g) || [];
  assert.equal(
    forbiddenMatches.length,
    0,
    `Forbidden tokens found in ${PROOF_PATH}: ${forbiddenMatches.join(', ')}`
  );

  // Toolchain identity
  const verRes = runCmd(LEAN_BIN, ['--version']);
  assert.equal(verRes.status, 0, `lean --version failed: ${verRes.stderr}`);
  const leanVersion = verRes.stdout.trim();
  const leanBinSha256 = sha256File(LEAN_BIN);
  const leanexportSha256 = sha256File(LEANEXPORT_BIN);
  const nanodaSha256 = sha256File(NANODA_BIN);
  const leancheckerSha256 = sha256File(LEANCHECKER_BIN);
  console.log(`Toolchain: ${leanVersion}`);

  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: OLEAN_DIR,
  };

  try {
    fs.rmSync(OLEAN_DIR, { recursive: true, force: true });
    fs.rmSync(EXPORT_DIR, { recursive: true, force: true });
    fs.mkdirSync(OLEAN_DIR, { recursive: true });
    fs.mkdirSync(EXPORT_DIR, { recursive: true });

    // 1. Stage X86_64StoreWorldSem dependency closure
    console.log('\n[1/5] Staging X86_64StoreWorldSem dependency .olean closure ...');
    const stageInfo = stageBaseOleans(leanEnv, leanBinSha256);
    console.log(
      `  PASS: ${stageInfo.modulesStaged} base modules staged (reused_cache=${stageInfo.reusedCache}, build_ms=${stageInfo.buildMs.toFixed(1)})`
    );

    // 2. Compile NobleOsInvariantsSem.lean fresh -> /tmp/noble-os-inv-oleans/NobleOsInvariantsSem.olean
    console.log('\n[2/5] Compiling NobleOsInvariantsSem.lean fresh with Lean 4.35.0 ...');
    const oleanPath = path.join(OLEAN_DIR, 'NobleOsInvariantsSem.olean');
    const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
    assert.equal(
      compileRes.status,
      0,
      `Lean compilation failed:\n${compileRes.stderr}\n${compileRes.stdout}`
    );
    const compileCombined = `${compileRes.stdout}\n${compileRes.stderr}`;
    const warningCount = (compileCombined.match(/\bwarning:/g) || []).length;
    assert.equal(
      warningCount,
      0,
      `Expected 0 Lean warnings, found ${warningCount}:\n${compileCombined}`
    );
    console.log(
      `  PASS: ${compileRes.elapsedMs.toFixed(1)} ms, 0 warnings, ${sourceLines} lines, sha256=${proofSha256.slice(0, 16)}...`
    );

    // Audit #print axioms on EVERY exported theorem (emitted by NobleOsInvariantsSem.lean)
    const theoremAxioms = parseAxioms(compileRes.stdout);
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
      `  AXIOM AUDIT PASS: ${ALL_THEOREMS.length}/${ALL_THEOREMS.length} theorems strictly in ${JSON.stringify(observedAxioms)} (0 sorryAx, 0 native axioms)`
    );

    // 3. Export via leanexport
    console.log(`\n[3/5] Running leanexport on ${ALL_THEOREMS.length} exported theorems ...`);
    const exportPath = path.join(EXPORT_DIR, 'NobleOsInvariantsSem.export');
    const expRes = runCmd(LEANEXPORT_BIN, ['NobleOsInvariantsSem', '--', ...ALL_THEOREMS], {
      env: leanEnv,
      timeoutMs: 300000,
    });
    assert.equal(
      expRes.status,
      0,
      `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`
    );
    fs.writeFileSync(exportPath, expRes.stdout);
    const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
    const exportLines = expRes.stdout.split('\n').filter(Boolean).length;
    const exportSha256 = sha256File(exportPath);
    console.log(
      `  PASS: ${expRes.elapsedMs.toFixed(1)} ms, ${exportLines} lines, ${exportBytes} bytes`
    );

    // 4. Independent Rust kernel nanoda_bin (strict ulimit -s 8192 / 8 MiB stack)
    console.log('\n[4/5] Running nanoda_bin under strict ulimit -s 8192 (8 MiB stack) ...');
    const nanodaCfgPath = path.join(EXPORT_DIR, 'nanoda_8mb.json');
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
      { env: leanEnv, timeoutMs: 300000 }
    );
    assert.equal(
      nanodaRes.status,
      0,
      `nanoda_bin (8 MiB stack) FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`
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
    console.log('\n[5/5] Running leanchecker-paranoid --fresh NobleOsInvariantsSem ...');
    const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NobleOsInvariantsSem'], {
      env: leanEnv,
      timeoutMs: 900000,
    });
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`
    );
    console.log(`  PASS: ${paranoidRes.elapsedMs.toFixed(1)} ms`);

    // Assert 0 .olean files in verification/gpu-lower/proofs/
    const strayOleans = fs
      .readdirSync(PROOFS_DIR)
      .filter((f) => f.endsWith('.olean'));
    assert.equal(
      strayOleans.length,
      0,
      `Stray .olean files found in verification/gpu-lower/proofs/: ${strayOleans.join(', ')}`
    );

    const receipt = {
      schema: 'noble-os-lean-invariants-receipt/v1',
      milestone: 'NOS-TRACK-2-LEAN-OS-INVARIANTS',
      title:
        'Pure Noble OS End-to-End Lean 4.35 Security Invariants (Cap Arena, 16-Slot Linear Ring, CAFS, SIP Hot-Swap/Migration, NMSH v1 Mesh & X86_64StoreWorldSem Machine-Code Bridge)',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      status: 'PASS',
      trust_model: 'lean4.35+nanoda-8MB+leanchecker-paranoid-fresh',
      proof_module: {
        path: 'verification/gpu-lower/proofs/NobleOsInvariantsSem.lean',
        sha256: proofSha256,
        line_count: sourceLines,
        imports: ['X86_64StoreWorldSem'],
        base_closure_modules: BASE_MODULES,
        exported_theorem_count: ALL_THEOREMS.length,
        theorem_groups: THEOREM_GROUPS,
        fail_closed_negative_controls: FAIL_CLOSED_NEGATIVE_CONTROLS,
      },
      covered_pure_noble_os_kernels: [
        'kernels/os/os_cap_arena.nssa',
        'kernels/os/os_linear_ring.nssa',
        'kernels/os/os_cafs_engine.nssa',
        'kernels/os/os_sip_exec.nssa',
        'kernels/os/os_mesh_proto.nssa',
      ],
      formal_verification: {
        lean_version: leanVersion,
        toolchain_sha256: {
          lean: leanBinSha256,
          leanexport: leanexportSha256,
          nanoda_bin: nanodaSha256,
          leanchecker_paranoid: leancheckerSha256,
        },
        base_closure_reused_cache: stageInfo.reusedCache,
        base_closure_build_ms: Number(stageInfo.buildMs.toFixed(1)),
        lean_compile_ms: Number(compileRes.elapsedMs.toFixed(1)),
        lean_warnings: warningCount,
        sorry_count: 0,
        native_axioms: 0,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        observed_axioms: observedAxioms,
        theorem_axioms: theoremAxioms,
        leanexport: {
          status: 'PASS',
          wall_ms: Number(expRes.elapsedMs.toFixed(1)),
          export_lines: exportLines,
          export_bytes: exportBytes,
          export_sha256: exportSha256,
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

    const receiptJson = JSON.stringify(receipt, null, 2) + '\n';
    for (const forbidden of ['/home/', '/Users/', '/tmp/', '/nix/store/']) {
      assert.ok(
        !receiptJson.includes(forbidden),
        `Host-local path '${forbidden}' leaked into receipt JSON!`
      );
    }

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson);
    console.log(`\nReceipt written to: verification/gpu-lower/receipts/nos-lean-os-invariants-receipt.json`);
    console.log('=== ALL CHECKS PASSED (0 errors, 0 warnings, 0 sorry, 0 stray .oleans) ===');
  } finally {
    fs.rmSync(OLEAN_DIR, { recursive: true, force: true });
    fs.rmSync(EXPORT_DIR, { recursive: true, force: true });
  }
}

main();
