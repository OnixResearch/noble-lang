#!/usr/bin/env bun
/**
 * Round 3 Track 1: Incremental Hash-Pinned Certified Base PCC Cache
 * (`noble-pcc certify-sw-base` + `verify-store-world-pcc --certified-base-cache <DIR>`)
 *
 * 3-Stage End-to-End Verification & Benchmark Harness:
 *   - Stage 1: Run `noble-pcc certify-sw-base --cache-dir /tmp/noble-r3-pcc-cache` ONCE
 *              (freshly compiles the 10-module `X86_64StoreWorldSem` closure into private sandbox,
 *              certifies with BOTH `leanchecker-paranoid --fresh X86_64StoreWorldSem` AND
 *              `nanoda_bin` strict 8 MiB stack, and writes hash-pinned `sw-base-cert.json`).
 *   - Stage 2: Compile & verify 3 real Pure Noble OS kernels (`os_cap_arena.nssa`,
 *              `os_mesh_proto.nssa`, `os_blake3_auth.nssa`) using
 *              `--certified-base-cache /tmp/noble-r3-pcc-cache --independent-kernel`.
 *              Asserts each kernel verifies in `< 30 s` (`> 10x` speedup over full paranoid),
 *              `0 sorryAx`, strict 8 MiB `nanoda_bin`, `trust_model ==
 *              "lean4.35+nanoda-8MB+pinned-paranoid-base"`, and exact `base_cert_blake3` binding.
 *   - Stage 3: 3 Fail-Closed Negative Controls:
 *              1. 1-bit flip in `X86_64StoreWorldSem.olean` -> `E_PCC_BASE_CACHE_OLEAN_MISMATCH`
 *              2. 1-bit flip in `sw-base-cert.json`         -> `E_PCC_BASE_CACHE_TAMPERED`
 *              3. 1-bit flip in kernel ELF `.text`          -> `E_PCC_SW_BYTES_MISMATCH`
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r3-fast-pcc-receipt.json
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

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r3-fast-pcc-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const EXPECTED_TRUST_MODEL = 'lean4.35+nanoda-8MB+pinned-paranoid-base';
const MAX_PER_KERNEL_WALL_MS = 30_000;
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const KERNELS = [
  {
    name: 'os_cap_arena',
    rel_ssa: 'kernels/os/os_cap_arena.nssa',
    fn_name: 'os_cap_arena_exec',
  },
  {
    name: 'os_mesh_proto',
    rel_ssa: 'kernels/os/os_mesh_proto.nssa',
    fn_name: 'os_mesh_proto_exec',
  },
  {
    name: 'os_blake3_auth',
    rel_ssa: 'kernels/os/os_blake3_auth.nssa',
    fn_name: 'os_blake3_auth_exec',
  },
];

function resolveBin(name) {
  const envKey = `${name.toUpperCase().replace(/-/g, '_')}_BIN`;
  const candidates = [
    process.env[envKey],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', name) : null,
    path.join(REPO_ROOT, 'target', 'release', name),
    path.join(os.homedir(), '.cargo-target', 'release', name),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary \`${name}\` (checked ${candidates.join(', ')})`);
}

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
}

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900_000,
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

function parseJsonStrict(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`${label} did not emit valid JSON: ${err.message}\nRAW:\n${raw}`);
  }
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

function getGitCommit() {
  const res = spawnSync('git', ['rev-parse', '--short=12', 'HEAD'], {
    cwd: REPO_ROOT,
    encoding: 'utf8',
  });
  return res.status === 0 ? res.stdout.trim() : 'unknown';
}

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(PERMITTED_AXIOMS.has(ax), `${label}: forbidden axiom ${ax}`);
  }
}

function listProofDirOleans() {
  return fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
}

function copyDirRecursive(src, dst) {
  fs.mkdirSync(dst, { recursive: true });
  for (const entry of fs.readdirSync(src, { withFileTypes: true })) {
    const s = path.join(src, entry.name);
    const d = path.join(dst, entry.name);
    if (entry.isDirectory()) {
      copyDirRecursive(s, d);
    } else {
      fs.copyFileSync(s, d);
    }
  }
}

async function main() {
  const totalT0 = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const noblePccSha256 = sha256File(noblePccBin);
  const nobleLowerSha256 = sha256File(nobleLowerBin);

  const cacheDir = '/tmp/noble-r3-pcc-cache';
  const workDir = `/tmp/noble-r3-pcc-work-${process.pid}`;
  fs.rmSync(cacheDir, { recursive: true, force: true });
  fs.rmSync(workDir, { recursive: true, force: true });
  fs.mkdirSync(workDir, { recursive: true });

  try {
    // ========================================================================
    // Stage 1: One-Time Certified Base Closure (`noble-pcc certify-sw-base`)
    // ========================================================================
    console.log('\n=== [Stage 1] `noble-pcc certify-sw-base` (one-time paranoid + nanoda 8 MiB base cert) ===');
    const certRes = runCmd(noblePccBin, [
      'certify-sw-base',
      '--cache-dir',
      cacheDir,
      '--proof-dir',
      PROOFS_DIR,
    ]);
    assert.equal(
      certRes.status,
      0,
      `certify-sw-base failed (rc=${certRes.status}):\n${certRes.stderr}\n${certRes.stdout}`,
    );
    const baseCert = parseJsonStrict(certRes.stdout, 'certify-sw-base');
    assert.equal(baseCert.schema, 'noble-sw-base-cert/v1');
    assert.equal(baseCert.paranoid_verified, true);
    assert.equal(baseCert.nanoda_8mb_verified, true);
    assert.equal(baseCert.nanoda_stack_size_bytes, 8_388_608);
    assert.ok(baseCert.nanoda_decl_count > 0, 'nanoda_decl_count must be > 0');
    assert.equal(Object.keys(baseCert.olean_blake3).length, 10, 'must pin all 10 StoreWorld modules');
    assert.match(baseCert.cert_blake3, /^[0-9a-f]{64}$/);
    assertPureAxioms(baseCert.axioms, 'certify-sw-base');
    assert.equal(
      listProofDirOleans().length,
      0,
      'certify-sw-base MUST leave 0 .olean files in verification/gpu-lower/proofs/',
    );
    console.log(
      `  PASS certify-sw-base: total_wall=${certRes.wall_ms} ms, paranoid=${baseCert.paranoid_elapsed_ms} ms, nanoda=${baseCert.nanoda_elapsed_ms} ms (${baseCert.nanoda_decl_count} decls), cert_blake3=${baseCert.cert_blake3.slice(0, 16)}...`,
    );

    const cacheOleanDir = path.join(cacheDir, 'oleans');
    const preOleanHashes = Object.fromEntries(
      fs
        .readdirSync(cacheOleanDir)
        .filter((f) => f.endsWith('.olean'))
        .sort()
        .map((f) => [f, sha256File(path.join(cacheOleanDir, f))]),
    );

    // ========================================================================
    // Stage 2: Fast Incremental PCC Verification on 3 Pure Noble OS Kernels
    // ========================================================================
    console.log('\n=== [Stage 2] Verify 3 Pure Noble OS Kernels via `--certified-base-cache --independent-kernel` ===');
    const kernelReports = [];
    const compiledArtifacts = [];

    for (const k of KERNELS) {
      const ssaPath = path.join(REPO_ROOT, k.rel_ssa);
      const elfPath = path.join(workDir, `${k.name}.so`);
      const witnessPath = path.join(workDir, `${k.name}.witness.json`);
      const binPath = path.join(workDir, `${k.name}.bin`);

      const compRes = runCmd(nobleLowerBin, [
        'compile-store-world',
        '--ssa',
        ssaPath,
        '--out-elf',
        elfPath,
        '--out-witness',
        witnessPath,
        '--out-bin',
        binPath,
      ]);
      assert.equal(
        compRes.status,
        0,
        `compile-store-world failed for ${k.name} (rc=${compRes.status}):\n${compRes.stderr}\n${compRes.stdout}`,
      );
      const compJson = parseJsonStrict(compRes.stdout, `compile-store-world ${k.name}`);
      assert.equal(compJson.status, 'ok');
      const art = compJson.artifact;
      assert.equal(art.fn_name, k.fn_name);
      compiledArtifacts.push({ k, ssaPath, elfPath, witnessPath, binPath, art });

      const pccRes = runCmd(noblePccBin, [
        'verify-store-world-pcc',
        '--ssa',
        ssaPath,
        '--elf',
        elfPath,
        '--witness',
        witnessPath,
        '--proof-dir',
        PROOFS_DIR,
        '--certified-base-cache',
        cacheDir,
        '--independent-kernel',
      ]);
      assert.equal(
        pccRes.status,
        0,
        `verify-store-world-pcc failed for ${k.name} (rc=${pccRes.status}):\n${pccRes.stderr}\n${pccRes.stdout}`,
      );
      const pccJson = parseJsonStrict(pccRes.stdout, `verify-store-world-pcc ${k.name}`);
      assert.equal(pccJson.status, 'verified');
      assert.equal(pccJson.verified, true);
      assert.equal(pccJson.trust_model, EXPECTED_TRUST_MODEL);
      assert.equal(pccJson.base_cert_blake3, baseCert.cert_blake3);
      assert.equal(pccJson.semantics_blake3, baseCert.semantics_blake3);
      assert.equal(pccJson.fn_name, k.fn_name);
      assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
      assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
      assert.equal(pccJson.linked_text_len, art.linked_text_len);
      assertPureAxioms(pccJson.axioms, `${k.name}.axioms`);
      assert.equal(pccJson.inclusive_resource_verified, true);
      assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
      assert.ok(pccJson.independent_kernel_recheck, `${k.name}: missing independent_kernel_recheck`);
      assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
      assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8_388_608);
      assert.ok(pccJson.independent_kernel_recheck.nanoda_declarations_checked > 0);
      assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, false);
      assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_ms, 0);
      assertPureAxioms(
        pccJson.independent_kernel_recheck.axioms,
        `${k.name}.independent_kernel_recheck.axioms`,
      );

      assert.ok(
        pccRes.wall_ms < MAX_PER_KERNEL_WALL_MS,
        `${k.name} took ${pccRes.wall_ms} ms, exceeding < ${MAX_PER_KERNEL_WALL_MS} ms gate!`,
      );

      const estimatedFullParanoidMs = Number(
        (pccRes.wall_ms + baseCert.paranoid_elapsed_ms).toFixed(3),
      );
      const speedupVsFullParanoid = Number((estimatedFullParanoidMs / pccRes.wall_ms).toFixed(2));
      assert.ok(
        speedupVsFullParanoid > 10.0,
        `${k.name} speedup ${speedupVsFullParanoid}x MUST be > 10x over full paranoid!`,
      );

      console.log(
        `  PASS ${k.name} (${art.linked_text_len} B .text): wall=${pccRes.wall_ms} ms (lean=${pccJson.lean_ms} ms, leanexport=${pccJson.independent_kernel_recheck.leanexport_ms} ms, nanoda_8mb=${pccJson.independent_kernel_recheck.nanoda_ms} ms / ${pccJson.independent_kernel_recheck.nanoda_declarations_checked} decls) -> ${speedupVsFullParanoid}x vs full paranoid`,
      );

      kernelReports.push({
        kernel: k.name,
        ssa_path: k.rel_ssa,
        fn_name: k.fn_name,
        linked_text_len: art.linked_text_len,
        ssa_blake3: pccJson.ssa_blake3,
        raw_linked_text_blake3: pccJson.raw_linked_text_blake3,
        stmt_blake3: pccJson.stmt_blake3,
        trust_model: pccJson.trust_model,
        base_cert_blake3: pccJson.base_cert_blake3,
        axioms: pccJson.axioms,
        wall_ms: pccRes.wall_ms,
        lean_ms: pccJson.lean_ms,
        leanexport_ms: pccJson.independent_kernel_recheck.leanexport_ms,
        nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
        nanoda_declarations_checked: pccJson.independent_kernel_recheck.nanoda_declarations_checked,
        nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        leanchecker_paranoid_skipped_via_base_cert: true,
        estimated_full_paranoid_ms: estimatedFullParanoidMs,
        speedup_vs_full_paranoid_x: speedupVsFullParanoid,
      });
    }

    // Confirm `<cache_dir>/oleans/` was NEVER mutated by Stage 2 runs.
    const postOleanHashes = Object.fromEntries(
      fs
        .readdirSync(cacheOleanDir)
        .filter((f) => f.endsWith('.olean'))
        .sort()
        .map((f) => [f, sha256File(path.join(cacheOleanDir, f))]),
    );
    assert.deepEqual(
      postOleanHashes,
      preOleanHashes,
      'verify-store-world-pcc MUST NEVER mutate certified base cache oleans!',
    );

    // ========================================================================
    // Stage 3: 3 Fail-Closed Negative Controls
    // ========================================================================
    console.log('\n=== [Stage 3] 3 Fail-Closed Negative Controls ===');
    const target = compiledArtifacts[0];

    // Neg 1: 1-bit flip in `X86_64StoreWorldSem.olean` inside cache -> E_PCC_BASE_CACHE_OLEAN_MISMATCH
    const badOleanCache = path.join(workDir, 'cache-bad-olean');
    copyDirRecursive(cacheDir, badOleanCache);
    const badSwOlean = path.join(badOleanCache, 'oleans', 'X86_64StoreWorldSem.olean');
    const oleanBuf = fs.readFileSync(badSwOlean);
    oleanBuf[Math.floor(oleanBuf.length / 2)] ^= 0x01;
    fs.writeFileSync(badSwOlean, oleanBuf);
    const neg1Res = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      target.ssaPath,
      '--elf',
      target.elfPath,
      '--witness',
      target.witnessPath,
      '--proof-dir',
      PROOFS_DIR,
      '--certified-base-cache',
      badOleanCache,
      '--independent-kernel',
    ]);
    assert.notEqual(neg1Res.status, 0, 'Neg 1 (1-bit .olean flip) MUST fail closed');
    const neg1Json = parseJsonStrict(neg1Res.stdout, 'Neg 1');
    assert.equal(neg1Json.verified, false);
    assert.equal(neg1Json.error_code, 'E_PCC_BASE_CACHE_OLEAN_MISMATCH');
    console.log(`  PASS Neg 1 (1-bit .olean flip): rejected ${neg1Json.error_code} in ${neg1Res.wall_ms} ms`);

    // Neg 2: 1-bit flip in `sw-base-cert.json` -> E_PCC_BASE_CACHE_TAMPERED
    const badCertCache = path.join(workDir, 'cache-bad-cert');
    copyDirRecursive(cacheDir, badCertCache);
    const badCertPath = path.join(badCertCache, 'sw-base-cert.json');
    const certBuf = fs.readFileSync(badCertPath);
    const flipIdx = certBuf.indexOf(Buffer.from('paranoid_elapsed_ms')) + 24;
    assert.ok(flipIdx > 24 && flipIdx < certBuf.length, 'failed locating byte in sw-base-cert.json');
    certBuf[flipIdx] ^= 0x01;
    fs.writeFileSync(badCertPath, certBuf);
    const neg2Res = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      target.ssaPath,
      '--elf',
      target.elfPath,
      '--witness',
      target.witnessPath,
      '--proof-dir',
      PROOFS_DIR,
      '--certified-base-cache',
      badCertCache,
      '--independent-kernel',
    ]);
    assert.notEqual(neg2Res.status, 0, 'Neg 2 (1-bit sw-base-cert.json flip) MUST fail closed');
    const neg2Json = parseJsonStrict(neg2Res.stdout, 'Neg 2');
    assert.equal(neg2Json.verified, false);
    assert.equal(neg2Json.error_code, 'E_PCC_BASE_CACHE_TAMPERED');
    console.log(`  PASS Neg 2 (1-bit sw-base-cert.json flip): rejected ${neg2Json.error_code} in ${neg2Res.wall_ms} ms`);

    // Neg 3: 1-bit flip in kernel ELF `.text` -> E_PCC_SW_BYTES_MISMATCH
    const origElf = fs.readFileSync(target.elfPath);
    const rawBin = fs.readFileSync(target.binPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, 'failed locating kernel .text bytes in ELF');
    const tamperedElf = Buffer.from(origElf);
    tamperedElf[textPos + Math.floor(rawBin.length / 2)] ^= 0x01;
    const tamperedElfPath = path.join(workDir, `${target.k.name}.tampered.so`);
    fs.writeFileSync(tamperedElfPath, tamperedElf);
    const neg3Res = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      target.ssaPath,
      '--elf',
      tamperedElfPath,
      '--witness',
      target.witnessPath,
      '--proof-dir',
      PROOFS_DIR,
      '--certified-base-cache',
      cacheDir,
      '--independent-kernel',
    ]);
    assert.notEqual(neg3Res.status, 0, 'Neg 3 (1-bit ELF .text flip) MUST fail closed');
    const neg3Json = parseJsonStrict(neg3Res.stdout, 'Neg 3');
    assert.equal(neg3Json.verified, false);
    assert.equal(neg3Json.error_code, 'E_PCC_SW_BYTES_MISMATCH');
    console.log(`  PASS Neg 3 (1-bit ELF .text flip): rejected ${neg3Json.error_code} in ${neg3Res.wall_ms} ms`);

    assert.equal(
      listProofDirOleans().length,
      0,
      'verification/gpu-lower/proofs/ MUST contain 0 .olean files after full run',
    );

    const avgKernelWallMs = Number(
      (kernelReports.reduce((a, r) => a + r.wall_ms, 0) / kernelReports.length).toFixed(3),
    );
    const maxKernelWallMs = Math.max(...kernelReports.map((r) => r.wall_ms));
    const avgFullParanoidMs = Number(
      (
        kernelReports.reduce((a, r) => a + r.estimated_full_paranoid_ms, 0) / kernelReports.length
      ).toFixed(3),
    );
    const avgSpeedupX = Number((avgFullParanoidMs / avgKernelWallMs).toFixed(2));
    const totalWallMs = Number((performance.now() - totalT0).toFixed(3));

    const receipt = {
      schema: 'noble-r3-fast-pcc-receipt/v1',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      git_commit: getGitCommit(),
      cpu_model: getCpuModel(),
      noble_pcc_sha256: noblePccSha256,
      noble_lower_sha256: nobleLowerSha256,
      total_wall_ms: totalWallMs,
      stage1_certify_sw_base: {
        schema: baseCert.schema,
        semantics_blake3: baseCert.semantics_blake3,
        cert_blake3: baseCert.cert_blake3,
        module_count: Object.keys(baseCert.olean_blake3).length,
        olean_blake3: baseCert.olean_blake3,
        lean_sha256: baseCert.lean_sha256,
        libleanshared_sha256: baseCert.libleanshared_sha256,
        leanexport_sha256: baseCert.leanexport_sha256,
        nanoda_sha256: baseCert.nanoda_sha256,
        leanchecker_paranoid_sha256: baseCert.leanchecker_paranoid_sha256,
        paranoid_verified: baseCert.paranoid_verified,
        nanoda_8mb_verified: baseCert.nanoda_8mb_verified,
        nanoda_stack_size_bytes: baseCert.nanoda_stack_size_bytes,
        nanoda_decl_count: baseCert.nanoda_decl_count,
        paranoid_elapsed_ms: baseCert.paranoid_elapsed_ms,
        nanoda_elapsed_ms: baseCert.nanoda_elapsed_ms,
        leanexport_elapsed_ms: baseCert.leanexport_elapsed_ms,
        export_blake3: baseCert.export_blake3,
        axioms: baseCert.axioms,
        total_certify_wall_ms: certRes.wall_ms,
      },
      stage2_incremental_kernel_verification: {
        trust_model: EXPECTED_TRUST_MODEL,
        cache_immutability_verified: true,
        max_per_kernel_gate_ms: MAX_PER_KERNEL_WALL_MS,
        avg_kernel_wall_ms: avgKernelWallMs,
        max_kernel_wall_ms: maxKernelWallMs,
        avg_estimated_full_paranoid_ms: avgFullParanoidMs,
        avg_speedup_vs_full_paranoid_x: avgSpeedupX,
        reference_nos5_full_paranoid_ms: {
          leanchecker_paranoid_ms: 226364,
          cold_proof_wall_ms: 499184.993,
        },
        kernels: kernelReports,
      },
      stage3_negative_controls: {
        all_passed: true,
        controls: [
          {
            name: 'flip_1bit_x86_64_store_world_sem_olean',
            expected_error_code: 'E_PCC_BASE_CACHE_OLEAN_MISMATCH',
            actual_error_code: neg1Json.error_code,
            rejected: true,
            wall_ms: neg1Res.wall_ms,
          },
          {
            name: 'flip_1bit_sw_base_cert_json',
            expected_error_code: 'E_PCC_BASE_CACHE_TAMPERED',
            actual_error_code: neg2Json.error_code,
            rejected: true,
            wall_ms: neg2Res.wall_ms,
          },
          {
            name: 'flip_1bit_kernel_elf_text',
            expected_error_code: 'E_PCC_SW_BYTES_MISMATCH',
            actual_error_code: neg3Json.error_code,
            rejected: true,
            wall_ms: neg3Res.wall_ms,
          },
        ],
      },
      proofs_dir_olean_count: 0,
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
      assert.ok(
        !receiptStr.includes(forbidden),
        `receipt MUST NOT contain host-local path prefix \`${forbidden}\`!`,
      );
    }

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptStr);
      console.log(`\nWrote clean receipt: verification/gpu-lower/receipts/r3-fast-pcc-receipt.json`);
    }
    console.log(
      `\nALL STAGES PASSED! avg=${avgKernelWallMs} ms (max=${maxKernelWallMs} ms) vs ~${avgFullParanoidMs} ms full paranoid = ${avgSpeedupX}x speedup!`,
    );
  } finally {
    fs.rmSync(cacheDir, { recursive: true, force: true });
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('FATAL:', err);
  process.exit(1);
});
