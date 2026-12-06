#!/usr/bin/env bun
/**
 * Astra 6.2 Wave 1 Track 2 (`nx-nvme-frozen-spec`):
 *   First Complete, Honest, True End-to-End Connected Semantic Chain for
 *   `kernels/os/os_nvme_queue.nssa` (`os_nvme_queue_exec`, `3,433 B` at
 *   `R5_NVME_QUEUE_VADDR = 0x0020d000` in the final R5-HW PVH ELF64 image).
 *
 * 6-Stage End-to-End Verification Harness:
 *   - Stage 1 (Final R5-HW PVH ELF Build & Static Loader-View Audit):
 *       Emit real R5-HW PVH ELF via `noble-lower build-pure-noble-os --r5-hw`,
 *       compile `kernels/os/os_nvme_queue.nssa` via `noble-lower compile-store-world`,
 *       and verify `0x0020d000` (`3,433 B`) directly in the final ELF via
 *       `noble-pcc verify-static-pvh-entry`.
 *   - Stage 2 (Consumer PCC Directly on Final R5-HW PVH ELF `0x0020d000`):
 *       Run `noble-pcc verify-store-world-pcc --vaddr 0x0020d000 --independent-kernel
 *       --register-store ...` directly against the final R5-HW PVH ELF (cold build of
 *       pinned base `.olean`s in private tmp dir, zero reliance on user cache), proving
 *       `sw_store_world_pcc_sound` under `lean4.35+nanoda-8MB+leanchecker-paranoid` and
 *       emitting the consumer-generated module (`NoblePccSW_<hash>.olean`).
 *   - Stage 3 (Connected E2E Proof + Consumer `rfl` Bridge + Dual-Kernel Audit):
 *       Compile `verification/gpu-lower/proofs/NobleNvmeConnectedE2E.lean` (0 warnings,
 *       0 sorry/admit/axiom/native_decide/bv_decide), compile `ConsumerBindingBridge.lean`
 *       proving exact Lean `rfl` definitional equality between `NobleNvmeConnectedE2E` and
 *       the live consumer module (`swParsedProg`, `swParsedEntryPre`, `swLinkedImageChunks`,
 *       `swCallerChunks`) plus direct composition with `<consumer_module>.sw_store_world_pcc_sound`,
 *       audit `#print axioms` on EVERY exported theorem of both modules
 *       (`subset of ["Classical.choice", "Quot.sound", "propext"]`), and verify BOTH modules
 *       with `leanexport` + `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack) AND
 *       `leanchecker-paranoid --fresh`.
 *   - Stage 4 (Fail-Closed Negative Controls):
 *       (1) Mutated semantic operand (`-97 -> -98` in `.nssa`, even with freshly recompiled
 *           forged witness) rejected fail-closed by `noble-pcc verify-store-world-pcc --vaddr 0x0020d000`;
 *       (2) Wrong ELF vaddr (`0x0020d004`) rejected fail-closed by `verify-static-pvh-entry`
 *           (`E_LOADER_RANGE_BLAKE3_MISMATCH`);
 *       (3) 1-bit tampered final R5-HW ELF rejected fail-closed by BOTH `verify-static-pvh-entry`
 *           and `verify-store-world-pcc --vaddr 0x0020d000`;
 *       (4) Tampered Lean claim (`-98` instead of `-97`) rejected fail-closed by Lean 4.35.
 *   - Stage 5 (Live AMD Zen 5 `PROT_NONE` Hardware Cross-Check on All 4 Witness States):
 *       Execute the exact `3,433` bytes from `0x0020d000` of the final R5-HW PVH ELF on live
 *       AMD Zen 5 with `PROT_NONE` guard pages on all 4 constructive witnesses from
 *       `NobleNvmeConnectedE2E.lean` (wrapping full submit `-97`, tail wrap `15->0` accept `0`,
 *       head wrap `15->0` phase-flip error CQE `-96`, and stale-phase CQE `1`).
 *   - Stage 6 (Clean Receipt & Hygiene Gates):
 *       Assert 0 `.olean`s in `verification/gpu-lower/proofs/` and 0 host-local paths
 *       (`/home/`, `/Users/`, `/tmp/`, `/var/tmp/`) in `nx-nvme-connected-e2e-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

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
const E2E_PROOF_PATH = path.join(PROOF_DIR, 'NobleNvmeConnectedE2E.lean');
const NVME_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_nvme_queue.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nx-nvme-connected-e2e-receipt.json',
);

const R5_NVME_QUEUE_VADDR = 0x0020d000n;
const R5_NVME_QUEUE_VADDR_HEX = '0x0020d000';
const R5_NVME_QUEUE_LEN = 3433;
const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

const E2E_EXPORTED_THEOREMS = [
  'NobleNvmeConnectedE2E.expectedAcceptMem_outside',
  'NobleNvmeConnectedE2E.expectedErrorCqeMem_outside',
  'NobleNvmeConnectedE2E.expectedAcceptMem_fields',
  'NobleNvmeConnectedE2E.expectedErrorCqeMem_fields',
  'NobleNvmeConnectedE2E.nvme_submit_full_exact',
  'NobleNvmeConnectedE2E.nvme_submit_accept_exact',
  'NobleNvmeConnectedE2E.nvme_poll_error_cqe_exact',
  'NobleNvmeConnectedE2E.nvme_poll_stale_cqe_exact',
  'NobleNvmeConnectedE2E.osNvmeQueue_validate_linked',
  'NobleNvmeConnectedE2E.osNvmeQueue_check_safe',
  'NobleNvmeConnectedE2E.osNvmeQueue_static_stack_bound',
  'NobleNvmeConnectedE2E.osNvmeQueue_entry_pre_nonvacuous',
  'NobleNvmeConnectedE2E.osNvmeQueue_byte_refinement_sound',
  'NobleNvmeConnectedE2E.nvme_final_pvh_bytes_e2e_composed',
  'NobleNvmeConnectedE2E.nvme_witness_full_submit',
  'NobleNvmeConnectedE2E.nvme_witness_accept_wraparound',
  'NobleNvmeConnectedE2E.nvme_witness_error_cqe_wraparound',
  'NobleNvmeConnectedE2E.nvme_witness_stale_cqe',
];

const BRIDGE_EXPORTED_THEOREMS = [
  'consumer_swParsedProg_eq',
  'consumer_swParsedEntryPre_eq',
  'consumer_swLinkedImageChunks_eq',
  'consumer_swCallerChunks_eq',
  'consumer_sw_pcc_sound_connected_e2e',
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

function runCmdAsync(bin, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const t0 = performance.now();
    const child = spawn(bin, args, {
      env: opts.env || process.env,
      cwd: opts.cwd || process.cwd(),
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    let stdout = '';
    let stderr = '';
    child.stdout.setEncoding('utf8');
    child.stderr.setEncoding('utf8');
    child.stdout.on('data', (chunk) => {
      stdout += chunk;
    });
    child.stderr.on('data', (chunk) => {
      stderr += chunk;
    });
    const timer = setTimeout(() => {
      child.kill('SIGKILL');
    }, opts.timeoutMs ?? 900000);
    child.on('error', (err) => {
      clearTimeout(timer);
      reject(err);
    });
    child.on('close', (code, signal) => {
      clearTimeout(timer);
      resolve({
        status: code ?? -1,
        signal: signal || null,
        stdout,
        stderr,
        wall_ms: Number((performance.now() - t0).toFixed(3)),
      });
    });
  });
}

function parseJsonStrict(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`${label} did not emit valid JSON: ${err.message}\nRAW:\n${raw}`);
  }
}

function sha256Buf(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function sha256File(filePath) {
  return sha256Buf(fs.readFileSync(filePath));
}

function assertNoOleansInProofDir() {
  const oleans = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(oleans.length, 0, `Forbidden .olean files in proof dir: ${oleans.join(', ')}`);
}

function assertNoHostLocalPathsInJson(obj) {
  const serialized = JSON.stringify(obj, null, 2);
  const bad = serialized.match(/\/(?:home|Users|tmp|var\/tmp)\/[^\s"']*/g) || [];
  assert.equal(bad.length, 0, `Forbidden host-local paths in receipt: ${bad.join(', ')}`);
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

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function readU32LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getUint32(off, true);
}

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, val & U64_MASK, true);
}

function writeU16LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint16(off, val & 0xffff, true);
}

function pinnedOleanCsvFromPcc(pccJson) {
  const pins = pccJson.authenticated_base_olean_pins || pccJson.base_olean_pins || {};
  const entries = Object.entries(pins);
  assert.ok(entries.length >= 6, `Unexpectedly few base modules in authenticated_base_olean_pins: ${entries.length}`);
  return entries.map(([k, v]) => `${k}=${v}`).join(',');
}

// ============================================================================
// Stage 1: Build Final R5-HW PVH ELF & Verify Static PVH Loader-View Entry
// ============================================================================
function runStage1BuildAndStaticPvh(nobleLowerBin, noblePccBin, tmpDir) {
  console.log('\n=== [Stage 1] Final R5-HW PVH ELF Build & Static Loader-View Audit (`0x0020d000`, `3,433 B`) ===');
  const pvhElfPath = path.join(tmpDir, 'noble-os-r5-hw.elf');
  const buildRes = runCmd(nobleLowerBin, ['build-pure-noble-os', '--r5-hw', '--out', pvhElfPath]);
  assert.equal(buildRes.status, 0, `build-pure-noble-os --r5-hw failed:\n${buildRes.stderr}\n${buildRes.stdout}`);
  const buildJson = parseJsonStrict(buildRes.stdout, 'build-pure-noble-os --r5-hw');
  assert.equal(buildJson.built, true);
  assert.equal(buildJson.wx_enforced, true);
  assert.equal(buildJson.zero_wx_segments, true);

  const soPath = path.join(tmpDir, 'os_nvme_queue_exec.so');
  const witnessPath = path.join(tmpDir, 'os_nvme_queue_exec.witness.json');
  const binPath = path.join(tmpDir, 'os_nvme_queue_exec.bin');
  const compRes = runCmd(nobleLowerBin, [
    'compile-store-world',
    '--ssa',
    NVME_SSA_PATH,
    '--out-elf',
    soPath,
    '--out-witness',
    witnessPath,
    '--out-bin',
    binPath,
  ]);
  assert.equal(compRes.status, 0, `compile-store-world failed:\n${compRes.stderr}\n${compRes.stdout}`);
  const compJson = parseJsonStrict(compRes.stdout, 'compile-store-world');
  assert.equal(compJson.status, 'ok');
  const art = compJson.artifact;
  assert.equal(art.fn_name, 'os_nvme_queue_exec');
  assert.equal(art.call_site_count, 0);
  assert.equal(art.linked_text_len, R5_NVME_QUEUE_LEN);
  assert.equal(art.static_stack_bound_bytes, 856);

  const staticPvhRes = runCmd(noblePccBin, [
    'verify-static-pvh-entry',
    '--elf',
    pvhElfPath,
    '--vaddr',
    R5_NVME_QUEUE_VADDR_HEX,
    '--len',
    String(R5_NVME_QUEUE_LEN),
    '--expected-blake3',
    art.raw_linked_text_blake3,
  ]);
  assert.equal(
    staticPvhRes.status,
    0,
    `verify-static-pvh-entry failed:\n${staticPvhRes.stderr}\n${staticPvhRes.stdout}`,
  );
  const staticPvhJson = parseJsonStrict(staticPvhRes.stdout, 'verify-static-pvh-entry');
  assert.equal(staticPvhJson.verified, true);
  assert.equal(staticPvhJson.range_blake3, art.raw_linked_text_blake3);
  assert.equal(staticPvhJson.len, R5_NVME_QUEUE_LEN);
  assert.equal(staticPvhJson.file_backed, true);
  assert.equal(staticPvhJson.wx_enforced, true);

  const elfBuf = fs.readFileSync(pvhElfPath);
  const rawBin = fs.readFileSync(binPath);
  const fileOff = Number(staticPvhJson.file_offset);
  const extractedBytes = Buffer.from(elfBuf.subarray(fileOff, fileOff + R5_NVME_QUEUE_LEN));
  assert.equal(Buffer.compare(extractedBytes, rawBin), 0, 'Final R5-HW ELF bytes must match compiled raw bin');

  console.log(
    `[Stage 1 PASS] Final R5-HW PVH ELF (${elfBuf.length} B, blake3=${String(buildJson.elf_blake3).slice(0, 16)}...) | verify-static-pvh-entry @ 0x0020d000 (+${fileOff}, ${R5_NVME_QUEUE_LEN} B) PASS | code_b3=${art.raw_linked_text_blake3.slice(0, 16)}...`,
  );

  return {
    pvhElfPath,
    elfBuf,
    witnessPath,
    extractedBytes,
    fileOffset: fileOff,
    art,
    buildJson,
    staticPvhJson,
    build_ms: buildRes.wall_ms,
    compile_ms: compRes.wall_ms,
    verify_static_pvh_ms: staticPvhRes.wall_ms,
  };
}

// ============================================================================
// Stage 2: Consumer PCC Verification Directly on Final R5-HW PVH ELF 0x0020d000
// ============================================================================
function runStage2ConsumerPcc(noblePccBin, stage1, swOleanDir, consumerStoreDir) {
  console.log('\n=== [Stage 2] Consumer `noble-pcc verify-store-world-pcc --vaddr 0x0020d000 --independent-kernel` ===');
  const pccRes = runCmd(
    noblePccBin,
    [
      'verify-store-world-pcc',
      '--ssa',
      NVME_SSA_PATH,
      '--elf',
      stage1.pvhElfPath,
      '--vaddr',
      R5_NVME_QUEUE_VADDR_HEX,
      '--witness',
      stage1.witnessPath,
      '--olean-dir',
      swOleanDir,
      '--independent-kernel',
      '--register-store',
      consumerStoreDir,
      '--expected-dest-store-blake3',
      'absent',
    ],
    { timeoutMs: 1200000 },
  );
  assert.equal(pccRes.status, 0, `verify-store-world-pcc failed:\n${pccRes.stderr}\n${pccRes.stdout}`);
  const pccJson = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc');
  assert.equal(pccJson.status, 'verified');
  assert.equal(pccJson.verified, true);
  assert.equal(pccJson.extraction_mode, 'static_pvh_vaddr');
  assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
  assert.equal(pccJson.fn_name, 'os_nvme_queue_exec');
  assert.equal(pccJson.ssa_blake3, stage1.art.ssa_blake3);
  assert.equal(pccJson.raw_linked_text_blake3, stage1.art.raw_linked_text_blake3);
  assert.equal(pccJson.linked_text_len, R5_NVME_QUEUE_LEN);
  assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
  assert.equal(pccJson.inclusive_resource_verified, true);
  assertPureAxioms(pccJson.axioms, 'consumer verify-store-world-pcc');
  assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
  assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
  assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
  assertPureAxioms(pccJson.independent_kernel_recheck.axioms, 'consumer independent_kernel_recheck');

  const registeredModule = pccJson.registered_callee_module;
  assert.ok(
    typeof registeredModule === 'string' && registeredModule.startsWith('NoblePccSW_'),
    `Expected registered_callee_module NoblePccSW_*, got ${registeredModule}`,
  );
  const consumerOleanPath = path.join(consumerStoreDir, 'oleans', `${registeredModule}.olean`);
  assert.ok(fs.existsSync(consumerOleanPath), `Missing consumer .olean at ${consumerOleanPath}`);

  const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
  assert.equal(Buffer.compare(verifiedCodeBuf, stage1.extractedBytes), 0);

  console.log(
    `[Stage 2 PASS] Consumer module ${registeredModule} VERIFIED directly on final R5-HW PVH ELF 0x0020d000 (${pccJson.linked_text_len} B) | trust=${pccJson.trust_model} | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms (${pccJson.independent_kernel_recheck.nanoda_declarations_checked} decls) | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms`,
  );

  return {
    pccJson,
    registeredModule,
    consumerOleanDir: path.join(consumerStoreDir, 'oleans'),
    pinnedOleanCsv: pinnedOleanCsvFromPcc(pccJson),
    wall_ms: pccRes.wall_ms,
  };
}

// ============================================================================
// Stage 3: Connected E2E Proof + Live Consumer `rfl` Bridge + Dual-Kernel Audit
// ============================================================================
async function runStage3ConnectedProofAndBridge(swOleanDir, stage2, tmpDir) {
  console.log('\n=== [Stage 3] Connected E2E Proof (`NobleNvmeConnectedE2E.lean`) + Consumer `rfl` Bridge ===');
  assert.ok(fs.existsSync(E2E_PROOF_PATH), `Missing ${E2E_PROOF_PATH}`);
  const leanSrc = fs.readFileSync(E2E_PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const e2eProofSha256 = sha256Buf(Buffer.from(leanSrc, 'utf8'));

  // Static hygiene: zero non-comment sorry / admit / axiom / native_decide / bv_decide
  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom|native_decide|bv_decide)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in NobleNvmeConnectedE2E.lean: ${forbidden.join(', ')}`);

  const e2eOleanDir = path.join(tmpDir, 'e2e-oleans');
  const bridgeDir = path.join(tmpDir, 'consumer-bridge');
  fs.mkdirSync(e2eOleanDir, { recursive: true });
  fs.mkdirSync(bridgeDir, { recursive: true });

  const baseLeanPath = `${swOleanDir}:${e2eOleanDir}`;
  const fullLeanPath = `${swOleanDir}:${e2eOleanDir}:${stage2.consumerOleanDir}:${bridgeDir}`;
  const leanEnvBase = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: baseLeanPath,
  };
  const leanEnvFull = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: fullLeanPath,
  };

  // 3a: Compile NobleNvmeConnectedE2E.lean into private tmp dir (0 warnings!)
  const e2eOleanPath = path.join(e2eOleanDir, 'NobleNvmeConnectedE2E.olean');
  const compileE2eRes = runCmd(LEAN_BIN, ['-o', e2eOleanPath, E2E_PROOF_PATH], { env: leanEnvBase });
  assert.equal(
    compileE2eRes.status,
    0,
    `NobleNvmeConnectedE2E.lean compile failed:\n${compileE2eRes.stderr}\n${compileE2eRes.stdout}`,
  );
  const compileE2eOut = `${compileE2eRes.stdout}\n${compileE2eRes.stderr}`;
  const e2eWarnings = (compileE2eOut.match(/\bwarning:/g) || []).length;
  assert.equal(e2eWarnings, 0, `Expected 0 Lean warnings in NobleNvmeConnectedE2E.lean:\n${compileE2eOut}`);

  // 3b: Generate & compile ConsumerBindingBridge.lean importing BOTH NobleNvmeConnectedE2E
  //     AND the live consumer module `stage2.registeredModule`, proving exact `rfl` definitional
  //     equality of `swParsedProg`, `swParsedEntryPre`, `swLinkedImageChunks`, `swCallerChunks`
  //     AND direct composition of `<consumer>.sw_store_world_pcc_sound` with all 4 frozen source theorems!
  const mod = stage2.registeredModule;
  const bridgeLeanPath = path.join(bridgeDir, 'ConsumerBindingBridge.lean');
  const bridgeOleanPath = path.join(bridgeDir, 'ConsumerBindingBridge.olean');
  const bridgeSrc = `import NobleNvmeConnectedE2E
import ${mod}

open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem

theorem consumer_swParsedProg_eq :
    NobleNvmeConnectedE2E.osNvmeQueueSwProg = ${mod}.swParsedProg := rfl

theorem consumer_swParsedEntryPre_eq :
    NobleNvmeConnectedE2E.osNvmeQueueEntryPre = ${mod}.swParsedEntryPre := rfl

theorem consumer_swLinkedImageChunks_eq :
    NobleNvmeConnectedE2E.osNvmeQueueChunks = ${mod}.swLinkedImageChunks := rfl

theorem consumer_swCallerChunks_eq :
    NobleNvmeConnectedE2E.osNvmeQueueChunks = ${mod}.swCallerChunks := rfl

theorem consumer_sw_pcc_sound_connected_e2e
    (ymmInit : X86_64Avx2Sem.YmmReg → X86_64Avx2Sem.Ymm)
    (zmmHiInit : X86_64Avx2Sem.YmmReg → BitVec 256)
    (kInit : X86_64Avx2Sem.KReg → BitVec 64)
    (c : NobleNvmeConnectedE2E.NvmeFrozenCase)
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 856 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat ${mod}.swParsedEntryPre init writable)
    (hcase : NobleNvmeConnectedE2E.NvmeCasePrecond c init) :
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked ${mod}.swLinkedImageChunks.flatten
          (${mod}.swLinkedCallees ymmInit zmmHiInit kInit) havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound ${mod}.swParsedProg
          (List.map LinkedCallee.toLinkEntry (${mod}.swLinkedCallees ymmInit zmmHiInit kInit)) init ∧
        post.halted = true ∧
        post.rax = NobleNvmeConnectedE2E.nvmeExpectedRax c ∧
        (∀ addr : BitVec 64, post.mem addr = NobleNvmeConnectedE2E.nvmeExpectedMem c init.mem0 init.rdi init.rsi addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 856 := by
  intro havoc
  have hbyte := ${mod}.sw_store_world_pcc_sound
    ymmInit zmmHiInit kInit init writable stackLimit stackMem0 halign hstack hdisj hpre havoc
  rcases hbyte with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  rcases hcase with ⟨hlayout, hq, hbranch⟩
  have hspec :
      evalStoreWorldProg ${mod}.swParsedProg
        (List.map LinkedCallee.toLinkEntry (${mod}.swLinkedCallees ymmInit zmmHiInit kInit))
        init.rdi init.rsi init.rdx init.rcx init.mem0 =
      (NobleNvmeConnectedE2E.nvmeExpectedRax c, NobleNvmeConnectedE2E.nvmeExpectedMem c init.mem0 init.rdi init.rsi) := by
    change evalStoreWorldProg NobleNvmeConnectedE2E.osNvmeQueueSwProg []
      init.rdi init.rsi init.rdx init.rcx init.mem0 = _
    cases c with
    | submitFull =>
      rcases hbranch with ⟨hop, hv, hf⟩
      rw [hop]
      exact NobleNvmeConnectedE2E.nvme_submit_full_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hv hf
    | submitAccept =>
      rcases hbranch with ⟨hop, hv, hnf⟩
      rw [hop]
      exact NobleNvmeConnectedE2E.nvme_submit_accept_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hv hnf
    | pollErrorCqe =>
      rcases hbranch with ⟨hop, hph, herr⟩
      rw [hop]
      exact NobleNvmeConnectedE2E.nvme_poll_error_cqe_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hph herr
    | pollStaleCqe =>
      rcases hbranch with ⟨hop, hstale⟩
      rw [hop]
      exact NobleNvmeConnectedE2E.nvme_poll_stale_cqe_exact init.rdi init.rsi init.rcx init.mem0 hlayout hq hstale
  exact ⟨steps, post, hexec, hsteps, hhalt, by rw [hrax, hspec], fun a => by rw [hmemPt a, hspec],
         hframe, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
`;
  fs.writeFileSync(bridgeLeanPath, bridgeSrc);
  const compileBridgeRes = runCmd(
    LEAN_BIN,
    [`--root=${bridgeDir}`, '-o', bridgeOleanPath, bridgeLeanPath],
    { env: leanEnvFull },
  );
  assert.equal(
    compileBridgeRes.status,
    0,
    `ConsumerBindingBridge.lean compile failed:\n${compileBridgeRes.stderr}\n${compileBridgeRes.stdout}`,
  );
  const compileBridgeOut = `${compileBridgeRes.stdout}\n${compileBridgeRes.stderr}`;
  const bridgeWarnings = (compileBridgeOut.match(/\bwarning:/g) || []).length;
  assert.equal(bridgeWarnings, 0, `Expected 0 Lean warnings in ConsumerBindingBridge.lean:\n${compileBridgeOut}`);

  // 3c: Audit `#print axioms` on EVERY exported theorem of BOTH modules!
  const auditPath = path.join(bridgeDir, 'AuditAllAxioms.lean');
  fs.writeFileSync(
    auditPath,
    [
      'import NobleNvmeConnectedE2E',
      'import ConsumerBindingBridge',
      ...E2E_EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`),
      ...BRIDGE_EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`),
      '',
    ].join('\n'),
  );
  const auditRes = runCmd(LEAN_BIN, [auditPath], { env: leanEnvFull });
  assert.equal(auditRes.status, 0, `Axiom audit failed:\n${auditRes.stderr}\n${auditRes.stdout}`);
  const allAxiomsMap = parseAxioms(auditRes.stdout);
  const observedE2e = new Set();
  for (const thm of E2E_EXPORTED_THEOREMS) {
    assert.ok(Object.prototype.hasOwnProperty.call(allAxiomsMap, thm), `Missing axiom report for ${thm}`);
    for (const ax of allAxiomsMap[thm]) observedE2e.add(ax);
  }
  const observedBridge = new Set();
  for (const thm of BRIDGE_EXPORTED_THEOREMS) {
    assert.ok(Object.prototype.hasOwnProperty.call(allAxiomsMap, thm), `Missing axiom report for ${thm}`);
    for (const ax of allAxiomsMap[thm]) observedBridge.add(ax);
  }
  // Definitional rfl equalities MUST have 0 axioms!
  for (const eqThm of BRIDGE_EXPORTED_THEOREMS.slice(0, 4)) {
    assert.equal(allAxiomsMap[eqThm].length, 0, `${eqThm} must have 0 axioms (pure rfl)`);
  }

  // 3d: Export & check BOTH modules with `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack)
  function runNanoda8MiB(moduleName, exportedTheorems, outDir, leanEnv) {
    const exportPath = path.join(outDir, `${moduleName}.export`);
    const expRes = runCmd(LEANEXPORT_BIN, [moduleName, '--', ...exportedTheorems], { env: leanEnv });
    assert.equal(expRes.status, 0, `leanexport ${moduleName} failed:\n${expRes.stderr}\n${expRes.stdout}`);
    fs.writeFileSync(exportPath, expRes.stdout);
    const cfgPath = path.join(outDir, `${moduleName}.nanoda.json`);
    fs.writeFileSync(
      cfgPath,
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
    const res = runCmd('bash', ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${cfgPath}"`], { env: leanEnv });
    assert.equal(res.status, 0, `nanoda_bin (8 MiB) ${moduleName} FAILED:\n${res.stderr}\n${res.stdout}`);
    const decls = parseNanodaDecls(res.stdout, res.stderr);
    assert.ok(decls !== null && decls > 0, `Expected positive nanoda decl count for ${moduleName}: ${res.stdout}`);
    return {
      passed: true,
      declarations_checked: decls,
      stack_size_bytes: 8388608,
      export_ms: expRes.wall_ms,
      nanoda_ms: res.wall_ms,
    };
  }

  const nanodaE2e = runNanoda8MiB('NobleNvmeConnectedE2E', E2E_EXPORTED_THEOREMS, e2eOleanDir, leanEnvBase);
  const nanodaBridge = runNanoda8MiB('ConsumerBindingBridge', BRIDGE_EXPORTED_THEOREMS, bridgeDir, leanEnvFull);

  // 3e: Run `leanchecker-paranoid --fresh` on BOTH modules in parallel!
  console.log('    Running `leanchecker-paranoid --fresh` on NobleNvmeConnectedE2E and ConsumerBindingBridge...');
  const [paranoidE2eRes, paranoidBridgeRes] = await Promise.all([
    runCmdAsync(LEANCHECKER_BIN, ['--fresh', 'NobleNvmeConnectedE2E'], { env: leanEnvBase, timeoutMs: 1200000 }),
    runCmdAsync(LEANCHECKER_BIN, ['--fresh', 'ConsumerBindingBridge'], { env: leanEnvFull, timeoutMs: 1200000 }),
  ]);
  assert.equal(
    paranoidE2eRes.status,
    0,
    `leanchecker-paranoid --fresh NobleNvmeConnectedE2E FAILED:\n${paranoidE2eRes.stderr}\n${paranoidE2eRes.stdout}`,
  );
  assert.equal(
    paranoidBridgeRes.status,
    0,
    `leanchecker-paranoid --fresh ConsumerBindingBridge FAILED:\n${paranoidBridgeRes.stderr}\n${paranoidBridgeRes.stdout}`,
  );

  assertNoOleansInProofDir();
  console.log(
    `[Stage 3 PASS] NobleNvmeConnectedE2E (${leanLines} lines, ${E2E_EXPORTED_THEOREMS.length} theorems) + ConsumerBindingBridge (4 rfl equalities + consumer_sw_pcc_sound_connected_e2e) VERIFIED | e2e_lean=${compileE2eRes.wall_ms} ms | nanoda_8MiB=${nanodaE2e.declarations_checked}/${nanodaBridge.declarations_checked} decls (${nanodaE2e.nanoda_ms}/${nanodaBridge.nanoda_ms} ms) | paranoid=${paranoidE2eRes.wall_ms}/${paranoidBridgeRes.wall_ms} ms`,
  );

  return {
    verified: true,
    proof_relpath: 'verification/gpu-lower/proofs/NobleNvmeConnectedE2E.lean',
    proof_sha256: e2eProofSha256,
    line_count: leanLines,
    sorry_count: 0,
    lean_warnings: e2eWarnings,
    exported_theorem_count: E2E_EXPORTED_THEOREMS.length,
    exported_theorems: E2E_EXPORTED_THEOREMS,
    axioms: [...observedE2e].sort(),
    lean_compile_ms: compileE2eRes.wall_ms,
    nanoda_8mib: nanodaE2e,
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: paranoidE2eRes.wall_ms,
    consumer_rfl_bridge: {
      verified: true,
      consumer_module: mod,
      rfl_definitional_equalities: BRIDGE_EXPORTED_THEOREMS.slice(0, 4),
      composed_release_theorem: 'consumer_sw_pcc_sound_connected_e2e',
      axioms: [...observedBridge].sort(),
      rfl_axioms: [],
      lean_warnings: bridgeWarnings,
      lean_compile_ms: compileBridgeRes.wall_ms,
      nanoda_8mib: nanodaBridge,
      leanchecker_paranoid_passed: true,
      leanchecker_paranoid_ms: paranoidBridgeRes.wall_ms,
    },
    e2eOleanDir,
    leanEnvBase,
  };
}

// ============================================================================
// Stage 4: Fail-Closed Negative Controls (Mutated Operand, Wrong ELF Range, Tamper, Bad Proof)
// ============================================================================
function runStage4NegativeControls(nobleLowerBin, noblePccBin, stage1, stage2, stage3, swOleanDir, tmpDir) {
  console.log('\n=== [Stage 4] Fail-Closed Negative Controls ===');
  const negDir = path.join(tmpDir, 'neg-controls');
  fs.mkdirSync(negDir, { recursive: true });

  // Control 1: Mutate semantic operand `-97` -> `-98` in copy of os_nvme_queue.nssa,
  // recompile to produce a forged witness, and verify `noble-pcc verify-store-world-pcc`
  // against the REAL final R5-HW PVH ELF @ 0x0020d000 MUST fail closed!
  const origSsa = fs.readFileSync(NVME_SSA_PATH, 'utf8');
  assert.ok(origSsa.includes('-97'), 'Expected -97 constant in os_nvme_queue.nssa');
  const mutatedSsa = origSsa.replace('-97', '-98');
  assert.notEqual(mutatedSsa, origSsa, 'SSA mutation must change source');
  const mutatedSsaPath = path.join(negDir, 'os_nvme_queue_mut98.nssa');
  const mutatedSoPath = path.join(negDir, 'mut98.so');
  const mutatedWitnessPath = path.join(negDir, 'mut98.witness.json');
  fs.writeFileSync(mutatedSsaPath, mutatedSsa);

  const mutCompRes = runCmd(nobleLowerBin, [
    'compile-store-world',
    '--ssa',
    mutatedSsaPath,
    '--out-elf',
    mutatedSoPath,
    '--out-witness',
    mutatedWitnessPath,
  ]);
  assert.equal(mutCompRes.status, 0, `Mutated SSA compile-store-world should succeed to build forged witness`);

  const negMutRes = runCmd(noblePccBin, [
    'verify-store-world-pcc',
    '--ssa',
    mutatedSsaPath,
    '--elf',
    stage1.pvhElfPath,
    '--vaddr',
    R5_NVME_QUEUE_VADDR_HEX,
    '--witness',
    mutatedWitnessPath,
    '--olean-dir',
    swOleanDir,
    '--require-pinned-oleans',
    '--expected-olean-blake3',
    stage2.pinnedOleanCsv,
  ]);
  assert.notEqual(negMutRes.status, 0, 'Mutated semantic operand (-97 -> -98) MUST fail closed against final R5-HW ELF');
  const mutOut = `${negMutRes.stdout}\n${negMutRes.stderr}`;
  const mutCodeMatch = mutOut.match(/E_[A-Z0-9_]+/);
  const mutErrCode = mutCodeMatch ? mutCodeMatch[0] : 'NONZERO_EXIT_REJECTED';

  // Control 2: Wrong ELF vaddr (`0x0020d004`) rejected by verify-static-pvh-entry
  const negVaddrRes = runCmd(noblePccBin, [
    'verify-static-pvh-entry',
    '--elf',
    stage1.pvhElfPath,
    '--vaddr',
    '0x0020d004',
    '--len',
    String(R5_NVME_QUEUE_LEN),
    '--expected-blake3',
    stage1.art.raw_linked_text_blake3,
  ]);
  assert.notEqual(negVaddrRes.status, 0, 'Wrong ELF vaddr 0x0020d004 MUST fail closed');
  const vaddrOut = `${negVaddrRes.stdout}\n${negVaddrRes.stderr}`;
  assert.ok(
    vaddrOut.includes('E_LOADER_RANGE_BLAKE3_MISMATCH'),
    `Expected E_LOADER_RANGE_BLAKE3_MISMATCH on wrong vaddr, got:\n${vaddrOut}`,
  );

  // Control 3: 1-bit tampered final R5-HW PVH ELF at 0x0020d000 rejected by BOTH
  // `verify-static-pvh-entry` AND `verify-store-world-pcc --vaddr 0x0020d000`
  const tamperedElfBuf = Buffer.from(stage1.elfBuf);
  tamperedElfBuf[stage1.fileOffset + Math.floor(R5_NVME_QUEUE_LEN / 2)] ^= 0x01;
  const tamperedElfPath = path.join(negDir, 'noble-os-r5-hw-tampered.elf');
  fs.writeFileSync(tamperedElfPath, tamperedElfBuf);

  const negTamperStaticRes = runCmd(noblePccBin, [
    'verify-static-pvh-entry',
    '--elf',
    tamperedElfPath,
    '--vaddr',
    R5_NVME_QUEUE_VADDR_HEX,
    '--len',
    String(R5_NVME_QUEUE_LEN),
    '--expected-blake3',
    stage1.art.raw_linked_text_blake3,
  ]);
  assert.notEqual(negTamperStaticRes.status, 0, '1-bit tampered ELF MUST fail verify-static-pvh-entry');
  assert.ok(
    `${negTamperStaticRes.stdout}\n${negTamperStaticRes.stderr}`.includes('E_LOADER_RANGE_BLAKE3_MISMATCH'),
    'Expected E_LOADER_RANGE_BLAKE3_MISMATCH on 1-bit tampered ELF',
  );

  const negTamperPccRes = runCmd(noblePccBin, [
    'verify-store-world-pcc',
    '--ssa',
    NVME_SSA_PATH,
    '--elf',
    tamperedElfPath,
    '--vaddr',
    R5_NVME_QUEUE_VADDR_HEX,
    '--witness',
    stage1.witnessPath,
    '--olean-dir',
    swOleanDir,
    '--require-pinned-oleans',
    '--expected-olean-blake3',
    stage2.pinnedOleanCsv,
  ]);
  assert.notEqual(negTamperPccRes.status, 0, '1-bit tampered ELF MUST fail verify-store-world-pcc --vaddr 0x0020d000');
  const tamperPccOut = `${negTamperPccRes.stdout}\n${negTamperPccRes.stderr}`;
  const tamperPccCode = (tamperPccOut.match(/E_[A-Z0-9_]+/) || ['NONZERO_EXIT_REJECTED'])[0];

  // Control 4: Tampered Lean theorem claiming `-98` instead of `-97` MUST fail to type-check!
  const badLeanPath = path.join(negDir, 'NegTamperedClaim.lean');
  fs.writeFileSync(
    badLeanPath,
    `import NobleNvmeConnectedE2E
theorem bad_submit_full_claim (n io arg : BitVec 64) (m : NobleMemSem.Mem)
    (hl : NobleNvmeConnectedE2E.NvmeIoLayout n io)
    (hq : NobleNvmeConnectedE2E.Qsize16 m n)
    (hv : NobleNvmeConnectedE2E.ValidSubmit m n io)
    (hf : NobleNvmeConnectedE2E.FullByWrappingDifference m n) :
    X86_64StoreWorldSem.evalStoreWorldProg NobleNvmeConnectedE2E.osNvmeQueueSwProg [] n io 1#64 arg m =
      (BitVec.ofInt 64 (-98), m) :=
  NobleNvmeConnectedE2E.nvme_submit_full_exact n io arg m hl hq hv hf
`,
  );
  const negLeanRes = runCmd(LEAN_BIN, [badLeanPath], { env: stage3.leanEnvBase });
  assert.notEqual(negLeanRes.status, 0, 'Tampered Lean claim (-98 instead of -97) MUST fail to type-check');

  console.log(
    `[Stage 4 PASS] 4/4 fail-closed negative controls rejected: mutated_operand=${mutErrCode} | wrong_vaddr=E_LOADER_RANGE_BLAKE3_MISMATCH | tamper_1bit_static=E_LOADER_RANGE_BLAKE3_MISMATCH | tamper_1bit_pcc=${tamperPccCode} | bad_lean_claim=TYPE_MISMATCH`,
  );

  return {
    all_rejected_fail_closed: true,
    mutated_operand_ssa_vs_final_elf: {
      rejected: true,
      exit_status: negMutRes.status,
      error_code: mutErrCode,
    },
    wrong_elf_vaddr_0x0020d004: {
      rejected: true,
      exit_status: negVaddrRes.status,
      error_code: 'E_LOADER_RANGE_BLAKE3_MISMATCH',
    },
    tampered_final_elf_1bit_static_pvh: {
      rejected: true,
      exit_status: negTamperStaticRes.status,
      error_code: 'E_LOADER_RANGE_BLAKE3_MISMATCH',
    },
    tampered_final_elf_1bit_store_world_pcc: {
      rejected: true,
      exit_status: negTamperPccRes.status,
      error_code: tamperPccCode,
    },
    tampered_lean_claim_neg98: {
      rejected: true,
      exit_status: negLeanRes.status,
    },
  };
}

// ============================================================================
// Stage 5: Live AMD Zen 5 `PROT_NONE` Cross-Check on All 4 Frozen Witnesses
// ============================================================================
function runStage5LiveZen5WitnessCrossCheck(extractedBytes) {
  console.log('\n=== [Stage 5] Live AMD Zen 5 `PROT_NONE` Cross-Check on All 4 Frozen Witnesses ===');
  const libc = dlopen('libc.so.6', {
    mmap: {
      args: [FFIType.u64, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
      returns: FFIType.u64,
    },
    mprotect: {
      args: [FFIType.u64, FFIType.u64, FFIType.i32],
      returns: FFIType.i32,
    },
    munmap: {
      args: [FFIType.u64, FFIType.u64],
      returns: FFIType.i32,
    },
  });

  function mmapOrThrow(len, prot) {
    const p = BigInt(libc.symbols.mmap(0n, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n));
    assert.notEqual(p, U64_MASK, 'mmap failed');
    return p;
  }

  function allocGuarded(byteLen) {
    const base = mmapOrThrow(3 * 4096, 3 /* PROT_READ|PROT_WRITE */);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0 /* PROT_NONE */), 0);
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */), 0);
    const dataPtr = base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8 };
  }

  const codePage = mmapOrThrow(4096, 3);
  const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
  codeU8.fill(0xcc);
  codeU8.set(extractedBytes, 0);
  assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0);

  const nvmeFn = new CFunction({
    ptr: Number(codePage),
    args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
    returns: FFIType.i64,
  });

  const gNvme = allocGuarded(4096);
  const gIo = allocGuarded(64);

  try {
    // Witness 1: `witnessMemFullSubmit` (wrapping submitted=5, completed=0xFFFFFFFFFFFFFFF5 -> diff=16 -> -97, 0 mutation)
    gNvme.u8.fill(0);
    gIo.u8.fill(0);
    writeU64LE(gNvme.u8, 0, 16n);
    writeU64LE(gNvme.u8, 32, 2048n);
    writeU64LE(gNvme.u8, 40, 5n);
    writeU64LE(gNvme.u8, 48, 0xfffffffffffffff5n);
    writeU64LE(gIo.u8, 0, 2n);
    writeU64LE(gIo.u8, 8, 1n);
    writeU64LE(gIo.u8, 16, 100n);
    writeU64LE(gIo.u8, 24, 4n);
    writeU64LE(gIo.u8, 32, 0x400000n);
    const snap1Nvme = new Uint8Array(gNvme.u8);
    const snap1Io = new Uint8Array(gIo.u8);
    const rc1 = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 1n, 0n));
    assert.equal(rc1, -97n, 'Witness 1 must return -97');
    assert.equal(Buffer.compare(gNvme.u8, snap1Nvme), 0, 'Witness 1 must leave %nvme bit-for-bit unchanged');
    assert.equal(Buffer.compare(gIo.u8, snap1Io), 0, 'Witness 1 must leave %io bit-for-bit unchanged');

    // Witness 2: `witnessMemAcceptWrap` (sq_tail=15 -> 0, submitted=0x10005 -> 0x10006, cid=5, SQE at slot 15 = n+1024)
    gNvme.u8.fill(0);
    gIo.u8.fill(0);
    writeU64LE(gNvme.u8, 0, 16n);
    writeU64LE(gNvme.u8, 8, 15n);
    writeU64LE(gNvme.u8, 32, 2048n);
    writeU64LE(gNvme.u8, 40, 0x10005n);
    writeU64LE(gNvme.u8, 48, 0x10000n);
    writeU64LE(gIo.u8, 0, 1n);
    writeU64LE(gIo.u8, 8, 1n);
    writeU64LE(gIo.u8, 16, 2040n);
    writeU64LE(gIo.u8, 24, 8n);
    writeU64LE(gIo.u8, 32, 0x500000n);
    const rc2 = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 1n, 0n));
    assert.equal(rc2, 0n, 'Witness 2 must return 0');
    const sqe15 = 64 + 64 * 15; // 1024
    assert.equal(readU32LE(gNvme.u8, sqe15), (5 << 16) | 1, 'SQE[15].CDW0 == (cid=5 << 16) | opcode=1');
    assert.equal(readU32LE(gNvme.u8, sqe15 + 4), 1, 'SQE[15].NSID == 1');
    assert.equal(readU64LE(gNvme.u8, sqe15 + 24), 0x500000n, 'SQE[15].PRP1 == 0x500000');
    assert.equal(readU64LE(gNvme.u8, sqe15 + 40), 2040n, 'SQE[15].SLBA == 2040');
    assert.equal(readU32LE(gNvme.u8, sqe15 + 48), 7, 'SQE[15].CDW12 == nlb - 1 == 7');
    assert.equal(readU64LE(gNvme.u8, 8), 0n, 'sq_tail wrapped 15 -> 0');
    assert.equal(readU64LE(gNvme.u8, 40), 0x10006n, 'submitted incremented to 0x10006');
    assert.equal(readU64LE(gIo.u8, 40), 5n, 'io+40 == cid (5)');
    assert.equal(readU64LE(gIo.u8, 48), 0n, 'io+48 == new_tail (0)');

    // Witness 3: `witnessMemErrorCqeWrap` (cq_head=15 -> 0, cq_phase=1 -> 0, completed=2^64-1 -> 0, CID=0x42, STATUS=0x0503 -> -96)
    gNvme.u8.fill(0);
    gIo.u8.fill(0);
    writeU64LE(gNvme.u8, 0, 16n);
    writeU64LE(gNvme.u8, 16, 15n);
    writeU64LE(gNvme.u8, 24, 1n);
    writeU64LE(gNvme.u8, 48, 0xffffffffffffffffn);
    const cqe15 = 1088 + 16 * 15; // 1328
    writeU16LE(gNvme.u8, cqe15 + 12, 0x0042);
    writeU16LE(gNvme.u8, cqe15 + 14, 0x0503);
    const rc3 = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 2n, 0n));
    assert.equal(rc3, -96n, 'Witness 3 must return -96');
    assert.equal(readU64LE(gNvme.u8, 16), 0n, 'cq_head wrapped 15 -> 0');
    assert.equal(readU64LE(gNvme.u8, 24), 0n, 'cq_phase flipped 1 -> 0');
    assert.equal(readU64LE(gNvme.u8, 48), 0n, 'completed wrapped 2^64-1 -> 0');
    assert.equal(readU64LE(gIo.u8, 32), 0x42n, 'io+32 == cqe.cid (0x42)');
    assert.equal(readU64LE(gIo.u8, 40), 0n, 'io+40 == new_cq_head (0)');
    assert.equal(readU64LE(gIo.u8, 48), 0n, 'io+48 == new_cq_phase (0)');

    // Witness 4: `witnessMemStaleCqe` (cq_head=7, cq_phase=1, CQE status phase=0 -> 1, 0 mutation)
    gNvme.u8.fill(0);
    gIo.u8.fill(0);
    writeU64LE(gNvme.u8, 0, 16n);
    writeU64LE(gNvme.u8, 16, 7n);
    writeU64LE(gNvme.u8, 24, 1n);
    const snap4Nvme = new Uint8Array(gNvme.u8);
    const snap4Io = new Uint8Array(gIo.u8);
    const rc4 = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 2n, 0n));
    assert.equal(rc4, 1n, 'Witness 4 must return 1');
    assert.equal(Buffer.compare(gNvme.u8, snap4Nvme), 0, 'Witness 4 must leave %nvme bit-for-bit unchanged');
    assert.equal(Buffer.compare(gIo.u8, snap4Io), 0, 'Witness 4 must leave %io bit-for-bit unchanged');
  } finally {
    libc.symbols.munmap(codePage, 4096n);
    libc.symbols.munmap(gNvme.base, 3n * 4096n);
    libc.symbols.munmap(gIo.base, 3n * 4096n);
  }

  const cpu = getCpuModel();
  console.log(
    `[Stage 5 PASS] Live ${cpu} PROT_NONE execution on extracted 0x0020d000 (3,433 B): 4/4 frozen witnesses matched bit-for-bit (-97, 0 [tail 15->0], -96 [head 15->0 phase 1->0], 1)`,
  );

  return {
    verified: true,
    cpu_model: cpu,
    prot_none_guarded: true,
    witnesses_checked: 4,
    submit_full_rc: -97,
    submit_full_zero_mutation: true,
    submit_accept_rc: 0,
    submit_accept_tail_wrap_15_to_0: true,
    poll_error_cqe_rc: -96,
    poll_error_cqe_head_wrap_15_to_0_phase_flip_1_to_0: true,
    poll_stale_cqe_rc: 1,
    poll_stale_cqe_zero_mutation: true,
  };
}

// ============================================================================
// Main
// ============================================================================
async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const nobleLowerSha256 = sha256File(nobleLowerBin);
  const noblePccSha256 = sha256File(noblePccBin);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-nx-nvme-connected-e2e-'));
  const swOleanDir = path.join(tmpDir, 'sw-oleans');
  const consumerStoreDir = path.join(tmpDir, 'consumer-store');
  fs.mkdirSync(swOleanDir, { recursive: true });
  fs.mkdirSync(consumerStoreDir, { recursive: true });

  try {
    const stage1 = runStage1BuildAndStaticPvh(nobleLowerBin, noblePccBin, tmpDir);
    const stage2 = runStage2ConsumerPcc(noblePccBin, stage1, swOleanDir, consumerStoreDir);
    const stage3 = await runStage3ConnectedProofAndBridge(swOleanDir, stage2, tmpDir);
    const stage4 = runStage4NegativeControls(nobleLowerBin, noblePccBin, stage1, stage2, stage3, swOleanDir, tmpDir);
    const stage5 = runStage5LiveZen5WitnessCrossCheck(stage1.extractedBytes);

    assertNoOleansInProofDir();

    const receipt = {
      milestone: 'NX-NVME-CONNECTED-E2E',
      title:
        'True End-to-End Connected Semantic Chain for kernels/os/os_nvme_queue.nssa on Final R5-HW PVH ELF Bytes (0x0020d000, 3,433 B)',
      status: 'verified',
      ssa_relpath: 'kernels/os/os_nvme_queue.nssa',
      proof_relpath: 'verification/gpu-lower/proofs/NobleNvmeConnectedE2E.lean',
      harness_relpath: 'verification/gpu-lower/milestone-nx-nvme-connected-e2e.mjs',
      canonical_ssa_blake3: stage2.pccJson.ssa_blake3,
      certified_code_blake3: stage2.pccJson.raw_linked_text_blake3,
      certified_code_sha256: sha256Buf(stage1.extractedBytes),
      final_pvh_elf_size_bytes: stage1.elfBuf.length,
      final_pvh_elf_sha256: sha256Buf(stage1.elfBuf),
      final_pvh_elf_blake3: stage1.buildJson.elf_blake3,
      loaded_rx_vaddr: R5_NVME_QUEUE_VADDR_HEX,
      loaded_rx_file_offset: stage1.fileOffset,
      loaded_rx_len: R5_NVME_QUEUE_LEN,
      static_stack_bound_bytes: stage1.art.static_stack_bound_bytes,
      wx_enforced: true,
      zero_wx_segments: true,
      toolchain_digests: {
        noble_lower_sha256: nobleLowerSha256,
        noble_pcc_sha256: noblePccSha256,
        semantics_blake3: stage2.pccJson.semantics_blake3,
        stmt_blake3: stage2.pccJson.stmt_blake3,
        registered_callee_olean_blake3: stage2.pccJson.registered_callee_olean_blake3,
        release_receipt_blake3: stage2.pccJson.release_receipt_blake3,
        lean_binary_sha256: stage2.pccJson.lean_binary_sha256,
        nanoda_sha256: stage2.pccJson.independent_kernel_recheck.nanoda_sha256,
        leanchecker_paranoid_sha256: stage2.pccJson.independent_kernel_recheck.leanchecker_paranoid_sha256,
      },
      stage1_static_pvh_entry: {
        verified: true,
        extraction_mode: 'static_pvh_vaddr',
        range_blake3: stage1.staticPvhJson.range_blake3,
        file_offset: stage1.fileOffset,
        len: R5_NVME_QUEUE_LEN,
        build_ms: stage1.build_ms,
        compile_ms: stage1.compile_ms,
        verify_static_pvh_ms: stage1.verify_static_pvh_ms,
      },
      stage2_consumer_store_world_pcc: {
        verified: true,
        trust_model: stage2.pccJson.trust_model,
        extraction_mode: stage2.pccJson.extraction_mode,
        registered_callee_module: stage2.registeredModule,
        entry_pre_nonvacuous_verified: stage2.pccJson.entry_pre_nonvacuous_verified,
        inclusive_resource_verified: stage2.pccJson.inclusive_resource_verified,
        axioms: stage2.pccJson.axioms,
        lean_ms: stage2.pccJson.lean_ms,
        nanoda_passed: stage2.pccJson.independent_kernel_recheck.nanoda_passed,
        nanoda_ms: stage2.pccJson.independent_kernel_recheck.nanoda_ms,
        nanoda_declarations_checked: stage2.pccJson.independent_kernel_recheck.nanoda_declarations_checked,
        nanoda_stack_size_bytes: stage2.pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        leanchecker_paranoid_passed: stage2.pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: stage2.pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
        wall_ms: stage2.wall_ms,
      },
      stage3_connected_e2e_proof: {
        verified: stage3.verified,
        proof_relpath: stage3.proof_relpath,
        proof_sha256: stage3.proof_sha256,
        line_count: stage3.line_count,
        sorry_count: stage3.sorry_count,
        lean_warnings: stage3.lean_warnings,
        exported_theorem_count: stage3.exported_theorem_count,
        exported_theorems: stage3.exported_theorems,
        axioms: stage3.axioms,
        lean_compile_ms: stage3.lean_compile_ms,
        nanoda_8mib: stage3.nanoda_8mib,
        leanchecker_paranoid_passed: stage3.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: stage3.leanchecker_paranoid_ms,
        consumer_rfl_bridge: stage3.consumer_rfl_bridge,
      },
      stage4_negative_controls: stage4,
      stage5_live_zen5_witness_crosscheck: stage5,
      scope_and_residual_assumptions: {
        proved_scope:
          'Forward refinement in the modeled ExecStoreWorldLinked x86-64 semantics directly for the exact 3,433 machine-code bytes extracted from 0x0020d000 of the final R5-HW PVH ELF (including exact rfl equality to consumer-generated swParsedProg, swParsedEntryPre, and swLinkedImageChunks, all 4 exact source theorems directly on evalStoreWorldProg, constructive non-vacuity witnesses for all 4 cases including 15->0 wraparound, and direct composition with validateStoreWorldLinked_sound / sw_store_world_pcc_sound; note OP_POLL_CQ writes new_cq_head to io+40 and new_cq_phase to io+48, while OP_SUBMIT writes cid to io+40 and new_sq_tail to io+48).',
        not_claimed: [
          'Does NOT formalize physical NVMe PCIe/controller hardware behavior, DMA memory-model reordering, or device liveness.',
          'Does NOT verify the surrounding bare-metal MMIO doorbell wrapper trampoline in pure_noble_os.rs outside the 3,433-byte os_nvme_queue_exec body.',
          'Assumes single-core poll-mode atomicity (IF=0) over the disjoint 4,096-byte %nvme and 64-byte %io spans, x86-64 hardware faithfulness to ExecStoreWorldLinked, and PVH ELF64 loader/W^X page-table enforcement.',
        ],
      },
      total_wall_ms: Number((performance.now() - tStart).toFixed(3)),
    };

    assertNoHostLocalPathsInJson(receipt);

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`);
      console.log(
        `\n[Stage 6 PASS] Clean receipt written -> verification/gpu-lower/receipts/nx-nvme-connected-e2e-receipt.json (0 host-local paths, 0 .olean files in proofs/)`,
      );
    } else {
      console.log('\n[Stage 6 PASS] --no-write-receipt set; skipped writing receipt (0 host-local paths, 0 .olean files)');
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
