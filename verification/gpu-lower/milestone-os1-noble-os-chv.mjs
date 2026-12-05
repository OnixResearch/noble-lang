#!/usr/bin/env bun
/**
 * Milestone OS-1 Phase 2: Full End-to-End Bare-Metal Noble OS Live Verification Harness
 *
 * Verifies all 6 stages end-to-end on Cloud Hypervisor 54.0 (`tap0`) and QEMU 11.1.2 KVM:
 *   - Stage 1: Verus `#![no_std]` TCB Core Gate (`./scripts/verify-verus.sh`, 150 verified, 0 errors)
 *   - Stage 2: Build Noble OS PVH ELFs (`cloud-hypervisor` & `qemu`) + `resp_cmd_router` witness
 *   - Stage 3: Consumer-Owned Independent-Kernel PCC Verification (`9/9` slots on BOTH ELFs:
 *              8 leaf slots via `verify-leaf-pcc --independent-kernel` + Slot 8 `resp_cmd_router`
 *              via `verify-store-world-pcc --independent-kernel`) + `coverage-report` +
 *              `check-coverage-gate --require-provenance` (`verified_exec_bytes: 4954`)
 *   - Stage 4: Live Cloud Hypervisor 54.0 Boot (`tap0`, `172.16.2.54`) + Interactive Serial (`tty:`)
 *              + Concurrent TCP `2323` Shell + Concurrent TCP `6379` RESP2 (`13/13`) + 3-way KV
 *              + `cat net:stats` verified kernel counters + clean `shutdown` (exit 0)
 *   - Stage 5: Live QEMU 11.1.2 KVM (`disable-legacy=on`) Boot + Interactive Serial (`tty:`)
 *              + Concurrent TCP `2323` Shell + Concurrent TCP `6379` RESP2 (`13/13`) + 3-way KV
 *              + `cat net:stats` verified kernel counters + clean `shutdown` (exit 0)
 *   - Stage 6: Tamper Negative Controls on Slot 7 (`virtio_tx_submit_avail`) of the Noble OS ELF:
 *              host `verify-leaf-pcc` -> `E_PCC_LEAF_BYTES_MISMATCH` AND live Cloud Hypervisor boot
 *              -> `IN_GUEST_RX_HASH_MISMATCH` (`executed_verified_kernels = 0`, halted before VirtIO)
 *
 * Generates:
 *   verification/gpu-lower/receipts/os1-noble-os-chv-receipt.json
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import { RespClient, runRespConformance } from './bench-resp-e2e.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

function resolveBin(envVar, preferredCandidates) {
  const candidates = [process.env[envVar], ...preferredCandidates].filter(Boolean);
  for (const cand of candidates) {
    if (fs.existsSync(cand)) return cand;
  }
  return candidates[0];
}

const NOBLE_LOWER_BIN = resolveBin('NOBLE_LOWER_BIN', [
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower') : null,
  '/tmp/noble-target-os1-verify/release/noble-lower',
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', 'noble-lower') : null,
]);
const NOBLE_PCC_BIN = resolveBin('NOBLE_PCC_BIN', [
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-pcc') : null,
  '/tmp/noble-target-os1-verify/release/noble-pcc',
  path.join(REPO_ROOT, 'target', 'release', 'noble-pcc'),
  process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', 'noble-pcc') : null,
]);

const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const READELF_BIN = path.join(LLVM21_BIN, 'llvm-readelf');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LEAN_STORE_DIR = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0';
const LLD_BIN = process.env.NOBLE_LLD_BIN || path.join(LEAN_STORE_DIR, 'bin', 'ld.lld');
const LEAN_BIN = process.env.NOBLE_LEAN_BIN || path.join(LEAN_STORE_DIR, 'bin', 'lean');
const CLOUD_HYPERVISOR_BIN =
  process.env.NOBLE_CLOUD_HYPERVISOR_BIN || '/run/current-system/sw/bin/cloud-hypervisor';
const QEMU_BIN =
  process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';

const PINNED_LEAN_435_SHA256 =
  'f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c';
const PINNED_LEANEXPORT_435_SHA256 =
  'beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f';
const PINNED_NANODA_435_SHA256 =
  '42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770';
const PINNED_LEANCHECKER_PARANOID_435_SHA256 =
  'ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea';
const UNIFIED_TRUST_MODEL = 'lean4.35+nanoda-8MB+leanchecker-paranoid';
const STRICT_NANODA_STACK_BYTES = 8388608;
const EXPECTED_VERIFIED_EXEC_BYTES = 4954;
const EXPECTED_VERIFIED_SLOTS = 9;
const MAX_NOBLE_OS_ELF_BYTES = 163840;

const CH_TAP_NAME = 'tap0';
const CH_GUEST_MAC = '52:54:00:12:34:56';
const CH_GUEST_IP = '172.16.2.54';
const SHELL_PORT = 2323;
const RESP_PORT = 6379;

const PROOF_DIR = process.env.NOBLE_PROOF_DIR
  ? path.resolve(process.env.NOBLE_PROOF_DIR)
  : path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const ROUTER_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'nssa2', 'resp_cmd_router.nssa');
const VERUS_SCRIPT_PATH = path.join(REPO_ROOT, 'scripts', 'verify-verus.sh');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'os1-noble-os-chv-receipt.json',
);

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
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
    const proc = spawn(bin, args, { stdio: ['ignore', 'pipe', 'pipe'], ...opts });
    let stdout = '';
    let stderr = '';
    proc.stdout.setEncoding('utf8');
    proc.stderr.setEncoding('utf8');
    proc.stdout.on('data', (d) => {
      stdout += d;
    });
    proc.stderr.on('data', (d) => {
      stderr += d;
    });
    proc.on('error', reject);
    proc.on('close', (code, signal) => {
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

function parseJsonOrThrow(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`Failed parsing JSON from ${label}: ${err.message}\nRAW:\n${raw}`);
  }
}

function sha256FileHex(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
}

function countNativeAxioms(axioms) {
  return (axioms || []).filter((ax) => {
    const s = String(ax);
    return s === 'Lean.ofReduceBool' || s === 'Lean.trustCompiler' || s.includes('ReduceBool');
  }).length;
}

function parseKeyValueLines(text) {
  const out = {};
  for (const rawLine of text.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (!line) continue;
    const eq = line.indexOf('=');
    if (eq > 0 && !line.slice(0, eq).includes(' ')) {
      out[line.slice(0, eq)] = line.slice(eq + 1);
    }
  }
  return out;
}

function extractPrefixedJson(serialOut, prefix, label) {
  for (const rawLine of serialOut.split(/\r?\n/)) {
    const idx = rawLine.indexOf(prefix);
    if (idx >= 0) {
      return parseJsonOrThrow(rawLine.slice(idx + prefix.length).trim(), `${label}(${prefix})`);
    }
  }
  throw new Error(`Missing "${prefix}" in ${label} serial output:\n${serialOut}`);
}

function extractEventJson(serialOut, expectedEvent, label) {
  for (const rawLine of serialOut.split(/\r?\n/)) {
    const start = rawLine.indexOf('{"event":');
    if (start >= 0) {
      const candidate = rawLine.slice(start).trim();
      try {
        const obj = JSON.parse(candidate);
        if (obj.event === expectedEvent) return obj;
      } catch {}
    }
  }
  throw new Error(`Missing JSON event "${expectedEvent}" in ${label} serial output:\n${serialOut}`);
}

function sanitizeReceiptPaths(obj) {
  // Replace ephemeral /tmp or host-local absolute paths inside embedded sub-receipts
  // so committed receipts contain zero host-local paths.
  if (Array.isArray(obj)) return obj.map(sanitizeReceiptPaths);
  if (obj && typeof obj === 'object') {
    const clean = {};
    for (const [k, v] of Object.entries(obj)) {
      if (typeof v === 'string' && (v.startsWith('/home/') || v.startsWith('/tmp/') || v.startsWith('/Users/'))) {
        clean[k] = path.basename(v);
      } else {
        clean[k] = sanitizeReceiptPaths(v);
      }
    }
    return clean;
  }
  return obj;
}

function validateLeafPccReceipt(receipt, { leaf, outPath }) {
  assert.equal(receipt.schema, 'noble-pcc-leaf-verify/v1');
  assert.equal(receipt.status, 'verified');
  assert.equal(receipt.verified, true);
  assert.equal(receipt.trust_model, UNIFIED_TRUST_MODEL);
  assert.equal(receipt.lean_binary_sha256, PINNED_LEAN_435_SHA256);
  assert.equal(countNativeAxioms(receipt.axioms), 0, `${leaf}: unexpected native axiom`);
  const ind = receipt.independent_kernel_recheck;
  assert.ok(ind, `${leaf}: missing independent_kernel_recheck`);
  assert.equal(ind.nanoda_passed, true);
  assert.equal(ind.nanoda_stack_size_bytes, STRICT_NANODA_STACK_BYTES);
  assert.equal(ind.leanchecker_paranoid_passed, true);
  assert.equal(ind.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
  assert.equal(ind.nanoda_sha256, PINNED_NANODA_435_SHA256);
  assert.equal(ind.leanchecker_paranoid_sha256, PINNED_LEANCHECKER_PARANOID_435_SHA256);
  assert.equal(countNativeAxioms(ind.axioms), 0, `${leaf}: unexpected native axiom in recheck`);
  assert.ok(fs.existsSync(outPath), `${leaf}: missing raw receipt at ${outPath}`);
  return receipt;
}

function validateStoreWorldPccReceipt(receipt, label) {
  assert.equal(receipt.status, 'verified', `${label}: expected status=verified`);
  assert.equal(receipt.verified, true, `${label}: expected verified=true`);
  assert.equal(receipt.trust_model, UNIFIED_TRUST_MODEL, `${label}: unexpected trust_model`);
  assert.equal(receipt.lean_binary_sha256, PINNED_LEAN_435_SHA256);
  assert.equal(receipt.inclusive_resource_verified, true, `${label}: inclusive_resource_verified must be true`);
  assert.equal(receipt.entry_pre_nonvacuous_verified, true, `${label}: entry_pre_nonvacuous_verified must be true`);
  assert.equal(countNativeAxioms(receipt.axioms), 0, `${label}: unexpected native axiom`);
  const ind = receipt.independent_kernel_recheck;
  assert.ok(ind, `${label}: missing independent_kernel_recheck`);
  assert.equal(ind.nanoda_passed, true);
  assert.equal(ind.nanoda_stack_size_bytes, STRICT_NANODA_STACK_BYTES);
  assert.equal(ind.leanchecker_paranoid_passed, true);
  assert.equal(ind.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
  assert.equal(ind.nanoda_sha256, PINNED_NANODA_435_SHA256);
  assert.equal(ind.leanchecker_paranoid_sha256, PINNED_LEANCHECKER_PARANOID_435_SHA256);
  assert.equal(countNativeAxioms(ind.axioms), 0, `${label}: unexpected native axiom in recheck`);
  return receipt;
}

async function verifyFinalElfLeafPccAsync({
  leaf,
  elfPath,
  vaddr,
  outPath,
  oleanDir,
  expectedOleanPinsCsv = null,
  writeLeafManifestPath = null,
  expectedLeafManifestBlake3 = null,
  verifyEnv,
}) {
  const vaddrHex = `0x${vaddr.toString(16)}`;
  const args = [
    'verify-leaf-pcc',
    '--leaf', leaf,
    '--elf', elfPath,
    '--vaddr', vaddrHex,
    '--proof-dir', PROOF_DIR,
    '--olean-dir', oleanDir,
    '--lean-bin', LEAN_BIN,
    '--independent-kernel',
    '--out', outPath,
  ];
  if (expectedOleanPinsCsv) {
    args.push('--require-pinned-oleans', '--expected-olean-blake3', expectedOleanPinsCsv);
  }
  if (writeLeafManifestPath) {
    assert.ok(
      expectedLeafManifestBlake3,
      `verify-leaf-pcc(${leaf}): writeLeafManifestPath requires expectedLeafManifestBlake3`,
    );
    args.push(
      '--write-leaf-manifest', writeLeafManifestPath,
      '--expected-leaf-manifest-blake3', expectedLeafManifestBlake3,
    );
  }
  const res = await runCmdAsync(NOBLE_PCC_BIN, args, { env: verifyEnv });
  assert.equal(
    res.status,
    0,
    `noble-pcc verify-leaf-pcc(${leaf} @ ${vaddrHex}) failed:\n${res.stdout}\n${res.stderr}`,
  );
  const receipt = parseJsonOrThrow(res.stdout, `verify-leaf-pcc(${leaf})`);
  return validateLeafPccReceipt(receipt, { leaf, outPath });
}

async function verifyFinalElfStoreWorldPccAsync({
  ssaPath,
  elfPath,
  witnessPath,
  vaddr,
  outPath,
  oleanDir,
  expectedOleanPinsCsv = null,
  registerStoreDir = null,
  expectedDestStoreBlake3 = null,
  verifyEnv,
  label,
}) {
  const vaddrHex = `0x${vaddr.toString(16)}`;
  const args = [
    'verify-store-world-pcc',
    '--ssa', ssaPath,
    '--elf', elfPath,
    '--witness', witnessPath,
    '--vaddr', vaddrHex,
    '--proof-dir', PROOF_DIR,
    '--olean-dir', oleanDir,
    '--lean-bin', LEAN_BIN,
    '--independent-kernel',
  ];
  if (expectedOleanPinsCsv) {
    args.push('--require-pinned-oleans', '--expected-olean-blake3', expectedOleanPinsCsv);
  }
  if (registerStoreDir) {
    args.push('--register-store', registerStoreDir);
  }
  if (expectedDestStoreBlake3) {
    args.push('--expected-dest-store-blake3', expectedDestStoreBlake3);
  }
  const res = await runCmdAsync(NOBLE_PCC_BIN, args, { env: verifyEnv });
  assert.equal(
    res.status,
    0,
    `noble-pcc verify-store-world-pcc(${label} @ ${vaddrHex}) failed:\n${res.stdout}\n${res.stderr}`,
  );
  fs.writeFileSync(outPath, res.stdout, 'utf8');
  const receipt = parseJsonOrThrow(res.stdout, `verify-store-world-pcc(${label})`);
  return { receipt: validateStoreWorldPccReceipt(receipt, label), wall_ms: res.wall_ms };
}

function allocateEphemeralPort(host = '127.0.0.1') {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.unref();
    srv.once('error', reject);
    srv.listen(0, host, () => {
      const addr = srv.address();
      assert(addr && typeof addr === 'object' && addr.port > 0, 'Failed allocating free TCP port');
      const port = addr.port;
      srv.close((err) => (err ? reject(err) : resolve(port)));
    });
  });
}

function inspectElfWithReadelf(elfPath) {
  const ph = runCmd(READELF_BIN, ['-W', '-l', elfPath]);
  assert.equal(ph.status, 0, `llvm-readelf -l failed: ${ph.stderr}`);
  const nt = runCmd(READELF_BIN, ['-W', '-n', elfPath]);
  assert.equal(nt.status, 0, `llvm-readelf -n failed: ${nt.stderr}`);
  const sh = runCmd(READELF_BIN, ['-W', '-S', elfPath]);
  assert.equal(sh.status, 0, `llvm-readelf -S failed: ${sh.stderr}`);

  const loadLines = ph.stdout
    .split('\n')
    .filter((l) => /^\s*LOAD\s+/.test(l))
    .map((l) => l.trim());
  const wxLoads = loadLines.filter((l) => /\bRWE\b|\bWE\b/.test(l));
  assert.equal(wxLoads.length, 0, `Found forbidden W+X PT_LOAD in Noble OS ELF:\n${ph.stdout}`);
  assert.ok(loadLines.length >= 3, `Expected >= 3 W^X PT_LOAD segments, got:\n${ph.stdout}`);

  const hasXenNote =
    /Xen/.test(nt.stdout) &&
    /0x00000012|Unknown note type:\s*\(0x00000012\)|PHYS32_ENTRY/i.test(nt.stdout);
  assert.ok(hasXenNote, `llvm-readelf -n did not confirm Xen type 0x12 PVH note:\n${nt.stdout}`);

  const verifiedSecLine = sh.stdout.split('\n').find((l) => l.includes('.text.noble_verified'));
  assert.ok(verifiedSecLine, `Missing .text.noble_verified section in:\n${sh.stdout}`);
  assert.ok(/\bAX\b/.test(verifiedSecLine), `.text.noble_verified must be AX (not W): ${verifiedSecLine}`);
  assert.ok(/\b002000\b/.test(verifiedSecLine), `.text.noble_verified must be 8,192 B (0x2000): ${verifiedSecLine}`);

  return {
    pt_load_lines: loadLines,
    wx_pt_load_count: wxLoads.length,
    xen_pvh_note_confirmed: hasXenNote,
    verified_section_line: verifiedSecLine.trim(),
  };
}

function buildSlotTable(buildReceipt) {
  const baseVaddr = Number(buildReceipt.elf_audit.verified_section_vaddr);
  return [
    {
      slot: 0,
      leaf: 'resp_index_lf_avx512',
      fn_name: buildReceipt.resp_index_fn_name,
      offset: 0x000,
      vaddr: baseVaddr + 0x000,
      vaddr_hex: `0x${(baseVaddr + 0x000).toString(16)}`,
      size_bytes: buildReceipt.resp_index_text_bytes,
      blake3: buildReceipt.resp_index_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 1,
      leaf: 'fnv1a_hash_u8',
      fn_name: buildReceipt.fnv1a_fn_name,
      offset: 0x200,
      vaddr: baseVaddr + 0x200,
      vaddr_hex: `0x${(baseVaddr + 0x200).toString(16)}`,
      size_bytes: buildReceipt.fnv1a_text_bytes,
      blake3: buildReceipt.fnv1a_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 2,
      leaf: 'bytes_eq_avx512',
      fn_name: buildReceipt.bytes_eq_fn_name,
      offset: 0x400,
      vaddr: baseVaddr + 0x400,
      vaddr_hex: `0x${(baseVaddr + 0x400).toString(16)}`,
      size_bytes: buildReceipt.bytes_eq_text_bytes,
      blake3: buildReceipt.bytes_eq_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 3,
      leaf: 'rfc1071_cksum_u8',
      fn_name: buildReceipt.cksum_fn_name,
      offset: 0x600,
      vaddr: baseVaddr + 0x600,
      vaddr_hex: `0x${(baseVaddr + 0x600).toString(16)}`,
      size_bytes: buildReceipt.cksum_text_bytes,
      blake3: buildReceipt.cksum_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 4,
      leaf: 'virtio_rx_consume_validate',
      fn_name: buildReceipt.virtio_consume_fn_name,
      offset: 0x800,
      vaddr: baseVaddr + 0x800,
      vaddr_hex: `0x${(baseVaddr + 0x800).toString(16)}`,
      size_bytes: buildReceipt.virtio_consume_text_bytes,
      blake3: buildReceipt.virtio_consume_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 5,
      leaf: 'virtio_rx_recycle_avail',
      fn_name: buildReceipt.virtio_recycle_fn_name,
      offset: 0xa00,
      vaddr: baseVaddr + 0xa00,
      vaddr_hex: `0x${(baseVaddr + 0xa00).toString(16)}`,
      size_bytes: buildReceipt.virtio_recycle_text_bytes,
      blake3: buildReceipt.virtio_recycle_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 6,
      leaf: 'virtio_tx_reclaim_used',
      fn_name: buildReceipt.virtio_tx_reclaim_fn_name,
      offset: 0xc00,
      vaddr: baseVaddr + 0xc00,
      vaddr_hex: `0x${(baseVaddr + 0xc00).toString(16)}`,
      size_bytes: buildReceipt.virtio_tx_reclaim_text_bytes,
      blake3: buildReceipt.virtio_tx_reclaim_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 7,
      leaf: 'virtio_tx_submit_avail',
      fn_name: buildReceipt.virtio_tx_submit_fn_name,
      offset: 0xe00,
      vaddr: baseVaddr + 0xe00,
      vaddr_hex: `0x${(baseVaddr + 0xe00).toString(16)}`,
      size_bytes: buildReceipt.virtio_tx_submit_text_bytes,
      blake3: buildReceipt.virtio_tx_submit_text_blake3,
      kind: 'leaf',
    },
    {
      slot: 8,
      leaf: 'resp_cmd_router',
      fn_name: buildReceipt.resp_cmd_router_fn_name,
      offset: 0x1000,
      vaddr: baseVaddr + 0x1000,
      vaddr_hex: `0x${(baseVaddr + 0x1000).toString(16)}`,
      size_bytes: buildReceipt.resp_cmd_router_text_len,
      blake3: buildReceipt.resp_cmd_router_text_blake3,
      kind: 'store_world',
    },
  ];
}

function vaddrToElfFileOffset(elfAudit, targetVaddr) {
  for (const seg of elfAudit.pt_load_segments) {
    if (targetVaddr >= seg.p_vaddr && targetVaddr < seg.p_vaddr + seg.p_filesz) {
      return seg.p_offset + (targetVaddr - seg.p_vaddr);
    }
  }
  throw new Error(`Virtual address 0x${targetVaddr.toString(16)} not mapped in any PT_LOAD segment`);
}

function connectUnixSocketRetry(sockPath, timeoutMs = 8000) {
  return new Promise((resolve, reject) => {
    const deadline = Date.now() + timeoutMs;
    const attempt = () => {
      if (!fs.existsSync(sockPath)) {
        if (Date.now() >= deadline) {
          return reject(new Error(`Timed out waiting for serial socket ${sockPath}`));
        }
        return setTimeout(attempt, 5);
      }
      const sock = net.createConnection(sockPath);
      const onConnect = () => {
        sock.removeListener('error', onError);
        resolve(sock);
      };
      const onError = (err) => {
        sock.destroy();
        if (Date.now() >= deadline) {
          return reject(new Error(`Failed connecting to serial socket ${sockPath}: ${err.message}`));
        }
        setTimeout(attempt, 10);
      };
      sock.once('connect', onConnect);
      sock.once('error', onError);
    };
    attempt();
  });
}

class NobleOsVmSession {
  constructor({ label, proc, tBootStart, writeFn, closeTransportFn, sockPath = null }) {
    this.label = label;
    this.proc = proc;
    this.tBootStart = tBootStart;
    this.writeFn = writeFn;
    this.closeTransportFn = closeTransportFn;
    this.sockPath = sockPath;
    this.serialBuf = '';
    this.stderrBuf = '';
    this.readPos = 0;
    this.waiters = [];
    this.exited = false;
    this.exitResult = null;

    this.exitPromise = new Promise((resolve) => {
      proc.once('exit', (code, signal) => {
        this.exited = true;
        this.exitResult = { code, signal };
        this._wakeWaiters();
        resolve(this.exitResult);
      });
    });

    proc.stderr.on('data', (chunk) => {
      this.stderrBuf += chunk.toString('utf8');
    });
  }

  attachSerialStream(stream) {
    stream.on('data', (chunk) => {
      this.serialBuf += chunk.toString('utf8');
      this._wakeWaiters();
    });
  }

  _wakeWaiters() {
    const remaining = [];
    for (const w of this.waiters) {
      if (w.check()) {
        clearTimeout(w.timer);
        w.resolve();
      } else if (this.exited && !w.allowExit) {
        clearTimeout(w.timer);
        w.reject(
          new Error(
            `${this.label} exited early (code=${this.exitResult.code}, signal=${this.exitResult.signal}) while waiting for ${w.desc}.\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
          ),
        );
      } else {
        remaining.push(w);
      }
    }
    this.waiters = remaining;
  }

  waitUntil(desc, predicate, timeoutMs = 15000, allowExit = false) {
    if (predicate()) return Promise.resolve();
    if (this.exited && !allowExit) {
      return Promise.reject(
        new Error(
          `${this.label} already exited before ${desc}.\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
        ),
      );
    }
    return new Promise((resolve, reject) => {
      const entry = {
        desc,
        check: predicate,
        allowExit,
        resolve,
        reject,
        timer: setTimeout(() => {
          const idx = this.waiters.indexOf(entry);
          if (idx >= 0) this.waiters.splice(idx, 1);
          reject(
            new Error(
              `Timed out waiting for ${desc} on ${this.label} after ${timeoutMs}ms.\nSERIAL TAIL:\n${this.serialBuf.slice(-2000)}\nSTDERR:\n${this.stderrBuf}`,
            ),
          );
        }, timeoutMs),
      };
      this.waiters.push(entry);
    });
  }

  async waitForBootReady(timeoutMs = 15000) {
    await this.waitUntil(
      'noble_os_ready + noble> prompt',
      () => this.serialBuf.includes('"event":"noble_os_ready"') && this.serialBuf.includes('\nnoble> '),
      timeoutMs,
    );
    const readyMs = Number((Number(process.hrtime.bigint() - this.tBootStart) / 1e6).toFixed(3));
    const promptIdx = this.serialBuf.indexOf('\nnoble> ');
    assert.ok(promptIdx >= 0, `${this.label}: missing initial noble> prompt`);
    this.readPos = promptIdx + '\nnoble> '.length;

    const respReadyJson = extractPrefixedJson(this.serialBuf, 'NOBLE_RESP_READY:', this.label);
    const osReadyJson = extractEventJson(this.serialBuf, 'noble_os_ready', this.label);
    return { readyMs, respReadyJson, osReadyJson };
  }

  async execSerial(cmd, timeoutMs = 8000) {
    const startPos = this.readPos;
    this.writeFn(`${cmd}\n`);
    await this.waitUntil(
      `serial prompt after "${cmd}"`,
      () => this.serialBuf.indexOf('noble> ', startPos) >= 0,
      timeoutMs,
    );
    const promptIdx = this.serialBuf.indexOf('noble> ', startPos);
    const rawSlice = this.serialBuf.slice(startPos, promptIdx).replace(/\r\n/g, '\n');
    this.readPos = promptIdx + 'noble> '.length;

    // COM1 serial echoes the typed command line followed by '\n'.
    const firstNl = rawSlice.indexOf('\n');
    const body = firstNl >= 0 ? rawSlice.slice(firstNl + 1) : rawSlice;
    return body.trimEnd();
  }

  async shutdownViaSerial(timeoutMs = 10000) {
    this.writeFn('shutdown\n');
    const exit = await Promise.race([
      this.exitPromise,
      new Promise((_, rej) =>
        setTimeout(
          () =>
            rej(
              new Error(
                `${this.label} clean serial shutdown timed out after ${timeoutMs}ms.\nSERIAL TAIL:\n${this.serialBuf.slice(-1500)}`,
              ),
            ),
          timeoutMs,
        ),
      ),
    ]);
    // Give serial socket/pipe a brief moment to flush final trailing bytes.
    await new Promise((r) => setTimeout(r, 30));
    assert.equal(
      exit.code,
      0,
      `${this.label}: expected clean shutdown exit code 0, got code=${exit.code}, signal=${exit.signal}\nSTDERR:\n${this.stderrBuf}`,
    );
    assert.ok(
      this.serialBuf.includes('NobleOS shutting down...'),
      `${this.label}: missing 'NobleOS shutting down...' banner`,
    );
    const shutdownJson = extractPrefixedJson(this.serialBuf, 'NOBLE_RESP_SHUTDOWN:', `${this.label} shutdown`);
    this.cleanupTransport();
    return { exitCode: exit.code, shutdownJson };
  }

  cleanupTransport() {
    try {
      this.closeTransportFn();
    } catch {}
    if (this.sockPath) {
      try {
        fs.unlinkSync(this.sockPath);
      } catch {}
    }
  }

  async kill() {
    this.cleanupTransport();
    if (!this.exited && this.proc.exitCode === null) {
      this.proc.kill('SIGKILL');
      await this.exitPromise;
    }
  }
}

async function spawnCloudHypervisorNobleOs(elfPath, sockPath, { withNet = true } = {}) {
  try {
    fs.unlinkSync(sockPath);
  } catch {}
  const args = [
    '--kernel', elfPath,
    '--cpus', 'boot=1',
    '--memory', 'size=128M',
    '--serial', `socket=${sockPath}`,
    '--console', 'off',
  ];
  if (withNet) {
    args.push('--net', `tap=${CH_TAP_NAME},mac=${CH_GUEST_MAC},offload_tso=off,offload_ufo=off,offload_csum=off`);
  }
  const tBootStart = process.hrtime.bigint();
  const proc = spawn(CLOUD_HYPERVISOR_BIN, args, { stdio: ['ignore', 'pipe', 'pipe'] });
  let sock = null;
  try {
    sock = await connectUnixSocketRetry(sockPath, 8000);
  } catch (err) {
    proc.kill('SIGKILL');
    throw err;
  }
  const vm = new NobleOsVmSession({
    label: 'Cloud Hypervisor 54.0 Noble OS',
    proc,
    tBootStart,
    writeFn: (s) => sock.write(s),
    closeTransportFn: () => sock.destroy(),
    sockPath,
  });
  vm.attachSerialStream(sock);
  return vm;
}

async function spawnQemuNobleOs(elfPath, { shellPort, respPort }) {
  const args = [
    '-enable-kvm',
    '-cpu', 'host',
    '-m', '128M',
    '-nographic',
    '-no-reboot',
    '-kernel', elfPath,
    '-netdev', `user,id=n0,hostfwd=tcp:127.0.0.1:${shellPort}-:${SHELL_PORT},hostfwd=tcp:127.0.0.1:${respPort}-:${RESP_PORT}`,
    '-device', 'virtio-net-pci,disable-legacy=on,netdev=n0',
  ];
  const tBootStart = process.hrtime.bigint();
  const proc = spawn(QEMU_BIN, args, { stdio: ['pipe', 'pipe', 'pipe'] });
  const vm = new NobleOsVmSession({
    label: 'QEMU 11.1.2 KVM Noble OS',
    proc,
    tBootStart,
    writeFn: (s) => proc.stdin.write(s),
    closeTransportFn: () => {
      try {
        proc.stdin.end();
      } catch {}
    },
  });
  vm.attachSerialStream(proc.stdout);
  return vm;
}

class TcpShellClient {
  constructor(socket) {
    this.socket = socket;
    this.buf = '';
    this.readPos = 0;
    this.closed = false;
    this.err = null;
    this.waiters = [];

    socket.setNoDelay(true);
    socket.on('data', (chunk) => {
      this.buf += chunk.toString('utf8');
      this._wake();
    });
    socket.on('error', (e) => {
      this.err = e;
      this._wake();
    });
    socket.on('close', () => {
      this.closed = true;
      this._wake();
    });
  }

  static async connectWithRetry(host, port, timeoutMs = 10000) {
    const deadline = Date.now() + timeoutMs;
    let lastErr = null;
    while (Date.now() < deadline) {
      let sock = null;
      try {
        sock = await new Promise((resolve, reject) => {
          const s = net.createConnection({ host, port });
          const t = setTimeout(() => {
            s.destroy();
            reject(new Error(`TCP shell connect timeout to ${host}:${port}`));
          }, Math.min(1500, Math.max(200, deadline - Date.now())));
          s.once('connect', () => {
            clearTimeout(t);
            resolve(s);
          });
          s.once('error', (e) => {
            clearTimeout(t);
            s.destroy();
            reject(e);
          });
        });
        const client = new TcpShellClient(sock);
        await client._waitUntil('initial TCP noble> prompt', () => client.buf.includes('noble> '), 3000);
        const idx = client.buf.indexOf('noble> ');
        client.readPos = idx + 'noble> '.length;
        return client;
      } catch (err) {
        lastErr = err;
        if (sock) sock.destroy();
        await new Promise((r) => setTimeout(r, 25));
      }
    }
    throw new Error(`Failed connecting TCP 2323 shell ${host}:${port}: ${lastErr?.message || lastErr}`);
  }

  _wake() {
    const keep = [];
    for (const w of this.waiters) {
      if (w.check()) {
        clearTimeout(w.timer);
        w.resolve();
      } else if (this.closed && !w.allowClose) {
        clearTimeout(w.timer);
        w.reject(this.err || new Error(`TCP shell closed early while waiting for ${w.desc}`));
      } else {
        keep.push(w);
      }
    }
    this.waiters = keep;
  }

  _waitUntil(desc, check, timeoutMs = 5000, allowClose = false) {
    if (check()) return Promise.resolve();
    return new Promise((resolve, reject) => {
      const entry = {
        desc,
        check,
        allowClose,
        resolve,
        reject,
        timer: setTimeout(() => {
          const idx = this.waiters.indexOf(entry);
          if (idx >= 0) this.waiters.splice(idx, 1);
          reject(new Error(`TCP shell timeout waiting for ${desc}; buf=${JSON.stringify(this.buf.slice(this.readPos))}`));
        }, timeoutMs),
      };
      this.waiters.push(entry);
    });
  }

  async exec(cmd, timeoutMs = 5000) {
    const startPos = this.readPos;
    this.socket.write(`${cmd}\n`);
    await this._waitUntil(
      `TCP prompt after "${cmd}"`,
      () => this.buf.indexOf('noble> ', startPos) >= 0,
      timeoutMs,
    );
    const promptIdx = this.buf.indexOf('noble> ', startPos);
    const out = this.buf.slice(startPos, promptIdx).replace(/\r\n/g, '\n');
    this.readPos = promptIdx + 'noble> '.length;
    return out.trimEnd();
  }

  async exit(timeoutMs = 5000) {
    const startPos = this.readPos;
    this.socket.write('exit\n');
    await this._waitUntil('TCP shell bye & close', () => this.closed, timeoutMs, true);
    return this.buf.slice(startPos).replace(/\r\n/g, '\n').trim();
  }

  close() {
    if (!this.closed) {
      this.socket.destroy();
    }
  }
}

async function connectRespWithRetry(host, port, timeoutMs = 10000) {
  const deadline = Date.now() + timeoutMs;
  let lastErr = null;
  while (Date.now() < deadline) {
    try {
      return await RespClient.connect(host, port, Math.min(1500, Math.max(200, deadline - Date.now())));
    } catch (err) {
      lastErr = err;
      await new Promise((r) => setTimeout(r, 25));
    }
  }
  throw new Error(`Timed out connecting RESP2 ${host}:${port}: ${lastErr?.message || lastErr}`);
}

async function runLiveNobleOsSuite({
  vm,
  vmmLabel,
  host,
  shellPort,
  respPort,
  expectedIp,
  expectedSlots,
}) {
  const { readyMs, respReadyJson, osReadyJson } = await vm.waitForBootReady(15000);

  // Verify boot JSON invariants
  assert.equal(osReadyJson.event, 'noble_os_ready');
  assert.equal(osReadyJson.os, 'NobleOS');
  assert.equal(osReadyJson.idt_entries, 256);
  assert.equal(osReadyJson.sips, 5);
  assert.deepEqual(osReadyJson.schemes, ['tty', 'sys', 'net', 'kv', 'proc']);
  assert.equal(osReadyJson.verified_kernels, 9);
  assert.equal(osReadyJson.verified_exec_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
  assert.equal(osReadyJson.arena_disjoint_ok, 1);
  assert.equal(osReadyJson.shell_tcp_port, SHELL_PORT);
  assert.equal(osReadyJson.resp_tcp_port, RESP_PORT);
  assert.equal(osReadyJson.net_ready, true, `${vmmLabel}: net_ready MUST be true`);

  assert.equal(respReadyJson.verified_kernels_count, 9);
  assert.equal(respReadyJson.in_guest_9slot_rx_blake3_verified, true);
  assert.equal(respReadyJson.cr0_wp, 1);
  assert.equal(respReadyJson.efer_nxe, 1);
  assert.equal(respReadyJson.wx_4kb_pagetables, true);

  // 1. Interactive serial console (`tty:`) commands
  const serialOut = {};
  serialOut.uname = await vm.execSerial('uname');
  assert.ok(serialOut.uname.includes('NobleOS 0.1.0 x86_64 PVH Ring-0 PCC-SIP'), `unexpected uname: ${serialOut.uname}`);

  serialOut.ps = await vm.execSerial('ps');
  for (const sipName of ['kernel', 'ttyd', 'netd', 'kvd', 'shd']) {
    assert.ok(serialOut.ps.includes(sipName), `${vmmLabel} ps missing SIP ${sipName}:\n${serialOut.ps}`);
  }

  serialOut.schemes = await vm.execSerial('schemes');
  for (const scheme of ['tty:', 'sys:', 'net:', 'kv:', 'proc:']) {
    assert.ok(serialOut.schemes.includes(scheme), `${vmmLabel} schemes missing ${scheme}:\n${serialOut.schemes}`);
  }

  serialOut.mem = await vm.execSerial('mem');
  assert.ok(serialOut.mem.includes('kernel.pcc_rx'), `${vmmLabel} mem missing kernel.pcc_rx`);
  assert.ok(serialOut.mem.includes('arena_disjoint_ok=1'), `${vmmLabel} mem arena_disjoint_ok!=1`);
  assert.ok(serialOut.mem.includes('wx_enforced=1'), `${vmmLabel} mem wx_enforced!=1`);

  serialOut.caps = await vm.execSerial('caps');
  assert.ok(serialOut.caps.includes('SLOT GEN OWNER ARENA RIGHTS'), `${vmmLabel} caps header missing`);
  for (const sip of ['sip0', 'sip1', 'sip2', 'sip3', 'sip4']) {
    assert.ok(serialOut.caps.includes(sip), `${vmmLabel} caps missing ${sip}`);
  }

  serialOut.sys_info = await vm.execSerial('cat sys:info');
  const sysInfoKv = parseKeyValueLines(serialOut.sys_info);
  assert.equal(sysInfoKv.os, 'NobleOS');
  assert.equal(sysInfoKv.verified_kernels, '9');
  assert.equal(sysInfoKv.verified_exec_bytes, String(EXPECTED_VERIFIED_EXEC_BYTES));
  assert.equal(sysInfoKv.idt_loaded, '1');
  assert.equal(sysInfoKv.idt_entries, '256');
  assert.equal(sysInfoKv.exception_count, '0');
  assert.equal(sysInfoKv.arena_disjoint_ok, '1');
  assert.equal(sysInfoKv.scheme_registry_ok, '1');
  assert.equal(sysInfoKv.cr0_wp, '1');
  assert.equal(sysInfoKv.efer_nxe, '1');

  serialOut.set_serial_k = await vm.execSerial('set serial_k from_tty');
  assert.equal(serialOut.set_serial_k.trim(), 'OK');

  serialOut.get_serial_k = await vm.execSerial('get serial_k');
  assert.equal(serialOut.get_serial_k.trim(), 'from_tty');

  serialOut.verify = await vm.execSerial('verify');
  assert.ok(serialOut.verify.includes('verified_slots=9/9'), `${vmmLabel} verify missing 9/9`);
  assert.ok(serialOut.verify.includes(`verified_exec_bytes=${EXPECTED_VERIFIED_EXEC_BYTES}`));
  for (const slot of expectedSlots) {
    assert.ok(
      serialOut.verify.includes(`slot[${slot.slot}] ${slot.leaf} blake3=${slot.blake3}`),
      `${vmmLabel} verify missing exact BLAKE3 for slot[${slot.slot}] ${slot.leaf}`,
    );
  }

  serialOut.uptime = await vm.execSerial('uptime');
  assert.match(serialOut.uptime, /^uptime_ms=\d+ tsc=\d+ tsc_khz=\d+$/);

  // 2. Concurrent TCP 2323 shell
  const tcpShellOut = {};
  const tcpShell = await TcpShellClient.connectWithRetry(host, shellPort, 10000);
  try {
    tcpShellOut.uname = await tcpShell.exec('uname');
    assert.ok(tcpShellOut.uname.includes('NobleOS 0.1.0 x86_64 PVH Ring-0 PCC-SIP'));

    tcpShellOut.get_serial_k = await tcpShell.exec('get serial_k');
    assert.equal(tcpShellOut.get_serial_k.trim(), 'from_tty', `${vmmLabel} TCP 2323 shell did not see serial_k`);

    tcpShellOut.set_tcp_k = await tcpShell.exec('set tcp_k from_2323');
    assert.equal(tcpShellOut.set_tcp_k.trim(), 'OK');

    tcpShellOut.net_stats = await tcpShell.exec('cat net:stats');
    const tcpNetStats = parseKeyValueLines(tcpShellOut.net_stats);
    assert.equal(tcpNetStats.net_ready, '1');
    assert.equal(tcpNetStats.ip, expectedIp);
    assert.ok(Number(tcpNetStats.rx_frames) > 0, `${vmmLabel} TCP net:stats rx_frames must be > 0`);
    assert.ok(Number(tcpNetStats.tx_frames) > 0, `${vmmLabel} TCP net:stats tx_frames must be > 0`);

    tcpShellOut.exit = await tcpShell.exit();
    assert.ok(tcpShellOut.exit.includes('bye'), `${vmmLabel} TCP shell exit expected bye, got ${tcpShellOut.exit}`);
  } finally {
    tcpShell.close();
  }

  // 3. Concurrent TCP 6379 RESP2 (cross-scheme KV + 13/13 conformance)
  const respClient = await connectRespWithRetry(host, respPort, 10000);
  let respGetTcpK = null;
  let respSetRespK = null;
  try {
    const rGet = await respClient.command('GET', 'tcp_k');
    assert.equal(rGet.type, 'bulk');
    assert.ok(rGet.value !== null, `${vmmLabel} RESP2 GET tcp_k returned nil`);
    respGetTcpK = rGet.value.toString('utf8');
    assert.equal(respGetTcpK, 'from_2323', `${vmmLabel} RESP2 did not see tcp_k from TCP 2323 shell`);

    const rSet = await respClient.command('SET', 'resp_k', 'from_6379');
    assert.deepEqual(rSet, { type: 'simple', value: 'OK' });
    respSetRespK = rSet.value;
  } finally {
    respClient.close();
  }

  const conformance = await runRespConformance({
    host,
    port: respPort,
    expectNoble: true,
  });
  assert.equal(conformance.ok, true, `${vmmLabel} RESP2 conformance failed`);
  assert.equal(conformance.passed, 13);
  assert.equal(conformance.total, 13);
  assert.equal(conformance.info.verified_kernels_count, '9');
  assert.equal(conformance.info.noble_verified_kernels, '9');
  assert.equal(conformance.info.noble_verified_rx_bytes, String(EXPECTED_VERIFIED_EXEC_BYTES));

  // 4. Back on serial console: verify 3-way KV (`resp_k`), live verified kernel counters, then clean `shutdown`
  serialOut.get_resp_k = await vm.execSerial('get resp_k');
  assert.equal(serialOut.get_resp_k.trim(), 'from_6379', `${vmmLabel} serial tty: did not see resp_k from TCP 6379`);

  serialOut.net_stats_final = await vm.execSerial('cat net:stats');
  const finalNetStats = parseKeyValueLines(serialOut.net_stats_final);
  const netCounters = {
    rx_frames: Number(finalNetStats.rx_frames),
    tx_frames: Number(finalNetStats.tx_frames),
    tcp_rx_bytes: Number(finalNetStats.tcp_rx_bytes),
    tcp_tx_bytes: Number(finalNetStats.tcp_tx_bytes),
    rx_consume: Number(finalNetStats.rx_consume),
    rx_recycle: Number(finalNetStats.rx_recycle),
    tx_submit: Number(finalNetStats.tx_submit),
    tx_reclaim: Number(finalNetStats.tx_reclaim),
    cksum: Number(finalNetStats.cksum),
    cmd_router: Number(finalNetStats.cmd_router),
    index_calls: Number(finalNetStats.index_calls),
    fnv1a_calls: Number(finalNetStats.fnv1a_calls),
    memeq_calls: Number(finalNetStats.memeq_calls),
    live_keys: Number(finalNetStats.live_keys),
  };
  for (const k of ['rx_consume', 'rx_recycle', 'tx_submit', 'tx_reclaim', 'cksum', 'cmd_router', 'index_calls', 'fnv1a_calls', 'memeq_calls']) {
    assert.ok(netCounters[k] > 0, `${vmmLabel} cat net:stats ${k} must be > 0, got ${netCounters[k]}`);
  }

  const { exitCode, shutdownJson } = await vm.shutdownViaSerial(10000);
  assert.equal(exitCode, 0);
  assert.equal(shutdownJson.serve_rc, 0);
  assert.equal(shutdownJson.cmd_router_precond_rejects, 0);
  assert.equal(shutdownJson.virtio_tx_reclaim_rejects, 0);
  assert.equal(shutdownJson.virtio_tx_submit_rejects, 0);

  return {
    boot_to_ready_ms: readyMs,
    noble_os_ready: osReadyJson,
    noble_resp_ready: respReadyJson,
    serial_console_verified: {
      uname: serialOut.uname,
      sys_info: sysInfoKv,
      uptime: serialOut.uptime,
      set_serial_k: serialOut.set_serial_k,
      get_serial_k: serialOut.get_serial_k,
      get_resp_k_from_6379: serialOut.get_resp_k,
      ps_sips_present: ['kernel', 'ttyd', 'netd', 'kvd', 'shd'],
      schemes_present: ['tty:', 'sys:', 'net:', 'kv:', 'proc:'],
      verify_9_of_9_blake3_matched: true,
    },
    tcp_2323_shell_verified: {
      uname: tcpShellOut.uname,
      get_serial_k_from_tty: tcpShellOut.get_serial_k,
      set_tcp_k: tcpShellOut.set_tcp_k,
      exit_response: tcpShellOut.exit,
    },
    tcp_6379_resp2_verified: {
      get_tcp_k_from_2323: respGetTcpK,
      set_resp_k: respSetRespK,
      conformance_ok: conformance.ok,
      conformance_passed: conformance.passed,
      conformance_total: conformance.total,
      info: conformance.info,
    },
    final_net_stats: netCounters,
    clean_shutdown: {
      exit_code: exitCode,
      shutdown_telemetry: shutdownJson,
    },
  };
}

function listOleansInProofDir(dir) {
  const found = [];
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      found.push(...listOleansInProofDir(full));
    } else if (entry.name.endsWith('.olean')) {
      found.push(full);
    }
  }
  return found;
}

async function main() {
  const tStart = performance.now();

  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing noble-lower at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `Missing noble-pcc at ${NOBLE_PCC_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35 at ${LEAN_BIN}`);
  assert.ok(fs.existsSync(ROUTER_SSA_PATH), `Missing ${ROUTER_SSA_PATH}`);
  assert.ok(fs.existsSync(VERUS_SCRIPT_PATH), `Missing ${VERUS_SCRIPT_PATH}`);
  assert.ok(fs.existsSync(CLOUD_HYPERVISOR_BIN), `Missing cloud-hypervisor at ${CLOUD_HYPERVISOR_BIN}`);
  assert.ok(fs.existsSync(QEMU_BIN), `Missing qemu-system-x86_64 at ${QEMU_BIN}`);
  assert.ok(fs.existsSync('/dev/kvm'), 'Missing /dev/kvm');
  assert.ok(fs.existsSync(`/sys/class/net/${CH_TAP_NAME}`), `Missing host TAP interface ${CH_TAP_NAME}`);

  const chVer = runCmd(CLOUD_HYPERVISOR_BIN, ['--version']).stdout.trim();
  const qemuVer = runCmd(QEMU_BIN, ['--version']).stdout.split('\n')[0].trim();
  const gitCommitRes = runCmd('git', ['-C', REPO_ROOT, 'rev-parse', 'HEAD']);
  const gitCommit = gitCommitRes.status === 0 ? gitCommitRes.stdout.trim() : 'unknown';
  const gitStatusRes = runCmd('git', ['-C', REPO_ROOT, 'status', '--porcelain']);
  const gitDirty = gitStatusRes.status === 0 && gitStatusRes.stdout.trim().length > 0;
  const noblePccSha256 = sha256FileHex(NOBLE_PCC_BIN);
  const nobleLowerSha256 = sha256FileHex(NOBLE_LOWER_BIN);

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-os1-work-'));
  const oleanRoot = fs.mkdtempSync('/tmp/noble-os1-oleans-');
  const privateCacheDir = path.join(oleanRoot, 'private_olean_cache');
  const leafOleanDir = path.join(oleanRoot, 'leaf_oleans');
  const swOleanDir = path.join(oleanRoot, 'sw_oleans');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  fs.mkdirSync(leafOleanDir, { mode: 0o700 });
  fs.mkdirSync(swOleanDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  let activeVm = null;

  try {
    // ========================================================================
    // STAGE 1: Verus `#![no_std]` TCB Core Gate
    // ========================================================================
    console.log('\n=== [Stage 1] Verus #![no_std] TCB Core Gate (./scripts/verify-verus.sh) ===');
    const verusCoreDir = path.join(REPO_ROOT, 'crates', 'noble-pcc-core', 'src');
    const expectedCoreModules = ['cap_arena.rs', 'elf64_loader.rs', 'interval_math.rs', 'extent_math.rs', 'lib.rs'];
    for (const mod of expectedCoreModules) {
      assert.ok(fs.existsSync(path.join(verusCoreDir, mod)), `Missing Verus core module crates/noble-pcc-core/src/${mod}`);
    }
    const verusRes = runCmd(VERUS_SCRIPT_PATH, [], { cwd: REPO_ROOT });
    assert.equal(
      verusRes.status,
      0,
      `./scripts/verify-verus.sh failed (status=${verusRes.status}):\n${verusRes.stdout}\n${verusRes.stderr}`,
    );
    const verusMatch = verusRes.stdout.match(/verification results::\s*(\d+)\s+verified,\s*(\d+)\s+errors/);
    assert.ok(verusMatch, `Could not parse Verus summary from output:\n${verusRes.stdout}`);
    const verusVerified = Number(verusMatch[1]);
    const verusErrors = Number(verusMatch[2]);
    assert.equal(verusErrors, 0, `Verus reported ${verusErrors} errors`);
    assert.ok(verusVerified >= 150, `Expected >= 150 Verus verified items, got ${verusVerified}`);
    console.log(
      `  [PASS] Verus noble-pcc-core: ${verusVerified} verified, ${verusErrors} errors (${verusRes.wall_ms}ms) | modules: ${expectedCoreModules.join(', ')}`,
    );

    // ========================================================================
    // STAGE 2: Build Noble OS PVH ELFs (`cloud-hypervisor` & `qemu`)
    // ========================================================================
    console.log('\n=== [Stage 2] Build Noble OS PVH ELFs (cloud-hypervisor & qemu) + resp_cmd_router witness ===');

    const rcrSoPath = path.join(workDir, 'resp_cmd_router.so');
    const rcrWitnessPath = path.join(workDir, 'resp_cmd_router.witness.json');
    const compileRcr = runCmd(
      NOBLE_LOWER_BIN,
      [
        'compile-store-world',
        '--ssa', ROUTER_SSA_PATH,
        '--out-elf', rcrSoPath,
        '--out-witness', rcrWitnessPath,
      ],
      { env: verifyEnv },
    );
    assert.equal(compileRcr.status, 0, `compile-store-world failed:\n${compileRcr.stdout}\n${compileRcr.stderr}`);
    const compileRcrJ = parseJsonOrThrow(compileRcr.stdout, 'compile-store-world(resp_cmd_router)');
    assert.equal(compileRcrJ.status, 'ok');
    assert.equal(compileRcrJ.artifact.linked_text_len, 3984);
    const rcrBlake3 = compileRcrJ.artifact.linked_text_blake3;

    const chElfPath = path.join(workDir, 'noble-os-chv.elf');
    const chBuild = runCmd(NOBLE_LOWER_BIN, [
      'build-noble-os',
      '--out', chElfPath,
      '--vmm', 'cloud-hypervisor',
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(chBuild.status, 0, `build-noble-os(cloud-hypervisor) failed:\n${chBuild.stdout}\n${chBuild.stderr}`);
    const chBuildJ = parseJsonOrThrow(chBuild.stdout, 'build-noble-os(cloud-hypervisor)');
    assert.equal(chBuildJ.built, true);
    assert.equal(chBuildJ.schema, 'noble-os-pvh/v1');
    assert.equal(chBuildJ.mode, 'noble-os');
    assert.equal(chBuildJ.guest_ip, CH_GUEST_IP);
    assert.equal(chBuildJ.verified_kernels_count, EXPECTED_VERIFIED_SLOTS);
    assert.equal(chBuildJ.verified_total_text_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
    assert.equal(chBuildJ.verified_section_bytes, 8192);
    assert.equal(chBuildJ.resp_cmd_router_text_blake3, rcrBlake3);
    assert.equal(chBuildJ.elf_audit.wx_segments_count, 0);
    assert.ok(chBuildJ.elf_audit.elf_size_bytes < MAX_NOBLE_OS_ELF_BYTES);
    assert.deepEqual(chBuildJ.elf_audit.verified_9slot_exact_match, new Array(9).fill(true));
    const chReadelf = inspectElfWithReadelf(chElfPath);
    const chSlots = buildSlotTable(chBuildJ);

    const qemuElfPath = path.join(workDir, 'noble-os-qemu.elf');
    const qemuBuild = runCmd(NOBLE_LOWER_BIN, [
      'build-noble-os',
      '--out', qemuElfPath,
      '--vmm', 'qemu',
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(qemuBuild.status, 0, `build-noble-os(qemu) failed:\n${qemuBuild.stdout}\n${qemuBuild.stderr}`);
    const qemuBuildJ = parseJsonOrThrow(qemuBuild.stdout, 'build-noble-os(qemu)');
    assert.equal(qemuBuildJ.built, true);
    assert.equal(qemuBuildJ.schema, 'noble-os-pvh/v1');
    assert.equal(qemuBuildJ.mode, 'noble-os');
    assert.equal(qemuBuildJ.guest_ip, '10.0.2.15');
    assert.equal(qemuBuildJ.verified_kernels_count, EXPECTED_VERIFIED_SLOTS);
    assert.equal(qemuBuildJ.verified_total_text_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
    assert.equal(qemuBuildJ.verified_section_bytes, 8192);
    assert.equal(qemuBuildJ.resp_cmd_router_text_blake3, rcrBlake3);
    assert.equal(qemuBuildJ.elf_audit.wx_segments_count, 0);
    assert.ok(qemuBuildJ.elf_audit.elf_size_bytes < MAX_NOBLE_OS_ELF_BYTES);
    assert.deepEqual(qemuBuildJ.elf_audit.verified_9slot_exact_match, new Array(9).fill(true));
    const qemuReadelf = inspectElfWithReadelf(qemuElfPath);
    const qemuSlots = buildSlotTable(qemuBuildJ);

    console.log(
      `  [PASS] Built CH ELF (${chBuildJ.elf_audit.elf_size_bytes} B, blake3=${chBuildJ.elf_audit.elf_blake3.slice(0, 16)}...) + QEMU ELF (${qemuBuildJ.elf_audit.elf_size_bytes} B, blake3=${qemuBuildJ.elf_audit.elf_blake3.slice(0, 16)}...) | 9 verified slots = ${EXPECTED_VERIFIED_EXEC_BYTES} B RX`,
    );

    // ========================================================================
    // STAGE 4: Live Cloud Hypervisor 54.0 Boot + Serial + TCP 2323 + TCP 6379
    // (Executed before Stage 3 PCC so live VMM checks fail fast in ~5s!)
    // ========================================================================
    console.log('\n=== [Stage 4] Live Cloud Hypervisor 54.0 Noble OS (`tap0`, `172.16.2.54` :2323 + :6379) ===');
    const chSerialSock = path.join(workDir, 'chv-serial.sock');
    activeVm = await spawnCloudHypervisorNobleOs(chElfPath, chSerialSock, { withNet: true });
    const stage4Ch = await runLiveNobleOsSuite({
      vm: activeVm,
      vmmLabel: 'Cloud Hypervisor 54.0',
      host: CH_GUEST_IP,
      shellPort: SHELL_PORT,
      respPort: RESP_PORT,
      expectedIp: CH_GUEST_IP,
      expectedSlots: chSlots,
    });
    activeVm = null;
    console.log(
      `  [PASS] Cloud Hypervisor 54.0: boot->ready=${stage4Ch.boot_to_ready_ms}ms | serial+TCP2323+RESP2(13/13)+3-way KV PASS | rx_consume=${stage4Ch.final_net_stats.rx_consume} rx_recycle=${stage4Ch.final_net_stats.rx_recycle} tx_submit=${stage4Ch.final_net_stats.tx_submit} tx_reclaim=${stage4Ch.final_net_stats.tx_reclaim} cksum=${stage4Ch.final_net_stats.cksum} cmd_router=${stage4Ch.final_net_stats.cmd_router} | exit=0`,
    );

    // ========================================================================
    // STAGE 5: Live QEMU 11.1.2 KVM (`disable-legacy=on`) Boot + Serial + TCP 2323 + TCP 6379
    // ========================================================================
    console.log('\n=== [Stage 5] Live QEMU 11.1.2 KVM Noble OS (`disable-legacy=on`, hostfwd :2323 + :6379) ===');
    const qemuShellPort = await allocateEphemeralPort('127.0.0.1');
    const qemuRespPort = await allocateEphemeralPort('127.0.0.1');
    activeVm = await spawnQemuNobleOs(qemuElfPath, { shellPort: qemuShellPort, respPort: qemuRespPort });
    const stage5Qemu = await runLiveNobleOsSuite({
      vm: activeVm,
      vmmLabel: 'QEMU 11.1.2 KVM',
      host: '127.0.0.1',
      shellPort: qemuShellPort,
      respPort: qemuRespPort,
      expectedIp: '10.0.2.15',
      expectedSlots: qemuSlots,
    });
    activeVm = null;
    console.log(
      `  [PASS] QEMU 11.1.2 KVM: boot->ready=${stage5Qemu.boot_to_ready_ms}ms | serial+TCP2323+RESP2(13/13)+3-way KV PASS | rx_consume=${stage5Qemu.final_net_stats.rx_consume} rx_recycle=${stage5Qemu.final_net_stats.rx_recycle} tx_submit=${stage5Qemu.final_net_stats.tx_submit} tx_reclaim=${stage5Qemu.final_net_stats.tx_reclaim} cksum=${stage5Qemu.final_net_stats.cksum} cmd_router=${stage5Qemu.final_net_stats.cmd_router} | exit=0`,
    );

    // ========================================================================
    // STAGE 6 (Part A — In-Guest): Flip 1 Byte in Slot 7 (`virtio_tx_submit_avail`)
    // ========================================================================
    console.log('\n=== [Stage 6A] Live Cloud Hypervisor In-Guest Tamper Control (1-byte flip in Slot 7 virtio_tx_submit_avail) ===');
    const tamperedElfPath = path.join(workDir, 'noble-os-chv-tampered-slot7.elf');
    const tamperedBytes = Buffer.from(fs.readFileSync(chElfPath));
    const slot7Vaddr = chSlots[7].vaddr;
    const slot7FileOffset = vaddrToElfFileOffset(chBuildJ.elf_audit, slot7Vaddr);
    const origByte = tamperedBytes[slot7FileOffset];
    tamperedBytes[slot7FileOffset] = origByte ^ 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedBytes);

    const guestTamperRun = runCmd(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel', tamperedElfPath,
        '--cpus', 'boot=1',
        '--memory', 'size=128M',
        '--serial', 'tty',
        '--console', 'off',
      ],
      { timeout: 15000, killSignal: 'SIGKILL' },
    );
    assert.equal(guestTamperRun.signal, null, `tampered Noble OS killed by signal ${guestTamperRun.signal}`);
    const guestTamperEv = extractEventJson(
      guestTamperRun.stdout,
      'IN_GUEST_RX_HASH_MISMATCH',
      'CH Noble OS Slot 7 tamper',
    );
    assert.equal(guestTamperEv.virtio_tx_submit_hash_match, false);
    assert.equal(guestTamperEv.virtio_tx_reclaim_hash_match, true);
    assert.equal(guestTamperEv.resp_cmd_router_hash_match, true);
    assert.equal(guestTamperEv.resp_index_hash_match, true);
    assert.equal(guestTamperEv.fnv1a_hash_match, true);
    assert.equal(guestTamperEv.bytes_eq_hash_match, true);
    assert.equal(guestTamperEv.cksum_hash_match, true);
    assert.equal(guestTamperEv.virtio_consume_hash_match, true);
    assert.equal(guestTamperEv.virtio_recycle_hash_match, true);
    assert.equal(guestTamperEv.executed_verified_kernels, 0);
    assert.equal(guestTamperRun.stdout.includes('NOBLE_RESP_READY'), false);
    assert.equal(guestTamperRun.stdout.includes('noble_os_ready'), false);
    console.log(
      `  [PASS] In-Guest Slot 7 Tamper (0x${origByte.toString(16).padStart(2, '0')} -> 0x${(origByte ^ 0x01).toString(16).padStart(2, '0')} @ file+0x${slot7FileOffset.toString(16)}): IN_GUEST_RX_HASH_MISMATCH (executed_verified_kernels=0, halted before VirtIO in ${guestTamperRun.wall_ms}ms)`,
    );

    // ========================================================================
    // STAGE 3: Consumer-Owned Independent-Kernel PCC Verification (`9/9` slots on BOTH ELFs)
    //          + `coverage-report` + `check-coverage-gate --require-provenance`
    // ========================================================================
    console.log('\n=== [Stage 3] Consumer-Owned Independent-Kernel PCC Verification (9/9 slots on BOTH CH & QEMU Noble OS ELFs) ===');

    const leafSpecs = chSlots.slice(0, 8);
    const leafManifestPath = path.join(workDir, 'os1-leaf-provenance-manifest.json');
    const chSwStoreDir = path.join(workDir, 'os1-sw-callee-store-ch');
    const qemuSwStoreDir = path.join(workDir, 'os1-sw-callee-store-qemu');

    const runLeafChain = async () => {
      let leafManifestPin = 'absent';
      const chLeafReceiptArgs = [];
      const chLeafReceipts = [];
      const leafBasePins = {};
      const formatPinsCsv = () => {
        const entries = Object.entries(leafBasePins);
        return entries.length > 0 ? entries.map(([mod, hash]) => `${mod}=${hash}`).join(',') : null;
      };

      for (let i = 0; i < leafSpecs.length; i++) {
        const spec = leafSpecs[i];
        const rPath = path.join(workDir, `pcc-os1-ch-slot${i}-${spec.leaf}.json`);
        const rJ = await verifyFinalElfLeafPccAsync({
          leaf: spec.leaf,
          elfPath: chElfPath,
          vaddr: spec.vaddr,
          outPath: rPath,
          oleanDir: leafOleanDir,
          expectedOleanPinsCsv: formatPinsCsv(),
          writeLeafManifestPath: leafManifestPath,
          expectedLeafManifestBlake3: leafManifestPin,
          verifyEnv,
        });
        assert.ok(
          rJ.authenticated_base_olean_pins && Object.keys(rJ.authenticated_base_olean_pins).length > 0,
          `CH Slot ${i} (${spec.leaf}) MUST emit authenticated_base_olean_pins`,
        );
        assert.ok(
          typeof rJ.leaf_manifest_blake3 === 'string' && /^[0-9a-f]{64}$/.test(rJ.leaf_manifest_blake3),
          `CH Slot ${i} (${spec.leaf}) MUST emit 64-hex leaf_manifest_blake3`,
        );
        leafManifestPin = rJ.leaf_manifest_blake3;
        Object.assign(leafBasePins, rJ.authenticated_base_olean_pins);
        assert.equal(rJ.text_size_bytes, spec.size_bytes);
        assert.equal(rJ.text_blake3, spec.blake3);
        chLeafReceipts.push({ slot: i, fn_name: spec.leaf, vaddr: spec.vaddr_hex, receipt: rJ });
        chLeafReceiptArgs.push('--receipt', rPath);
        const ind = rJ.independent_kernel_recheck;
        console.log(
          `  [PASS] CH   Slot ${i} ${spec.leaf.padEnd(26)} (${String(rJ.text_size_bytes).padStart(4)} B @ ${spec.vaddr_hex}): nanoda=${ind.nanoda_ms}ms + paranoid=${ind.leanchecker_paranoid_ms}ms`,
        );
      }

      const leafBasePinsCsv = formatPinsCsv();
      assert.ok(leafBasePinsCsv, 'accumulated leaf authenticated_base_olean_pins MUST be non-empty');

      // Parallel warm independent-kernel verification for all 8 QEMU Noble OS leaf slots
      const qemuLeafPaths = leafSpecs.map((spec, i) =>
        path.join(workDir, `pcc-os1-qemu-slot${i}-${spec.leaf}.json`),
      );
      const qemuLeafRaw = await Promise.all(
        leafSpecs.map((spec, i) =>
          verifyFinalElfLeafPccAsync({
            leaf: spec.leaf,
            elfPath: qemuElfPath,
            vaddr: qemuSlots[i].vaddr,
            outPath: qemuLeafPaths[i],
            oleanDir: leafOleanDir,
            expectedOleanPinsCsv: leafBasePinsCsv,
            verifyEnv,
          }),
        ),
      );
      const qemuLeafReceiptArgs = [];
      const qemuLeafReceipts = [];
      for (let i = 0; i < leafSpecs.length; i++) {
        const spec = qemuSlots[i];
        const rJ = qemuLeafRaw[i];
        assert.equal(rJ.text_size_bytes, spec.size_bytes);
        assert.equal(rJ.text_blake3, spec.blake3);
        qemuLeafReceipts.push({ slot: i, fn_name: spec.leaf, vaddr: spec.vaddr_hex, receipt: rJ });
        qemuLeafReceiptArgs.push('--receipt', qemuLeafPaths[i]);
        const ind = rJ.independent_kernel_recheck;
        console.log(
          `  [PASS] QEMU Slot ${i} ${spec.leaf.padEnd(26)} (${String(rJ.text_size_bytes).padStart(4)} B @ ${spec.vaddr_hex}): nanoda=${ind.nanoda_ms}ms + paranoid=${ind.leanchecker_paranoid_ms}ms`,
        );
      }

      return {
        leafManifestPin,
        leafBasePinsCsv,
        chLeafReceiptArgs,
        chLeafReceipts,
        qemuLeafReceiptArgs,
        qemuLeafReceipts,
      };
    };

    const runStoreWorldChain = async () => {
      const chSlot8Path = path.join(workDir, 'pcc-os1-ch-slot8-resp_cmd_router.json');
      const chSlot8Res = await verifyFinalElfStoreWorldPccAsync({
        ssaPath: ROUTER_SSA_PATH,
        elfPath: chElfPath,
        witnessPath: rcrWitnessPath,
        vaddr: chSlots[8].vaddr,
        outPath: chSlot8Path,
        oleanDir: swOleanDir,
        registerStoreDir: chSwStoreDir,
        expectedDestStoreBlake3: 'absent',
        verifyEnv,
        label: 'CH Noble OS Slot 8 resp_cmd_router',
      });
      const chSlot8Ind = chSlot8Res.receipt.independent_kernel_recheck;
      const chSwStorePin = chSlot8Res.receipt.store_index_blake3;
      assert.ok(typeof chSwStorePin === 'string' && /^[0-9a-f]{64}$/.test(chSwStorePin));
      const swBasePinsCsv = Object.entries(chSlot8Res.receipt.authenticated_base_olean_pins)
        .map(([mod, hash]) => `${mod}=${hash}`)
        .join(',');
      console.log(
        `  [PASS] CH   Slot 8 resp_cmd_router            (3984 B @ ${chSlots[8].vaddr_hex}): nanoda=${chSlot8Ind.nanoda_ms}ms + paranoid=${chSlot8Ind.leanchecker_paranoid_ms}ms`,
      );

      const qemuSlot8Path = path.join(workDir, 'pcc-os1-qemu-slot8-resp_cmd_router.json');
      const qemuSlot8Res = await verifyFinalElfStoreWorldPccAsync({
        ssaPath: ROUTER_SSA_PATH,
        elfPath: qemuElfPath,
        witnessPath: rcrWitnessPath,
        vaddr: qemuSlots[8].vaddr,
        outPath: qemuSlot8Path,
        oleanDir: swOleanDir,
        expectedOleanPinsCsv: swBasePinsCsv,
        registerStoreDir: qemuSwStoreDir,
        expectedDestStoreBlake3: 'absent',
        verifyEnv,
        label: 'QEMU Noble OS Slot 8 resp_cmd_router',
      });
      const qemuSlot8Ind = qemuSlot8Res.receipt.independent_kernel_recheck;
      const qemuSwStorePin = qemuSlot8Res.receipt.store_index_blake3;
      assert.ok(typeof qemuSwStorePin === 'string' && /^[0-9a-f]{64}$/.test(qemuSwStorePin));
      console.log(
        `  [PASS] QEMU Slot 8 resp_cmd_router            (3984 B @ ${qemuSlots[8].vaddr_hex}): nanoda=${qemuSlot8Ind.nanoda_ms}ms + paranoid=${qemuSlot8Ind.leanchecker_paranoid_ms}ms`,
      );

      return {
        chSlot8Path,
        chSlot8Res,
        chSwStorePin,
        qemuSlot8Path,
        qemuSlot8Res,
        qemuSwStorePin,
      };
    };

    const [leafChain, swChain] = await Promise.all([runLeafChain(), runStoreWorldChain()]);

    // Coverage Reports + Provenance Gate on BOTH Noble OS ELFs
    const reportChPath = path.join(workDir, 'coverage-report-os1-ch.json');
    const reportQemuPath = path.join(workDir, 'coverage-report-os1-qemu.json');

    const covChRes = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', chElfPath,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafChain.leafManifestPin,
      '--store-world-callee-store', chSwStoreDir,
      '--expected-store-world-callee-store-blake3', swChain.chSwStorePin,
      ...leafChain.chLeafReceiptArgs,
      '--receipt', swChain.chSlot8Path,
      '--out', reportChPath,
    ]);
    assert.equal(covChRes.status, 0, `coverage-report(CH Noble OS) failed:\n${covChRes.stdout}\n${covChRes.stderr}`);
    const covChJ = parseJsonOrThrow(covChRes.stdout, 'coverage-report(CH Noble OS)');
    assert.equal(covChJ.provenance_verified, true);
    assert.equal(covChJ.verified_exec_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
    assert.equal(covChJ.verified_functions.length, EXPECTED_VERIFIED_SLOTS);

    const covQemuRes = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', qemuElfPath,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafChain.leafManifestPin,
      '--store-world-callee-store', qemuSwStoreDir,
      '--expected-store-world-callee-store-blake3', swChain.qemuSwStorePin,
      ...leafChain.qemuLeafReceiptArgs,
      '--receipt', swChain.qemuSlot8Path,
      '--out', reportQemuPath,
    ]);
    assert.equal(covQemuRes.status, 0, `coverage-report(QEMU Noble OS) failed:\n${covQemuRes.stdout}\n${covQemuRes.stderr}`);
    const covQemuJ = parseJsonOrThrow(covQemuRes.stdout, 'coverage-report(QEMU Noble OS)');
    assert.equal(covQemuJ.provenance_verified, true);
    assert.equal(covQemuJ.verified_exec_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
    assert.equal(covQemuJ.verified_functions.length, EXPECTED_VERIFIED_SLOTS);

    const gateChRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', reportChPath,
      '--baseline', reportChPath,
      '--require-verified-slots', String(EXPECTED_VERIFIED_SLOTS),
      '--min-verified-exec-bytes', String(EXPECTED_VERIFIED_EXEC_BYTES),
      '--require-provenance',
    ]);
    assert.equal(gateChRes.status, 0, `check-coverage-gate(CH Noble OS) failed:\n${gateChRes.stdout}\n${gateChRes.stderr}`);
    const gateChJ = parseJsonOrThrow(gateChRes.stdout, 'check-coverage-gate(CH Noble OS)');
    assert.equal(gateChJ.passed, true);

    const gateQemuRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', reportQemuPath,
      '--baseline', reportQemuPath,
      '--require-verified-slots', String(EXPECTED_VERIFIED_SLOTS),
      '--min-verified-exec-bytes', String(EXPECTED_VERIFIED_EXEC_BYTES),
      '--require-provenance',
    ]);
    assert.equal(gateQemuRes.status, 0, `check-coverage-gate(QEMU Noble OS) failed:\n${gateQemuRes.stdout}\n${gateQemuRes.stderr}`);
    const gateQemuJ = parseJsonOrThrow(gateQemuRes.stdout, 'check-coverage-gate(QEMU Noble OS)');
    assert.equal(gateQemuJ.passed, true);

    console.log(
      `  [PASS] Coverage Reports: CH (verified=${covChJ.verified_exec_bytes} B / total=${covChJ.total_exec_bytes} B, provenance_verified=true) | QEMU (verified=${covQemuJ.verified_exec_bytes} B / total=${covQemuJ.total_exec_bytes} B, provenance_verified=true)`,
    );

    // ========================================================================
    // STAGE 6 (Part B — Host PCC): `verify-leaf-pcc` rejects tampered Slot 7
    // ========================================================================
    console.log('\n=== [Stage 6B] Host noble-pcc Tamper Control (Slot 7 virtio_tx_submit_avail) ===');
    const hostTamperRes = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-leaf-pcc',
        '--leaf', 'virtio_tx_submit_avail',
        '--elf', tamperedElfPath,
        '--vaddr', chSlots[7].vaddr_hex,
        '--proof-dir', PROOF_DIR,
        '--olean-dir', leafOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3', leafChain.leafBasePinsCsv,
        '--lean-bin', LEAN_BIN,
      ],
      { env: verifyEnv },
    );
    assert.notEqual(hostTamperRes.status, 0, 'verify-leaf-pcc MUST reject tampered Slot 7');
    const hostTamperJ = parseJsonOrThrow(hostTamperRes.stdout, 'verify-leaf-pcc(tamper slot7)');
    assert.equal(hostTamperJ.verified, false);
    assert.equal(
      hostTamperJ.error_code,
      'E_PCC_LEAF_BYTES_MISMATCH',
      `Expected E_PCC_LEAF_BYTES_MISMATCH, got ${hostTamperJ.error_code}`,
    );
    console.log(`  [PASS] Host verify-leaf-pcc rejected tampered Slot 7 with ${hostTamperJ.error_code}`);

    // Verify zero `.olean` files polluted `verification/gpu-lower/proofs/`
    const leakedOleans = listOleansInProofDir(PROOF_DIR);
    assert.equal(
      leakedOleans.length,
      0,
      `Found forbidden .olean files in ${PROOF_DIR}: ${leakedOleans.join(', ')}`,
    );

    // ========================================================================
    // Write Canonical OS-1 Noble OS Live Verification Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-os1-live-chv-receipt/v1',
      milestone: 'OS-1',
      status: 'PASS',
      git_commit: gitCommit,
      git_dirty: gitDirty,
      noble_pcc_sha256: noblePccSha256,
      noble_lower_sha256: nobleLowerSha256,
      generated_at_utc: new Date().toISOString(),
      total_wall_ms: Number((performance.now() - tStart).toFixed(2)),
      host_environment: {
        kvm_available: true,
        cloud_hypervisor_version: chVer,
        qemu_version: qemuVer,
        tap_interface: CH_TAP_NAME,
        guest_ip_chv: CH_GUEST_IP,
        proof_dir_olean_count: leakedOleans.length,
      },
      stage1_verus_tcb_core: {
        script: 'scripts/verify-verus.sh',
        verified_count: verusVerified,
        errors_count: verusErrors,
        wall_ms: verusRes.wall_ms,
        modules: expectedCoreModules.map((m) => `crates/noble-pcc-core/src/${m}`),
      },
      stage2_noble_os_pvh_builds: {
        cloud_hypervisor: {
          schema: chBuildJ.schema,
          mode: chBuildJ.mode,
          guest_ip: chBuildJ.guest_ip,
          gateway_ip: chBuildJ.gateway_ip,
          c_opt_flag: chBuildJ.c_opt_flag,
          elf_size_bytes: chBuildJ.elf_audit.elf_size_bytes,
          elf_blake3: chBuildJ.elf_audit.elf_blake3,
          verified_kernels_count: chBuildJ.verified_kernels_count,
          verified_exec_bytes: chBuildJ.verified_total_text_bytes,
          verified_section_bytes: chBuildJ.verified_section_bytes,
          verified_section_vaddr: chBuildJ.elf_audit.verified_section_vaddr_hex,
          readelf_audit: chReadelf,
          slots: chSlots,
        },
        qemu_kvm: {
          schema: qemuBuildJ.schema,
          mode: qemuBuildJ.mode,
          guest_ip: qemuBuildJ.guest_ip,
          gateway_ip: qemuBuildJ.gateway_ip,
          c_opt_flag: qemuBuildJ.c_opt_flag,
          elf_size_bytes: qemuBuildJ.elf_audit.elf_size_bytes,
          elf_blake3: qemuBuildJ.elf_audit.elf_blake3,
          verified_kernels_count: qemuBuildJ.verified_kernels_count,
          verified_exec_bytes: qemuBuildJ.verified_total_text_bytes,
          verified_section_bytes: qemuBuildJ.verified_section_bytes,
          verified_section_vaddr: qemuBuildJ.elf_audit.verified_section_vaddr_hex,
          readelf_audit: qemuReadelf,
          slots: qemuSlots,
        },
      },
      stage3_pcc_independent_kernel_verification: {
        trust_model: UNIFIED_TRUST_MODEL,
        nanoda_stack_size_bytes: STRICT_NANODA_STACK_BYTES,
        leaf_manifest_blake3: leafChain.leafManifestPin,
        cloud_hypervisor: {
          verified_slots: EXPECTED_VERIFIED_SLOTS,
          verified_exec_bytes: covChJ.verified_exec_bytes,
          total_exec_bytes: covChJ.total_exec_bytes,
          unverified_text_bytes: covChJ.unverified_text_bytes,
          provenance_verified: covChJ.provenance_verified,
          gate_passed: gateChJ.passed,
          sw_store_index_blake3: swChain.chSwStorePin,
          coverage_report: sanitizeReceiptPaths(covChJ),
          leaf_slots: sanitizeReceiptPaths(leafChain.chLeafReceipts),
          slot8_resp_cmd_router: {
            vaddr: chSlots[8].vaddr_hex,
            wall_ms: swChain.chSlot8Res.wall_ms,
            receipt: sanitizeReceiptPaths(swChain.chSlot8Res.receipt),
          },
        },
        qemu_kvm: {
          verified_slots: EXPECTED_VERIFIED_SLOTS,
          verified_exec_bytes: covQemuJ.verified_exec_bytes,
          total_exec_bytes: covQemuJ.total_exec_bytes,
          unverified_text_bytes: covQemuJ.unverified_text_bytes,
          provenance_verified: covQemuJ.provenance_verified,
          gate_passed: gateQemuJ.passed,
          sw_store_index_blake3: swChain.qemuSwStorePin,
          coverage_report: sanitizeReceiptPaths(covQemuJ),
          leaf_slots: sanitizeReceiptPaths(leafChain.qemuLeafReceipts),
          slot8_resp_cmd_router: {
            vaddr: qemuSlots[8].vaddr_hex,
            wall_ms: swChain.qemuSlot8Res.wall_ms,
            receipt: sanitizeReceiptPaths(swChain.qemuSlot8Res.receipt),
          },
        },
      },
      stage4_live_cloud_hypervisor: stage4Ch,
      stage5_live_qemu_kvm: stage5Qemu,
      stage6_tamper_negative_controls: {
        target_slot: 7,
        target_leaf: 'virtio_tx_submit_avail',
        target_vaddr: chSlots[7].vaddr_hex,
        file_offset_hex: `0x${slot7FileOffset.toString(16)}`,
        byte_flip: `0x${origByte.toString(16).padStart(2, '0')} -> 0x${(origByte ^ 0x01).toString(16).padStart(2, '0')}`,
        host_verify_leaf_pcc: {
          rejected: true,
          error_code: hostTamperJ.error_code,
          verified: hostTamperJ.verified,
        },
        in_guest_cloud_hypervisor: {
          halted_before_virtio: true,
          wall_ms: guestTamperRun.wall_ms,
          event: guestTamperEv,
        },
      },
    };

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
      console.log(
        `\n=== OS-1 PASS: Noble OS live on Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM | 150 Verus + 9/9 PCC (4,954 B) | Wrote ${RECEIPT_PATH} ===`,
      );
    } else {
      console.log('\n=== OS-1 PASS (--no-write-receipt) ===');
    }
  } finally {
    if (activeVm) await activeVm.kill();
    fs.rmSync(workDir, { recursive: true, force: true });
    fs.rmSync(oleanRoot, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('OS-1 VERIFICATION FAILED:', err);
  process.exit(1);
});
