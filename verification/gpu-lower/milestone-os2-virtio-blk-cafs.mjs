#!/usr/bin/env bun
/**
 * Milestone OS-2 Phase 2: VirtIO-blk + BLAKE3 Content-Addressed FS (CAFS) Live Verification Harness
 *
 * Verifies all 6 stages end-to-end on Cloud Hypervisor 54.0 (`tap0`) and QEMU 11.1.2 KVM:
 *   - Stage 1: Verus `#![no_std]` TCB Core Gate (`./scripts/verify-verus.sh`, >= 194 verified, 0 errors,
 *              incl. `linear_ring.rs` + `ca_fs.rs`)
 *   - Stage 2: Build OS-2 Noble OS PVH ELFs (`cloud-hypervisor` & `qemu`): 9 verified slots (4,954 B RX),
 *              0 W+X PT_LOADs, Xen PVH note, `.text.noble_verified` AX
 *   - Stage 3: Consumer-Owned Independent-Kernel PCC Verification (`9/9` slots on BOTH ELFs:
 *              8 leaf slots via `verify-leaf-pcc --independent-kernel` + Slot 8 `resp_cmd_router` via
 *              `verify-store-world-pcc --independent-kernel`) + `coverage-report --require-independent-kernel`
 *              + `check-coverage-gate --require-provenance` (oleans in /tmp/noble-os2-oleans only)
 *   - Stage 4: Live Cloud Hypervisor 54.0 (`tap0`, 172.16.2.54) + 4 MiB raw VirtIO-blk disk:
 *              Boot 1 fresh disk (auto-mkfs, writes, ls, cat, blk:info, sys:rings, TCP 2323 + RESP2),
 *              Boot 2 reboot persistence (fs_files=2, byte-exact), Boot 3 1-bit flip in Block 8 ->
 *              `ERR_CAFS_CORRUPT` fail-closed while untouched `cfg.txt` still reads cleanly
 *   - Stage 5: Live QEMU 11.1.2 KVM (`virtio-blk-pci,disable-legacy=on`) persistence + 1-bit tamper,
 *              plus cross-VMM disk interop (CH reads QEMU disk; QEMU reads tampered CH disk)
 *   - Stage 6: Committed receipt with zero host-local paths
 *
 * Generates:
 *   verification/gpu-lower/receipts/os2-virtio-blk-cafs-receipt.json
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
  '/tmp/noble-target-os2-verify/release/noble-lower',
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', 'noble-lower') : null,
]);
const NOBLE_PCC_BIN = resolveBin('NOBLE_PCC_BIN', [
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-pcc') : null,
  '/tmp/noble-target-os2-verify/release/noble-pcc',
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
const LLD_BIN = resolveBin('NOBLE_LLD_BIN', [
  path.join(LEAN_STORE_DIR, 'bin', 'ld.lld'),
  '/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/ld.lld',
]);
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
const OS2_OLEAN_ROOT = '/tmp/noble-os2-oleans';
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'os2-virtio-blk-cafs-receipt.json',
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

async function spawnCloudHypervisorNobleOs(elfPath, sockPath, { withNet = true, diskPath = null } = {}) {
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
  if (diskPath) {
    // Cloud Hypervisor 54.0 requires an explicit image_type for --disk.
    args.push('--disk', `path=${diskPath},image_type=raw`);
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

async function spawnQemuNobleOs(elfPath, { shellPort, respPort, diskPath = null }) {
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
  if (diskPath) {
    args.push(
      '-drive', `file=${diskPath},format=raw,if=none,id=d0`,
      '-device', 'virtio-blk-pci,drive=d0,disable-legacy=on',
    );
  }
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

// ============================================================================
// OS-2: VirtIO-blk + BLAKE3 Content-Addressed FS (CAFS) helpers
// ============================================================================

const EXPECTED_SIPS = 7;
const EXPECTED_SCHEMES = ['tty', 'sys', 'net', 'kv', 'proc', 'blk', 'fs'];
const EXPECTED_SIP_NAMES = ['kernel', 'ttyd', 'netd', 'kvd', 'shd', 'blkd', 'fsd'];
const DISK_SIZE_BYTES = 4 * 1024 * 1024;
const DISK_SECTORS = DISK_SIZE_BYTES / 512;
const CAFS_BLOCK_SIZE = 4096;
const CAFS_DATA_START_BLOCK = 8;
const CAFS_MAGIC_LE = Buffer.from('SFACLBON', 'ascii'); // u64 LE 0x4E4F424C43414653 ("NOBLCAFS")
const TAMPER_BLOCK = 8;
const TAMPER_OFFSET = TAMPER_BLOCK * CAFS_BLOCK_SIZE; // 32768
const TAMPER_XOR = 0x01;

const HELLO_NAME = 'hello.txt';
const HELLO_TEXT = 'noble_os_persistent_cafs';
const CFG_NAME = 'cfg.txt';
const CFG_TEXT = 'ring0_pcc_sip_v2';
const QEMU_FILE_NAME = 'qemu_file.txt';
const QEMU_FILE_TEXT = 'qemu_kvm_virtio_blk_pci_cafs';

const B3SUM_BIN = resolveBin('NOBLE_B3SUM_BIN', [
  '/run/current-system/sw/bin/b3sum',
  '/nix/store/0by3mqkn4gk970s8h0ns546jcm8hfl7w-b3sum-1.8.7/bin/b3sum',
]);

function hostBlake3Hex(text) {
  const res = spawnSync(B3SUM_BIN, ['--no-names'], { input: Buffer.from(text, 'utf8'), encoding: 'utf8' });
  assert.equal(res.status, 0, `b3sum failed: ${res.stderr}`);
  const hex = res.stdout.trim();
  assert.match(hex, /^[0-9a-f]{64}$/);
  return hex;
}

function createSparseRawDisk(diskPath) {
  try {
    fs.unlinkSync(diskPath);
  } catch {}
  fs.writeFileSync(diskPath, Buffer.alloc(0));
  fs.truncateSync(diskPath, DISK_SIZE_BYTES);
  const st = fs.statSync(diskPath);
  assert.equal(st.size, DISK_SIZE_BYTES);
  return { size_bytes: st.size, allocated_bytes_at_create: st.blocks * 512 };
}

function readDiskRange(diskPath, offset, len) {
  const fd = fs.openSync(diskPath, 'r');
  try {
    const buf = Buffer.alloc(len);
    const n = fs.readSync(fd, buf, 0, len, offset);
    assert.equal(n, len, `short read of ${diskPath} @ ${offset}`);
    return buf;
  } finally {
    fs.closeSync(fd);
  }
}

function flipDiskBit(diskPath, offset, xorMask) {
  const fd = fs.openSync(diskPath, 'r+');
  try {
    const b = Buffer.alloc(1);
    assert.equal(fs.readSync(fd, b, 0, 1, offset), 1);
    const orig = b[0];
    b[0] = orig ^ xorMask;
    assert.equal(fs.writeSync(fd, b, 0, 1, offset), 1);
    fs.fsyncSync(fd);
    return {
      block: Math.floor(offset / CAFS_BLOCK_SIZE),
      offset,
      offset_hex: `0x${offset.toString(16)}`,
      xor_mask: `0x${xorMask.toString(16).padStart(2, '0')}`,
      bits_flipped: 1,
      byte_before: `0x${orig.toString(16).padStart(2, '0')}`,
      byte_after: `0x${b[0].toString(16).padStart(2, '0')}`,
    };
  } finally {
    fs.closeSync(fd);
  }
}

/** Host-side, VMM-independent inspection of the raw CAFS image (superblock magic + plaintext data blocks). */
function inspectDiskOnHost(diskPath, expectedFiles) {
  const sb = readDiskRange(diskPath, 0, 16);
  const magicOk = sb.subarray(0, 8).equals(CAFS_MAGIC_LE);
  assert.ok(magicOk, `CAFS superblock magic missing on host image: ${sb.subarray(0, 8).toString('hex')}`);
  const blocks = {};
  for (const f of expectedFiles) {
    const raw = readDiskRange(diskPath, f.block * CAFS_BLOCK_SIZE, Buffer.byteLength(f.text));
    blocks[f.name] = { block: f.block, plaintext_match: raw.toString('utf8') === f.text };
    assert.ok(blocks[f.name].plaintext_match, `host image block ${f.block} does not contain ${f.name} bytes`);
  }
  return { superblock_magic_ok: magicOk, size_bytes: fs.statSync(diskPath).size, data_blocks: blocks };
}

function assertOs2BootJson(osReadyJson, respReadyJson, { label, expectNet, expectFsFiles }) {
  assert.equal(osReadyJson.event, 'noble_os_ready');
  assert.equal(osReadyJson.os, 'NobleOS');
  assert.equal(osReadyJson.idt_entries, 256);
  assert.equal(osReadyJson.sips, EXPECTED_SIPS, `${label}: sips`);
  assert.deepEqual(osReadyJson.schemes, EXPECTED_SCHEMES, `${label}: schemes`);
  assert.equal(osReadyJson.verified_kernels, EXPECTED_VERIFIED_SLOTS);
  assert.equal(osReadyJson.verified_exec_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
  assert.equal(osReadyJson.arena_disjoint_ok, 1, `${label}: arena_disjoint_ok`);
  assert.equal(osReadyJson.shell_tcp_port, SHELL_PORT);
  assert.equal(osReadyJson.resp_tcp_port, RESP_PORT);
  assert.equal(osReadyJson.net_ready, expectNet, `${label}: net_ready`);
  assert.equal(osReadyJson.blk_ready, true, `${label}: blk_ready MUST be true`);
  assert.equal(osReadyJson.blk_sectors, DISK_SECTORS, `${label}: blk_sectors`);
  assert.equal(osReadyJson.fs_mounted, true, `${label}: fs_mounted MUST be true`);
  assert.equal(osReadyJson.fs_files, expectFsFiles, `${label}: fs_files`);
  assert.equal(respReadyJson.verified_kernels_count, 9);
  assert.equal(respReadyJson.in_guest_9slot_rx_blake3_verified, true);
  assert.equal(respReadyJson.cr0_wp, 1);
  assert.equal(respReadyJson.efer_nxe, 1);
  assert.equal(respReadyJson.wx_4kb_pagetables, true);
}

function parseBlkInfo(text) {
  const out = {};
  for (const tok of text.trim().split(/\s+/)) {
    const eq = tok.indexOf('=');
    if (eq > 0) out[tok.slice(0, eq)] = Number(tok.slice(eq + 1));
  }
  for (const k of ['ready', 'sectors', 'reads', 'writes', 'errors']) {
    assert.ok(Number.isFinite(out[k]), `blk:info missing ${k}: ${text}`);
  }
  return out;
}

function parseFsList(text) {
  const lines = text.split('\n').map((l) => l.trim()).filter(Boolean);
  assert.ok(lines[0] && lines[0].startsWith('NAME'), `fs: listing header missing:\n${text}`);
  return lines.slice(1).map((l) => {
    const [name, bytes, block, b3_16] = l.split(/\s+/);
    return { name, bytes: Number(bytes), block: Number(block), blake3_16: b3_16 };
  });
}

function assertWriteOk(out, name, text) {
  const m = out.trim().match(/^OK (\S+) (\d+)B blake3=([0-9a-f]{64})$/);
  assert.ok(m, `unexpected write output for ${name}: ${out}`);
  assert.equal(m[1], name);
  assert.equal(Number(m[2]), Buffer.byteLength(text));
  const hostB3 = hostBlake3Hex(text);
  assert.equal(m[3], hostB3, `in-guest BLAKE3 for ${name} != host b3sum`);
  return { name, bytes: Number(m[2]), guest_blake3: m[3], host_b3sum_blake3: hostB3, blake3_match: true };
}

async function bootOs2(vm, { label, expectNet, expectFsFiles }) {
  const { readyMs, respReadyJson, osReadyJson } = await vm.waitForBootReady(20000);
  assertOs2BootJson(osReadyJson, respReadyJson, { label, expectNet, expectFsFiles });
  return { readyMs, osReadyJson };
}

async function shutdownOs2(vm, label) {
  const { exitCode, shutdownJson } = await vm.shutdownViaSerial(10000);
  assert.equal(exitCode, 0, `${label}: shutdown exit`);
  assert.equal(shutdownJson.serve_rc, 0);
  return { exit_code: exitCode, serve_rc: shutdownJson.serve_rc };
}

/** Boot 1 (fresh disk): auto-format, writes, ls, cat, blk:info, sys:rings, TCP 2323 + RESP2. */
async function runChBoot1({ vm, host, expectedSlots }) {
  const label = 'CH Boot 1 (fresh disk)';
  const { readyMs, osReadyJson } = await bootOs2(vm, { label, expectNet: true, expectFsFiles: 0 });
  const serial = {};

  serial.uname = await vm.execSerial('uname');
  assert.ok(serial.uname.includes('NobleOS 0.1.0 x86_64 PVH Ring-0 PCC-SIP'), serial.uname);
  serial.ps = await vm.execSerial('ps');
  for (const s of EXPECTED_SIP_NAMES) assert.ok(serial.ps.includes(s), `${label} ps missing ${s}:\n${serial.ps}`);
  serial.schemes = await vm.execSerial('schemes');
  for (const s of EXPECTED_SCHEMES) assert.ok(serial.schemes.includes(`${s}:`), `${label} schemes missing ${s}:`);

  serial.verify = await vm.execSerial('verify');
  assert.ok(serial.verify.includes('verified_slots=9/9'), `${label} verify missing 9/9`);
  for (const slot of expectedSlots) {
    assert.ok(
      serial.verify.includes(`slot[${slot.slot}] ${slot.leaf} blake3=${slot.blake3}`),
      `${label} verify missing exact BLAKE3 for slot[${slot.slot}]`,
    );
  }

  serial.write_hello = await vm.execSerial(`write ${HELLO_NAME} ${HELLO_TEXT}`);
  const writeHello = assertWriteOk(serial.write_hello, HELLO_NAME, HELLO_TEXT);
  serial.write_cfg = await vm.execSerial(`write ${CFG_NAME} ${CFG_TEXT}`);
  const writeCfg = assertWriteOk(serial.write_cfg, CFG_NAME, CFG_TEXT);

  serial.ls = await vm.execSerial('ls');
  const lsEntries = parseFsList(serial.ls);
  assert.equal(lsEntries.length, 2, `${label} ls expected 2 entries:\n${serial.ls}`);
  const lsHello = lsEntries.find((e) => e.name === HELLO_NAME);
  const lsCfg = lsEntries.find((e) => e.name === CFG_NAME);
  assert.ok(lsHello && lsCfg, `${label} ls missing files:\n${serial.ls}`);
  assert.equal(lsHello.bytes, HELLO_TEXT.length);
  assert.equal(lsHello.block, CAFS_DATA_START_BLOCK);
  assert.equal(lsHello.blake3_16, writeHello.guest_blake3.slice(0, 16));
  assert.equal(lsCfg.bytes, CFG_TEXT.length);
  assert.equal(lsCfg.block, CAFS_DATA_START_BLOCK + 1);
  assert.equal(lsCfg.blake3_16, writeCfg.guest_blake3.slice(0, 16));

  serial.cat_hello = await vm.execSerial(`cat fs:${HELLO_NAME}`);
  assert.equal(serial.cat_hello.trim(), HELLO_TEXT);

  serial.blk_info = await vm.execSerial('cat blk:info');
  const blk = parseBlkInfo(serial.blk_info);
  assert.equal(blk.ready, 1);
  assert.equal(blk.sectors, DISK_SECTORS);
  assert.ok(blk.writes > 0, `${label} blk:info writes must be > 0: ${serial.blk_info}`);
  assert.ok(blk.reads > 0, `${label} blk:info reads must be > 0: ${serial.blk_info}`);
  assert.equal(blk.errors, 0, `${label} blk:info errors must be 0: ${serial.blk_info}`);

  serial.sys_rings = await vm.execSerial('cat sys:rings');
  const rings = parseKeyValueLines(serial.sys_rings.replace(/ /g, '\n'));
  assert.equal(rings.owner_conserved, '1', `${label} sys:rings owner_conserved!=1: ${serial.sys_rings}`);
  assert.ok(Number(rings.produced) > 0 && rings.produced === rings.consumed, `${label} ring produced/consumed: ${serial.sys_rings}`);
  assert.equal(rings.in_flight, '0');

  serial.sys_info = await vm.execSerial('cat sys:info');
  const sysInfo = parseKeyValueLines(serial.sys_info);
  assert.equal(sysInfo.arena_disjoint_ok, '1');
  assert.equal(sysInfo.exception_count, '0');
  assert.equal(sysInfo.cr0_wp, '1');
  assert.equal(sysInfo.efer_nxe, '1');

  // Concurrent TCP 2323 shell reads persistent fs:
  const tcp = {};
  const tcpShell = await TcpShellClient.connectWithRetry(host, SHELL_PORT, 10000);
  try {
    tcp.cat_cfg = await tcpShell.exec(`cat fs:${CFG_NAME}`);
    assert.equal(tcp.cat_cfg.trim(), CFG_TEXT, `${label} TCP 2323 cat fs:${CFG_NAME}`);
    tcp.ls = await tcpShell.exec('ls');
    assert.equal(parseFsList(tcp.ls).length, 2);
    tcp.exit = await tcpShell.exit();
    assert.ok(tcp.exit.includes('bye'));
  } finally {
    tcpShell.close();
  }

  // Concurrent TCP 6379 RESP2
  const resp = {};
  const respClient = await connectRespWithRetry(host, RESP_PORT, 10000);
  try {
    const rPing = await respClient.command('PING');
    assert.deepEqual(rPing, { type: 'simple', value: 'PONG' });
    resp.ping = rPing.value;
    const rSet = await respClient.command('SET', 'os2_k', 'from_6379_os2');
    assert.deepEqual(rSet, { type: 'simple', value: 'OK' });
    resp.set = rSet.value;
    const rGet = await respClient.command('GET', 'os2_k');
    assert.equal(rGet.type, 'bulk');
    resp.get = rGet.value.toString('utf8');
    assert.equal(resp.get, 'from_6379_os2');
  } finally {
    respClient.close();
  }
  serial.get_os2_k = await vm.execSerial('get os2_k');
  assert.equal(serial.get_os2_k.trim(), 'from_6379_os2');

  serial.net_stats = await vm.execSerial('cat net:stats');
  const netStats = parseKeyValueLines(serial.net_stats);
  assert.equal(netStats.net_ready, '1');
  assert.equal(netStats.ip, CH_GUEST_IP);

  const clean = await shutdownOs2(vm, label);
  return {
    boot_to_ready_ms: readyMs,
    noble_os_ready: osReadyJson,
    writes: [writeHello, writeCfg],
    ls: lsEntries,
    cat_hello: serial.cat_hello.trim(),
    blk_info: blk,
    sys_rings: rings,
    tcp_2323: { cat_cfg: tcp.cat_cfg.trim(), ls_entries: 2, exit: tcp.exit },
    tcp_6379_resp2: resp,
    serial_get_os2_k_from_6379: serial.get_os2_k.trim(),
    verify_9_of_9_blake3_matched: true,
    net_stats: { rx_frames: Number(netStats.rx_frames), tx_frames: Number(netStats.tx_frames) },
    clean_shutdown: clean,
  };
}

/** Persistence reboot: assert fs_files on boot and exact file contents. */
async function runPersistenceBoot({ vm, label, expectNet, files }) {
  const { readyMs, osReadyJson } = await bootOs2(vm, { label, expectNet, expectFsFiles: files.length });
  const ls = parseFsList(await vm.execSerial('ls'));
  assert.equal(ls.length, files.length, `${label} ls count`);
  const reads = {};
  for (const f of files) {
    const out = (await vm.execSerial(`cat fs:${f.name}`)).trim();
    assert.equal(out, f.text, `${label} cat fs:${f.name}`);
    reads[f.name] = out;
  }
  const blk = parseBlkInfo(await vm.execSerial('cat blk:info'));
  assert.equal(blk.errors, 0);
  const clean = await shutdownOs2(vm, label);
  return { boot_to_ready_ms: readyMs, fs_mounted: osReadyJson.fs_mounted, fs_files: osReadyJson.fs_files, ls, reads, blk_info: blk, clean_shutdown: clean };
}

/** Tamper reboot: corrupted file FAILS CLOSED with ERR_CAFS_CORRUPT, untouched files still read. */
async function runTamperBoot({ vm, label, expectNet, expectFsFiles, corruptName, intactFiles }) {
  const { readyMs, osReadyJson } = await bootOs2(vm, { label, expectNet, expectFsFiles });
  const corruptOut = (await vm.execSerial(`cat fs:${corruptName}`)).trim();
  assert.equal(corruptOut, 'ERR_CAFS_CORRUPT', `${label}: cat fs:${corruptName} MUST fail closed, got: ${corruptOut}`);
  const intact = {};
  for (const f of intactFiles) {
    const out = (await vm.execSerial(`cat fs:${f.name}`)).trim();
    assert.equal(out, f.text, `${label}: untouched fs:${f.name} MUST still read cleanly`);
    intact[f.name] = out;
  }
  // Re-read the corrupted file: still fails closed (no caching of tampered bytes).
  const corruptOut2 = (await vm.execSerial(`cat fs:${corruptName}`)).trim();
  assert.equal(corruptOut2, 'ERR_CAFS_CORRUPT');
  const blk = parseBlkInfo(await vm.execSerial('cat blk:info'));
  assert.equal(blk.errors, 0, `${label}: tamper must be detected cryptographically, not as an I/O error`);
  const clean = await shutdownOs2(vm, label);
  return {
    boot_to_ready_ms: readyMs,
    fs_mounted: osReadyJson.fs_mounted,
    fs_files: osReadyJson.fs_files,
    corrupted_file: corruptName,
    corrupted_read: corruptOut,
    corrupted_reread: corruptOut2,
    intact_reads: intact,
    blk_info: blk,
    clean_shutdown: clean,
  };
}

async function main() {
  const tStart = performance.now();

  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing noble-lower at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `Missing noble-pcc at ${NOBLE_PCC_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35 at ${LEAN_BIN}`);
  assert.ok(fs.existsSync(LLD_BIN), `Missing ld.lld at ${LLD_BIN}`);
  assert.ok(fs.existsSync(B3SUM_BIN), `Missing b3sum at ${B3SUM_BIN}`);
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

  const workDir = fs.mkdtempSync('/tmp/noble-os2-work-');
  const oleanRoot = OS2_OLEAN_ROOT;
  fs.rmSync(oleanRoot, { recursive: true, force: true });
  fs.mkdirSync(oleanRoot, { mode: 0o700 });
  const privateCacheDir = path.join(oleanRoot, 'private_olean_cache');
  const leafOleanDir = path.join(oleanRoot, 'leaf_oleans');
  const swOleanDir = path.join(oleanRoot, 'sw_oleans');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  fs.mkdirSync(leafOleanDir, { mode: 0o700 });
  fs.mkdirSync(swOleanDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  let activeVm = null;
  const bootVm = async (vm) => {
    activeVm = vm;
    return vm;
  };

  try {
    // ========================================================================
    // STAGE 1: Verus `#![no_std]` TCB Core Gate
    // ========================================================================
    console.log('\n=== [Stage 1] Verus #![no_std] TCB Core Gate (./scripts/verify-verus.sh) ===');
    const verusCoreDir = path.join(REPO_ROOT, 'crates', 'noble-pcc-core', 'src');
    const expectedCoreModules = [
      'cap_arena.rs',
      'elf64_loader.rs',
      'interval_math.rs',
      'extent_math.rs',
      'linear_ring.rs',
      'ca_fs.rs',
      'lib.rs',
    ];
    for (const mod of expectedCoreModules) {
      assert.ok(fs.existsSync(path.join(verusCoreDir, mod)), `Missing Verus core module crates/noble-pcc-core/src/${mod}`);
    }
    const verusRes = runCmd(VERUS_SCRIPT_PATH, [], { cwd: REPO_ROOT });
    assert.equal(verusRes.status, 0, `./scripts/verify-verus.sh failed:\n${verusRes.stdout}\n${verusRes.stderr}`);
    const verusMatch = verusRes.stdout.match(/verification results::\s*(\d+)\s+verified,\s*(\d+)\s+errors/);
    assert.ok(verusMatch, `Could not parse Verus summary:\n${verusRes.stdout}`);
    const verusVerified = Number(verusMatch[1]);
    const verusErrors = Number(verusMatch[2]);
    assert.equal(verusErrors, 0);
    assert.ok(verusVerified >= 194, `Expected >= 194 Verus verified items, got ${verusVerified}`);
    console.log(`  [PASS] Verus noble-pcc-core: ${verusVerified} verified, ${verusErrors} errors (${verusRes.wall_ms}ms)`);

    // ========================================================================
    // STAGE 2: Build OS-2 Noble OS PVH ELFs (`cloud-hypervisor` & `qemu`)
    // ========================================================================
    console.log('\n=== [Stage 2] Build OS-2 Noble OS PVH ELFs (cloud-hypervisor & qemu) + resp_cmd_router witness ===');
    const rcrSoPath = path.join(workDir, 'resp_cmd_router.so');
    const rcrWitnessPath = path.join(workDir, 'resp_cmd_router.witness.json');
    const compileRcr = runCmd(
      NOBLE_LOWER_BIN,
      ['compile-store-world', '--ssa', ROUTER_SSA_PATH, '--out-elf', rcrSoPath, '--out-witness', rcrWitnessPath],
      { env: verifyEnv },
    );
    assert.equal(compileRcr.status, 0, `compile-store-world failed:\n${compileRcr.stdout}\n${compileRcr.stderr}`);
    const compileRcrJ = parseJsonOrThrow(compileRcr.stdout, 'compile-store-world(resp_cmd_router)');
    assert.equal(compileRcrJ.status, 'ok');
    assert.equal(compileRcrJ.artifact.linked_text_len, 3984);
    const rcrBlake3 = compileRcrJ.artifact.linked_text_blake3;

    const buildOs = (vmm, outPath, expectedIp) => {
      const res = runCmd(NOBLE_LOWER_BIN, [
        'build-noble-os', '--out', outPath, '--vmm', vmm, '--clang', CLANG_BIN, '--lld', LLD_BIN,
      ]);
      assert.equal(res.status, 0, `build-noble-os(${vmm}) failed:\n${res.stdout}\n${res.stderr}`);
      const j = parseJsonOrThrow(res.stdout, `build-noble-os(${vmm})`);
      assert.equal(j.built, true);
      assert.equal(j.schema, 'noble-os-pvh/v1');
      assert.equal(j.mode, 'noble-os');
      assert.equal(j.guest_ip, expectedIp);
      assert.equal(j.verified_kernels_count, EXPECTED_VERIFIED_SLOTS);
      assert.equal(j.verified_total_text_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
      assert.equal(j.verified_section_bytes, 8192);
      assert.equal(j.resp_cmd_router_text_blake3, rcrBlake3);
      assert.equal(j.elf_audit.wx_segments_count, 0);
      assert.ok(j.elf_audit.elf_size_bytes < MAX_NOBLE_OS_ELF_BYTES);
      assert.deepEqual(j.elf_audit.verified_9slot_exact_match, new Array(9).fill(true));
      return j;
    };
    const chElfPath = path.join(workDir, 'noble-os2-chv.elf');
    const chBuildJ = buildOs('cloud-hypervisor', chElfPath, CH_GUEST_IP);
    const chReadelf = inspectElfWithReadelf(chElfPath);
    const chSlots = buildSlotTable(chBuildJ);
    const qemuElfPath = path.join(workDir, 'noble-os2-qemu.elf');
    const qemuBuildJ = buildOs('qemu', qemuElfPath, '10.0.2.15');
    const qemuReadelf = inspectElfWithReadelf(qemuElfPath);
    const qemuSlots = buildSlotTable(qemuBuildJ);
    console.log(
      `  [PASS] CH ELF ${chBuildJ.elf_audit.elf_size_bytes} B (blake3=${chBuildJ.elf_audit.elf_blake3.slice(0, 16)}...) | QEMU ELF ${qemuBuildJ.elf_audit.elf_size_bytes} B (blake3=${qemuBuildJ.elf_audit.elf_blake3.slice(0, 16)}...) | 9 verified slots = ${EXPECTED_VERIFIED_EXEC_BYTES} B RX, 0 W+X PT_LOADs`,
    );

    // ========================================================================
    // STAGE 4: Live Cloud Hypervisor 54.0 multi-boot persistence + bit-flip tamper
    // ========================================================================
    console.log('\n=== [Stage 4] Live Cloud Hypervisor 54.0 (tap0, 172.16.2.54) + 4 MiB raw VirtIO-blk: 3-boot persistence + 1-bit tamper ===');
    const chDisk = path.join(workDir, 'noble-os2-chv-disk.img');
    const chDiskCreate = createSparseRawDisk(chDisk);
    const chSock = path.join(workDir, 'chv-serial.sock');

    const chBoot1 = await runChBoot1({
      vm: await bootVm(await spawnCloudHypervisorNobleOs(chElfPath, chSock, { withNet: true, diskPath: chDisk })),
      host: CH_GUEST_IP,
      expectedSlots: chSlots,
    });
    activeVm = null;
    const chHostAfterBoot1 = inspectDiskOnHost(chDisk, [
      { name: HELLO_NAME, text: HELLO_TEXT, block: CAFS_DATA_START_BLOCK },
      { name: CFG_NAME, text: CFG_TEXT, block: CAFS_DATA_START_BLOCK + 1 },
    ]);
    console.log(
      `  [PASS] CH Boot 1: ready=${chBoot1.boot_to_ready_ms}ms fs_files=0 -> wrote ${HELLO_NAME}+${CFG_NAME} (guest BLAKE3 == host b3sum) | blk writes=${chBoot1.blk_info.writes} errors=0 | owner_conserved=1 | TCP2323 cat fs:${CFG_NAME} + RESP2 PING/SET/GET | exit=0`,
    );

    const chBoot2 = await runPersistenceBoot({
      vm: await bootVm(await spawnCloudHypervisorNobleOs(chElfPath, chSock, { withNet: true, diskPath: chDisk })),
      label: 'CH Boot 2 (reboot persistence)',
      expectNet: true,
      files: [
        { name: HELLO_NAME, text: HELLO_TEXT },
        { name: CFG_NAME, text: CFG_TEXT },
      ],
    });
    activeVm = null;
    console.log(`  [PASS] CH Boot 2: fs_mounted=true fs_files=2 | ${HELLO_NAME} + ${CFG_NAME} byte-exact after reboot | exit=0`);

    const chTamper = flipDiskBit(chDisk, TAMPER_OFFSET, TAMPER_XOR);
    const chBoot3 = await runTamperBoot({
      vm: await bootVm(await spawnCloudHypervisorNobleOs(chElfPath, chSock, { withNet: true, diskPath: chDisk })),
      label: 'CH Boot 3 (1-bit tamper)',
      expectNet: true,
      expectFsFiles: 2,
      corruptName: HELLO_NAME,
      intactFiles: [{ name: CFG_NAME, text: CFG_TEXT }],
    });
    activeVm = null;
    console.log(
      `  [PASS] CH Boot 3: bit flip @ block ${chTamper.block} (${chTamper.offset_hex}: ${chTamper.byte_before}->${chTamper.byte_after}) -> cat fs:${HELLO_NAME} = ERR_CAFS_CORRUPT; cat fs:${CFG_NAME} still clean | exit=0`,
    );

    // ========================================================================
    // STAGE 5: Live QEMU 11.1.2 KVM persistence + bit-flip + cross-VMM disk interop
    // ========================================================================
    console.log('\n=== [Stage 5] Live QEMU 11.1.2 KVM (virtio-blk-pci,disable-legacy=on) persistence + tamper + cross-VMM interop ===');
    const qemuDisk = path.join(workDir, 'noble-os2-qemu-disk.img');
    const qemuDiskCreate = createSparseRawDisk(qemuDisk);
    const qemuPorts = async () => ({
      shellPort: await allocateEphemeralPort('127.0.0.1'),
      respPort: await allocateEphemeralPort('127.0.0.1'),
    });

    // QEMU Boot 1: fresh disk, write qemu_file.txt, TCP 2323 hostfwd read-back
    let qp = await qemuPorts();
    const qVm1 = await bootVm(await spawnQemuNobleOs(qemuElfPath, { ...qp, diskPath: qemuDisk }));
    const q1 = await bootOs2(qVm1, { label: 'QEMU Boot 1 (fresh disk)', expectNet: true, expectFsFiles: 0 });
    const q1Write = assertWriteOk(await qVm1.execSerial(`write ${QEMU_FILE_NAME} ${QEMU_FILE_TEXT}`), QEMU_FILE_NAME, QEMU_FILE_TEXT);
    const q1Cat = (await qVm1.execSerial(`cat fs:${QEMU_FILE_NAME}`)).trim();
    assert.equal(q1Cat, QEMU_FILE_TEXT);
    const q1Blk = parseBlkInfo(await qVm1.execSerial('cat blk:info'));
    assert.ok(q1Blk.writes > 0);
    assert.equal(q1Blk.errors, 0);
    const q1Rings = parseKeyValueLines((await qVm1.execSerial('cat sys:rings')).replace(/ /g, '\n'));
    assert.equal(q1Rings.owner_conserved, '1');
    const q1Tcp = await TcpShellClient.connectWithRetry('127.0.0.1', qp.shellPort, 10000);
    let q1TcpCat;
    try {
      q1TcpCat = (await q1Tcp.exec(`cat fs:${QEMU_FILE_NAME}`)).trim();
      assert.equal(q1TcpCat, QEMU_FILE_TEXT);
      await q1Tcp.exit();
    } finally {
      q1Tcp.close();
    }
    const q1Resp = await connectRespWithRetry('127.0.0.1', qp.respPort, 10000);
    let q1Ping;
    try {
      q1Ping = await q1Resp.command('PING');
      assert.deepEqual(q1Ping, { type: 'simple', value: 'PONG' });
    } finally {
      q1Resp.close();
    }
    const q1Clean = await shutdownOs2(qVm1, 'QEMU Boot 1');
    activeVm = null;
    const qemuHostAfterBoot1 = inspectDiskOnHost(qemuDisk, [
      { name: QEMU_FILE_NAME, text: QEMU_FILE_TEXT, block: CAFS_DATA_START_BLOCK },
    ]);
    const qemuBoot1 = {
      boot_to_ready_ms: q1.readyMs,
      noble_os_ready: q1.osReadyJson,
      write: q1Write,
      cat: q1Cat,
      tcp_2323_cat: q1TcpCat,
      resp2_ping: q1Ping.value,
      blk_info: q1Blk,
      sys_rings: q1Rings,
      clean_shutdown: q1Clean,
    };
    console.log(
      `  [PASS] QEMU Boot 1: ready=${q1.readyMs}ms fs_files=0 -> wrote ${QEMU_FILE_NAME} (guest BLAKE3 == host b3sum) | TCP2323 hostfwd cat + RESP2 PING | blk writes=${q1Blk.writes} errors=0 | exit=0`,
    );

    // QEMU Boot 2: reboot persistence
    qp = await qemuPorts();
    const qemuBoot2 = await runPersistenceBoot({
      vm: await bootVm(await spawnQemuNobleOs(qemuElfPath, { ...qp, diskPath: qemuDisk })),
      label: 'QEMU Boot 2 (reboot persistence)',
      expectNet: true,
      files: [{ name: QEMU_FILE_NAME, text: QEMU_FILE_TEXT }],
    });
    activeVm = null;
    console.log(`  [PASS] QEMU Boot 2: fs_files=1 | cat fs:${QEMU_FILE_NAME} byte-exact after reboot | exit=0`);

    // Cross-VMM interop A: Cloud Hypervisor reads the QEMU-written disk (serial-only, no tap)
    const crossChReadsQemu = await runPersistenceBoot({
      vm: await bootVm(await spawnCloudHypervisorNobleOs(chElfPath, chSock, { withNet: false, diskPath: qemuDisk })),
      label: 'Cross-VMM: CH boots QEMU-written disk',
      expectNet: false,
      files: [{ name: QEMU_FILE_NAME, text: QEMU_FILE_TEXT }],
    });
    activeVm = null;
    console.log(`  [PASS] Cross-VMM: Cloud Hypervisor reads QEMU-written disk (fs_files=1, ${QEMU_FILE_NAME} byte-exact) | exit=0`);

    // Cross-VMM interop B: QEMU reads the tampered CH-written disk (cfg.txt clean, hello.txt fails closed)
    qp = await qemuPorts();
    const crossQemuReadsCh = await runTamperBoot({
      vm: await bootVm(await spawnQemuNobleOs(qemuElfPath, { ...qp, diskPath: chDisk })),
      label: 'Cross-VMM: QEMU boots tampered CH-written disk',
      expectNet: true,
      expectFsFiles: 2,
      corruptName: HELLO_NAME,
      intactFiles: [{ name: CFG_NAME, text: CFG_TEXT }],
    });
    activeVm = null;
    console.log(`  [PASS] Cross-VMM: QEMU reads CH-written disk: ${CFG_NAME} clean, tampered ${HELLO_NAME} = ERR_CAFS_CORRUPT | exit=0`);

    // QEMU Boot 3: 1-bit tamper of QEMU disk block 8
    const qemuTamper = flipDiskBit(qemuDisk, TAMPER_OFFSET, TAMPER_XOR);
    qp = await qemuPorts();
    const qemuBoot3 = await runTamperBoot({
      vm: await bootVm(await spawnQemuNobleOs(qemuElfPath, { ...qp, diskPath: qemuDisk })),
      label: 'QEMU Boot 3 (1-bit tamper)',
      expectNet: true,
      expectFsFiles: 1,
      corruptName: QEMU_FILE_NAME,
      intactFiles: [],
    });
    activeVm = null;
    console.log(
      `  [PASS] QEMU Boot 3: bit flip @ block ${qemuTamper.block} (${qemuTamper.offset_hex}: ${qemuTamper.byte_before}->${qemuTamper.byte_after}) -> cat fs:${QEMU_FILE_NAME} = ERR_CAFS_CORRUPT | exit=0`,
    );

    // ========================================================================
    // STAGE 3: Consumer-Owned Independent-Kernel PCC Verification (9/9 on BOTH ELFs)
    // ========================================================================
    console.log('\n=== [Stage 3] Consumer-Owned Independent-Kernel PCC Verification (9/9 slots on BOTH CH & QEMU OS-2 ELFs) ===');
    const leafSpecs = chSlots.slice(0, 8);
    const leafManifestPath = path.join(workDir, 'os2-leaf-provenance-manifest.json');
    const chSwStoreDir = path.join(workDir, 'os2-sw-callee-store-ch');
    const qemuSwStoreDir = path.join(workDir, 'os2-sw-callee-store-qemu');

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
        const rPath = path.join(workDir, `pcc-os2-ch-slot${i}-${spec.leaf}.json`);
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
        assert.ok(rJ.authenticated_base_olean_pins && Object.keys(rJ.authenticated_base_olean_pins).length > 0);
        assert.ok(typeof rJ.leaf_manifest_blake3 === 'string' && /^[0-9a-f]{64}$/.test(rJ.leaf_manifest_blake3));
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
      assert.ok(leafBasePinsCsv);
      const qemuLeafPaths = leafSpecs.map((spec, i) => path.join(workDir, `pcc-os2-qemu-slot${i}-${spec.leaf}.json`));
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
      return { leafManifestPin, leafBasePinsCsv, chLeafReceiptArgs, chLeafReceipts, qemuLeafReceiptArgs, qemuLeafReceipts };
    };

    const runStoreWorldChain = async () => {
      const chSlot8Path = path.join(workDir, 'pcc-os2-ch-slot8-resp_cmd_router.json');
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
        label: 'CH OS-2 Slot 8 resp_cmd_router',
      });
      const chSwStorePin = chSlot8Res.receipt.store_index_blake3;
      assert.ok(typeof chSwStorePin === 'string' && /^[0-9a-f]{64}$/.test(chSwStorePin));
      const swBasePinsCsv = Object.entries(chSlot8Res.receipt.authenticated_base_olean_pins)
        .map(([mod, hash]) => `${mod}=${hash}`)
        .join(',');
      const chInd = chSlot8Res.receipt.independent_kernel_recheck;
      console.log(`  [PASS] CH   Slot 8 resp_cmd_router            (3984 B @ ${chSlots[8].vaddr_hex}): nanoda=${chInd.nanoda_ms}ms + paranoid=${chInd.leanchecker_paranoid_ms}ms`);
      const qemuSlot8Path = path.join(workDir, 'pcc-os2-qemu-slot8-resp_cmd_router.json');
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
        label: 'QEMU OS-2 Slot 8 resp_cmd_router',
      });
      const qemuSwStorePin = qemuSlot8Res.receipt.store_index_blake3;
      assert.ok(typeof qemuSwStorePin === 'string' && /^[0-9a-f]{64}$/.test(qemuSwStorePin));
      const qInd = qemuSlot8Res.receipt.independent_kernel_recheck;
      console.log(`  [PASS] QEMU Slot 8 resp_cmd_router            (3984 B @ ${qemuSlots[8].vaddr_hex}): nanoda=${qInd.nanoda_ms}ms + paranoid=${qInd.leanchecker_paranoid_ms}ms`);
      return { chSlot8Path, chSlot8Res, chSwStorePin, qemuSlot8Path, qemuSlot8Res, qemuSwStorePin };
    };

    const [leafChain, swChain] = await Promise.all([runLeafChain(), runStoreWorldChain()]);

    const coverage = (label, elfPath, swStoreDir, swStorePin, leafArgs, slot8Path, outPath) => {
      const res = runCmd(NOBLE_PCC_BIN, [
        'coverage-report',
        '--elf', elfPath,
        '--require-independent-kernel',
        '--leaf-manifest', leafManifestPath,
        '--expected-leaf-manifest-blake3', leafChain.leafManifestPin,
        '--store-world-callee-store', swStoreDir,
        '--expected-store-world-callee-store-blake3', swStorePin,
        ...leafArgs,
        '--receipt', slot8Path,
        '--out', outPath,
      ]);
      assert.equal(res.status, 0, `coverage-report(${label}) failed:\n${res.stdout}\n${res.stderr}`);
      const j = parseJsonOrThrow(res.stdout, `coverage-report(${label})`);
      assert.equal(j.provenance_verified, true);
      assert.equal(j.verified_exec_bytes, EXPECTED_VERIFIED_EXEC_BYTES);
      assert.equal(j.verified_functions.length, EXPECTED_VERIFIED_SLOTS);
      const gate = runCmd(NOBLE_PCC_BIN, [
        'check-coverage-gate',
        '--current', outPath,
        '--baseline', outPath,
        '--require-verified-slots', String(EXPECTED_VERIFIED_SLOTS),
        '--min-verified-exec-bytes', String(EXPECTED_VERIFIED_EXEC_BYTES),
        '--require-provenance',
      ]);
      assert.equal(gate.status, 0, `check-coverage-gate(${label}) failed:\n${gate.stdout}\n${gate.stderr}`);
      const gj = parseJsonOrThrow(gate.stdout, `check-coverage-gate(${label})`);
      assert.equal(gj.passed, true);
      return { cov: j, gate: gj };
    };
    const covCh = coverage(
      'CH OS-2', chElfPath, chSwStoreDir, swChain.chSwStorePin, leafChain.chLeafReceiptArgs, swChain.chSlot8Path,
      path.join(workDir, 'coverage-report-os2-ch.json'),
    );
    const covQemu = coverage(
      'QEMU OS-2', qemuElfPath, qemuSwStoreDir, swChain.qemuSwStorePin, leafChain.qemuLeafReceiptArgs, swChain.qemuSlot8Path,
      path.join(workDir, 'coverage-report-os2-qemu.json'),
    );
    console.log(
      `  [PASS] Coverage: CH verified=${covCh.cov.verified_exec_bytes} B / total=${covCh.cov.total_exec_bytes} B (unverified=${covCh.cov.unverified_text_bytes}) | QEMU verified=${covQemu.cov.verified_exec_bytes} B / total=${covQemu.cov.total_exec_bytes} B (unverified=${covQemu.cov.unverified_text_bytes}) | provenance_verified=true`,
    );

    const leakedOleans = listOleansInProofDir(PROOF_DIR);
    assert.equal(leakedOleans.length, 0, `Found forbidden .olean files in proof dir: ${leakedOleans.join(', ')}`);

    // ========================================================================
    // STAGE 6: Write committed OS-2 receipt (zero host-local paths)
    // ========================================================================
    const stage3Side = (label, slots, cov, leafReceipts, slot8Res, swPin) => ({
      verified_slots: EXPECTED_VERIFIED_SLOTS,
      verified_exec_bytes: cov.cov.verified_exec_bytes,
      total_exec_bytes: cov.cov.total_exec_bytes,
      unverified_text_bytes: cov.cov.unverified_text_bytes,
      provenance_verified: cov.cov.provenance_verified,
      gate_passed: cov.gate.passed,
      sw_store_index_blake3: swPin,
      leaf_slots: leafReceipts.map((r) => ({
        slot: r.slot,
        fn_name: r.fn_name,
        vaddr: r.vaddr,
        status: r.receipt.status,
        verified: r.receipt.verified,
        text_size_bytes: r.receipt.text_size_bytes,
        text_blake3: r.receipt.text_blake3,
        axioms: r.receipt.axioms,
        nanoda_passed: r.receipt.independent_kernel_recheck.nanoda_passed,
        nanoda_stack_size_bytes: r.receipt.independent_kernel_recheck.nanoda_stack_size_bytes,
        leanchecker_paranoid_passed: r.receipt.independent_kernel_recheck.leanchecker_paranoid_passed,
      })),
      slot8_resp_cmd_router: {
        vaddr: slots[8].vaddr_hex,
        wall_ms: slot8Res.wall_ms,
        status: slot8Res.receipt.status,
        verified: slot8Res.receipt.verified,
        inclusive_resource_verified: slot8Res.receipt.inclusive_resource_verified,
        entry_pre_nonvacuous_verified: slot8Res.receipt.entry_pre_nonvacuous_verified,
        axioms: slot8Res.receipt.axioms,
        nanoda_passed: slot8Res.receipt.independent_kernel_recheck.nanoda_passed,
        leanchecker_paranoid_passed: slot8Res.receipt.independent_kernel_recheck.leanchecker_paranoid_passed,
      },
      coverage_report: sanitizeReceiptPaths(cov.cov),
    });
    const buildSide = (j, readelf, slots) => ({
      schema: j.schema,
      mode: j.mode,
      guest_ip: j.guest_ip,
      gateway_ip: j.gateway_ip,
      c_opt_flag: j.c_opt_flag,
      elf_size_bytes: j.elf_audit.elf_size_bytes,
      elf_blake3: j.elf_audit.elf_blake3,
      verified_kernels_count: j.verified_kernels_count,
      verified_exec_bytes: j.verified_total_text_bytes,
      verified_section_bytes: j.verified_section_bytes,
      verified_section_vaddr: j.elf_audit.verified_section_vaddr_hex,
      wx_pt_load_count: readelf.wx_pt_load_count,
      readelf_audit: readelf,
      slots,
    });

    const receipt = {
      schema: 'noble-os2-virtio-blk-cafs-receipt/v1',
      milestone: 'OS-2',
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
        ch_disk_args: 'path=<img>,image_type=raw',
        qemu_disk_args: '-drive file=<img>,format=raw,if=none,id=d0 -device virtio-blk-pci,drive=d0,disable-legacy=on',
        disk_size_bytes: DISK_SIZE_BYTES,
        disk_sectors: DISK_SECTORS,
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
        resp_cmd_router_text_blake3: rcrBlake3,
        cloud_hypervisor: buildSide(chBuildJ, chReadelf, chSlots),
        qemu_kvm: buildSide(qemuBuildJ, qemuReadelf, qemuSlots),
      },
      stage3_pcc_independent_kernel_verification: {
        trust_model: UNIFIED_TRUST_MODEL,
        nanoda_stack_size_bytes: STRICT_NANODA_STACK_BYTES,
        leaf_manifest_blake3: leafChain.leafManifestPin,
        cloud_hypervisor: stage3Side('CH', chSlots, covCh, leafChain.chLeafReceipts, swChain.chSlot8Res, swChain.chSwStorePin),
        qemu_kvm: stage3Side('QEMU', qemuSlots, covQemu, leafChain.qemuLeafReceipts, swChain.qemuSlot8Res, swChain.qemuSwStorePin),
      },
      stage4_live_cloud_hypervisor_disk_persistence: {
        disk_create: chDiskCreate,
        boot1_fresh_disk: chBoot1,
        host_image_after_boot1: chHostAfterBoot1,
        boot2_reboot_persistence: chBoot2,
        bit_flip: chTamper,
        boot3_bit_flip_fail_closed: chBoot3,
      },
      stage5_live_qemu_kvm_disk_persistence: {
        disk_create: qemuDiskCreate,
        boot1_fresh_disk: qemuBoot1,
        host_image_after_boot1: qemuHostAfterBoot1,
        boot2_reboot_persistence: qemuBoot2,
        cross_vmm_ch_reads_qemu_disk: crossChReadsQemu,
        cross_vmm_qemu_reads_tampered_ch_disk: crossQemuReadsCh,
        bit_flip: qemuTamper,
        boot3_bit_flip_fail_closed: qemuBoot3,
      },
    };
    const sanitized = sanitizeReceiptPaths(receipt);
    const serialized = JSON.stringify(sanitized, null, 2) + '\n';
    assert.ok(!/\/home\/|\/tmp\/|\/Users\//.test(serialized), 'receipt contains host-local paths');

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, serialized, 'utf8');
      console.log(
        `\n=== OS-2 PASS: VirtIO-blk + BLAKE3 CAFS live on CH 54.0 + QEMU 11.1.2 KVM | ${verusVerified} Verus + 9/9 PCC (4,954 B) on both ELFs | 3-boot persistence + 1-bit tamper fail-closed | Wrote ${path.relative(REPO_ROOT, RECEIPT_PATH)} ===`,
      );
    } else {
      console.log('\n=== OS-2 PASS (--no-write-receipt) ===');
    }
  } finally {
    if (activeVm) await activeVm.kill();
    fs.rmSync(workDir, { recursive: true, force: true });
    fs.rmSync(oleanRoot, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('OS-2 VERIFICATION FAILED:', err);
  process.exit(1);
});
