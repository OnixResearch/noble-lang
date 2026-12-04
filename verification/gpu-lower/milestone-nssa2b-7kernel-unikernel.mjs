#!/usr/bin/env bun
/**
 * Milestone NSSA-2B Pillar 2 (Gate G2): 7-Kernel Bare-Metal PVH Unikernel
 *
 * Embeds consumer-verified `kernels/nssa2/resp_cmd_router.nssa` (3,984 B StoreWorld kernel)
 * alongside the 6 HW-56 proved leaves (790 B) into a 2-page (8,192 B) hardware-`RX`
 * `.text.noble_verified` section on BOTH Cloud Hypervisor 54.0 (`tap0`) and QEMU 11.1.2 KVM:
 *   - `verified_exec_bytes`: 790 B -> 4,774 B (+6.04x)
 *   - `unverified_text_bytes`: STRICTLY BELOW HW-56 baseline (`52,458 B`) via
 *     `noble-pcc check-coverage-gate --require-provenance`
 *   - Slot 6 (`resp_cmd_router`) consumer-verified directly inside BOTH final booted PVH ELFs via
 *     `noble-pcc verify-store-world-pcc --vaddr --independent-kernel`
 *     (`Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid --fresh`, inclusive resources + non-vacuity)
 *   - Live Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM TCP RESP2 workload + Slot 6 tamper negative controls
 *
 * Generates:
 *   verification/gpu-lower/receipts/nssa2b-7kernel-unikernel-receipt.json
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
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', 'noble-lower') : null,
]);
const NOBLE_PCC_BIN = resolveBin('NOBLE_PCC_BIN', [
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-pcc') : null,
  process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', 'noble-pcc') : null,
  path.join(REPO_ROOT, 'target', 'release', 'noble-pcc'),
]);

const ALLOW_DIRTY = process.argv.includes('--allow-dirty');
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const READELF_BIN = path.join(LLVM21_BIN, 'llvm-readelf');
const LLVM_MC_BIN = path.join(LLVM21_BIN, 'llvm-mc');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LEAN_STORE_DIR = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0';
const LLD_BIN = process.env.NOBLE_LLD_BIN || path.join(LEAN_STORE_DIR, 'bin', 'ld.lld');
const LEAN_BIN = process.env.NOBLE_LEAN_BIN || path.join(LEAN_STORE_DIR, 'bin', 'lean');
const B3SUM_BIN =
  process.env.NOBLE_B3SUM_BIN ||
  (fs.existsSync('/nix/store/brfnb6wll2hqhq5dscr3wl6j5l7a3c3d-b3sum-1.8.3/bin/b3sum')
    ? '/nix/store/brfnb6wll2hqhq5dscr3wl6j5l7a3c3d-b3sum-1.8.3/bin/b3sum'
    : 'b3sum');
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
const MAX_RESP_UNIKERNEL_ELF_BYTES = 81920;

const CH_TAP_NAME = 'tap0';
const CH_GUEST_IP = '172.16.2.54';
const CH_GATEWAY_IP = '172.16.2.1';
const RESP_PORT = 6379;

const PROOF_DIR = process.env.NOBLE_PROOF_DIR
  ? path.resolve(process.env.NOBLE_PROOF_DIR)
  : path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const ROUTER_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'nssa2', 'resp_cmd_router.nssa');
const HW56_RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw56-6kernel-virtio-unikernel-receipt.json',
);
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nssa2b-7kernel-unikernel-receipt.json',
);

const RESP_INDEX_LF_SSA = `fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 {
  %count = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_lf = i64.eq %b, 10
    %has_room = i64.lt %acc, %max_offsets
    %do_write = i64.and %is_lf, %has_room
    %next_acc = if %do_write {
      buf.store %out_offsets, %acc, %i
      %acc1 = i64.add %acc, 1
      yield %acc1
    } else {
      yield %acc
    }
    yield %next_acc
  }
  ret %count
}
`;

const FNV1A_SSA = `fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = buf.load.u8 %input, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}
`;

const BYTES_EQ_SSA = `fn noble_bytes_eq_avx512(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {
  %eq = iterate %n (%i, %acc = 1) {
    %ba = buf.load.u8 %a, %i
    %bb = buf.load.u8 %b, %i
    %same = i64.eq %ba, %bb
    %next = i64.and %acc, %same
    yield %next
  }
  ret %eq
}
`;

const RFC1071_CKSUM_SSA = `fn rfc1071_cksum_u8(buf.u8 %data, %n: i64, %init_sum: i64) -> i64 {
  %raw = iterate %n (%i, %acc = %init_sum) {
    %b = buf.load.u8 %data, %i
    %is_odd = i64.and %i, 1
    %term = if %is_odd {
      yield %b
    } else {
      %b_hi = i64.shl %b, 8
      yield %b_hi
    }
    %acc1 = i64.add %acc, %term
    yield %acc1
  }
  %lo1 = i64.and %raw, 65535
  %hi1 = i64.shr %raw, 16
  %f1 = i64.add %lo1, %hi1
  %lo2 = i64.and %f1, 65535
  %hi2 = i64.shr %f1, 16
  %f2 = i64.add %lo2, %hi2
  %lo3 = i64.and %f2, 65535
  %hi3 = i64.shr %f2, 16
  %f3 = i64.add %lo3, %hi3
  %res = i64.xor %f3, 65535
  ret %res
}
`;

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

function blake3DomainHex(domain, payloadBuf) {
  const domBuf = Buffer.from(`${domain}\0`, 'utf8');
  const res = spawnSync(B3SUM_BIN, ['--no-names'], {
    input: Buffer.concat([domBuf, payloadBuf]),
    encoding: 'utf8',
  });
  assert.equal(res.status, 0, `b3sum failed: ${res.stderr}`);
  return res.stdout.trim();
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

function verifyFinalElfLeafPcc({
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
  const res = runCmd(
    NOBLE_PCC_BIN,
    args,
    { env: verifyEnv },
  );
  assert.equal(
    res.status,
    0,
    `noble-pcc verify-leaf-pcc(${leaf} @ ${vaddrHex}) failed:\n${res.stdout}\n${res.stderr}`,
  );
  const receipt = parseJsonOrThrow(res.stdout, `verify-leaf-pcc(${leaf})`);
  return validateLeafPccReceipt(receipt, { leaf, outPath });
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
  const res = await runCmdAsync(
    NOBLE_PCC_BIN,
    args,
    { env: verifyEnv },
  );
  assert.equal(
    res.status,
    0,
    `noble-pcc verify-leaf-pcc(${leaf} @ ${vaddrHex}) failed:\n${res.stdout}\n${res.stderr}`,
  );
  const receipt = parseJsonOrThrow(res.stdout, `verify-leaf-pcc(${leaf})`);
  return validateLeafPccReceipt(receipt, { leaf, outPath });
}

function verifyFinalElfStoreWorldPcc({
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
  const res = runCmd(
    NOBLE_PCC_BIN,
    args,
    { env: verifyEnv },
  );
  assert.equal(
    res.status,
    0,
    `noble-pcc verify-store-world-pcc(${label} @ ${vaddrHex}) failed:\n${res.stdout}\n${res.stderr}`,
  );
  fs.writeFileSync(outPath, res.stdout, 'utf8');
  const receipt = parseJsonOrThrow(res.stdout, `verify-store-world-pcc(${label})`);
  return { receipt: validateStoreWorldPccReceipt(receipt, label), wall_ms: res.wall_ms };
}

function extractLeanByteListHex(leanSrc, defName) {
  const re = new RegExp(`def\\s+${defName}\\s*:\\s*List\\s+UInt8\\s*:=\\s*\\[([\\s\\S]*?)\\]`);
  const m = leanSrc.match(re);
  assert(m, `Could not find ${defName} in Lean proof source`);
  const stripped = m[1].replace(/--[^\n]*/g, '');
  const matches = stripped.match(/0x[0-9a-fA-F]{2}/g) || [];
  return matches.map((h) => h.slice(2).toLowerCase()).join('');
}

function assembleStandalonePicSo(fnName, hexStr, outDir) {
  const bytes = Buffer.from(hexStr, 'hex');
  assert(bytes.length > 0, `Empty byte list for ${fnName}`);
  const sPath = path.join(outDir, `${fnName}.s`);
  const oPath = path.join(outDir, `${fnName}.o`);
  const soPath = path.join(outDir, `${fnName}.so`);
  const byteTokens = Array.from(bytes).map((b) => `0x${b.toString(16).padStart(2, '0')}`);
  const lines = [];
  for (let i = 0; i < byteTokens.length; i += 16) {
    lines.push(`  .byte ${byteTokens.slice(i, i + 16).join(', ')}`);
  }
  const asm =
    `.section .text,"ax",@progbits\n` +
    `.globl ${fnName}\n` +
    `.type ${fnName},@function\n` +
    `${fnName}:\n` +
    `${lines.join('\n')}\n` +
    `.size ${fnName}, ${bytes.length}\n` +
    `.section .note.GNU-stack,"",@progbits\n`;
  fs.writeFileSync(sPath, asm, 'utf8');
  const mc = runCmd(LLVM_MC_BIN, [
    '-triple=x86_64-unknown-linux-gnu',
    '-filetype=obj',
    sPath,
    '-o',
    oPath,
  ]);
  assert.equal(mc.status, 0, `llvm-mc failed for ${fnName}: ${mc.stderr}`);
  const ld = runCmd(LLD_BIN, [
    '-shared',
    '-z',
    'noexecstack',
    '--build-id=none',
    '-o',
    soPath,
    oPath,
  ]);
  assert.equal(ld.status, 0, `ld.lld failed for ${fnName}: ${ld.stderr}`);
  return {
    soPath,
    text_bytes_hex: hexStr,
    text_size_bytes: bytes.length,
    text_blake3: blake3DomainHex('noble-pcc-text/v1', bytes),
  };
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
  assert.equal(wxLoads.length, 0, `Found forbidden W+X PT_LOAD in unikernel ELF:\n${ph.stdout}`);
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

async function waitForFirstPong(host, port, tBootStart, timeoutMs = 10000) {
  const deadline = Date.now() + timeoutMs;
  let lastErr = null;
  while (Date.now() < deadline) {
    let client = null;
    try {
      client = await RespClient.connect(host, port, Math.min(1000, deadline - Date.now()));
      const reply = await client.command('PING');
      assert.deepEqual(reply, { type: 'simple', value: 'PONG' });
      const firstPongMs = Number(process.hrtime.bigint() - tBootStart) / 1e6;
      client.close();
      return Number(firstPongMs.toFixed(3));
    } catch (err) {
      lastErr = err;
      if (client) client.close();
      await new Promise((r) => setTimeout(r, 15));
    }
  }
  throw new Error(
    `Timed out waiting for first live TCP PONG on ${host}:${port}: ${lastErr?.message || lastErr}`,
  );
}

async function spawnUnikernelUntilReady(bin, args, label) {
  const tBootStart = process.hrtime.bigint();
  const proc = spawn(bin, args, { stdio: ['ignore', 'pipe', 'pipe'] });

  let stdoutBuf = '';
  let stderrBuf = '';
  let readyMs = null;
  let readyJson = null;
  let resolveReady = null;
  let rejectReady = null;

  const readyPromise = new Promise((resolve, reject) => {
    resolveReady = resolve;
    rejectReady = reject;
  });

  const readyTimer = setTimeout(() => {
    rejectReady(
      new Error(
        `Timed out waiting for NOBLE_RESP_READY from ${label}.\nSTDOUT:\n${stdoutBuf}\nSTDERR:\n${stderrBuf}`,
      ),
    );
  }, 15000);

  const exitPromise = new Promise((resolve) => {
    proc.once('exit', (code, signal) => {
      clearTimeout(readyTimer);
      if (!readyJson) {
        rejectReady(
          new Error(
            `${label} exited early (code=${code}, signal=${signal}) before NOBLE_RESP_READY.\nSTDOUT:\n${stdoutBuf}\nSTDERR:\n${stderrBuf}`,
          ),
        );
      }
      resolve({ code, signal });
    });
  });

  proc.stdout.on('data', (chunk) => {
    stdoutBuf += chunk.toString('utf8');
    if (!readyJson) {
      for (const rawLine of stdoutBuf.split(/\r?\n/)) {
        const idx = rawLine.indexOf('NOBLE_RESP_READY:');
        if (idx >= 0) {
          const tail = rawLine.slice(idx + 'NOBLE_RESP_READY:'.length).trim();
          if (tail.startsWith('{') && tail.endsWith('}')) {
            try {
              readyJson = JSON.parse(tail);
              readyMs = Number((Number(process.hrtime.bigint() - tBootStart) / 1e6).toFixed(3));
              clearTimeout(readyTimer);
              resolveReady({ readyJson, readyMs });
            } catch {}
          }
        }
      }
    }
  });

  proc.stderr.on('data', (chunk) => {
    stderrBuf += chunk.toString('utf8');
  });

  const kill = async () => {
    if (proc.exitCode === null) {
      proc.kill('SIGKILL');
      await exitPromise;
    }
  };

  try {
    const ready = await readyPromise;
    return {
      proc,
      tBootStart,
      readyJson: ready.readyJson,
      readyMs: ready.readyMs,
      getStdout: () => stdoutBuf,
      getStderr: () => stderrBuf,
      exitPromise,
      kill,
    };
  } catch (err) {
    await kill();
    throw err;
  }
}

async function main() {
  const tStart = performance.now();
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing noble-lower at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `Missing noble-pcc at ${NOBLE_PCC_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35 at ${LEAN_BIN}`);
  assert.ok(fs.existsSync(ROUTER_SSA_PATH), `Missing ${ROUTER_SSA_PATH}`);
  assert.ok(fs.existsSync(HW56_RECEIPT_PATH), `Missing HW-56 baseline receipt at ${HW56_RECEIPT_PATH}`);
  assert.ok(fs.existsSync(CLOUD_HYPERVISOR_BIN), `Missing cloud-hypervisor at ${CLOUD_HYPERVISOR_BIN}`);
  assert.ok(fs.existsSync(QEMU_BIN), `Missing qemu-system-x86_64 at ${QEMU_BIN}`);
  assert.ok(fs.existsSync('/dev/kvm'), 'Missing /dev/kvm');

  const chVer = runCmd(CLOUD_HYPERVISOR_BIN, ['--version']).stdout.trim();
  const qemuVer = runCmd(QEMU_BIN, ['--version']).stdout.split('\n')[0].trim();
  const gitCommitRes = runCmd('git', ['-C', REPO_ROOT, 'rev-parse', 'HEAD']);
  const gitCommit = gitCommitRes.status === 0 ? gitCommitRes.stdout.trim() : 'unknown';
  const gitStatusRes = runCmd('git', ['-C', REPO_ROOT, 'status', '--porcelain']);
  assert.equal(gitStatusRes.status, 0, `git status --porcelain failed: ${gitStatusRes.stderr}`);
  const gitDirty = gitStatusRes.stdout.trim().length > 0;
  if (gitDirty && !ALLOW_DIRTY) {
    throw new Error(
      `Refusing to generate canonical G2 receipt from dirty git tree (pass --allow-dirty ONLY for local dev testing):\n${gitStatusRes.stdout}`,
    );
  }
  const noblePccSha256 = sha256FileHex(NOBLE_PCC_BIN);
  const nobleLowerSha256 = sha256FileHex(NOBLE_LOWER_BIN);

  const hw56Receipt = parseJsonOrThrow(fs.readFileSync(HW56_RECEIPT_PATH, 'utf8'), 'hw56 receipt');
  const hw56BaselineReport = hw56Receipt.monotonic_coverage_gate.current_6kernel_loader_view_report;
  assert.equal(hw56BaselineReport.unverified_text_bytes, 52458);
  assert.equal(hw56BaselineReport.verified_exec_bytes, 790);

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'ag-nssa2b-7kern-'));
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  const leafOleanDir = path.join(workDir, 'leaf_oleans');
  const swOleanDir = path.join(workDir, 'sw_oleans');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  fs.mkdirSync(leafOleanDir, { mode: 0o700 });
  fs.mkdirSync(swOleanDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  const hw56BaselinePath = path.join(workDir, 'hw56-baseline-52458.json');
  fs.writeFileSync(hw56BaselinePath, JSON.stringify(hw56BaselineReport, null, 2), 'utf8');

  let activeVm = null;

  try {
    // ========================================================================
    // STEP A: Emit ALL 7 Kernel Artifacts (6 HW-56 Leaves + resp_cmd_router)
    // ========================================================================
    console.log('\n=== [Step A] Emit 6 HW-56 Leaves + Compile `kernels/nssa2/resp_cmd_router.nssa` (3,984 B) ===');

    // Slot 0: resp_index_lf_avx512 (191 B)
    const riSsaPath = path.join(workDir, 'resp_index_lf.nssa');
    const riRawSo = path.join(workDir, 'resp_index_lf.avx512.so');
    const riPccSo = path.join(workDir, 'resp_index_lf.avx512.pcc.so');
    fs.writeFileSync(riSsaPath, RESP_INDEX_LF_SSA, 'utf8');
    const emitRi = runCmd(
      NOBLE_LOWER_BIN,
      ['emit-resp-index-pcc', '--ssa', riSsaPath, '--fn', 'resp_index_lf', '--out-elf', riRawSo],
      { env: verifyEnv },
    );
    assert.equal(emitRi.status, 0, `emit-resp-index-pcc failed:\n${emitRi.stdout}\n${emitRi.stderr}`);
    const emitRiJ = parseJsonOrThrow(emitRi.stdout, 'emit-resp-index-pcc');
    assert.equal(emitRiJ.text_size_bytes, 191);

    const proveRi = runCmd(
      NOBLE_PCC_BIN,
      [
        'prove-mem-btv',
        '--elf', riRawSo,
        '--ssa', riSsaPath,
        '--fn', 'resp_index_lf',
        '--proof-mode', 'resp-index-avx512',
        '--proof-dir', PROOF_DIR,
        '--lean-bin', LEAN_BIN,
        '--out-elf', riPccSo,
      ],
      { env: verifyEnv },
    );
    assert.equal(proveRi.status, 0, `prove-mem-btv(resp-index-avx512) failed:\n${proveRi.stdout}\n${proveRi.stderr}`);
    const proveRiJ = parseJsonOrThrow(proveRi.stdout, 'prove-mem-btv');

    // Slot 1: fnv1a_hash_u8 (47 B)
    const fnvSsaPath = path.join(workDir, 'fnv1a_hash_u8.nssa');
    const fnvSoPath = path.join(workDir, 'fnv1a_hash_u8.so');
    fs.writeFileSync(fnvSsaPath, FNV1A_SSA, 'utf8');
    const emitFnv = runCmd(
      NOBLE_LOWER_BIN,
      ['emit-fnv1a-pcc', '--ssa', fnvSsaPath, '--fn', 'fnv1a_hash_u8', '--out-elf', fnvSoPath],
      { env: verifyEnv },
    );
    assert.equal(emitFnv.status, 0, `emit-fnv1a-pcc failed:\n${emitFnv.stdout}\n${emitFnv.stderr}`);
    const emitFnvJ = parseJsonOrThrow(emitFnv.stdout, 'emit-fnv1a-pcc');
    assert.equal(emitFnvJ.text_size_bytes, 47);

    // Slot 2: bytes_eq_avx512 (134 B)
    const eqSsaPath = path.join(workDir, 'bytes_eq_avx512.nssa');
    const eqSoPath = path.join(workDir, 'bytes_eq_avx512.so');
    fs.writeFileSync(eqSsaPath, BYTES_EQ_SSA, 'utf8');
    const emitEq = runCmd(
      NOBLE_LOWER_BIN,
      ['emit-bytes-eq-pcc', '--ssa', eqSsaPath, '--fn', 'noble_bytes_eq_avx512', '--out-elf', eqSoPath],
      { env: verifyEnv },
    );
    assert.equal(emitEq.status, 0, `emit-bytes-eq-pcc failed:\n${emitEq.stdout}\n${emitEq.stderr}`);
    const emitEqJ = parseJsonOrThrow(emitEq.stdout, 'emit-bytes-eq-pcc');
    assert.equal(emitEqJ.text_size_bytes, 134);

    // Slot 3: rfc1071_cksum_u8 (215 B)
    const ckSsaPath = path.join(workDir, 'rfc1071_cksum_u8.nssa');
    const ckSoPath = path.join(workDir, 'rfc1071_cksum_u8.so');
    fs.writeFileSync(ckSsaPath, RFC1071_CKSUM_SSA, 'utf8');
    const emitCk = runCmd(
      NOBLE_LOWER_BIN,
      ['emit-rfc1071-cksum-pcc', '--ssa', ckSsaPath, '--fn', 'rfc1071_cksum_u8', '--out-elf', ckSoPath],
      { env: verifyEnv },
    );
    assert.equal(emitCk.status, 0, `emit-rfc1071-cksum-pcc failed:\n${emitCk.stdout}\n${emitCk.stderr}`);
    const emitCkJ = parseJsonOrThrow(emitCk.stdout, 'emit-rfc1071-cksum-pcc');
    assert.equal(emitCkJ.text_size_bytes, 215);

    // Slots 4 & 5: VirtIO RX split-ring leaves (119 B, 84 B)
    const virtioLeanSrc = fs.readFileSync(path.join(PROOF_DIR, 'X86_64VirtioDmaSem.lean'), 'utf8');
    const emitVc = assembleStandalonePicSo(
      'virtio_rx_consume_validate',
      extractLeanByteListHex(virtioLeanSrc, 'virtioRxConsumeValidateBytes'),
      workDir,
    );
    const emitVr = assembleStandalonePicSo(
      'virtio_rx_recycle_avail',
      extractLeanByteListHex(virtioLeanSrc, 'virtioRxRecycleAvailBytes'),
      workDir,
    );
    assert.equal(emitVc.text_size_bytes, 119);
    assert.equal(emitVr.text_size_bytes, 84);

    // Slot 6: resp_cmd_router (3,984 B) via `noble-lower compile-store-world --ssa`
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
    assert.equal(compileRcr.status, 0, `compile-store-world(resp_cmd_router) failed:\n${compileRcr.stdout}\n${compileRcr.stderr}`);
    const compileRcrJ = parseJsonOrThrow(compileRcr.stdout, 'compile-store-world(resp_cmd_router)');
    assert.equal(compileRcrJ.status, 'ok');
    assert.equal(compileRcrJ.artifact.fn_name, 'resp_cmd_router');
    assert.equal(compileRcrJ.artifact.linked_text_len, 3984);
    const rcrBlake3 = compileRcrJ.artifact.linked_text_blake3;
    console.log(
      `  [OK] Compiled resp_cmd_router.nssa -> ${compileRcrJ.artifact.linked_text_len} B | blake3=${rcrBlake3.slice(0, 16)}...`,
    );

    // ========================================================================
    // STEP B: Build Matched-`-O2` 6-Kernel Baseline + BOTH 7-Kernel PVH ELFs
    //         & Consumer-Verify ALL Slots Directly Inside Final ELFs!
    // ========================================================================
    console.log('\n=== [Step B] Build Matched-`-O2` 6-Kernel Baseline + 7-Kernel PVH ELFs + Consumer-Verify ALL Slots (G2) ===');

    const common6KernelArgs = [
      'build-pvh-unikernel',
      '--mode', 'resp-server',
      '--resp-index-pcc', riPccSo,
      '--resp-index-expected-blake3', proveRiJ.text_blake3,
      '--resp-index-fn', 'resp_index_lf',
      '--fnv1a-pcc', fnvSoPath,
      '--fnv1a-expected-blake3', emitFnvJ.text_blake3,
      '--fnv1a-fn', 'fnv1a_hash_u8',
      '--bytes-eq-pcc', eqSoPath,
      '--bytes-eq-expected-blake3', emitEqJ.text_blake3,
      '--bytes-eq-fn', 'noble_bytes_eq_avx512',
      '--cksum-pcc', ckSoPath,
      '--cksum-expected-blake3', emitCkJ.text_blake3,
      '--cksum-fn', 'rfc1071_cksum_u8',
      '--virtio-consume-pcc', emitVc.soPath,
      '--virtio-consume-expected-blake3', emitVc.text_blake3,
      '--virtio-consume-fn', 'virtio_rx_consume_validate',
      '--virtio-recycle-pcc', emitVr.soPath,
      '--virtio-recycle-expected-blake3', emitVr.text_blake3,
      '--virtio-recycle-fn', 'virtio_rx_recycle_avail',
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ];

    const common7KernelArgs = [
      ...common6KernelArgs,
      '--resp-cmd-router-elf', rcrSoPath,
      '--resp-cmd-router-expected-blake3', rcrBlake3,
    ];

    // Matched-`-O2` 6-kernel baseline build (identical `-O2` compiler flag!)
    const chElf6Path = path.join(workDir, 'noble-nssa2b-6kern-ch-tap0.elf');
    const chBuild6 = runCmd(NOBLE_LOWER_BIN, [
      ...common6KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--output', chElf6Path,
    ]);
    assert.equal(chBuild6.status, 0, `build-pvh-unikernel(CH 6-kernel) failed:\n${chBuild6.stdout}\n${chBuild6.stderr}`);
    const chBuild6J = parseJsonOrThrow(chBuild6.stdout, 'build-pvh-unikernel(CH 6-kernel)');
    assert.equal(chBuild6J.built, true);
    assert.equal(chBuild6J.c_opt_flag, '-O2');
    assert.equal(chBuild6J.has_verified_cmd_router_only, false);
    assert.equal(chBuild6J.verified_kernels_count, 6);
    assert.equal(chBuild6J.verified_total_text_bytes, 790);
    assert.equal(chBuild6J.verified_section_bytes, 4096);
    assert.deepEqual(chBuild6J.elf_audit.verified_6slot_exact_match, [true, true, true, true, true, true]);
    assert.equal(chBuild6J.elf_audit.wx_segments_count, 0);

    const chElf7Path = path.join(workDir, 'noble-nssa2b-7kern-ch-tap0.elf');
    const chBuild7 = runCmd(NOBLE_LOWER_BIN, [
      ...common7KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--output', chElf7Path,
    ]);
    assert.equal(chBuild7.status, 0, `build-pvh-unikernel(CH 7-kernel) failed:\n${chBuild7.stdout}\n${chBuild7.stderr}`);
    const chBuild7J = parseJsonOrThrow(chBuild7.stdout, 'build-pvh-unikernel(CH 7-kernel)');
    assert.equal(chBuild7J.built, true);
    assert.equal(chBuild7J.c_opt_flag, '-O2');
    assert.equal(chBuild7J.has_verified_cmd_router_only, true);
    assert.equal(chBuild7J.verified_kernels_count, 7);
    assert.equal(chBuild7J.verified_total_text_bytes, 4774);
    assert.equal(chBuild7J.verified_section_bytes, 8192);
    assert.equal(chBuild7J.elf_audit.verified_section_size, 8192);
    assert.deepEqual(chBuild7J.elf_audit.verified_7slot_exact_match, [true, true, true, true, true, true, true]);
    assert.equal(chBuild7J.resp_cmd_router_text_len, 3984);
    assert.equal(chBuild7J.resp_cmd_router_text_blake3, rcrBlake3);
    assert.ok(
      chBuild7J.c_text_section_bytes < chBuild6J.c_text_section_bytes,
      `Equal-flag -O2 7-kernel .text (${chBuild7J.c_text_section_bytes}) MUST be < 6-kernel (${chBuild6J.c_text_section_bytes})`,
    );
    assert.ok(
      chBuild7J.c_text_section_bytes < 45056,
      `Equal-flag -O2 7-kernel .text (${chBuild7J.c_text_section_bytes}) MUST be < 45056 B to drop 1 C page`,
    );
    assert.ok(chBuild7J.elf_audit.elf_size_bytes < MAX_RESP_UNIKERNEL_ELF_BYTES);
    assert.equal(chBuild7J.elf_audit.wx_segments_count, 0);
    const chReadelf7 = inspectElfWithReadelf(chElf7Path);

    const qemuElf7Path = path.join(workDir, 'noble-nssa2b-7kern-qemu-modern.elf');
    const qemuBuild7 = runCmd(NOBLE_LOWER_BIN, [
      ...common7KernelArgs,
      '--output', qemuElf7Path,
    ]);
    assert.equal(qemuBuild7.status, 0, `build-pvh-unikernel(QEMU 7-kernel) failed:\n${qemuBuild7.stdout}\n${qemuBuild7.stderr}`);
    const qemuBuild7J = parseJsonOrThrow(qemuBuild7.stdout, 'build-pvh-unikernel(QEMU 7-kernel)');
    assert.equal(qemuBuild7J.built, true);
    assert.equal(qemuBuild7J.c_opt_flag, '-O2');
    assert.equal(qemuBuild7J.has_verified_cmd_router_only, true);
    assert.equal(qemuBuild7J.verified_kernels_count, 7);
    assert.equal(qemuBuild7J.verified_total_text_bytes, 4774);
    assert.equal(qemuBuild7J.verified_section_bytes, 8192);
    assert.equal(qemuBuild7J.elf_audit.verified_section_size, 8192);
    assert.deepEqual(qemuBuild7J.elf_audit.verified_7slot_exact_match, [true, true, true, true, true, true, true]);
    const qemuReadelf7 = inspectElfWithReadelf(qemuElf7Path);

    const leafSpecs = [
      { slot: 0, leaf: 'resp_index_lf_avx512', offsetHex: '0x000', expectedBytes: 191, expectedBlake3: proveRiJ.text_blake3 },
      { slot: 1, leaf: 'fnv1a_hash_u8', offsetHex: '0x200', expectedBytes: 47, expectedBlake3: emitFnvJ.text_blake3 },
      { slot: 2, leaf: 'bytes_eq_avx512', offsetHex: '0x400', expectedBytes: 134, expectedBlake3: emitEqJ.text_blake3 },
      { slot: 3, leaf: 'rfc1071_cksum_u8', offsetHex: '0x600', expectedBytes: 215, expectedBlake3: emitCkJ.text_blake3 },
      { slot: 4, leaf: 'virtio_rx_consume_validate', offsetHex: '0x800', expectedBytes: 119, expectedBlake3: emitVc.text_blake3 },
      { slot: 5, leaf: 'virtio_rx_recycle_avail', offsetHex: '0xa00', expectedBytes: 84, expectedBlake3: emitVr.text_blake3 },
    ];

    const baseChVaddr = Number(chBuild7J.elf_audit.verified_section_vaddr);
    const baseQemuVaddr = Number(qemuBuild7J.elf_audit.verified_section_vaddr);
    const chSlot6Vaddr = baseChVaddr + 4096;
    const qemuSlot6Vaddr = baseQemuVaddr + 4096;
    assert.equal(chBuild7J.resp_cmd_router_vaddr, `0x${chSlot6Vaddr.toString(16).padStart(8, '0')}`);
    assert.equal(qemuBuild7J.resp_cmd_router_vaddr, `0x${qemuSlot6Vaddr.toString(16).padStart(8, '0')}`);

    // Warm leafOleanDir sequentially on ALL 6 CH slots (0..5), carrying forward
    // authenticated_base_olean_pins AND chaining the verifier-owned `PinnedLeafProvenanceManifest`
    // (`absent` -> pin1 -> ... -> pin6, `R35 P1-2`)!
    const leafManifestPath = path.join(workDir, 'leaf-provenance-manifest.json');
    let leafManifestPin = 'absent';
    const chReceiptArgs = [];
    const chSlotReceipts = [];
    const leafBasePins = {};
    const formatLeafBasePinsCsv = () => {
      const entries = Object.entries(leafBasePins);
      return entries.length > 0 ? entries.map(([mod, hash]) => `${mod}=${hash}`).join(',') : null;
    };
    for (let i = 0; i < 6; i++) {
      const spec = leafSpecs[i];
      const vaddrStart = baseChVaddr + i * 512;
      const rPath = path.join(workDir, `pcc-ch-slot${i}-${spec.leaf}.json`);
      const rJ = verifyFinalElfLeafPcc({
        leaf: spec.leaf,
        elfPath: chElf7Path,
        vaddr: vaddrStart,
        outPath: rPath,
        oleanDir: leafOleanDir,
        expectedOleanPinsCsv: formatLeafBasePinsCsv(),
        writeLeafManifestPath: leafManifestPath,
        expectedLeafManifestBlake3: leafManifestPin,
        verifyEnv,
      });
      assert.ok(
        rJ.authenticated_base_olean_pins &&
          Object.keys(rJ.authenticated_base_olean_pins).length > 0,
        `CH Slot ${i} (${spec.leaf}) MUST emit authenticated_base_olean_pins`,
      );
      assert.ok(
        typeof rJ.leaf_manifest_blake3 === 'string' && /^[0-9a-f]{64}$/.test(rJ.leaf_manifest_blake3),
        `CH Slot ${i} (${spec.leaf}) MUST emit 64-hex leaf_manifest_blake3 (got ${rJ.leaf_manifest_blake3})`,
      );
      leafManifestPin = rJ.leaf_manifest_blake3;
      Object.assign(leafBasePins, rJ.authenticated_base_olean_pins);
      assert.equal(rJ.text_size_bytes, spec.expectedBytes);
      assert.equal(rJ.text_blake3, spec.expectedBlake3);
      chSlotReceipts.push({ slot: i, fn_name: spec.leaf, vaddr: `0x${vaddrStart.toString(16)}`, receipt: rJ });
      chReceiptArgs.push('--receipt', rPath);
      const ind = rJ.independent_kernel_recheck;
      console.log(
        `  [PASS] CH   Slot ${i} ${spec.leaf.padEnd(26)} (${String(rJ.text_size_bytes).padStart(4)} B @ 0x${vaddrStart.toString(16)}): nanoda=${ind.nanoda_ms}ms + paranoid PASS | leaf_manifest=${leafManifestPin.slice(0, 16)}...`,
      );
    }

    // Parallel warm verification for ALL 6 QEMU leaf slots + matched-`-O2` 6-kernel baseline slots
    const leafBasePinsCsv = formatLeafBasePinsCsv();
    assert.ok(leafBasePinsCsv, 'accumulated leaf authenticated_base_olean_pins MUST be non-empty');
    const baseCh6Vaddr = Number(chBuild6J.elf_audit.verified_section_vaddr);
    const qemuLeafPaths = Array.from({ length: 6 }, (_, i) =>
      path.join(workDir, `pcc-qemu-slot${i}-${leafSpecs[i].leaf}.json`),
    );
    const ch6LeafPaths = Array.from({ length: 6 }, (_, i) =>
      path.join(workDir, `pcc-ch6-slot${i}-${leafSpecs[i].leaf}.json`),
    );
    const [qemuLeafReceipts, ch6LeafReceipts] = await Promise.all([
      Promise.all(
        Array.from({ length: 6 }, (_, i) =>
          verifyFinalElfLeafPccAsync({
            leaf: leafSpecs[i].leaf,
            elfPath: qemuElf7Path,
            vaddr: baseQemuVaddr + i * 512,
            outPath: qemuLeafPaths[i],
            oleanDir: leafOleanDir,
            expectedOleanPinsCsv: leafBasePinsCsv,
            verifyEnv,
          }),
        ),
      ),
      Promise.all(
        Array.from({ length: 6 }, (_, i) =>
          verifyFinalElfLeafPccAsync({
            leaf: leafSpecs[i].leaf,
            elfPath: chElf6Path,
            vaddr: baseCh6Vaddr + i * 512,
            outPath: ch6LeafPaths[i],
            oleanDir: leafOleanDir,
            expectedOleanPinsCsv: leafBasePinsCsv,
            verifyEnv,
          }),
        ),
      ),
    ]);

    const qemuReceiptArgs = [];
    const qemuSlotReceipts = [];
    for (let i = 0; i < 6; i++) {
      const spec = leafSpecs[i];
      const rJ = qemuLeafReceipts[i];
      assert.equal(rJ.text_size_bytes, spec.expectedBytes);
      assert.equal(rJ.text_blake3, spec.expectedBlake3);
      qemuSlotReceipts.push({
        slot: i,
        fn_name: spec.leaf,
        vaddr: `0x${(baseQemuVaddr + i * 512).toString(16)}`,
        receipt: rJ,
      });
      qemuReceiptArgs.push('--receipt', qemuLeafPaths[i]);
    }

    // Slot 6 (`resp_cmd_router`, 3,984 B): Consumer-owned `verify-store-world-pcc --vaddr
    // --independent-kernel --register-store` directly inside BOTH final booted PVH ELFs so
    // `coverage-report` authenticates Slot 6 against the hash-pinned `PinnedStoreWorldCalleeStore`
    // (`R32 P2-D`).
    const swStoreDir = path.join(workDir, 'sw-callee-store');
    const chSlot6Path = path.join(workDir, 'pcc-ch-slot6-resp_cmd_router.json');
    const chSlot6Res = verifyFinalElfStoreWorldPcc({
      ssaPath: ROUTER_SSA_PATH,
      elfPath: chElf7Path,
      witnessPath: rcrWitnessPath,
      vaddr: chSlot6Vaddr,
      outPath: chSlot6Path,
      oleanDir: swOleanDir,
      registerStoreDir: swStoreDir,
      expectedDestStoreBlake3: 'absent',
      verifyEnv,
      label: 'CH Slot 6 resp_cmd_router',
    });
    chReceiptArgs.push('--receipt', chSlot6Path);
    const chSlot6Ind = chSlot6Res.receipt.independent_kernel_recheck;
    assert.ok(
      chSlot6Res.receipt.authenticated_base_olean_pins &&
        Object.keys(chSlot6Res.receipt.authenticated_base_olean_pins).length > 0,
      'CH cold Slot 6 verification MUST emit authenticated_base_olean_pins'
    );
    const swStorePin = chSlot6Res.receipt.store_index_blake3;
    assert.ok(
      typeof swStorePin === 'string' && /^[0-9a-f]{64}$/.test(swStorePin),
      `CH Slot 6 --register-store MUST emit 64-hex store_index_blake3 (got ${swStorePin})`,
    );
    const swBaseOleanPinsCsv = Object.entries(chSlot6Res.receipt.authenticated_base_olean_pins)
      .map(([mod, hash]) => `${mod}=${hash}`)
      .join(',');
    console.log(
      `  [PASS] CH   Slot 6 resp_cmd_router            (3984 B @ 0x${chSlot6Vaddr.toString(16)}): nanoda=${chSlot6Ind.nanoda_ms}ms + paranoid=${chSlot6Ind.leanchecker_paranoid_ms}ms | inclusive_res=${chSlot6Res.receipt.inclusive_resource_verified} nonvacuous=${chSlot6Res.receipt.entry_pre_nonvacuous_verified} | sw_store=${swStorePin.slice(0, 16)}...`,
    );

    const qemuSlot6Path = path.join(workDir, 'pcc-qemu-slot6-resp_cmd_router.json');
    const qemuSlot6Res = verifyFinalElfStoreWorldPcc({
      ssaPath: ROUTER_SSA_PATH,
      elfPath: qemuElf7Path,
      witnessPath: rcrWitnessPath,
      vaddr: qemuSlot6Vaddr,
      outPath: qemuSlot6Path,
      oleanDir: swOleanDir,
      expectedOleanPinsCsv: swBaseOleanPinsCsv,
      registerStoreDir: swStoreDir,
      expectedDestStoreBlake3: swStorePin,
      verifyEnv,
      label: 'QEMU Slot 6 resp_cmd_router',
    });
    assert.equal(
      qemuSlot6Res.receipt.store_index_blake3,
      swStorePin,
      'QEMU Slot 6 idempotent --register-store MUST preserve exact store_index_blake3 pin',
    );
    qemuReceiptArgs.push('--receipt', qemuSlot6Path);
    const qemuSlot6Ind = qemuSlot6Res.receipt.independent_kernel_recheck;
    console.log(
      `  [PASS] QEMU Slot 6 resp_cmd_router            (3984 B @ 0x${qemuSlot6Vaddr.toString(16)}): nanoda=${qemuSlot6Ind.nanoda_ms}ms + paranoid=${qemuSlot6Ind.leanchecker_paranoid_ms}ms | inclusive_res=${qemuSlot6Res.receipt.inclusive_resource_verified} nonvacuous=${qemuSlot6Res.receipt.entry_pre_nonvacuous_verified} | sw_store=${swStorePin.slice(0, 16)}...`,
    );

    // Coverage report on matched-`-O2` 6-kernel baseline + BOTH 7-kernel ELFs + Gate G2 monotonicity!
    const ch6ReceiptArgs = [];
    for (let i = 0; i < 6; i++) {
      assert.equal(ch6LeafReceipts[i].text_size_bytes, leafSpecs[i].expectedBytes);
      assert.equal(ch6LeafReceipts[i].text_blake3, leafSpecs[i].expectedBlake3);
      ch6ReceiptArgs.push('--receipt', ch6LeafPaths[i]);
    }
    const reportCh6Path = path.join(workDir, 'coverage-report-ch-6kernel-o2.json');
    const covCh6Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', chElf6Path,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafManifestPin,
      ...ch6ReceiptArgs,
      '--out', reportCh6Path,
    ]);
    assert.equal(covCh6Res.status, 0, `coverage-report(CH 6-kernel -O2) failed:\n${covCh6Res.stdout}\n${covCh6Res.stderr}`);
    const covCh6J = parseJsonOrThrow(covCh6Res.stdout, 'coverage-report(CH 6-kernel -O2)');
    assert.equal(covCh6J.provenance_verified, true);
    assert.equal(covCh6J.verified_exec_bytes, 790);
    assert.equal(covCh6J.verified_functions.length, 6);

    const reportCh7Path = path.join(workDir, 'coverage-report-ch-7kernel.json');
    const reportQemu7Path = path.join(workDir, 'coverage-report-qemu-7kernel.json');

    const covCh7Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', chElf7Path,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafManifestPin,
      '--store-world-callee-store', swStoreDir,
      '--expected-store-world-callee-store-blake3', swStorePin,
      ...chReceiptArgs,
      '--out', reportCh7Path,
    ]);
    assert.equal(covCh7Res.status, 0, `coverage-report(CH 7-kernel) failed:\n${covCh7Res.stdout}\n${covCh7Res.stderr}`);
    const covCh7J = parseJsonOrThrow(covCh7Res.stdout, 'coverage-report(CH 7-kernel)');
    assert.equal(covCh7J.provenance_verified, true);
    assert.equal(covCh7J.verified_exec_bytes, 4774);
    assert.equal(covCh7J.verified_functions.length, 7);
    assert.ok(
      covCh7J.unverified_text_bytes < 52458,
      `CH unverified_text_bytes (${covCh7J.unverified_text_bytes}) MUST be < 52458`,
    );

    const covQemu7Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', qemuElf7Path,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafManifestPin,
      '--store-world-callee-store', swStoreDir,
      '--expected-store-world-callee-store-blake3', swStorePin,
      ...qemuReceiptArgs,
      '--out', reportQemu7Path,
    ]);
    assert.equal(covQemu7Res.status, 0, `coverage-report(QEMU 7-kernel) failed:\n${covQemu7Res.stdout}\n${covQemu7Res.stderr}`);
    const covQemu7J = parseJsonOrThrow(covQemu7Res.stdout, 'coverage-report(QEMU 7-kernel)');
    assert.equal(covQemu7J.provenance_verified, true);
    assert.equal(covQemu7J.verified_exec_bytes, 4774);
    assert.equal(covQemu7J.verified_functions.length, 7);
    assert.ok(
      covQemu7J.unverified_text_bytes < 52458,
      `QEMU unverified_text_bytes (${covQemu7J.unverified_text_bytes}) MUST be < 52458`,
    );

    const gateChRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', reportCh7Path,
      '--baseline', hw56BaselinePath,
      '--require-verified-slots', '7',
      '--min-verified-exec-bytes', '4774',
      '--require-provenance',
    ]);
    assert.equal(gateChRes.status, 0, `check-coverage-gate(CH) failed:\n${gateChRes.stdout}\n${gateChRes.stderr}`);
    const gateChJ = parseJsonOrThrow(gateChRes.stdout, 'check-coverage-gate(CH)');
    assert.equal(gateChJ.passed, true);
    assert.ok(gateChJ.delta_bytes < 0);

    const gateQemuRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', reportQemu7Path,
      '--baseline', hw56BaselinePath,
      '--require-verified-slots', '7',
      '--min-verified-exec-bytes', '4774',
      '--require-provenance',
    ]);
    assert.equal(gateQemuRes.status, 0, `check-coverage-gate(QEMU) failed:\n${gateQemuRes.stdout}\n${gateQemuRes.stderr}`);
    const gateQemuJ = parseJsonOrThrow(gateQemuRes.stdout, 'check-coverage-gate(QEMU)');
    assert.equal(gateQemuJ.passed, true);
    assert.ok(gateQemuJ.delta_bytes < 0);

    const sixCRegionBytes = covCh6J.total_exec_bytes - chBuild6J.verified_section_bytes;
    const sevenCRegionBytes = covCh7J.total_exec_bytes - chBuild7J.verified_section_bytes;
    const equalFlagO2Decomposition = {
      c_opt_flag: '-O2',
      six_kernel_c_opt_flag: chBuild6J.c_opt_flag,
      seven_kernel_c_opt_flag: chBuild7J.c_opt_flag,
      six_kernel_cflags: chBuild6J.cflags,
      seven_kernel_cflags: chBuild7J.cflags,
      six_kernel_has_verified_cmd_router_only: chBuild6J.has_verified_cmd_router_only,
      seven_kernel_has_verified_cmd_router_only: chBuild7J.has_verified_cmd_router_only,
      six_kernel_c_text_bytes: chBuild6J.c_text_section_bytes,
      seven_kernel_c_text_bytes: chBuild7J.c_text_section_bytes,
      c_text_section_delta: chBuild7J.c_text_section_bytes - chBuild6J.c_text_section_bytes,
      six_kernel_c_region_bytes: sixCRegionBytes,
      seven_kernel_c_region_bytes: sevenCRegionBytes,
      c_region_delta: sevenCRegionBytes - sixCRegionBytes,
      six_kernel_verified_section_bytes: chBuild6J.verified_section_bytes,
      seven_kernel_verified_section_bytes: chBuild7J.verified_section_bytes,
      verified_section_delta: chBuild7J.verified_section_bytes - chBuild6J.verified_section_bytes,
      six_kernel_verified_bytes: covCh6J.verified_exec_bytes,
      seven_kernel_verified_bytes: covCh7J.verified_exec_bytes,
      verified_bytes_delta: covCh7J.verified_exec_bytes - covCh6J.verified_exec_bytes,
      six_kernel_total_exec_bytes: covCh6J.total_exec_bytes,
      seven_kernel_total_exec_bytes: covCh7J.total_exec_bytes,
      six_kernel_unverified_text_bytes: covCh6J.unverified_text_bytes,
      seven_kernel_unverified_text_bytes: covCh7J.unverified_text_bytes,
      unverified_text_delta: covCh7J.unverified_text_bytes - covCh6J.unverified_text_bytes,
    };
    assert.equal(equalFlagO2Decomposition.six_kernel_c_opt_flag, '-O2');
    assert.equal(equalFlagO2Decomposition.seven_kernel_c_opt_flag, '-O2');
    assert.ok(equalFlagO2Decomposition.c_text_section_delta < 0);
    assert.ok(equalFlagO2Decomposition.unverified_text_delta < 0);

    console.log(
      `  [PASS] Equal-Flag -O2 Decomposition: c_text ${equalFlagO2Decomposition.six_kernel_c_text_bytes} -> ${equalFlagO2Decomposition.seven_kernel_c_text_bytes} (${equalFlagO2Decomposition.c_text_section_delta} B) | c_region ${sixCRegionBytes} -> ${sevenCRegionBytes} (${equalFlagO2Decomposition.c_region_delta} B) | verified_sec ${chBuild6J.verified_section_bytes} -> ${chBuild7J.verified_section_bytes} (+${equalFlagO2Decomposition.verified_section_delta} B) | verified ${covCh6J.verified_exec_bytes} -> ${covCh7J.verified_exec_bytes} (+${equalFlagO2Decomposition.verified_bytes_delta} B) | unverified ${covCh6J.unverified_text_bytes} -> ${covCh7J.unverified_text_bytes} (${equalFlagO2Decomposition.unverified_text_delta} B)`,
    );
    console.log(
      `  [PASS] Gate G2 CH:   verified_exec_bytes=4774 (+6.04x) | unverified_text_bytes: 52458 -> ${covCh7J.unverified_text_bytes} (delta=${gateChJ.delta_bytes} B) | provenance_verified=true`,
    );
    console.log(
      `  [PASS] Gate G2 QEMU: verified_exec_bytes=4774 (+6.04x) | unverified_text_bytes: 52458 -> ${covQemu7J.unverified_text_bytes} (delta=${gateQemuJ.delta_bytes} B) | provenance_verified=true`,
    );

    // ========================================================================
    // STEP C: Live Cloud Hypervisor 54.0 7-Kernel PVH Unikernel (`tap0`)
    // ========================================================================
    console.log('\n=== [Step C] Live Cloud Hypervisor 54.0 7-Kernel PVH Unikernel (`tap0`, `172.16.2.54:6379`) ===');
    activeVm = await spawnUnikernelUntilReady(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel', chElf7Path,
        '--cpus', 'boot=1',
        '--memory', 'size=128M',
        '--serial', 'tty',
        '--console', 'off',
        '--net', `tap=${CH_TAP_NAME},offload_tso=off,offload_ufo=off,offload_csum=off`,
      ],
      'Cloud Hypervisor 7-Kernel',
    );
    const chReadyMs = activeVm.readyMs;
    const chReadyJson = activeVm.readyJson;
    assert.equal(chReadyJson.ip, CH_GUEST_IP);
    assert.equal(chReadyJson.port, RESP_PORT);
    assert.equal(chReadyJson.verified_kernels_count, 7);
    assert.equal(chReadyJson.in_guest_7slot_rx_blake3_verified, true);
    assert.equal(chReadyJson.resp_cmd_router_rx_blake3, rcrBlake3);
    assert.equal(chReadyJson.cr0_wp, 1);
    assert.equal(chReadyJson.efer_nxe, 1);
    assert.equal(chReadyJson.wx_4kb_pagetables, true);

    const chFirstPongMs = await waitForFirstPong(CH_GUEST_IP, RESP_PORT, activeVm.tBootStart, 10000);
    const chConformance = await runRespConformance({
      host: CH_GUEST_IP,
      port: RESP_PORT,
      expectNoble: true,
    });
    assert.equal(chConformance.ok, true);
    assert.equal(chConformance.passed, 13);
    assert.equal(chConformance.total, 13);
    assert.equal(chConformance.info.verified_kernels_count, '7');
    assert.equal(chConformance.info.noble_verified_kernels, '7');
    assert.equal(chConformance.info.noble_verified_rx_bytes, '4774');
    assert.ok(
      Number(chConformance.info.noble_verified_cmd_router_calls) > 0,
      `CH noble_verified_cmd_router_calls must be > 0, got ${chConformance.info.noble_verified_cmd_router_calls}`,
    );

    const chShutClient = await RespClient.connect(CH_GUEST_IP, RESP_PORT, 3000);
    try {
      const r = await chShutClient.command('SHUTDOWN');
      assert.deepEqual(r, { type: 'simple', value: 'OK' });
    } finally {
      chShutClient.close();
    }
    const chExit = await Promise.race([
      activeVm.exitPromise,
      new Promise((_, rej) => setTimeout(() => rej(new Error('Cloud Hypervisor SHUTDOWN timeout')), 10000)),
    ]);
    assert.equal(chExit.code, 0, `Expected Cloud Hypervisor exit 0, got code=${chExit.code}`);
    const chShutdown = extractPrefixedJson(activeVm.getStdout(), 'NOBLE_RESP_SHUTDOWN:', 'Cloud Hypervisor SHUTDOWN');
    assert.equal(chShutdown.serve_rc, 0);
    assert.ok(chShutdown.verified_cmd_router_calls > 0);
    assert.ok(chShutdown.verified_cmd_router_hits > 0);
    assert.equal(chShutdown.cmd_router_precond_rejects, 0);
    assert.ok(chShutdown.index_calls > 0);
    assert.ok(chShutdown.fnv1a_calls > 0);
    assert.ok(chShutdown.memeq_calls > 0);
    assert.ok(chShutdown.cksum_calls > 0);
    assert.ok(chShutdown.virtio_consume_calls > 0);
    assert.ok(chShutdown.virtio_recycle_calls > 0);
    console.log(
      `  [PASS] Cloud Hypervisor 7-Kernel 13/13 PASS | boot->ready=${chReadyMs}ms boot->pong=${chFirstPongMs}ms | cmd_router_calls=${chShutdown.verified_cmd_router_calls} (hits=${chShutdown.verified_cmd_router_hits}, rejects=0) | exit=0`,
    );
    activeVm = null;

    // ========================================================================
    // STEP D: Live QEMU 11.1.2 KVM 7-Kernel Pure Modern VirtIO 1.0
    // ========================================================================
    console.log('\n=== [Step D] Live QEMU 11.1.2 KVM 7-Kernel Pure Modern VirtIO 1.0 (`disable-legacy=on`) ===');
    const qemuPort = await allocateEphemeralPort('127.0.0.1');
    activeVm = await spawnUnikernelUntilReady(
      QEMU_BIN,
      [
        '-enable-kvm',
        '-cpu', 'host',
        '-m', '128M',
        '-nographic',
        '-no-reboot',
        '-kernel', qemuElf7Path,
        '-netdev', `user,id=n0,hostfwd=tcp:127.0.0.1:${qemuPort}-:6379`,
        '-device', 'virtio-net-pci,disable-legacy=on,netdev=n0',
      ],
      'QEMU KVM 7-Kernel Modern',
    );
    const qemuReadyMs = activeVm.readyMs;
    const qemuReadyJson = activeVm.readyJson;
    assert.equal(qemuReadyJson.verified_kernels_count, 7);
    assert.equal(qemuReadyJson.in_guest_7slot_rx_blake3_verified, true);
    assert.equal(qemuReadyJson.resp_cmd_router_rx_blake3, rcrBlake3);

    const qemuFirstPongMs = await waitForFirstPong('127.0.0.1', qemuPort, activeVm.tBootStart, 10000);
    const qemuConformance = await runRespConformance({
      host: '127.0.0.1',
      port: qemuPort,
      expectNoble: true,
    });
    assert.equal(qemuConformance.ok, true);
    assert.equal(qemuConformance.passed, 13);
    assert.equal(qemuConformance.total, 13);
    assert.equal(qemuConformance.info.verified_kernels_count, '7');
    assert.equal(qemuConformance.info.noble_verified_kernels, '7');
    assert.equal(qemuConformance.info.noble_verified_rx_bytes, '4774');
    assert.ok(
      Number(qemuConformance.info.noble_verified_cmd_router_calls) > 0,
      `QEMU noble_verified_cmd_router_calls must be > 0, got ${qemuConformance.info.noble_verified_cmd_router_calls}`,
    );

    const qShutClient = await RespClient.connect('127.0.0.1', qemuPort, 3000);
    try {
      const r = await qShutClient.command('SHUTDOWN');
      assert.deepEqual(r, { type: 'simple', value: 'OK' });
    } finally {
      qShutClient.close();
    }
    const qemuExit = await Promise.race([
      activeVm.exitPromise,
      new Promise((_, rej) => setTimeout(() => rej(new Error('QEMU SHUTDOWN timeout')), 10000)),
    ]);
    assert.equal(qemuExit.code, 0, `Expected QEMU exit 0, got code=${qemuExit.code}`);
    const qemuShutdown = extractPrefixedJson(activeVm.getStdout(), 'NOBLE_RESP_SHUTDOWN:', 'QEMU SHUTDOWN');
    assert.equal(qemuShutdown.serve_rc, 0);
    assert.ok(qemuShutdown.verified_cmd_router_calls > 0);
    assert.ok(qemuShutdown.verified_cmd_router_hits > 0);
    assert.equal(qemuShutdown.cmd_router_precond_rejects, 0);
    console.log(
      `  [PASS] QEMU KVM 7-Kernel 13/13 PASS | boot->ready=${qemuReadyMs}ms boot->pong=${qemuFirstPongMs}ms | cmd_router_calls=${qemuShutdown.verified_cmd_router_calls} (hits=${qemuShutdown.verified_cmd_router_hits}, rejects=0) | exit=0`,
    );
    activeVm = null;

    // ========================================================================
    // STEP E: Slot 6 Negative Controls (Host `verify-store-world-pcc --vaddr`
    //         Tamper Rejection + In-Guest `IN_GUEST_RX_HASH_MISMATCH` Halt!)
    // ========================================================================
    console.log('\n=== [Step E] Slot 6 (`resp_cmd_router`) Tamper Negative Controls ===');
    const tamperedElfPath = path.join(workDir, 'noble-nssa2b-tamper-resp-cmd-router.elf');
    const tamperBuild = runCmd(NOBLE_LOWER_BIN, [
      ...common7KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--diagnostic', 'tamper-resp-cmd-router',
      '--output', tamperedElfPath,
    ]);
    assert.equal(tamperBuild.status, 0, `build tamper-resp-cmd-router failed:\n${tamperBuild.stdout}\n${tamperBuild.stderr}`);
    const tamperBuildJ = parseJsonOrThrow(tamperBuild.stdout, 'build tamper-resp-cmd-router');
    const tamperSlot6Vaddr = Number(tamperBuildJ.elf_audit.verified_section_vaddr) + 4096;

    // Negative Control (a): Host `noble-pcc verify-store-world-pcc --vaddr` MUST fail closed!
    const hostTamperRes = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-store-world-pcc',
        '--ssa', ROUTER_SSA_PATH,
        '--elf', tamperedElfPath,
        '--witness', rcrWitnessPath,
        '--vaddr', `0x${tamperSlot6Vaddr.toString(16)}`,
        '--proof-dir', PROOF_DIR,
        '--olean-dir', swOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3', swBaseOleanPinsCsv,
        '--lean-bin', LEAN_BIN,
      ],
      { env: verifyEnv },
    );
    assert.notEqual(hostTamperRes.status, 0, 'verify-store-world-pcc MUST reject tampered Slot 6 ELF');
    const hostTamperJ = parseJsonOrThrow(hostTamperRes.stdout, 'verify-store-world-pcc(tamper)');
    assert.equal(hostTamperJ.verified, false);
    assert.equal(
      hostTamperJ.error_code,
      'E_PCC_SW_BYTES_MISMATCH',
      `Expected E_PCC_SW_BYTES_MISMATCH, got ${hostTamperJ.error_code}`,
    );

    // Negative Control (b): In-guest Ring-0 RX BLAKE3 self-check MUST halt before opening VirtIO!
    const guestTamperRun = runCmd(
      CLOUD_HYPERVISOR_BIN,
      ['--kernel', tamperedElfPath, '--cpus', 'boot=1', '--memory', 'size=128M', '--serial', 'tty', '--console', 'off'],
      { timeout: 15000, killSignal: 'SIGKILL' },
    );
    assert.equal(guestTamperRun.signal, null, `tamper-resp-cmd-router killed by signal ${guestTamperRun.signal}`);
    const guestTamperEv = extractEventJson(guestTamperRun.stdout, 'IN_GUEST_RX_HASH_MISMATCH', 'CH tamper-resp-cmd-router');
    assert.equal(guestTamperEv.resp_cmd_router_hash_match, false);
    assert.equal(guestTamperEv.resp_index_hash_match, true);
    assert.equal(guestTamperEv.fnv1a_hash_match, true);
    assert.equal(guestTamperEv.bytes_eq_hash_match, true);
    assert.equal(guestTamperEv.cksum_hash_match, true);
    assert.equal(guestTamperEv.virtio_consume_hash_match, true);
    assert.equal(guestTamperEv.virtio_recycle_hash_match, true);
    assert.equal(guestTamperEv.executed_verified_kernels, 0);
    assert.equal(guestTamperRun.stdout.includes('NOBLE_RESP_READY'), false);
    console.log(
      `  [PASS] Slot 6 Tamper Control: host verify-store-world-pcc -> ${hostTamperJ.error_code} + guest IN_GUEST_RX_HASH_MISMATCH (resp_cmd_router_hash_match=false, halted before VirtIO in ${guestTamperRun.wall_ms}ms)`,
    );

    // ========================================================================
    // STEP F: Load-Bearing Ablation (`--diagnostic stub-cmd-router`) on Live
    //         Cloud Hypervisor — Proves ZERO C Fallback for PING/SET/GET!
    // ========================================================================
    console.log('\n=== [Step F] Load-Bearing Ablation (`--diagnostic stub-cmd-router`) on Live Cloud Hypervisor ===');
    const stubRouterElfPath = path.join(workDir, 'noble-nssa2b-stub-cmd-router.elf');
    const stubRouterBuild = runCmd(NOBLE_LOWER_BIN, [
      ...common7KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--diagnostic', 'stub-cmd-router',
      '--output', stubRouterElfPath,
    ]);
    assert.equal(stubRouterBuild.status, 0, `build stub-cmd-router failed:\n${stubRouterBuild.stdout}\n${stubRouterBuild.stderr}`);
    const stubRouterBuildJ = parseJsonOrThrow(stubRouterBuild.stdout, 'build stub-cmd-router');
    assert.equal(stubRouterBuildJ.c_opt_flag, '-O2');
    assert.equal(stubRouterBuildJ.has_verified_cmd_router_only, true);

    activeVm = await spawnUnikernelUntilReady(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel', stubRouterElfPath,
        '--cpus', 'boot=1',
        '--memory', 'size=128M',
        '--serial', 'tty',
        '--console', 'off',
        '--net', `tap=${CH_TAP_NAME},offload_tso=off,offload_ufo=off,offload_csum=off`,
      ],
      'Cloud Hypervisor stub-cmd-router',
    );
    let stubPingReply = null;
    let stubSetReply = null;
    let stubGetReply = null;
    {
      const deadline = Date.now() + 8000;
      let client = null;
      let lastErr = null;
      while (Date.now() < deadline && !client) {
        try {
          client = await RespClient.connect(CH_GUEST_IP, RESP_PORT, 1000);
        } catch (err) {
          lastErr = err;
          await new Promise((r) => setTimeout(r, 20));
        }
      }
      assert.ok(client, `Failed connecting to stub-cmd-router guest: ${lastErr?.message || lastErr}`);
      try {
        stubPingReply = await client.command('PING');
        stubSetReply = await client.command('SET', 'ablation_k', 'ablation_v');
        stubGetReply = await client.command('GET', 'ablation_k');
      } finally {
        client.close();
      }
    }
    await activeVm.kill();
    activeVm = null;
    assert.equal(stubPingReply.type, 'error', `stub-cmd-router PING MUST fail, got ${JSON.stringify(stubPingReply)}`);
    assert.ok(String(stubPingReply.value).includes('unknown command'), `Unexpected stub PING error: ${stubPingReply.value}`);
    assert.equal(stubSetReply.type, 'error', `stub-cmd-router SET MUST fail, got ${JSON.stringify(stubSetReply)}`);
    assert.ok(String(stubSetReply.value).includes('unknown command'), `Unexpected stub SET error: ${stubSetReply.value}`);
    assert.equal(stubGetReply.type, 'error', `stub-cmd-router GET MUST fail, got ${JSON.stringify(stubGetReply)}`);
    assert.ok(String(stubGetReply.value).includes('unknown command'), `Unexpected stub GET error: ${stubGetReply.value}`);
    console.log(
      `  [PASS] stub-cmd-router Ablation: live TCP PING="${stubPingReply.value}", SET="${stubSetReply.value}", GET="${stubGetReply.value}" (ZERO C fallback confirmed!)`,
    );

    // ========================================================================
    // STEP G: Page-1 Hardware W^X Write-Fault (`--diagnostic wx-write-fault-page1`)
    //         on Live Cloud Hypervisor — Proves Page 1 (0x208000) is Hardware RX!
    // ========================================================================
    console.log('\n=== [Step G] Page-1 Hardware W^X Write-Fault (`--diagnostic wx-write-fault-page1`) on Live Cloud Hypervisor ===');
    const wxPage1ElfPath = path.join(workDir, 'noble-nssa2b-wx-write-fault-page1.elf');
    const wxPage1Build = runCmd(NOBLE_LOWER_BIN, [
      ...common7KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--diagnostic', 'wx-write-fault-page1',
      '--output', wxPage1ElfPath,
    ]);
    assert.equal(wxPage1Build.status, 0, `build wx-write-fault-page1 failed:\n${wxPage1Build.stdout}\n${wxPage1Build.stderr}`);
    const wxPage1BuildJ = parseJsonOrThrow(wxPage1Build.stdout, 'build wx-write-fault-page1');
    const wxPage1ExpectedCr2 = BigInt(wxPage1BuildJ.resp_cmd_router_vaddr);
    const wxPage1BasePlus4k = BigInt(wxPage1BuildJ.elf_audit.verified_section_vaddr) + 4096n;
    assert.equal(
      wxPage1ExpectedCr2,
      wxPage1BasePlus4k,
      `Expected Page-1 vaddr 0x${wxPage1BasePlus4k.toString(16)}, got ${wxPage1BuildJ.resp_cmd_router_vaddr}`,
    );

    const wxPage1Run = runCmd(
      CLOUD_HYPERVISOR_BIN,
      ['--kernel', wxPage1ElfPath, '--cpus', 'boot=1', '--memory', 'size=128M', '--serial', 'tty', '--console', 'off'],
      { timeout: 15000, killSignal: 'SIGKILL' },
    );
    assert.equal(wxPage1Run.signal, null, `wx-write-fault-page1 killed by signal ${wxPage1Run.signal}`);
    const wxPage1Ev = extractEventJson(wxPage1Run.stdout, 'HARDWARE_FAULT', 'CH wx-write-fault-page1');
    assert.equal(wxPage1Ev.vector, 14, `Expected #PF vector 14, got ${wxPage1Ev.vector}`);
    assert.equal(wxPage1Ev.err_code, 3, `Expected #PF err_code 3 (P=1, W=1), got ${wxPage1Ev.err_code}`);
    assert.equal(
      BigInt(wxPage1Ev.cr2),
      wxPage1ExpectedCr2,
      `Expected CR2=${wxPage1BuildJ.resp_cmd_router_vaddr}, got ${wxPage1Ev.cr2}`,
    );
    assert.equal(wxPage1Ev.cr0_wp, 1);
    assert.equal(wxPage1Ev.efer_nxe, 1);
    assert.equal(wxPage1Ev.executed_verified_kernels, 0);
    assert.equal(wxPage1Run.stdout.includes('NOBLE_RESP_READY'), false);
    console.log(
      `  [PASS] wx-write-fault-page1: hardware #PF vector=14 err_code=3 CR2=${wxPage1Ev.cr2} (cr0_wp=1, efer_nxe=1, halted in ${wxPage1Run.wall_ms}ms)`,
    );

    // ========================================================================
    // Write Canonical NSSA-2B 7-Kernel Unikernel Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-nssa2b-7kernel-unikernel-receipt/v1',
      milestone: 'NSSA-2B-Pillar-2',
      gate: 'G2',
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
      },
      equal_flag_o2_decomposition: equalFlagO2Decomposition,
      coverage_gate_g2: {
        hw56_baseline_verified_exec_bytes: hw56BaselineReport.verified_exec_bytes,
        hw56_baseline_unverified_text_bytes: hw56BaselineReport.unverified_text_bytes,
        matched_o2_6kernel_baseline: {
          c_opt_flag: chBuild6J.c_opt_flag,
          c_text_section_bytes: chBuild6J.c_text_section_bytes,
          verified_section_bytes: chBuild6J.verified_section_bytes,
          verified_exec_bytes: covCh6J.verified_exec_bytes,
          total_exec_bytes: covCh6J.total_exec_bytes,
          unverified_text_bytes: covCh6J.unverified_text_bytes,
          provenance_verified: covCh6J.provenance_verified,
        },
        cloud_hypervisor: {
          c_opt_flag: chBuild7J.c_opt_flag,
          c_text_section_bytes: chBuild7J.c_text_section_bytes,
          verified_section_bytes: chBuild7J.verified_section_bytes,
          has_verified_cmd_router_only: chBuild7J.has_verified_cmd_router_only,
          verified_exec_bytes: covCh7J.verified_exec_bytes,
          total_exec_bytes: covCh7J.total_exec_bytes,
          unverified_text_bytes: covCh7J.unverified_text_bytes,
          delta_unverified_bytes: gateChJ.delta_bytes,
          provenance_verified: covCh7J.provenance_verified,
          gate_passed: gateChJ.passed,
          coverage_report: covCh7J,
          gate_result: gateChJ,
        },
        qemu_kvm: {
          c_opt_flag: qemuBuild7J.c_opt_flag,
          c_text_section_bytes: qemuBuild7J.c_text_section_bytes,
          verified_section_bytes: qemuBuild7J.verified_section_bytes,
          has_verified_cmd_router_only: qemuBuild7J.has_verified_cmd_router_only,
          verified_exec_bytes: covQemu7J.verified_exec_bytes,
          total_exec_bytes: covQemu7J.total_exec_bytes,
          unverified_text_bytes: covQemu7J.unverified_text_bytes,
          delta_unverified_bytes: gateQemuJ.delta_bytes,
          provenance_verified: covQemu7J.provenance_verified,
          gate_passed: gateQemuJ.passed,
          coverage_report: covQemu7J,
          gate_result: gateQemuJ,
        },
      },
      slot6_resp_cmd_router_pcc: {
        ssa_path: 'kernels/nssa2/resp_cmd_router.nssa',
        fn_name: 'resp_cmd_router',
        text_bytes: 3984,
        text_blake3: rcrBlake3,
        cloud_hypervisor: {
          vaddr: chBuild7J.resp_cmd_router_vaddr,
          wall_ms: chSlot6Res.wall_ms,
          nanoda_ms: chSlot6Ind.nanoda_ms,
          leanchecker_paranoid_ms: chSlot6Ind.leanchecker_paranoid_ms,
          receipt: chSlot6Res.receipt,
        },
        qemu_kvm: {
          vaddr: qemuBuild7J.resp_cmd_router_vaddr,
          wall_ms: qemuSlot6Res.wall_ms,
          nanoda_ms: qemuSlot6Ind.nanoda_ms,
          leanchecker_paranoid_ms: qemuSlot6Ind.leanchecker_paranoid_ms,
          receipt: qemuSlot6Res.receipt,
        },
      },
      unikernel_elf: {
        cloud_hypervisor_elf_size_bytes: chBuild7J.elf_audit.elf_size_bytes,
        qemu_elf_size_bytes: qemuBuild7J.elf_audit.elf_size_bytes,
        verified_section_size_bytes: 8192,
        verified_kernels_count: 7,
        verified_total_text_bytes: 4774,
        cloud_hypervisor_readelf: chReadelf7,
        qemu_readelf: qemuReadelf7,
        cloud_hypervisor_leaf_slots: chSlotReceipts,
        qemu_leaf_slots: qemuSlotReceipts,
      },
      live_cloud_hypervisor_7kernel: {
        boot_to_ready_ms: chReadyMs,
        boot_to_first_pong_ms: chFirstPongMs,
        ready_telemetry: chReadyJson,
        conformance: {
          ok: chConformance.ok,
          passed: chConformance.passed,
          total: chConformance.total,
          info: chConformance.info,
        },
        clean_shutdown: {
          exit_code: chExit.code,
          shutdown_telemetry: chShutdown,
        },
      },
      live_qemu_kvm_7kernel: {
        boot_to_ready_ms: qemuReadyMs,
        boot_to_first_pong_ms: qemuFirstPongMs,
        ready_telemetry: qemuReadyJson,
        conformance: {
          ok: qemuConformance.ok,
          passed: qemuConformance.passed,
          total: qemuConformance.total,
          info: qemuConformance.info,
        },
        clean_shutdown: {
          exit_code: qemuExit.code,
          shutdown_telemetry: qemuShutdown,
        },
      },
      slot6_tamper_negative_controls: {
        host_verify_store_world_pcc: {
          rejected: true,
          error_code: hostTamperJ.error_code,
          vaddr: `0x${tamperSlot6Vaddr.toString(16)}`,
        },
        in_guest_rx_hash_mismatch: {
          halted_before_virtio: true,
          wall_ms: guestTamperRun.wall_ms,
          event: guestTamperEv,
        },
      },
      stub_cmd_router_ablation: {
        diagnostic_mode: 'stub-cmd-router',
        c_opt_flag: stubRouterBuildJ.c_opt_flag,
        has_verified_cmd_router_only: stubRouterBuildJ.has_verified_cmd_router_only,
        ping_reply: stubPingReply,
        set_reply: stubSetReply,
        get_reply: stubGetReply,
        conformance_failed_as_expected: true,
      },
      wx_write_fault_page1: {
        diagnostic_mode: 'wx-write-fault-page1',
        target_vaddr: wxPage1BuildJ.resp_cmd_router_vaddr,
        halted_before_virtio: true,
        wall_ms: wxPage1Run.wall_ms,
        event: wxPage1Ev,
      },
    };

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
      console.log(
        `\n=== NSSA-2B PILLAR 2 (GATE G2) PASS: 7 verified kernels (4,774 B) live on Cloud Hypervisor + QEMU KVM! Wrote ${RECEIPT_PATH} ===`,
      );
    } else {
      console.log(
        `\n=== NSSA-2B PILLAR 2 (GATE G2) PASS (--no-write-receipt): 7 verified kernels (4,774 B) live on Cloud Hypervisor + QEMU KVM! ===`,
      );
    }
  } finally {
    if (activeVm) await activeVm.kill();
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('NSSA-2B PILLAR 2 FAILED:', err);
  process.exit(1);
});
