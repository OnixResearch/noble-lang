#!/usr/bin/env bun
/**
 * Milestone NSSA-3C: 9-Kernel Bare-Metal PVH Unikernel with Verified VirtIO 1.0 TX Split-Ring
 *
 * Embeds the two newly proved VirtIO 1.0 split-ring TX hot-path kernels from
 * `verification/gpu-lower/proofs/X86_64VirtioTxSem.lean`:
 *   - Slot 6 (`+0xc00`): `virtio_tx_reclaim_used` (96 B PIC x86_64, `lfence` acquire, zero double-fetch)
 *   - Slot 7 (`+0xe00`): `virtio_tx_submit_avail` (84 B PIC x86_64, `sfence` release barrier)
 * alongside the 6 HW-56 proved leaves (Slots 0..5, 790 B) and `resp_cmd_router` (Slot 8 at `+0x1000`,
 * 3,984 B StoreWorld `.nssa`) inside the SAME 2-page (8,192 B) hardware-`RX` `.text.noble_verified`
 * section on BOTH Cloud Hypervisor 54.0 (`tap0`) and QEMU 11.1.2 KVM:
 *   - `verified_exec_bytes`: 4,774 B -> 4,954 B (+180 B, zero extra RX pages)
 *   - `unverified_text_bytes`: STRICTLY BELOW 7-kernel baseline (`48,474 B`) at equal `-O2` via
 *     `noble-pcc check-coverage-gate --require-verified-slots 9 --min-verified-exec-bytes 4954 --require-provenance`
 *   - ALL 8 leaf slots (Slots 0..7) consumer-verified directly inside BOTH final booted PVH ELFs via
 *     `noble-pcc verify-leaf-pcc --independent-kernel`
 *   - Slot 8 (`resp_cmd_router`) consumer-verified directly inside BOTH final booted PVH ELFs via
 *     `noble-pcc verify-store-world-pcc --vaddr --independent-kernel --register-store`
 *   - Live Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM 13/13 TCP RESP2 conformance proving
 *     `noble_verified_tx_submit_calls > 0` AND `noble_verified_tx_reclaim_calls > 0` (`rejects == 0`)
 *   - Host (`E_PCC_LEAF_BYTES_MISMATCH`) + live in-guest (`IN_GUEST_RX_HASH_MISMATCH`) tamper negative
 *     controls on BOTH VirtIO TX slots (Slot 6 & Slot 7)
 *
 * Generates:
 *   verification/gpu-lower/receipts/nssa3c-9kernel-virtio-tx-unikernel-receipt.json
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
  '/tmp/noble-target-nssa3c/release/noble-lower',
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', 'noble-lower') : null,
]);
const NOBLE_PCC_BIN = resolveBin('NOBLE_PCC_BIN', [
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-pcc') : null,
  '/tmp/noble-target-nssa3c/release/noble-pcc',
  path.join(REPO_ROOT, 'target', 'release', 'noble-pcc'),
  process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', 'noble-pcc') : null,
]);

const ALLOW_DIRTY = process.argv.includes('--allow-dirty');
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
const BASELINE_7KERN_RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nssa2b-7kernel-unikernel-receipt.json',
);
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nssa3c-9kernel-virtio-tx-unikernel-receipt.json',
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

function extractLeanByteListHex(leanSrc, defName) {
  const re = new RegExp(`def\\s+${defName}\\s*:\\s*List\\s+UInt8\\s*:=\\s*\\[([\\s\\S]*?)\\]`);
  const m = leanSrc.match(re);
  assert(m, `Could not find ${defName} in Lean proof source`);
  const stripped = m[1].replace(/--[^\n]*/g, '');
  const matches = stripped.match(/0x[0-9a-fA-F]{2}/g) || [];
  return matches.map((h) => h.slice(2).toLowerCase()).join('');
}

function assembleStandalonePicSo(fnName, hexStr, outDir) {
  // Emits a loader-view-clean `-nostdlib` ELF64 `ET_DYN` shared object matching
  // `noble-lower`'s `package_pic_text_as_elf64_so` (strict closed PHDR allowlist:
  // `PT_LOAD(R)`, `PT_LOAD(RX)`, `PT_LOAD(RW)`, `PT_DYNAMIC`, non-exec `PT_GNU_STACK`;
  // zero `PT_PHDR`, zero relocations, zero `DT_NEEDED`, zero `W+X`).
  const textBytes = Buffer.from(hexStr, 'hex');
  assert(textBytes.length > 0 && textBytes.length <= 4096, `Invalid byte list length for ${fnName}`);

  const alignUp = (v, a) => (v + (a - 1)) & ~(a - 1);
  const shstrParts = ['.dynsym', '.dynstr', '.text', '.dynamic', '.symtab', '.strtab', '.shstrtab', '.hash'];
  const shNameOff = {};
  let shstrChunks = [Buffer.from([0])];
  let shstrLen = 1;
  for (const name of shstrParts) {
    shNameOff[name] = shstrLen;
    const b = Buffer.from(`${name}\0`, 'utf8');
    shstrChunks.push(b);
    shstrLen += b.length;
  }
  const shstrtab = Buffer.concat(shstrChunks);

  const dynstr = Buffer.concat([Buffer.from([0]), Buffer.from(`${fnName}\0`, 'utf8')]);
  const textVaddr = 0x1000n;

  const symEntries = Buffer.alloc(48);
  // Entry 1: STB_GLOBAL (1<<4) | STT_FUNC (2), STV_DEFAULT (0), shndx=3 (.text)
  symEntries.writeUInt32LE(1, 24);
  symEntries.writeUInt8((1 << 4) | 2, 28);
  symEntries.writeUInt8(0, 29);
  symEntries.writeUInt16LE(3, 30);
  symEntries.writeBigUInt64LE(textVaddr, 32);
  symEntries.writeBigUInt64LE(BigInt(textBytes.length), 40);

  const ehdrSize = 64;
  const phdrSize = 56;
  const shdrSize = 64;
  const phnum = 5;
  const dynsymOff = alignUp(ehdrSize + phnum * phdrSize, 8);
  const dynstrOff = dynsymOff + symEntries.length;
  const hashOff = alignUp(dynstrOff + dynstr.length, 4);
  const hashBytes = Buffer.alloc(20);
  hashBytes.writeUInt32LE(1, 0);
  hashBytes.writeUInt32LE(2, 4);
  hashBytes.writeUInt32LE(1, 8);
  hashBytes.writeUInt32LE(0, 12);
  hashBytes.writeUInt32LE(0, 16);
  const roFilesz = hashOff + hashBytes.length;
  assert(roFilesz <= 0x1000, `RO metadata exceeded 0x1000 for ${fnName}`);

  const textOff = 0x1000;
  const dynamicOff = 0x2000;
  const dynEntries = [
    [4n, BigInt(hashOff)],      // DT_HASH
    [6n, BigInt(dynsymOff)],    // DT_SYMTAB
    [5n, BigInt(dynstrOff)],    // DT_STRTAB
    [10n, BigInt(dynstr.length)], // DT_STRSZ
    [11n, 24n],                 // DT_SYMENT
    [0n, 0n],                   // DT_NULL
  ];
  const dynBytes = Buffer.alloc(dynEntries.length * 16);
  for (let i = 0; i < dynEntries.length; i++) {
    dynBytes.writeBigInt64LE(dynEntries[i][0], i * 16);
    dynBytes.writeBigUInt64LE(dynEntries[i][1], i * 16 + 8);
  }
  const rwFilesz = dynBytes.length;

  const symtabOff = alignUp(dynamicOff + rwFilesz, 8);
  const strtabOff = symtabOff + symEntries.length;
  const shstrtabOff = strtabOff + dynstr.length;
  const shoff = alignUp(shstrtabOff + shstrtab.length, 8);
  const shnum = 9;
  const totalLen = shoff + shnum * shdrSize;
  const elf = Buffer.alloc(totalLen);

  // ELF64 Header (ET_DYN, EM_X86_64)
  elf[0] = 0x7f; elf[1] = 0x45; elf[2] = 0x4c; elf[3] = 0x46;
  elf[4] = 2; elf[5] = 1; elf[6] = 1;
  elf.writeUInt16LE(3, 16);   // ET_DYN
  elf.writeUInt16LE(62, 18);  // EM_X86_64
  elf.writeUInt32LE(1, 20);   // EV_CURRENT
  elf.writeBigUInt64LE(BigInt(ehdrSize), 32); // e_phoff
  elf.writeBigUInt64LE(BigInt(shoff), 40);    // e_shoff
  elf.writeUInt16LE(ehdrSize, 52);
  elf.writeUInt16LE(phdrSize, 54);
  elf.writeUInt16LE(phnum, 56);
  elf.writeUInt16LE(shdrSize, 58);
  elf.writeUInt16LE(shnum, 60);
  elf.writeUInt16LE(7, 62);   // e_shstrndx = 7 (.shstrtab)

  const writePhdr = (idx, pType, pFlags, pOff, pVaddr, pFilesz, pMemsz, pAlign) => {
    const o = ehdrSize + idx * phdrSize;
    elf.writeUInt32LE(pType, o);
    elf.writeUInt32LE(pFlags, o + 4);
    elf.writeBigUInt64LE(BigInt(pOff), o + 8);
    elf.writeBigUInt64LE(BigInt(pVaddr), o + 16);
    elf.writeBigUInt64LE(BigInt(pVaddr), o + 24);
    elf.writeBigUInt64LE(BigInt(pFilesz), o + 32);
    elf.writeBigUInt64LE(BigInt(pMemsz), o + 40);
    elf.writeBigUInt64LE(BigInt(pAlign), o + 48);
  };
  writePhdr(0, 1, 4, 0, 0, roFilesz, roFilesz, 0x1000);                        // PT_LOAD(R)
  writePhdr(1, 1, 5, textOff, textVaddr, textBytes.length, textBytes.length, 0x1000); // PT_LOAD(RX)
  writePhdr(2, 1, 6, dynamicOff, dynamicOff, rwFilesz, rwFilesz, 0x1000);      // PT_LOAD(RW)
  writePhdr(3, 2, 6, dynamicOff, dynamicOff, rwFilesz, rwFilesz, 8);           // PT_DYNAMIC
  writePhdr(4, 0x6474e551, 6, 0, 0, 0, 0, 0x10);                               // PT_GNU_STACK(RW)

  symEntries.copy(elf, dynsymOff);
  dynstr.copy(elf, dynstrOff);
  hashBytes.copy(elf, hashOff);
  textBytes.copy(elf, textOff);
  dynBytes.copy(elf, dynamicOff);
  symEntries.copy(elf, symtabOff);
  dynstr.copy(elf, strtabOff);
  shstrtab.copy(elf, shstrtabOff);

  const writeShdr = (idx, name, type, flags, addr, off, size, link, info, align, entsize) => {
    const o = shoff + idx * shdrSize;
    elf.writeUInt32LE(name, o);
    elf.writeUInt32LE(type, o + 4);
    elf.writeBigUInt64LE(BigInt(flags), o + 8);
    elf.writeBigUInt64LE(BigInt(addr), o + 16);
    elf.writeBigUInt64LE(BigInt(off), o + 24);
    elf.writeBigUInt64LE(BigInt(size), o + 32);
    elf.writeUInt32LE(link, o + 40);
    elf.writeUInt32LE(info, o + 44);
    elf.writeBigUInt64LE(BigInt(align), o + 48);
    elf.writeBigUInt64LE(BigInt(entsize), o + 56);
  };
  writeShdr(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
  writeShdr(1, shNameOff['.dynsym'], 11, 2, dynsymOff, dynsymOff, symEntries.length, 2, 1, 8, 24);
  writeShdr(2, shNameOff['.dynstr'], 3, 2, dynstrOff, dynstrOff, dynstr.length, 0, 0, 1, 0);
  writeShdr(3, shNameOff['.text'], 1, 6, textVaddr, textOff, textBytes.length, 0, 0, 16, 0);
  writeShdr(4, shNameOff['.dynamic'], 6, 3, dynamicOff, dynamicOff, dynBytes.length, 2, 0, 8, 16);
  writeShdr(5, shNameOff['.symtab'], 2, 0, 0, symtabOff, symEntries.length, 6, 1, 8, 24);
  writeShdr(6, shNameOff['.strtab'], 3, 0, 0, strtabOff, dynstr.length, 0, 0, 1, 0);
  writeShdr(7, shNameOff['.shstrtab'], 3, 0, 0, shstrtabOff, shstrtab.length, 0, 0, 1, 0);
  writeShdr(8, shNameOff['.hash'], 5, 2, hashOff, hashOff, hashBytes.length, 1, 0, 4, 4);

  const soPath = path.join(outDir, `${fnName}.so`);
  fs.writeFileSync(soPath, elf);
  return {
    soPath,
    text_bytes_hex: hexStr,
    text_size_bytes: textBytes.length,
    text_blake3: blake3DomainHex('noble-pcc-text/v1', textBytes),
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
  assert.ok(
    fs.existsSync(BASELINE_7KERN_RECEIPT_PATH),
    `Missing 7-kernel baseline receipt at ${BASELINE_7KERN_RECEIPT_PATH}`,
  );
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
      `Refusing to generate canonical NSSA-3C receipt from dirty git tree (pass --allow-dirty ONLY for local dev testing):\n${gitStatusRes.stdout}`,
    );
  }
  const noblePccSha256 = sha256FileHex(NOBLE_PCC_BIN);
  const nobleLowerSha256 = sha256FileHex(NOBLE_LOWER_BIN);

  const baseline7Receipt = parseJsonOrThrow(
    fs.readFileSync(BASELINE_7KERN_RECEIPT_PATH, 'utf8'),
    'nssa2b 7-kernel receipt',
  );
  const baseline7ChReport = baseline7Receipt.coverage_gate_g2.cloud_hypervisor.coverage_report;
  const baseline7QemuReport = baseline7Receipt.coverage_gate_g2.qemu_kvm.coverage_report;
  assert.equal(baseline7ChReport.unverified_text_bytes, 48474);
  assert.equal(baseline7ChReport.verified_exec_bytes, 4774);
  assert.equal(baseline7QemuReport.unverified_text_bytes, 48474);
  assert.equal(baseline7QemuReport.verified_exec_bytes, 4774);

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-nssa3c-9kern-'));
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  const leafOleanDir = path.join(workDir, 'leaf_oleans');
  const swOleanDir = path.join(workDir, 'sw_oleans');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  fs.mkdirSync(leafOleanDir, { mode: 0o700 });
  fs.mkdirSync(swOleanDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  let activeVm = null;

  try {
    // ========================================================================
    // STEP A: Emit ALL 9 Kernel Artifacts (8 Proved Leaves + resp_cmd_router)
    // ========================================================================
    console.log('\n=== [Step A] Emit 8 Proved Leaf Kernels (incl. VirtIO TX 96 B + 84 B) + resp_cmd_router (3,984 B) ===');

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
    const virtioRxLeanSrc = fs.readFileSync(path.join(PROOF_DIR, 'X86_64VirtioDmaSem.lean'), 'utf8');
    const emitVc = assembleStandalonePicSo(
      'virtio_rx_consume_validate',
      extractLeanByteListHex(virtioRxLeanSrc, 'virtioRxConsumeValidateBytes'),
      workDir,
    );
    const emitVr = assembleStandalonePicSo(
      'virtio_rx_recycle_avail',
      extractLeanByteListHex(virtioRxLeanSrc, 'virtioRxRecycleAvailBytes'),
      workDir,
    );
    assert.equal(emitVc.text_size_bytes, 119);
    assert.equal(emitVr.text_size_bytes, 84);

    // Slots 6 & 7: VirtIO TX split-ring leaves (96 B, 84 B) from X86_64VirtioTxSem.lean
    const virtioTxLeanSrc = fs.readFileSync(path.join(PROOF_DIR, 'X86_64VirtioTxSem.lean'), 'utf8');
    const emitTxRec = assembleStandalonePicSo(
      'virtio_tx_reclaim_used',
      extractLeanByteListHex(virtioTxLeanSrc, 'virtioTxReclaimUsedBytes'),
      workDir,
    );
    const emitTxSub = assembleStandalonePicSo(
      'virtio_tx_submit_avail',
      extractLeanByteListHex(virtioTxLeanSrc, 'virtioTxSubmitAvailBytes'),
      workDir,
    );
    assert.equal(emitTxRec.text_size_bytes, 96);
    assert.equal(emitTxSub.text_size_bytes, 84);
    console.log(
      `  [OK] Assembled VirtIO TX leaves: virtio_tx_reclaim_used (96 B, blake3=${emitTxRec.text_blake3.slice(0, 16)}...) + virtio_tx_submit_avail (84 B, blake3=${emitTxSub.text_blake3.slice(0, 16)}...)`,
    );

    // Slot 8: resp_cmd_router (3,984 B) via `noble-lower compile-store-world --ssa`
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
    assert.equal(
      compileRcr.status,
      0,
      `compile-store-world(resp_cmd_router) failed:\n${compileRcr.stdout}\n${compileRcr.stderr}`,
    );
    const compileRcrJ = parseJsonOrThrow(compileRcr.stdout, 'compile-store-world(resp_cmd_router)');
    assert.equal(compileRcrJ.status, 'ok');
    assert.equal(compileRcrJ.artifact.fn_name, 'resp_cmd_router');
    assert.equal(compileRcrJ.artifact.linked_text_len, 3984);
    const rcrBlake3 = compileRcrJ.artifact.linked_text_blake3;
    console.log(
      `  [OK] Compiled resp_cmd_router.nssa -> ${compileRcrJ.artifact.linked_text_len} B | blake3=${rcrBlake3.slice(0, 16)}...`,
    );

    // ========================================================================
    // STEP B: Build Matched-`-O2` 7-Kernel Baseline + BOTH 9-Kernel PVH ELFs
    // ========================================================================
    console.log('\n=== [Step B] Build Matched-`-O2` 7-Kernel Baseline + CH & QEMU 9-Kernel PVH ELFs ===');

    const common7KernelArgs = [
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
      '--resp-cmd-router-elf', rcrSoPath,
      '--resp-cmd-router-expected-blake3', rcrBlake3,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ];

    const common9KernelArgs = [
      ...common7KernelArgs,
      '--virtio-tx-reclaim-pcc', emitTxRec.soPath,
      '--virtio-tx-reclaim-expected-blake3', emitTxRec.text_blake3,
      '--virtio-tx-reclaim-fn', 'virtio_tx_reclaim_used',
      '--virtio-tx-submit-pcc', emitTxSub.soPath,
      '--virtio-tx-submit-expected-blake3', emitTxSub.text_blake3,
      '--virtio-tx-submit-fn', 'virtio_tx_submit_avail',
    ];

    // Matched-`-O2` 7-kernel baseline build (strictly equal `-O2` flag!)
    const chElf7Path = path.join(workDir, 'noble-nssa3c-7kern-baseline-ch.elf');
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
    assert.equal(chBuild7J.has_verified_virtio_tx_only, false);
    assert.equal(chBuild7J.verified_kernels_count, 7);
    assert.equal(chBuild7J.verified_total_text_bytes, 4774);
    assert.equal(chBuild7J.verified_section_bytes, 8192);

    // Cloud Hypervisor 9-kernel PVH ELF
    const chElf9Path = path.join(workDir, 'noble-nssa3c-9kern-ch-tap0.elf');
    const chBuild9 = runCmd(NOBLE_LOWER_BIN, [
      ...common9KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--output', chElf9Path,
    ]);
    assert.equal(chBuild9.status, 0, `build-pvh-unikernel(CH 9-kernel) failed:\n${chBuild9.stdout}\n${chBuild9.stderr}`);
    const chBuild9J = parseJsonOrThrow(chBuild9.stdout, 'build-pvh-unikernel(CH 9-kernel)');
    assert.equal(chBuild9J.built, true);
    assert.equal(chBuild9J.c_opt_flag, '-O2');
    assert.equal(chBuild9J.has_verified_cmd_router_only, true);
    assert.equal(chBuild9J.has_verified_virtio_tx_only, true);
    assert.equal(chBuild9J.verified_kernels_count, 9);
    assert.equal(chBuild9J.verified_total_text_bytes, 4954);
    assert.equal(chBuild9J.verified_section_bytes, 8192);
    assert.equal(chBuild9J.elf_audit.verified_section_size, 8192);
    assert.deepEqual(
      chBuild9J.elf_audit.verified_9slot_exact_match,
      [true, true, true, true, true, true, true, true, true],
    );
    assert.equal(chBuild9J.virtio_tx_reclaim_text_bytes, 96);
    assert.equal(chBuild9J.virtio_tx_reclaim_text_blake3, emitTxRec.text_blake3);
    assert.equal(chBuild9J.virtio_tx_submit_text_bytes, 84);
    assert.equal(chBuild9J.virtio_tx_submit_text_blake3, emitTxSub.text_blake3);
    assert.equal(chBuild9J.resp_cmd_router_text_len, 3984);
    assert.equal(chBuild9J.resp_cmd_router_text_blake3, rcrBlake3);
    assert.ok(
      chBuild9J.c_text_section_bytes < chBuild7J.c_text_section_bytes,
      `Equal-flag -O2 9-kernel .text (${chBuild9J.c_text_section_bytes}) MUST be < 7-kernel (${chBuild7J.c_text_section_bytes})`,
    );
    assert.ok(chBuild9J.elf_audit.elf_size_bytes < MAX_RESP_UNIKERNEL_ELF_BYTES);
    assert.equal(chBuild9J.elf_audit.wx_segments_count, 0);
    const chReadelf9 = inspectElfWithReadelf(chElf9Path);

    // QEMU KVM 9-kernel PVH ELF
    const qemuElf9Path = path.join(workDir, 'noble-nssa3c-9kern-qemu-modern.elf');
    const qemuBuild9 = runCmd(NOBLE_LOWER_BIN, [
      ...common9KernelArgs,
      '--output', qemuElf9Path,
    ]);
    assert.equal(qemuBuild9.status, 0, `build-pvh-unikernel(QEMU 9-kernel) failed:\n${qemuBuild9.stdout}\n${qemuBuild9.stderr}`);
    const qemuBuild9J = parseJsonOrThrow(qemuBuild9.stdout, 'build-pvh-unikernel(QEMU 9-kernel)');
    assert.equal(qemuBuild9J.built, true);
    assert.equal(qemuBuild9J.c_opt_flag, '-O2');
    assert.equal(qemuBuild9J.has_verified_cmd_router_only, true);
    assert.equal(qemuBuild9J.has_verified_virtio_tx_only, true);
    assert.equal(qemuBuild9J.verified_kernels_count, 9);
    assert.equal(qemuBuild9J.verified_total_text_bytes, 4954);
    assert.equal(qemuBuild9J.verified_section_bytes, 8192);
    assert.equal(qemuBuild9J.elf_audit.verified_section_size, 8192);
    assert.deepEqual(
      qemuBuild9J.elf_audit.verified_9slot_exact_match,
      [true, true, true, true, true, true, true, true, true],
    );
    assert.equal(qemuBuild9J.elf_audit.wx_segments_count, 0);
    const qemuReadelf9 = inspectElfWithReadelf(qemuElf9Path);

    console.log(
      `  [OK] Built matched -O2 7-kern (c_text=${chBuild7J.c_text_section_bytes} B) + 9-kern CH (c_text=${chBuild9J.c_text_section_bytes} B, elf=${chBuild9J.elf_audit.elf_size_bytes} B) + 9-kern QEMU (c_text=${qemuBuild9J.c_text_section_bytes} B, elf=${qemuBuild9J.elf_audit.elf_size_bytes} B) | verified=4,954 B in 8,192 B RX section`,
    );

    // ========================================================================
    // STEP C: Live Cloud Hypervisor 54.0 9-Kernel PVH Unikernel (`tap0`)
    // ========================================================================
    console.log('\n=== [Step C] Live Cloud Hypervisor 54.0 9-Kernel PVH Unikernel (`tap0`, `172.16.2.54:6379`) ===');
    activeVm = await spawnUnikernelUntilReady(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel', chElf9Path,
        '--cpus', 'boot=1',
        '--memory', 'size=128M',
        '--serial', 'tty',
        '--console', 'off',
        '--net', `tap=${CH_TAP_NAME},offload_tso=off,offload_ufo=off,offload_csum=off`,
      ],
      'Cloud Hypervisor 9-Kernel',
    );
    const chReadyMs = activeVm.readyMs;
    const chReadyJson = activeVm.readyJson;
    assert.equal(chReadyJson.ip, CH_GUEST_IP);
    assert.equal(chReadyJson.port, RESP_PORT);
    assert.equal(chReadyJson.verified_kernels_count, 9);
    assert.equal(chReadyJson.in_guest_9slot_rx_blake3_verified, true);
    assert.equal(chReadyJson.virtio_tx_reclaim_rx_blake3, emitTxRec.text_blake3);
    assert.equal(chReadyJson.virtio_tx_submit_rx_blake3, emitTxSub.text_blake3);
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
    assert.equal(chConformance.info.verified_kernels_count, '9');
    assert.equal(chConformance.info.noble_verified_kernels, '9');
    assert.equal(chConformance.info.noble_verified_rx_bytes, '4954');
    assert.ok(
      Number(chConformance.info.noble_verified_cmd_router_calls) > 0,
      `CH noble_verified_cmd_router_calls must be > 0, got ${chConformance.info.noble_verified_cmd_router_calls}`,
    );
    assert.ok(
      Number(chConformance.info.noble_verified_tx_submit_calls) > 0,
      `CH noble_verified_tx_submit_calls must be > 0, got ${chConformance.info.noble_verified_tx_submit_calls}`,
    );
    assert.ok(
      Number(chConformance.info.noble_verified_tx_reclaim_calls) > 0,
      `CH noble_verified_tx_reclaim_calls must be > 0, got ${chConformance.info.noble_verified_tx_reclaim_calls}`,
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
    assert.ok(chShutdown.noble_verified_tx_reclaim_calls > 0);
    assert.ok(chShutdown.noble_verified_tx_submit_calls > 0);
    assert.equal(chShutdown.virtio_tx_reclaim_rejects, 0);
    assert.equal(chShutdown.virtio_tx_submit_rejects, 0);
    console.log(
      `  [PASS] Cloud Hypervisor 9-Kernel 13/13 PASS | boot->ready=${chReadyMs}ms boot->pong=${chFirstPongMs}ms | tx_submit=${chShutdown.noble_verified_tx_submit_calls} tx_reclaim=${chShutdown.noble_verified_tx_reclaim_calls} (rejects=0) | exit=0`,
    );
    activeVm = null;

    // ========================================================================
    // STEP D: Live QEMU 11.1.2 KVM 9-Kernel Pure Modern VirtIO 1.0
    // ========================================================================
    console.log('\n=== [Step D] Live QEMU 11.1.2 KVM 9-Kernel Pure Modern VirtIO 1.0 (`disable-legacy=on`) ===');
    const qemuPort = await allocateEphemeralPort('127.0.0.1');
    activeVm = await spawnUnikernelUntilReady(
      QEMU_BIN,
      [
        '-enable-kvm',
        '-cpu', 'host',
        '-m', '128M',
        '-nographic',
        '-no-reboot',
        '-kernel', qemuElf9Path,
        '-netdev', `user,id=n0,hostfwd=tcp:127.0.0.1:${qemuPort}-:6379`,
        '-device', 'virtio-net-pci,disable-legacy=on,netdev=n0',
      ],
      'QEMU KVM 9-Kernel Modern',
    );
    const qemuReadyMs = activeVm.readyMs;
    const qemuReadyJson = activeVm.readyJson;
    assert.equal(qemuReadyJson.verified_kernels_count, 9);
    assert.equal(qemuReadyJson.in_guest_9slot_rx_blake3_verified, true);
    assert.equal(qemuReadyJson.virtio_tx_reclaim_rx_blake3, emitTxRec.text_blake3);
    assert.equal(qemuReadyJson.virtio_tx_submit_rx_blake3, emitTxSub.text_blake3);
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
    assert.equal(qemuConformance.info.verified_kernels_count, '9');
    assert.equal(qemuConformance.info.noble_verified_kernels, '9');
    assert.equal(qemuConformance.info.noble_verified_rx_bytes, '4954');
    assert.ok(
      Number(qemuConformance.info.noble_verified_tx_submit_calls) > 0,
      `QEMU noble_verified_tx_submit_calls must be > 0, got ${qemuConformance.info.noble_verified_tx_submit_calls}`,
    );
    assert.ok(
      Number(qemuConformance.info.noble_verified_tx_reclaim_calls) > 0,
      `QEMU noble_verified_tx_reclaim_calls must be > 0, got ${qemuConformance.info.noble_verified_tx_reclaim_calls}`,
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
    assert.ok(qemuShutdown.noble_verified_tx_reclaim_calls > 0);
    assert.ok(qemuShutdown.noble_verified_tx_submit_calls > 0);
    assert.equal(qemuShutdown.virtio_tx_reclaim_rejects, 0);
    assert.equal(qemuShutdown.virtio_tx_submit_rejects, 0);
    console.log(
      `  [PASS] QEMU KVM 9-Kernel 13/13 PASS | boot->ready=${qemuReadyMs}ms boot->pong=${qemuFirstPongMs}ms | tx_submit=${qemuShutdown.noble_verified_tx_submit_calls} tx_reclaim=${qemuShutdown.noble_verified_tx_reclaim_calls} (rejects=0) | exit=0`,
    );
    activeVm = null;

    // ========================================================================
    // STEP E: Live In-Guest Tamper Negative Controls on VirtIO TX Slots 6 & 7
    // ========================================================================
    console.log('\n=== [Step E] Build & Boot VirtIO TX Tamper ELFs (Slots 6 & 7 In-Guest RX BLAKE3 Controls) ===');
    const tamperTxRecElfPath = path.join(workDir, 'noble-nssa3c-tamper-virtio-tx-reclaim.elf');
    const tamperTxRecBuild = runCmd(NOBLE_LOWER_BIN, [
      ...common9KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--diagnostic', 'tamper-virtio-tx-reclaim',
      '--output', tamperTxRecElfPath,
    ]);
    assert.equal(
      tamperTxRecBuild.status,
      0,
      `build tamper-virtio-tx-reclaim failed:\n${tamperTxRecBuild.stdout}\n${tamperTxRecBuild.stderr}`,
    );
    const tamperTxRecBuildJ = parseJsonOrThrow(tamperTxRecBuild.stdout, 'build tamper-virtio-tx-reclaim');
    const tamperTxRecSlot6Vaddr = Number(tamperTxRecBuildJ.elf_audit.verified_section_vaddr) + 6 * 512;

    const guestTamperTxRecRun = runCmd(
      CLOUD_HYPERVISOR_BIN,
      ['--kernel', tamperTxRecElfPath, '--cpus', 'boot=1', '--memory', 'size=128M', '--serial', 'tty', '--console', 'off'],
      { timeout: 15000, killSignal: 'SIGKILL' },
    );
    assert.equal(guestTamperTxRecRun.signal, null, `tamper-virtio-tx-reclaim killed by signal ${guestTamperTxRecRun.signal}`);
    const guestTamperTxRecEv = extractEventJson(
      guestTamperTxRecRun.stdout,
      'IN_GUEST_RX_HASH_MISMATCH',
      'CH tamper-virtio-tx-reclaim',
    );
    assert.equal(guestTamperTxRecEv.virtio_tx_reclaim_hash_match, false);
    assert.equal(guestTamperTxRecEv.virtio_tx_submit_hash_match, true);
    assert.equal(guestTamperTxRecEv.resp_cmd_router_hash_match, true);
    assert.equal(guestTamperTxRecEv.resp_index_hash_match, true);
    assert.equal(guestTamperTxRecEv.fnv1a_hash_match, true);
    assert.equal(guestTamperTxRecEv.bytes_eq_hash_match, true);
    assert.equal(guestTamperTxRecEv.cksum_hash_match, true);
    assert.equal(guestTamperTxRecEv.virtio_consume_hash_match, true);
    assert.equal(guestTamperTxRecEv.virtio_recycle_hash_match, true);
    assert.equal(guestTamperTxRecEv.executed_verified_kernels, 0);
    assert.equal(guestTamperTxRecRun.stdout.includes('NOBLE_RESP_READY'), false);
    console.log(
      `  [PASS] In-Guest Slot 6 (virtio_tx_reclaim_used) Tamper: IN_GUEST_RX_HASH_MISMATCH (halted before VirtIO in ${guestTamperTxRecRun.wall_ms}ms)`,
    );

    const tamperTxSubElfPath = path.join(workDir, 'noble-nssa3c-tamper-virtio-tx-submit.elf');
    const tamperTxSubBuild = runCmd(NOBLE_LOWER_BIN, [
      ...common9KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--diagnostic', 'tamper-virtio-tx-submit',
      '--output', tamperTxSubElfPath,
    ]);
    assert.equal(
      tamperTxSubBuild.status,
      0,
      `build tamper-virtio-tx-submit failed:\n${tamperTxSubBuild.stdout}\n${tamperTxSubBuild.stderr}`,
    );
    const tamperTxSubBuildJ = parseJsonOrThrow(tamperTxSubBuild.stdout, 'build tamper-virtio-tx-submit');
    const tamperTxSubSlot7Vaddr = Number(tamperTxSubBuildJ.elf_audit.verified_section_vaddr) + 7 * 512;

    const guestTamperTxSubRun = runCmd(
      CLOUD_HYPERVISOR_BIN,
      ['--kernel', tamperTxSubElfPath, '--cpus', 'boot=1', '--memory', 'size=128M', '--serial', 'tty', '--console', 'off'],
      { timeout: 15000, killSignal: 'SIGKILL' },
    );
    assert.equal(guestTamperTxSubRun.signal, null, `tamper-virtio-tx-submit killed by signal ${guestTamperTxSubRun.signal}`);
    const guestTamperTxSubEv = extractEventJson(
      guestTamperTxSubRun.stdout,
      'IN_GUEST_RX_HASH_MISMATCH',
      'CH tamper-virtio-tx-submit',
    );
    assert.equal(guestTamperTxSubEv.virtio_tx_reclaim_hash_match, true);
    assert.equal(guestTamperTxSubEv.virtio_tx_submit_hash_match, false);
    assert.equal(guestTamperTxSubEv.resp_cmd_router_hash_match, true);
    assert.equal(guestTamperTxSubEv.executed_verified_kernels, 0);
    assert.equal(guestTamperTxSubRun.stdout.includes('NOBLE_RESP_READY'), false);
    console.log(
      `  [PASS] In-Guest Slot 7 (virtio_tx_submit_avail) Tamper: IN_GUEST_RX_HASH_MISMATCH (halted before VirtIO in ${guestTamperTxSubRun.wall_ms}ms)`,
    );

    // ========================================================================
    // STEP F: Full Consumer-Owned Independent-Kernel PCC Verification on BOTH
    //         CH & QEMU 9-Kernel ELFs (All 8 Leaf Slots + Slot 8 StoreWorld)
    //         + Coverage Reports + Coverage Gate + Host TX Tamper Controls!
    // ========================================================================
    console.log('\n=== [Step F] Consumer-Owned Independent-Kernel PCC (All 9 Slots on CH & QEMU) + Coverage Gate ===');

    const leafSpecs = [
      { slot: 0, leaf: 'resp_index_lf_avx512', offsetHex: '0x000', expectedBytes: 191, expectedBlake3: proveRiJ.text_blake3 },
      { slot: 1, leaf: 'fnv1a_hash_u8', offsetHex: '0x200', expectedBytes: 47, expectedBlake3: emitFnvJ.text_blake3 },
      { slot: 2, leaf: 'bytes_eq_avx512', offsetHex: '0x400', expectedBytes: 134, expectedBlake3: emitEqJ.text_blake3 },
      { slot: 3, leaf: 'rfc1071_cksum_u8', offsetHex: '0x600', expectedBytes: 215, expectedBlake3: emitCkJ.text_blake3 },
      { slot: 4, leaf: 'virtio_rx_consume_validate', offsetHex: '0x800', expectedBytes: 119, expectedBlake3: emitVc.text_blake3 },
      { slot: 5, leaf: 'virtio_rx_recycle_avail', offsetHex: '0xa00', expectedBytes: 84, expectedBlake3: emitVr.text_blake3 },
      { slot: 6, leaf: 'virtio_tx_reclaim_used', offsetHex: '0xc00', expectedBytes: 96, expectedBlake3: emitTxRec.text_blake3 },
      { slot: 7, leaf: 'virtio_tx_submit_avail', offsetHex: '0xe00', expectedBytes: 84, expectedBlake3: emitTxSub.text_blake3 },
    ];

    const baseCh7Vaddr = Number(chBuild7J.elf_audit.verified_section_vaddr);
    const ch7Slot6Vaddr = baseCh7Vaddr + 4096;
    const baseChVaddr = Number(chBuild9J.elf_audit.verified_section_vaddr);
    const baseQemuVaddr = Number(qemuBuild9J.elf_audit.verified_section_vaddr);
    const chSlot8Vaddr = baseChVaddr + 4096;
    const qemuSlot8Vaddr = baseQemuVaddr + 4096;
    assert.equal(chBuild7J.resp_cmd_router_vaddr, `0x${ch7Slot6Vaddr.toString(16).padStart(8, '0')}`);
    assert.equal(chBuild9J.resp_cmd_router_vaddr, `0x${chSlot8Vaddr.toString(16).padStart(8, '0')}`);
    assert.equal(qemuBuild9J.resp_cmd_router_vaddr, `0x${qemuSlot8Vaddr.toString(16).padStart(8, '0')}`);

    const leafManifestPath = path.join(workDir, 'leaf-provenance-manifest.json');
    const ch7SwStoreDir = path.join(workDir, 'sw-callee-store-ch7');
    const chSwStoreDir = path.join(workDir, 'sw-callee-store-ch');
    const qemuSwStoreDir = path.join(workDir, 'sw-callee-store-qemu');

    // Run Chain 1 (All 8 leaf slots in `leafOleanDir`) and Chain 2 (Slot 8 StoreWorld in `swOleanDir`)
    // concurrently — disjoint `.olean` directories and disjoint manifests/stores!
    const runLeafChain = async () => {
      let leafManifestPin = 'absent';
      const chLeafReceiptArgs = [];
      const chSlotReceipts = [];
      const leafBasePins = {};
      const formatLeafBasePinsCsv = () => {
        const entries = Object.entries(leafBasePins);
        return entries.length > 0 ? entries.map(([mod, hash]) => `${mod}=${hash}`).join(',') : null;
      };

      for (let i = 0; i < leafSpecs.length; i++) {
        const spec = leafSpecs[i];
        const vaddrStart = baseChVaddr + i * 512;
        const rPath = path.join(workDir, `pcc-ch-slot${i}-${spec.leaf}.json`);
        const rJ = await verifyFinalElfLeafPccAsync({
          leaf: spec.leaf,
          elfPath: chElf9Path,
          vaddr: vaddrStart,
          outPath: rPath,
          oleanDir: leafOleanDir,
          expectedOleanPinsCsv: formatLeafBasePinsCsv(),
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
        assert.equal(rJ.text_size_bytes, spec.expectedBytes);
        assert.equal(rJ.text_blake3, spec.expectedBlake3);
        chSlotReceipts.push({ slot: i, fn_name: spec.leaf, vaddr: `0x${vaddrStart.toString(16)}`, receipt: rJ });
        chLeafReceiptArgs.push('--receipt', rPath);
        const ind = rJ.independent_kernel_recheck;
        console.log(
          `  [PASS] CH   Slot ${i} ${spec.leaf.padEnd(26)} (${String(rJ.text_size_bytes).padStart(4)} B @ 0x${vaddrStart.toString(16)}): nanoda=${ind.nanoda_ms}ms + paranoid=${ind.leanchecker_paranoid_ms}ms | leaf_manifest=${leafManifestPin.slice(0, 16)}...`,
        );
      }

      const leafBasePinsCsv = formatLeafBasePinsCsv();
      assert.ok(leafBasePinsCsv, 'accumulated leaf authenticated_base_olean_pins MUST be non-empty');

      // Parallel warm independent-kernel verification for ALL 8 QEMU leaf slots + matched-`-O2` 7-kernel baseline Slots 0..5!
      const qemuLeafPaths = leafSpecs.map((spec, i) =>
        path.join(workDir, `pcc-qemu-slot${i}-${spec.leaf}.json`),
      );
      const ch7LeafPaths = leafSpecs.slice(0, 6).map((spec, i) =>
        path.join(workDir, `pcc-ch7-slot${i}-${spec.leaf}.json`),
      );
      const [qemuLeafReceipts, ch7LeafReceipts] = await Promise.all([
        Promise.all(
          leafSpecs.map((spec, i) =>
            verifyFinalElfLeafPccAsync({
              leaf: spec.leaf,
              elfPath: qemuElf9Path,
              vaddr: baseQemuVaddr + i * 512,
              outPath: qemuLeafPaths[i],
              oleanDir: leafOleanDir,
              expectedOleanPinsCsv: leafBasePinsCsv,
              verifyEnv,
            }),
          ),
        ),
        Promise.all(
          leafSpecs.slice(0, 6).map((spec, i) =>
            verifyFinalElfLeafPccAsync({
              leaf: spec.leaf,
              elfPath: chElf7Path,
              vaddr: baseCh7Vaddr + i * 512,
              outPath: ch7LeafPaths[i],
              oleanDir: leafOleanDir,
              expectedOleanPinsCsv: leafBasePinsCsv,
              verifyEnv,
            }),
          ),
        ),
      ]);
      const ch7LeafReceiptArgs = [];
      for (let i = 0; i < 6; i++) {
        const spec = leafSpecs[i];
        const rJ = ch7LeafReceipts[i];
        assert.equal(rJ.text_size_bytes, spec.expectedBytes);
        assert.equal(rJ.text_blake3, spec.expectedBlake3);
        ch7LeafReceiptArgs.push('--receipt', ch7LeafPaths[i]);
      }
      const qemuLeafReceiptArgs = [];
      const qemuSlotReceipts = [];
      for (let i = 0; i < leafSpecs.length; i++) {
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
        qemuLeafReceiptArgs.push('--receipt', qemuLeafPaths[i]);
        const ind = rJ.independent_kernel_recheck;
        console.log(
          `  [PASS] QEMU Slot ${i} ${spec.leaf.padEnd(26)} (${String(rJ.text_size_bytes).padStart(4)} B @ 0x${(baseQemuVaddr + i * 512).toString(16)}): nanoda=${ind.nanoda_ms}ms + paranoid=${ind.leanchecker_paranoid_ms}ms`,
        );
      }

      return {
        leafManifestPin,
        leafBasePinsCsv,
        ch7LeafReceiptArgs,
        chLeafReceiptArgs,
        chSlotReceipts,
        qemuLeafReceiptArgs,
        qemuSlotReceipts,
      };
    };

    const runStoreWorldChain = async () => {
      const chSlot8Path = path.join(workDir, 'pcc-ch-slot8-resp_cmd_router.json');
      const chSlot8Res = await verifyFinalElfStoreWorldPccAsync({
        ssaPath: ROUTER_SSA_PATH,
        elfPath: chElf9Path,
        witnessPath: rcrWitnessPath,
        vaddr: chSlot8Vaddr,
        outPath: chSlot8Path,
        oleanDir: swOleanDir,
        registerStoreDir: chSwStoreDir,
        expectedDestStoreBlake3: 'absent',
        verifyEnv,
        label: 'CH Slot 8 resp_cmd_router',
      });
      const chSlot8Ind = chSlot8Res.receipt.independent_kernel_recheck;
      assert.ok(
        chSlot8Res.receipt.authenticated_base_olean_pins &&
          Object.keys(chSlot8Res.receipt.authenticated_base_olean_pins).length > 0,
        'CH cold Slot 8 verification MUST emit authenticated_base_olean_pins',
      );
      const chSwStorePin = chSlot8Res.receipt.store_index_blake3;
      assert.ok(
        typeof chSwStorePin === 'string' && /^[0-9a-f]{64}$/.test(chSwStorePin),
        `CH Slot 8 --register-store MUST emit 64-hex store_index_blake3 (got ${chSwStorePin})`,
      );
      const swBaseOleanPinsCsv = Object.entries(chSlot8Res.receipt.authenticated_base_olean_pins)
        .map(([mod, hash]) => `${mod}=${hash}`)
        .join(',');
      console.log(
        `  [PASS] CH   Slot 8 resp_cmd_router            (3984 B @ 0x${chSlot8Vaddr.toString(16)}): nanoda=${chSlot8Ind.nanoda_ms}ms + paranoid=${chSlot8Ind.leanchecker_paranoid_ms}ms | sw_store=${chSwStorePin.slice(0, 16)}...`,
      );

      const qemuSlot8Path = path.join(workDir, 'pcc-qemu-slot8-resp_cmd_router.json');
      const ch7Slot6Path = path.join(workDir, 'pcc-ch7-slot6-resp_cmd_router.json');
      const [qemuSlot8Res, ch7Slot6Res] = await Promise.all([
        verifyFinalElfStoreWorldPccAsync({
          ssaPath: ROUTER_SSA_PATH,
          elfPath: qemuElf9Path,
          witnessPath: rcrWitnessPath,
          vaddr: qemuSlot8Vaddr,
          outPath: qemuSlot8Path,
          oleanDir: swOleanDir,
          expectedOleanPinsCsv: swBaseOleanPinsCsv,
          registerStoreDir: qemuSwStoreDir,
          expectedDestStoreBlake3: 'absent',
          verifyEnv,
          label: 'QEMU Slot 8 resp_cmd_router',
        }),
        verifyFinalElfStoreWorldPccAsync({
          ssaPath: ROUTER_SSA_PATH,
          elfPath: chElf7Path,
          witnessPath: rcrWitnessPath,
          vaddr: ch7Slot6Vaddr,
          outPath: ch7Slot6Path,
          oleanDir: swOleanDir,
          expectedOleanPinsCsv: swBaseOleanPinsCsv,
          registerStoreDir: ch7SwStoreDir,
          expectedDestStoreBlake3: 'absent',
          verifyEnv,
          label: 'CH 7-kernel Baseline Slot 6 resp_cmd_router',
        }),
      ]);
      const qemuSwStorePin = qemuSlot8Res.receipt.store_index_blake3;
      assert.ok(
        typeof qemuSwStorePin === 'string' && /^[0-9a-f]{64}$/.test(qemuSwStorePin),
        `QEMU Slot 8 --register-store MUST emit 64-hex store_index_blake3 (got ${qemuSwStorePin})`,
      );
      const ch7SwStorePin = ch7Slot6Res.receipt.store_index_blake3;
      assert.ok(
        typeof ch7SwStorePin === 'string' && /^[0-9a-f]{64}$/.test(ch7SwStorePin),
        `CH 7-kernel Slot 6 --register-store MUST emit 64-hex store_index_blake3 (got ${ch7SwStorePin})`,
      );
      const qemuSlot8Ind = qemuSlot8Res.receipt.independent_kernel_recheck;
      console.log(
        `  [PASS] QEMU Slot 8 resp_cmd_router            (3984 B @ 0x${qemuSlot8Vaddr.toString(16)}): nanoda=${qemuSlot8Ind.nanoda_ms}ms + paranoid=${qemuSlot8Ind.leanchecker_paranoid_ms}ms | sw_store=${qemuSwStorePin.slice(0, 16)}...`,
      );
      console.log(
        `  [PASS] CH7  Slot 6 resp_cmd_router (baseline) (3984 B @ 0x${ch7Slot6Vaddr.toString(16)}): nanoda=${ch7Slot6Res.receipt.independent_kernel_recheck.nanoda_ms}ms + paranoid=${ch7Slot6Res.receipt.independent_kernel_recheck.leanchecker_paranoid_ms}ms | sw_store=${ch7SwStorePin.slice(0, 16)}...`,
      );

      return {
        ch7Slot6Path,
        ch7SwStorePin,
        chSlot8Path,
        chSlot8Res,
        chSlot8Ind,
        qemuSlot8Path,
        qemuSlot8Res,
        qemuSlot8Ind,
        chSwStorePin,
        qemuSwStorePin,
      };
    };

    const [leafChain, swChain] = await Promise.all([runLeafChain(), runStoreWorldChain()]);
    const {
      leafManifestPin,
      leafBasePinsCsv,
      ch7LeafReceiptArgs,
      chLeafReceiptArgs,
      chSlotReceipts,
      qemuLeafReceiptArgs,
      qemuSlotReceipts,
    } = leafChain;
    const {
      ch7Slot6Path,
      ch7SwStorePin,
      chSlot8Path,
      chSlot8Res,
      chSlot8Ind,
      qemuSlot8Path,
      qemuSlot8Res,
      qemuSlot8Ind,
      chSwStorePin,
      qemuSwStorePin,
    } = swChain;

    const ch7ReceiptArgs = [...ch7LeafReceiptArgs, '--receipt', ch7Slot6Path];
    const chReceiptArgs = [...chLeafReceiptArgs, '--receipt', chSlot8Path];
    const qemuReceiptArgs = [...qemuLeafReceiptArgs, '--receipt', qemuSlot8Path];

    // Host `verify-leaf-pcc` tamper controls on BOTH TX slots (Slot 6 & Slot 7) using warm pinned oleans!
    const hostTamperTxRecRes = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-leaf-pcc',
        '--leaf', 'virtio_tx_reclaim_used',
        '--elf', tamperTxRecElfPath,
        '--vaddr', `0x${tamperTxRecSlot6Vaddr.toString(16)}`,
        '--proof-dir', PROOF_DIR,
        '--olean-dir', leafOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3', leafBasePinsCsv,
        '--lean-bin', LEAN_BIN,
      ],
      { env: verifyEnv },
    );
    assert.notEqual(hostTamperTxRecRes.status, 0, 'verify-leaf-pcc MUST reject tampered Slot 6 (virtio_tx_reclaim_used)');
    const hostTamperTxRecJ = parseJsonOrThrow(hostTamperTxRecRes.stdout, 'verify-leaf-pcc(tamper tx_reclaim)');
    assert.equal(hostTamperTxRecJ.verified, false);
    assert.equal(
      hostTamperTxRecJ.error_code,
      'E_PCC_LEAF_BYTES_MISMATCH',
      `Expected E_PCC_LEAF_BYTES_MISMATCH for tx_reclaim tamper, got ${hostTamperTxRecJ.error_code}`,
    );

    const hostTamperTxSubRes = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-leaf-pcc',
        '--leaf', 'virtio_tx_submit_avail',
        '--elf', tamperTxSubElfPath,
        '--vaddr', `0x${tamperTxSubSlot7Vaddr.toString(16)}`,
        '--proof-dir', PROOF_DIR,
        '--olean-dir', leafOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3', leafBasePinsCsv,
        '--lean-bin', LEAN_BIN,
      ],
      { env: verifyEnv },
    );
    assert.notEqual(hostTamperTxSubRes.status, 0, 'verify-leaf-pcc MUST reject tampered Slot 7 (virtio_tx_submit_avail)');
    const hostTamperTxSubJ = parseJsonOrThrow(hostTamperTxSubRes.stdout, 'verify-leaf-pcc(tamper tx_submit)');
    assert.equal(hostTamperTxSubJ.verified, false);
    assert.equal(
      hostTamperTxSubJ.error_code,
      'E_PCC_LEAF_BYTES_MISMATCH',
      `Expected E_PCC_LEAF_BYTES_MISMATCH for tx_submit tamper, got ${hostTamperTxSubJ.error_code}`,
    );
    console.log(
      `  [PASS] Host TX Tamper Controls: Slot 6 -> ${hostTamperTxRecJ.error_code} | Slot 7 -> ${hostTamperTxSubJ.error_code}`,
    );

    // Coverage reports (schema v2) on matched-`-O2` 7-kernel baseline + BOTH 9-kernel ELFs + monotonic coverage gate!
    const reportCh7Path = path.join(workDir, 'coverage-report-ch-7kernel-baseline-v2.json');
    const covCh7Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', chElf7Path,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafManifestPin,
      '--store-world-callee-store', ch7SwStoreDir,
      '--expected-store-world-callee-store-blake3', ch7SwStorePin,
      ...ch7ReceiptArgs,
      '--out', reportCh7Path,
    ]);
    assert.equal(covCh7Res.status, 0, `coverage-report(CH 7-kernel baseline) failed:\n${covCh7Res.stdout}\n${covCh7Res.stderr}`);
    const covCh7J = parseJsonOrThrow(covCh7Res.stdout, 'coverage-report(CH 7-kernel baseline)');
    assert.equal(covCh7J.provenance_verified, true);
    assert.equal(covCh7J.verified_exec_bytes, baseline7ChReport.verified_exec_bytes);
    assert.equal(covCh7J.unverified_text_bytes, baseline7ChReport.unverified_text_bytes);
    assert.equal(covCh7J.verified_functions.length, 7);

    const reportCh9Path = path.join(workDir, 'coverage-report-ch-9kernel.json');
    const reportQemu9Path = path.join(workDir, 'coverage-report-qemu-9kernel.json');

    const covCh9Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', chElf9Path,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafManifestPin,
      '--store-world-callee-store', chSwStoreDir,
      '--expected-store-world-callee-store-blake3', chSwStorePin,
      ...chReceiptArgs,
      '--out', reportCh9Path,
    ]);
    assert.equal(covCh9Res.status, 0, `coverage-report(CH 9-kernel) failed:\n${covCh9Res.stdout}\n${covCh9Res.stderr}`);
    const covCh9J = parseJsonOrThrow(covCh9Res.stdout, 'coverage-report(CH 9-kernel)');
    assert.equal(covCh9J.provenance_verified, true);
    assert.equal(covCh9J.verified_exec_bytes, 4954);
    assert.equal(covCh9J.verified_functions.length, 9);
    assert.ok(
      covCh9J.unverified_text_bytes < 48474,
      `CH unverified_text_bytes (${covCh9J.unverified_text_bytes}) MUST be < 48474`,
    );

    const covQemu9Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', qemuElf9Path,
      '--require-independent-kernel',
      '--leaf-manifest', leafManifestPath,
      '--expected-leaf-manifest-blake3', leafManifestPin,
      '--store-world-callee-store', qemuSwStoreDir,
      '--expected-store-world-callee-store-blake3', qemuSwStorePin,
      ...qemuReceiptArgs,
      '--out', reportQemu9Path,
    ]);
    assert.equal(covQemu9Res.status, 0, `coverage-report(QEMU 9-kernel) failed:\n${covQemu9Res.stdout}\n${covQemu9Res.stderr}`);
    const covQemu9J = parseJsonOrThrow(covQemu9Res.stdout, 'coverage-report(QEMU 9-kernel)');
    assert.equal(covQemu9J.provenance_verified, true);
    assert.equal(covQemu9J.verified_exec_bytes, 4954);
    assert.equal(covQemu9J.verified_functions.length, 9);
    assert.ok(
      covQemu9J.unverified_text_bytes < 48474,
      `QEMU unverified_text_bytes (${covQemu9J.unverified_text_bytes}) MUST be < 48474`,
    );

    const gateChRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', reportCh9Path,
      '--baseline', reportCh7Path,
      '--require-verified-slots', '9',
      '--min-verified-exec-bytes', '4954',
      '--require-provenance',
    ]);
    assert.equal(gateChRes.status, 0, `check-coverage-gate(CH) failed:\n${gateChRes.stdout}\n${gateChRes.stderr}`);
    const gateChJ = parseJsonOrThrow(gateChRes.stdout, 'check-coverage-gate(CH)');
    assert.equal(gateChJ.passed, true);
    assert.ok(gateChJ.delta_bytes < 0);

    const gateQemuRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', reportQemu9Path,
      '--baseline', reportCh7Path,
      '--require-verified-slots', '9',
      '--min-verified-exec-bytes', '4954',
      '--require-provenance',
    ]);
    assert.equal(gateQemuRes.status, 0, `check-coverage-gate(QEMU) failed:\n${gateQemuRes.stdout}\n${gateQemuRes.stderr}`);
    const gateQemuJ = parseJsonOrThrow(gateQemuRes.stdout, 'check-coverage-gate(QEMU)');
    assert.equal(gateQemuJ.passed, true);
    assert.ok(gateQemuJ.delta_bytes < 0);

    const equalFlagO2Decomposition = {
      c_opt_flag: '-O2',
      seven_kernel_c_opt_flag: chBuild7J.c_opt_flag,
      nine_kernel_c_opt_flag: chBuild9J.c_opt_flag,
      seven_kernel_cflags: chBuild7J.cflags,
      nine_kernel_cflags: chBuild9J.cflags,
      seven_kernel_has_verified_virtio_tx_only: chBuild7J.has_verified_virtio_tx_only,
      nine_kernel_has_verified_virtio_tx_only: chBuild9J.has_verified_virtio_tx_only,
      seven_kernel_c_text_bytes: chBuild7J.c_text_section_bytes,
      nine_kernel_c_text_bytes: chBuild9J.c_text_section_bytes,
      c_text_section_delta: chBuild9J.c_text_section_bytes - chBuild7J.c_text_section_bytes,
      seven_kernel_verified_section_bytes: chBuild7J.verified_section_bytes,
      nine_kernel_verified_section_bytes: chBuild9J.verified_section_bytes,
      verified_section_delta: chBuild9J.verified_section_bytes - chBuild7J.verified_section_bytes,
      seven_kernel_verified_bytes: baseline7ChReport.verified_exec_bytes,
      nine_kernel_verified_bytes: covCh9J.verified_exec_bytes,
      verified_bytes_delta: covCh9J.verified_exec_bytes - baseline7ChReport.verified_exec_bytes,
      seven_kernel_unverified_text_bytes: baseline7ChReport.unverified_text_bytes,
      nine_kernel_unverified_text_bytes: covCh9J.unverified_text_bytes,
      unverified_text_delta: covCh9J.unverified_text_bytes - baseline7ChReport.unverified_text_bytes,
    };

    console.log(
      `  [PASS] Coverage Gate CH:   verified_exec_bytes=4954 (+180 B) | unverified_text_bytes: 48474 -> ${covCh9J.unverified_text_bytes} (delta=${gateChJ.delta_bytes} B) | provenance_verified=true`,
    );
    console.log(
      `  [PASS] Coverage Gate QEMU: verified_exec_bytes=4954 (+180 B) | unverified_text_bytes: 48474 -> ${covQemu9J.unverified_text_bytes} (delta=${gateQemuJ.delta_bytes} B) | provenance_verified=true`,
    );

    // ========================================================================
    // Write Canonical NSSA-3C 9-Kernel Unikernel Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-nssa3c-9kernel-virtio-tx-unikernel-receipt/v1',
      milestone: 'NSSA-3C',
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
      coverage_gate_nssa3c: {
        baseline_7kernel_verified_exec_bytes: covCh7J.verified_exec_bytes,
        baseline_7kernel_unverified_text_bytes: covCh7J.unverified_text_bytes,
        matched_o2_7kernel_baseline: {
          c_opt_flag: chBuild7J.c_opt_flag,
          c_text_section_bytes: chBuild7J.c_text_section_bytes,
          verified_section_bytes: chBuild7J.verified_section_bytes,
          verified_exec_bytes: covCh7J.verified_exec_bytes,
          total_exec_bytes: covCh7J.total_exec_bytes,
          unverified_text_bytes: covCh7J.unverified_text_bytes,
          provenance_verified: covCh7J.provenance_verified,
        },
        cloud_hypervisor: {
          c_opt_flag: chBuild9J.c_opt_flag,
          c_text_section_bytes: chBuild9J.c_text_section_bytes,
          verified_section_bytes: chBuild9J.verified_section_bytes,
          has_verified_virtio_tx_only: chBuild9J.has_verified_virtio_tx_only,
          verified_exec_bytes: covCh9J.verified_exec_bytes,
          total_exec_bytes: covCh9J.total_exec_bytes,
          unverified_text_bytes: covCh9J.unverified_text_bytes,
          delta_unverified_bytes: gateChJ.delta_bytes,
          provenance_verified: covCh9J.provenance_verified,
          gate_passed: gateChJ.passed,
          coverage_report: covCh9J,
          gate_result: gateChJ,
        },
        qemu_kvm: {
          c_opt_flag: qemuBuild9J.c_opt_flag,
          c_text_section_bytes: qemuBuild9J.c_text_section_bytes,
          verified_section_bytes: qemuBuild9J.verified_section_bytes,
          has_verified_virtio_tx_only: qemuBuild9J.has_verified_virtio_tx_only,
          verified_exec_bytes: covQemu9J.verified_exec_bytes,
          total_exec_bytes: covQemu9J.total_exec_bytes,
          unverified_text_bytes: covQemu9J.unverified_text_bytes,
          delta_unverified_bytes: gateQemuJ.delta_bytes,
          provenance_verified: covQemu9J.provenance_verified,
          gate_passed: gateQemuJ.passed,
          coverage_report: covQemu9J,
          gate_result: gateQemuJ,
        },
      },
      virtio_tx_slots_pcc: {
        slot6_virtio_tx_reclaim_used: {
          fn_name: 'virtio_tx_reclaim_used',
          text_bytes: 96,
          text_blake3: emitTxRec.text_blake3,
          cloud_hypervisor: chSlotReceipts[6],
          qemu_kvm: qemuSlotReceipts[6],
        },
        slot7_virtio_tx_submit_avail: {
          fn_name: 'virtio_tx_submit_avail',
          text_bytes: 84,
          text_blake3: emitTxSub.text_blake3,
          cloud_hypervisor: chSlotReceipts[7],
          qemu_kvm: qemuSlotReceipts[7],
        },
      },
      slot8_resp_cmd_router_pcc: {
        ssa_path: 'kernels/nssa2/resp_cmd_router.nssa',
        fn_name: 'resp_cmd_router',
        text_bytes: 3984,
        text_blake3: rcrBlake3,
        cloud_hypervisor: {
          vaddr: chBuild9J.resp_cmd_router_vaddr,
          wall_ms: chSlot8Res.wall_ms,
          nanoda_ms: chSlot8Ind.nanoda_ms,
          leanchecker_paranoid_ms: chSlot8Ind.leanchecker_paranoid_ms,
          receipt: chSlot8Res.receipt,
        },
        qemu_kvm: {
          vaddr: qemuBuild9J.resp_cmd_router_vaddr,
          wall_ms: qemuSlot8Res.wall_ms,
          nanoda_ms: qemuSlot8Ind.nanoda_ms,
          leanchecker_paranoid_ms: qemuSlot8Ind.leanchecker_paranoid_ms,
          receipt: qemuSlot8Res.receipt,
        },
      },
      unikernel_elf: {
        cloud_hypervisor_elf_size_bytes: chBuild9J.elf_audit.elf_size_bytes,
        qemu_elf_size_bytes: qemuBuild9J.elf_audit.elf_size_bytes,
        verified_section_size_bytes: 8192,
        verified_kernels_count: 9,
        verified_total_text_bytes: 4954,
        cloud_hypervisor_readelf: chReadelf9,
        qemu_readelf: qemuReadelf9,
        cloud_hypervisor_leaf_slots: chSlotReceipts,
        qemu_leaf_slots: qemuSlotReceipts,
      },
      live_cloud_hypervisor_9kernel: {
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
      live_qemu_kvm_9kernel: {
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
      tx_tamper_negative_controls: {
        slot6_virtio_tx_reclaim_used: {
          host_verify_leaf_pcc: {
            rejected: true,
            error_code: hostTamperTxRecJ.error_code,
            vaddr: `0x${tamperTxRecSlot6Vaddr.toString(16)}`,
          },
          in_guest_rx_hash_mismatch: {
            halted_before_virtio: true,
            wall_ms: guestTamperTxRecRun.wall_ms,
            event: guestTamperTxRecEv,
          },
        },
        slot7_virtio_tx_submit_avail: {
          host_verify_leaf_pcc: {
            rejected: true,
            error_code: hostTamperTxSubJ.error_code,
            vaddr: `0x${tamperTxSubSlot7Vaddr.toString(16)}`,
          },
          in_guest_rx_hash_mismatch: {
            halted_before_virtio: true,
            wall_ms: guestTamperTxSubRun.wall_ms,
            event: guestTamperTxSubEv,
          },
        },
      },
    };

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
      console.log(
        `\n=== NSSA-3C PASS: 9 verified kernels (4,954 B) live on Cloud Hypervisor + QEMU KVM! Wrote ${RECEIPT_PATH} ===`,
      );
    } else {
      console.log(
        `\n=== NSSA-3C PASS (--no-write-receipt): 9 verified kernels (4,954 B) live on Cloud Hypervisor + QEMU KVM! ===`,
      );
    }
  } finally {
    if (activeVm) await activeVm.kill();
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('NSSA-3C FAILED:', err);
  process.exit(1);
});
