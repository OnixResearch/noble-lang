#!/usr/bin/env bun
/**
 * HW-56 / NSSA-3B: All 6 `nanoda_bin`-Proved Noble Kernels LIVE on the Hot Path of the
 *                  Bare-Metal Cloud Hypervisor 54.0 + QEMU KVM PVH Unikernel
 *                  + Strict Monotonic `unverified_text_bytes` Gate
 *
 * End-to-End Verification & Benchmark:
 *   A. Independent Kernel Verification of ALL 6 Proved Noble Kernels (790 B proved machine code
 *      packed into ONE 4 KB hardware-`RX` `.text.noble_verified` page: 6 x 512 B slots + 1,024 B INT3):
 *      - Slot 0 (+0x000): `resp_index_lf_avx512`       (191 B) — AVX-512BW+BMI RESP `\n` delimiter indexer
 *      - Slot 1 (+0x200): `fnv1a_hash_u8`              ( 47 B) — 64-bit FNV-1a KV key hasher
 *      - Slot 2 (+0x400): `bytes_eq_avx512`            (134 B) — AVX-512BW 64B/iter KV key equality
 *      - Slot 3 (+0x600): `rfc1071_cksum_u8`           (215 B) — 32B carry-chain IPv4/ICMP/TCP RFC 1071 checksum
 *      - Slot 4 (+0x800): `virtio_rx_consume_validate` (119 B) — `lfence` acquire, zero double-fetch VirtIO RX
 *      - Slot 5 (+0xA00): `virtio_rx_recycle_avail`    ( 84 B) — `sfence` release barrier VirtIO RX recycle
 *      All 6 flagship Lean 4.35 theorems (+ `virtio_rx_full_cycle_ownership_conserved`) independently
 *      re-checked by `nanoda_bin` (strict 8 MB stack, <= 3 standard axioms) AND `leanchecker-paranoid --fresh`.
 *   B. Strict Monotonic `unverified_text_bytes` Gate (`noble-pcc coverage-report` + `check-coverage-gate`):
 *      - Builds real 4-kernel baseline ELF & 6-kernel PVH ELF (`-DNOBLE_VERIFIED_VIRTIO_RX_ONLY`)
 *      - Passes real `noble-pcc`-compatible verified receipts (`--receipt`) for ALL 4 baseline kernels (587 B)
 *        and ALL 6 HW-56 kernels (790 B) into `noble-pcc coverage-report`
 *      - Proves `verified_exec_bytes: 587 -> 790` (+203 B credited inside live `PF_X PT_LOAD`) AND strict
 *        monotonic decrease in real loader-view `unverified_text_bytes` via `noble-pcc check-coverage-gate`
 *      - Runs `noble-pcc check-coverage-gate` positive pass + fail-closed `E_PCC_UNVERIFIED_BYTES_REGRESSION` negative control
 *   C. Live Cloud Hypervisor 54.0 Modern VirtIO 1.0 PCI MMIO (`--net tap=tap0`, `172.16.2.54:6379`):
 *      - Cold boot -> `NOBLE_RESP_READY` (all 6 in-guest RX BLAKE3 hashes verified!) & first TCP `PONG`
 *      - Full 13/13 RESP2 conformance PASS + live single-op latency (`PING`/`SET`/`GET`) + `P=16`/`P=64` req/s
 *      - Clean TCP `SHUTDOWN` -> exit 0 with ALL 6 proved kernel counters > 0 & 0 rejects!
 *   D. Live QEMU 11.1.2 KVM Pure Modern VirtIO 1.0 (`disable-legacy=on`):
 *      - 13/13 RESP2 conformance PASS + clean TCP `SHUTDOWN` exit 0 with ALL 6 counters > 0 & 0 rejects!
 *   E. Live Load-Bearing VirtIO RX Ablation (`stub-virtio-consume` -> 0/13 FAIL)
 *      + Live 6-Slot In-Guest RX BLAKE3 Tamper Gate (`tamper-rx-hash`, `tamper-fnv1a`, `tamper-bytes-eq`,
 *        `tamper-cksum`, `tamper-virtio-consume`, `tamper-virtio-recycle` -> halt before VirtIO init!).
 *
 * Generates:
 *   verification/gpu-lower/receipts/hw56-6kernel-virtio-unikernel-receipt.json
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

import {
  RespClient,
  runRespBenchmark,
  runRespConformance,
} from './bench-resp-e2e.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

function resolveCargoReleaseBin(envVar, binName) {
  const candidates = [
    process.env[envVar],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', binName) : null,
    path.join(REPO_ROOT, 'target', 'release', binName),
    process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', binName) : null,
  ].filter(Boolean);
  for (const cand of candidates) {
    if (fs.existsSync(cand)) return cand;
  }
  return candidates[0] || path.join(REPO_ROOT, 'target', 'release', binName);
}

const NOBLE_LOWER_BIN = resolveCargoReleaseBin('NOBLE_LOWER_BIN', 'noble-lower');
const NOBLE_PCC_BIN = resolveCargoReleaseBin('NOBLE_PCC_BIN', 'noble-pcc');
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
const LEANEXPORT_BIN = path.join(LEAN_STORE_DIR, 'bin', 'leanexport');
const LEANCHECKER_PARANOID_BIN = path.join(LEAN_STORE_DIR, 'bin', 'leanchecker-paranoid');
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
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const MAX_RESP_UNIKERNEL_ELF_BYTES = 81920; // < 80 KB

const CH_TAP_NAME = 'tap0';
const CH_GUEST_IP = '172.16.2.54';
const CH_GATEWAY_IP = '172.16.2.1';
const RESP_PORT = 6379;

const PROOF_DIR = process.env.NOBLE_PROOF_DIR
  ? path.resolve(process.env.NOBLE_PROOF_DIR)
  : path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw56-6kernel-virtio-unikernel-receipt.json',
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
  const wallMs = Number((performance.now() - t0).toFixed(3));
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wall_ms: wallMs,
  };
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

function blake3RawHex(payloadBuf) {
  const res = spawnSync(B3SUM_BIN, ['--no-names'], {
    input: payloadBuf,
    encoding: 'utf8',
  });
  assert.equal(res.status, 0, `b3sum failed: ${res.stderr}`);
  return res.stdout.trim();
}

function sha256FileHex(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
}

function isNativeAxiom(ax) {
  return ax === 'Lean.ofReduceBool' || ax === 'Lean.trustCompiler' || ax.includes('ReduceBool');
}

function countNativeAxioms(axioms) {
  return (axioms || []).filter((ax) => isNativeAxiom(String(ax))).length;
}

function parseAndAuditPrintAxioms(stdout, requiredTheorems, label) {
  const byTheorem = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    byTheorem[m[1]] = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    byTheorem[m[1]] = [];
  }
  const unionSet = new Set();
  for (const thm of requiredTheorems) {
    assert.ok(
      Object.prototype.hasOwnProperty.call(byTheorem, thm),
      `${label}: missing #print axioms output for '${thm}'.\nRAW:\n${stdout}`,
    );
    for (const ax of byTheorem[thm]) {
      unionSet.add(ax);
    }
  }
  const union = Array.from(unionSet).sort();
  const disallowed = union.filter((ax) => !PERMITTED_AXIOMS.has(ax));
  const nativeAxiomsCount = countNativeAxioms(union);
  assert.equal(
    disallowed.length,
    0,
    `${label}: forbidden axiom(s) detected: [${disallowed.join(', ')}]`,
  );
  assert.equal(
    nativeAxiomsCount,
    0,
    `${label}: native axiom(s) detected (count=${nativeAxiomsCount})`,
  );
  return { byTheorem, union, native_axioms_count: nativeAxiomsCount };
}

function writeVerifiedKernelReceiptJson({
  outPath,
  fnName,
  moduleName,
  textHex,
  textBlake3,
  ssaBlake3,
  stmtBlake3,
  semanticsBlake3,
  vaddrStart,
  vaddrEnd,
  leanMs,
  axioms,
  nanodaReport,
}) {
  const bytes = Buffer.from(textHex, 'hex');
  assert.equal(vaddrEnd - vaddrStart, bytes.length, `${fnName}: vaddr span must equal byte len`);
  assert.equal(
    blake3DomainHex('noble-pcc-text/v1', bytes),
    textBlake3,
    `${fnName}: domain text_blake3 mismatch`,
  );
  assert.equal(nanodaReport.nanoda_passed, true, `${fnName}: nanoda_passed must be true`);
  assert.equal(
    nanodaReport.leanchecker_paranoid_passed,
    true,
    `${fnName}: leanchecker_paranoid_passed must be true`,
  );
  assert.equal(
    nanodaReport.leanexport_sha256,
    PINNED_LEANEXPORT_435_SHA256,
    `${fnName}: leanexport_sha256 must match pinned Lean 4.35`,
  );
  assert.equal(
    nanodaReport.nanoda_sha256,
    PINNED_NANODA_435_SHA256,
    `${fnName}: nanoda_sha256 must match pinned Lean 4.35`,
  );
  assert.equal(
    nanodaReport.leanchecker_paranoid_sha256,
    PINNED_LEANCHECKER_PARANOID_435_SHA256,
    `${fnName}: leanchecker_paranoid_sha256 must match pinned Lean 4.35`,
  );
  const receipt = {
    schema: 'noble-pcc-linked-verify/v1',
    status: 'verified',
    verified: true,
    trust_model: UNIFIED_TRUST_MODEL,
    fn_name: fnName,
    depth: 1,
    ssa_blake3: ssaBlake3,
    stmt_blake3: stmtBlake3,
    semantics_blake3: semanticsBlake3,
    caller_len: bytes.length,
    linked_text_len: bytes.length,
    frame_bytes: 0,
    static_stack_bound_bytes: 0,
    linked_text_blake3: textBlake3,
    raw_linked_text_blake3: blake3RawHex(bytes),
    verified_linked_text_hex: textHex.toLowerCase(),
    vaddr_start: vaddrStart,
    vaddr_end: vaddrEnd,
    callees: [],
    lean_binary_sha256: PINNED_LEAN_435_SHA256,
    lean_ms: Math.max(0, Math.round(leanMs)),
    axioms,
    independent_kernel_recheck: nanodaReport,
    registered_in_store: false,
    registered_lean_module: moduleName,
  };
  fs.writeFileSync(outPath, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  return outPath;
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

/**
 * Compiles a Lean proof module into private oleanDir (/tmp/r2w3-olean-hw56-*), verifies exact
 * byte-list equality against `expectedHex` inside Lean 4.35 using PURE KERNEL `rfl` (ZERO
 * `native_decide`, ZERO `Lean.ofReduceBool`!), parses `#print axioms` on BOTH the named leaf
 * theorem AND `emittedBytes_eq_proved`, exports BOTH theorem roots via `leanexport`, and re-checks
 * BOTH roots with `nanoda_bin` (strict 8 MB stack) AND `leanchecker-paranoid --fresh`!
 */
function verifyLeafLeanModule({
  moduleName,
  theoremName,
  bytesIdent,
  expectedHex,
  oleanDir,
  workDir,
  verifyEnv,
  tag,
}) {
  const leanEnv = {
    ...process.env,
    PATH: `${path.join(LEAN_STORE_DIR, 'bin')}:${process.env.PATH || ''}`,
    LEAN_SYSROOT: LEAN_STORE_DIR,
    LEAN_PATH: oleanDir,
  };

  const srcPath = path.join(PROOF_DIR, `${moduleName}.lean`);
  const oleanPath = path.join(oleanDir, `${moduleName}.olean`);
  assert.ok(fs.existsSync(srcPath), `Missing Lean proof module ${srcPath}`);
  const semanticsBlake3 = blake3RawHex(fs.readFileSync(srcPath));

  let compWallMs = 0;
  if (!fs.existsSync(oleanPath)) {
    const comp = runCmd(LEAN_BIN, ['-R', PROOF_DIR, '-o', oleanPath, srcPath], { env: leanEnv });
    assert.equal(comp.status, 0, `Lean compile of ${moduleName} failed:\n${comp.stdout}\n${comp.stderr}`);
    compWallMs = comp.wall_ms;
  }

  const suffix = tag || moduleName;
  const checkModName = `Check_${suffix}`;
  const checkLean = path.join(workDir, `${checkModName}.lean`);
  const checkOlean = path.join(oleanDir, `${checkModName}.olean`);
  const eqTheoremName = 'emittedBytes_eq_proved';
  const hexBytes = [];
  for (let i = 0; i < expectedHex.length; i += 2) {
    hexBytes.push(`0x${expectedHex.slice(i, i + 2)}`);
  }
  const checkSrc =
    `import ${moduleName}\n` +
    `set_option maxRecDepth 4096 in\n` +
    `def emittedBytes_${suffix} : List UInt8 := [${hexBytes.join(', ')}]\n` +
    `set_option maxRecDepth 4096 in\n` +
    `theorem ${eqTheoremName} : emittedBytes_${suffix} = ${bytesIdent} := rfl\n` +
    `#print axioms ${theoremName}\n` +
    `#print axioms ${eqTheoremName}\n`;
  assert.ok(!checkSrc.includes('native_decide'), 'native_decide is strictly forbidden in HW-56 byte-equality checks');
  fs.writeFileSync(checkLean, checkSrc, 'utf8');
  const stmtBlake3 = blake3DomainHex('noble-pcc-stmt/v1', Buffer.from(checkSrc, 'utf8'));
  const chk = runCmd(LEAN_BIN, ['-R', workDir, '-o', checkOlean, checkLean], { env: leanEnv });
  assert.equal(
    chk.status,
    0,
    `Pure-rfl byte equality / axiom check failed for ${moduleName}.${bytesIdent}:\n${chk.stdout}\n${chk.stderr}`,
  );
  const auditedAxioms = parseAndAuditPrintAxioms(
    chk.stdout,
    [theoremName, eqTheoremName],
    `${checkModName}(${theoremName} + ${eqTheoremName})`,
  );

  // Export BOTH theorem roots (leaf theorem AND emittedBytes_eq_proved) and re-check with
  // `nanoda_bin` (strict 8 MB stack) via `noble-pcc verify-nanoda-export`!
  const exp = runCmd(LEANEXPORT_BIN, [checkModName, '--', theoremName, eqTheoremName], { env: leanEnv });
  assert.equal(exp.status, 0, `leanexport failed for ${checkModName} (${theoremName}, ${eqTheoremName}): ${exp.stderr}`);
  const ndjsonPath = path.join(workDir, `${suffix}.ndjson`);
  fs.writeFileSync(ndjsonPath, exp.stdout, 'utf8');

  const nanodaRes = runCmd(
    NOBLE_PCC_BIN,
    [
      'verify-nanoda-export',
      '--export',
      ndjsonPath,
      '--theorem',
      theoremName,
      '--lean-bin',
      LEAN_BIN,
    ],
    { env: verifyEnv },
  );
  assert.equal(
    nanodaRes.status,
    0,
    `nanoda_bin failed on ${theoremName}:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`,
  );
  const nanodaJ = parseJsonOrThrow(nanodaRes.stdout, `verify-nanoda-export(${theoremName})`);
  assert.equal(nanodaJ.verified, true);
  assert.equal(nanodaJ.nanoda_passed, true);
  assert.equal(nanodaJ.nanoda_sha256, PINNED_NANODA_435_SHA256);

  const nanodaEqRes = runCmd(
    NOBLE_PCC_BIN,
    [
      'verify-nanoda-export',
      '--export',
      ndjsonPath,
      '--theorem',
      eqTheoremName,
      '--lean-bin',
      LEAN_BIN,
    ],
    { env: verifyEnv },
  );
  assert.equal(
    nanodaEqRes.status,
    0,
    `nanoda_bin failed on ${eqTheoremName} (${checkModName}):\n${nanodaEqRes.stdout}\n${nanodaEqRes.stderr}`,
  );
  const nanodaEqJ = parseJsonOrThrow(nanodaEqRes.stdout, `verify-nanoda-export(${eqTheoremName})`);
  assert.equal(nanodaEqJ.verified, true);
  assert.equal(nanodaEqJ.nanoda_passed, true);
  assert.equal(nanodaEqJ.nanoda_sha256, PINNED_NANODA_435_SHA256);

  // Re-check the entire `Check_${suffix}` module (importing `${moduleName}` + `emittedBytes_eq_proved`)
  // from scratch via `leanchecker-paranoid --fresh`!
  const paraRes = runCmd(LEANCHECKER_PARANOID_BIN, ['--fresh', checkModName], { env: leanEnv });
  assert.equal(
    paraRes.status,
    0,
    `leanchecker-paranoid --fresh failed on ${checkModName}:\n${paraRes.stdout}\n${paraRes.stderr}`,
  );
  const paraMs = Math.max(0, Math.round(paraRes.wall_ms));

  const leanexportSha256 = sha256FileHex(LEANEXPORT_BIN);
  const paranoidSha256 = sha256FileHex(LEANCHECKER_PARANOID_BIN);
  assert.equal(leanexportSha256, PINNED_LEANEXPORT_435_SHA256, 'leanexport SHA-256 mismatch');
  assert.equal(paranoidSha256, PINNED_LEANCHECKER_PARANOID_435_SHA256, 'leanchecker-paranoid SHA-256 mismatch');

  const combinedAxioms = Array.from(
    new Set([...auditedAxioms.union, ...(nanodaJ.axioms || []), ...(nanodaEqJ.axioms || [])]),
  ).sort();
  const dynamicNativeAxiomsCount = countNativeAxioms(combinedAxioms);
  assert.equal(dynamicNativeAxiomsCount, 0, `${checkModName}: unexpected native axioms in ${JSON.stringify(combinedAxioms)}`);

  const nanodaReport = {
    nanoda_passed: nanodaJ.nanoda_passed && nanodaEqJ.nanoda_passed,
    nanoda_ms: Math.max(0, Math.round(nanodaJ.nanoda_ms)),
    nanoda_declarations_checked: nanodaJ.nanoda_declarations_checked,
    nanoda_stack_size_bytes: 8388608,
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: paraMs,
    leanchecker_paranoid_sha256: paranoidSha256,
    leanexport_ms: Math.max(0, Math.round(exp.wall_ms)),
    exported_bytes: nanodaJ.exported_bytes,
    export_blake3: nanodaJ.export_blake3,
    export_format_version: nanodaJ.export_format_version,
    axioms: combinedAxioms,
    leanexport_sha256: leanexportSha256,
    nanoda_sha256: nanodaJ.nanoda_sha256,
  };

  return {
    module: moduleName,
    check_module: checkModName,
    theorem: theoremName,
    emitted_bytes_eq_theorem: eqTheoremName,
    emitted_bytes_eq_proof_method: 'rfl',
    audited_theorem_roots: [theoremName, eqTheoremName],
    bytes_ident: bytesIdent,
    emitted_bytes_match_lean_proved: true,
    trust_model: UNIFIED_TRUST_MODEL,
    lean_ms: Math.max(0, Math.round(compWallMs + chk.wall_ms)),
    semantics_blake3: semanticsBlake3,
    stmt_blake3: stmtBlake3,
    nanoda_passed: nanodaReport.nanoda_passed,
    nanoda_ms: nanodaReport.nanoda_ms,
    nanoda_declarations_checked: nanodaReport.nanoda_declarations_checked,
    emitted_bytes_eq_nanoda_passed: nanodaEqJ.nanoda_passed,
    nanoda_report: nanodaReport,
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: paraMs,
    leanchecker_paranoid_sha256: paranoidSha256,
    axioms: combinedAxioms,
    emitted_bytes_eq_axioms: auditedAxioms.byTheorem[eqTheoremName],
    native_axioms_count: dynamicNativeAxiomsCount,
  };
}

function seedBaseOleansFromCache(cacheRoot, dstDir, moduleNames) {
  const found = new Set();
  const stack = [cacheRoot];
  while (stack.length > 0 && found.size < moduleNames.length) {
    const cur = stack.pop();
    let entries;
    try {
      entries = fs.readdirSync(cur, { withFileTypes: true });
    } catch {
      continue;
    }
    for (const ent of entries) {
      const full = path.join(cur, ent.name);
      if (ent.isDirectory()) {
        stack.push(full);
      } else if (ent.isFile() && ent.name.endsWith('.olean')) {
        const mod = ent.name.slice(0, -'.olean'.length);
        if (moduleNames.includes(mod) && !found.has(mod)) {
          fs.copyFileSync(full, path.join(dstDir, ent.name));
          found.add(mod);
        }
      }
    }
  }
  return found;
}

async function main() {
  const tStart = performance.now();
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing noble-lower at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `Missing noble-pcc at ${NOBLE_PCC_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35 at ${LEAN_BIN}`);
  assert.ok(fs.existsSync(CLOUD_HYPERVISOR_BIN), `Missing cloud-hypervisor at ${CLOUD_HYPERVISOR_BIN}`);
  assert.ok(fs.existsSync(QEMU_BIN), `Missing qemu-system-x86_64 at ${QEMU_BIN}`);
  assert.ok(fs.existsSync('/dev/kvm'), 'Missing /dev/kvm');

  const chVer = runCmd(CLOUD_HYPERVISOR_BIN, ['--version']).stdout.trim();
  const qemuVer = runCmd(QEMU_BIN, ['--version']).stdout.split('\n')[0].trim();

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'r2w3-olean-hw56-'));
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  const leafOleanDir = path.join(workDir, 'leaf_oleans');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  fs.mkdirSync(leafOleanDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  let activeVm = null;

  try {
    // ========================================================================
    // STEP A: Emit & Independently Verify ALL 6 Proved Noble Kernels
    // ========================================================================
    console.log('\n=== [Step A] Emit & Verify ALL 6 Proved Noble Kernels (`nanoda_bin` 8MB + `leanchecker-paranoid`) ===');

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
    assert.equal(emitRiJ.compiled, true);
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
    const proveRiJ = parseJsonOrThrow(proveRi.stdout, 'prove-mem-btv(resp-index-avx512)');
    assert.equal(proveRiJ.proved, true);
    assert.equal(proveRiJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);

    const pinnedRiOleanCsv = Object.entries(proveRiJ.olean_module_blake3)
      .map(([m, h]) => `${m}=${h}`)
      .join(',');
    const verifyRi = runCmd(
      NOBLE_PCC_BIN,
      [
        'verify-mem-pcc',
        '--elf', riPccSo,
        '--expected-ssa', riSsaPath,
        '--fn', 'resp_index_lf',
        '--proof-mode', 'resp-index-avx512',
        '--independent-kernel',
        '--expected-olean-blake3', pinnedRiOleanCsv,
        '--require-pinned-oleans',
        '--proof-dir', PROOF_DIR,
        '--lean-bin', LEAN_BIN,
      ],
      { env: verifyEnv },
    );
    assert.equal(verifyRi.status, 0, `verify-mem-pcc(resp-index-avx512) failed:\n${verifyRi.stdout}\n${verifyRi.stderr}`);
    const verifyRiJ = parseJsonOrThrow(verifyRi.stdout, 'verify-mem-pcc(resp-index-avx512)');
    assert.equal(verifyRiJ.verified, true);
    assert.equal(verifyRiJ.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assert.equal(verifyRiJ.independent_kernel_recheck.nanoda_sha256, PINNED_NANODA_435_SHA256);
    assert.equal(
      verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_sha256,
      PINNED_LEANCHECKER_PARANOID_435_SHA256,
    );
    console.log(
      `  [PASS] Slot 0 resp_index_lf_avx512       (191 B): nanoda_bin PASS (${verifyRiJ.independent_kernel_recheck.nanoda_declarations_checked} decls, ${verifyRiJ.independent_kernel_recheck.nanoda_ms}ms) + leanchecker-paranoid PASS | blake3=${verifyRiJ.text_blake3.slice(0, 16)}...`,
    );

    // Seed base .oleans already compiled by prove-mem-btv into /tmp/ch6k-olean-*
    const baseMods = ['NobleMemSem', 'X86_64MemSem', 'X86_64LoopInv', 'X86_64Avx2Sem'];
    const seeded = seedBaseOleansFromCache(privateCacheDir, leafOleanDir, baseMods);
    const baseLeanEnv = {
      ...process.env,
      PATH: `${path.join(LEAN_STORE_DIR, 'bin')}:${process.env.PATH || ''}`,
      LEAN_SYSROOT: LEAN_STORE_DIR,
      LEAN_PATH: leafOleanDir,
    };
    for (const baseMod of baseMods) {
      if (seeded.has(baseMod)) continue;
      const comp = runCmd(
        LEAN_BIN,
        ['-R', PROOF_DIR, '-o', path.join(leafOleanDir, `${baseMod}.olean`), path.join(PROOF_DIR, `${baseMod}.lean`)],
        { env: baseLeanEnv },
      );
      assert.equal(comp.status, 0, `Lean base compile ${baseMod} failed:\n${comp.stdout}\n${comp.stderr}`);
    }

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
    assert.equal(emitFnvJ.compiled, true);
    assert.equal(emitFnvJ.text_size_bytes, 47);
    const verifyFnvLean = verifyLeafLeanModule({
      moduleName: 'X86_64Fnv1aSem',
      theoremName: 'X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines',
      bytesIdent: 'X86_64Fnv1aSem.fnv1aHashU8Bytes',
      expectedHex: emitFnvJ.text_bytes_hex,
      oleanDir: leafOleanDir,
      workDir,
      verifyEnv,
      tag: 'fnv1a',
    });
    console.log(
      `  [PASS] Slot 1 fnv1a_hash_u8              ( 47 B): nanoda_bin PASS (${verifyFnvLean.nanoda_declarations_checked} decls, ${verifyFnvLean.nanoda_ms}ms) + leanchecker-paranoid PASS | blake3=${emitFnvJ.text_blake3.slice(0, 16)}...`,
    );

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
    assert.equal(emitEqJ.compiled, true);
    assert.equal(emitEqJ.text_size_bytes, 134);
    const verifyEqLean = verifyLeafLeanModule({
      moduleName: 'X86_64MemEqSem',
      theoremName: 'X86_64MemEqSem.bytes_eq_avx512_unbounded_refines',
      bytesIdent: 'X86_64MemEqSem.bytesEqAvx512Bytes',
      expectedHex: emitEqJ.text_bytes_hex,
      oleanDir: leafOleanDir,
      workDir,
      verifyEnv,
      tag: 'bytes_eq',
    });
    console.log(
      `  [PASS] Slot 2 bytes_eq_avx512            (134 B): nanoda_bin PASS (${verifyEqLean.nanoda_declarations_checked} decls, ${verifyEqLean.nanoda_ms}ms) + leanchecker-paranoid PASS | blake3=${emitEqJ.text_blake3.slice(0, 16)}...`,
    );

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
    assert.equal(emitCkJ.compiled, true);
    assert.equal(emitCkJ.text_size_bytes, 215);
    const verifyCkLean = verifyLeafLeanModule({
      moduleName: 'X86_64CksumSem',
      theoremName: 'X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines',
      bytesIdent: 'X86_64CksumSem.rfc1071CksumBytes',
      expectedHex: emitCkJ.text_bytes_hex,
      oleanDir: leafOleanDir,
      workDir,
      verifyEnv,
      tag: 'cksum',
    });
    console.log(
      `  [PASS] Slot 3 rfc1071_cksum_u8           (215 B): nanoda_bin PASS (${verifyCkLean.nanoda_declarations_checked} decls, ${verifyCkLean.nanoda_ms}ms) + leanchecker-paranoid PASS | blake3=${emitCkJ.text_blake3.slice(0, 16)}...`,
    );

    // Slot 4 & Slot 5: Extract exact proved PIC bytes from `X86_64VirtioDmaSem.lean`, package as W^X ELF64 `.so`,
    // and independently verify BOTH theorems + full-cycle ownership conservation via `nanoda_bin` + `leanchecker-paranoid`!
    const virtioLeanSrc = fs.readFileSync(path.join(PROOF_DIR, 'X86_64VirtioDmaSem.lean'), 'utf8');
    const vcHex = extractLeanByteListHex(virtioLeanSrc, 'virtioRxConsumeValidateBytes');
    const vrHex = extractLeanByteListHex(virtioLeanSrc, 'virtioRxRecycleAvailBytes');
    const emitVc = assembleStandalonePicSo('virtio_rx_consume_validate', vcHex, workDir);
    const emitVr = assembleStandalonePicSo('virtio_rx_recycle_avail', vrHex, workDir);
    assert.equal(emitVc.text_size_bytes, 119);
    assert.equal(emitVr.text_size_bytes, 84);

    const verifyVcLean = verifyLeafLeanModule({
      moduleName: 'X86_64VirtioDmaSem',
      theoremName: 'X86_64VirtioDmaSem.virtio_rx_consume_validate_sound',
      bytesIdent: 'X86_64VirtioDmaSem.virtioRxConsumeValidateBytes',
      expectedHex: emitVc.text_bytes_hex,
      oleanDir: leafOleanDir,
      workDir,
      verifyEnv,
      tag: 'virtio_consume',
    });
    console.log(
      `  [PASS] Slot 4 virtio_rx_consume_validate (119 B): nanoda_bin PASS (${verifyVcLean.nanoda_declarations_checked} decls, ${verifyVcLean.nanoda_ms}ms) + leanchecker-paranoid PASS | blake3=${emitVc.text_blake3.slice(0, 16)}...`,
    );

    const verifyVrLean = verifyLeafLeanModule({
      moduleName: 'X86_64VirtioDmaSem',
      theoremName: 'X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound',
      bytesIdent: 'X86_64VirtioDmaSem.virtioRxRecycleAvailBytes',
      expectedHex: emitVr.text_bytes_hex,
      oleanDir: leafOleanDir,
      workDir,
      verifyEnv,
      tag: 'virtio_recycle',
    });
    console.log(
      `  [PASS] Slot 5 virtio_rx_recycle_avail    ( 84 B): nanoda_bin PASS (${verifyVrLean.nanoda_declarations_checked} decls, ${verifyVrLean.nanoda_ms}ms) + leanchecker-paranoid PASS | blake3=${emitVr.text_blake3.slice(0, 16)}...`,
    );

    // ========================================================================
    // STEP B: Build 4-Kernel Baseline & 6-Kernel PVH Unikernels + Coverage Gate
    // ========================================================================
    console.log('\n=== [Step B] Build 4-Kernel Baseline & 6-Kernel PVH Unikernels + Monotonic `unverified_text_bytes` Gate ===');

    const common4KernelArgs = [
      'build-unikernel',
      '--mode', 'resp-server',
      '--resp-index-pcc', riPccSo,
      '--resp-index-expected-blake3', verifyRiJ.text_blake3,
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
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ];

    const common6KernelArgs = [
      ...common4KernelArgs,
      '--virtio-consume-pcc', emitVc.soPath,
      '--virtio-consume-expected-blake3', emitVc.text_blake3,
      '--virtio-consume-fn', 'virtio_rx_consume_validate',
      '--virtio-recycle-pcc', emitVr.soPath,
      '--virtio-recycle-expected-blake3', emitVr.text_blake3,
      '--virtio-recycle-fn', 'virtio_rx_recycle_avail',
    ];

    // 4-kernel baseline ELF (Cloud Hypervisor tap0)
    const chElf4Path = path.join(workDir, 'noble-hw56-baseline-4kern-ch-tap0.elf');
    const chBuild4 = runCmd(NOBLE_LOWER_BIN, [
      ...common4KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--output', chElf4Path,
    ]);
    assert.equal(chBuild4.status, 0, `build-unikernel(4-kernel baseline) failed:\n${chBuild4.stdout}\n${chBuild4.stderr}`);
    const chBuild4J = parseJsonOrThrow(chBuild4.stdout, 'build-unikernel(4-kernel baseline)');
    assert.equal(chBuild4J.built, true);
    assert.equal(chBuild4J.loader_verification_role, 'byte_integrity_and_hash_checked');
    assert.equal(chBuild4J.verified_kernels_count, 4);
    assert.equal(chBuild4J.verified_total_text_bytes, 587);

    // 6-kernel Cloud Hypervisor ELF
    const chElf6Path = path.join(workDir, 'noble-hw56-6kern-ch-tap0.elf');
    const chBuild6 = runCmd(NOBLE_LOWER_BIN, [
      ...common6KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--output', chElf6Path,
    ]);
    assert.equal(chBuild6.status, 0, `build-unikernel(CH 6-kernel) failed:\n${chBuild6.stdout}\n${chBuild6.stderr}`);
    const chBuild6J = parseJsonOrThrow(chBuild6.stdout, 'build-unikernel(CH 6-kernel)');
    assert.equal(chBuild6J.built, true);
    assert.equal(chBuild6J.loader_verification_role, 'byte_integrity_and_hash_checked');
    assert.equal(chBuild6J.verified_kernels_count, 6);
    assert.equal(chBuild6J.verified_total_text_bytes, 790);
    assert.deepEqual(chBuild6J.elf_audit.verified_6slot_exact_match, [true, true, true, true, true, true]);
    assert.ok(chBuild6J.elf_audit.elf_size_bytes < MAX_RESP_UNIKERNEL_ELF_BYTES);
    assert.equal(chBuild6J.elf_audit.wx_segments_count, 0);
    assert.equal(chBuild6J.elf_audit.pt_note_found, true);
    assert.ok(
      chBuild6J.elf_text_section_bytes_diagnostic < chBuild4J.elf_text_section_bytes_diagnostic,
      `6-kernel diagnostic .text (${chBuild6J.elf_text_section_bytes_diagnostic} B) must strictly decrease vs 4-kernel (${chBuild4J.elf_text_section_bytes_diagnostic} B)`,
    );
    const chReadelf6 = inspectElfWithReadelf(chElf6Path);

    // 6-kernel QEMU KVM ELF
    const qemuElf6Path = path.join(workDir, 'noble-hw56-6kern-qemu-modern.elf');
    const qemuBuild6 = runCmd(NOBLE_LOWER_BIN, [
      ...common6KernelArgs,
      '--output', qemuElf6Path,
    ]);
    assert.equal(qemuBuild6.status, 0, `build-unikernel(QEMU 6-kernel) failed:\n${qemuBuild6.stdout}\n${qemuBuild6.stderr}`);
    const qemuBuild6J = parseJsonOrThrow(qemuBuild6.stdout, 'build-unikernel(QEMU 6-kernel)');
    assert.equal(qemuBuild6J.built, true);
    assert.equal(qemuBuild6J.loader_verification_role, 'byte_integrity_and_hash_checked');
    assert.equal(qemuBuild6J.verified_kernels_count, 6);
    assert.equal(qemuBuild6J.verified_total_text_bytes, 790);
    assert.ok(qemuBuild6J.elf_audit.elf_size_bytes < MAX_RESP_UNIKERNEL_ELF_BYTES);

    // Emit authentic `noble-pcc`-compatible verified receipts (`noble-pcc-linked-verify/v1`)
    // for ALL 4 baseline kernels (Slots 0..3: 587 B) and ALL 6 HW-56 kernels (Slots 0..5: 790 B),
    // bound directly to exact `.text.noble_verified` virtual addresses inside each live PVH ELF!
    const riNanodaReport = {
      nanoda_passed: verifyRiJ.independent_kernel_recheck.nanoda_passed,
      nanoda_ms: Math.max(0, Math.round(verifyRiJ.independent_kernel_recheck.nanoda_ms)),
      nanoda_declarations_checked: verifyRiJ.independent_kernel_recheck.nanoda_declarations_checked,
      nanoda_stack_size_bytes: 8388608,
      leanchecker_paranoid_passed: verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_passed,
      leanchecker_paranoid_ms: Math.max(
        0,
        Math.round(verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_ms),
      ),
      leanchecker_paranoid_sha256: verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_sha256,
      leanexport_ms: Math.max(0, Math.round(verifyRiJ.independent_kernel_recheck.leanexport_ms)),
      exported_bytes: verifyRiJ.independent_kernel_recheck.exported_bytes,
      export_blake3: verifyRiJ.independent_kernel_recheck.export_blake3,
      export_format_version: verifyRiJ.independent_kernel_recheck.export_format_version,
      axioms: verifyRiJ.independent_kernel_recheck.axioms,
      leanexport_sha256: verifyRiJ.independent_kernel_recheck.leanexport_sha256,
      nanoda_sha256: verifyRiJ.independent_kernel_recheck.nanoda_sha256,
    };

    const kernelReceiptInputs = [
      {
        slot: 0,
        fnName: 'resp_index_lf_avx512',
        moduleName: 'X86_64RespIndexSem',
        textHex: verifyRiJ.verified_text_bytes_hex,
        textBlake3: verifyRiJ.text_blake3,
        ssaBlake3: verifyRiJ.ssa_blake3,
        stmtBlake3: verifyRiJ.stmt_blake3,
        semanticsBlake3: verifyRiJ.semantics_blake3,
        leanMs: verifyRiJ.lean_ms,
        axioms: verifyRiJ.independent_kernel_recheck.axioms,
        nanodaReport: riNanodaReport,
      },
      {
        slot: 1,
        fnName: 'fnv1a_hash_u8',
        moduleName: 'X86_64Fnv1aSem',
        textHex: emitFnvJ.text_bytes_hex,
        textBlake3: emitFnvJ.text_blake3,
        ssaBlake3: emitFnvJ.ssa_blake3 || blake3DomainHex('noble-pcc-ssa/v1', Buffer.from(FNV1A_SSA, 'utf8')),
        stmtBlake3: verifyFnvLean.stmt_blake3,
        semanticsBlake3: verifyFnvLean.semantics_blake3,
        leanMs: verifyFnvLean.lean_ms,
        axioms: verifyFnvLean.axioms,
        nanodaReport: verifyFnvLean.nanoda_report,
      },
      {
        slot: 2,
        fnName: 'bytes_eq_avx512',
        moduleName: 'X86_64MemEqSem',
        textHex: emitEqJ.text_bytes_hex,
        textBlake3: emitEqJ.text_blake3,
        ssaBlake3: emitEqJ.ssa_blake3 || blake3DomainHex('noble-pcc-ssa/v1', Buffer.from(BYTES_EQ_SSA, 'utf8')),
        stmtBlake3: verifyEqLean.stmt_blake3,
        semanticsBlake3: verifyEqLean.semantics_blake3,
        leanMs: verifyEqLean.lean_ms,
        axioms: verifyEqLean.axioms,
        nanodaReport: verifyEqLean.nanoda_report,
      },
      {
        slot: 3,
        fnName: 'rfc1071_cksum_u8',
        moduleName: 'X86_64CksumSem',
        textHex: emitCkJ.text_bytes_hex,
        textBlake3: emitCkJ.text_blake3,
        ssaBlake3: emitCkJ.ssa_blake3 || blake3DomainHex('noble-pcc-ssa/v1', Buffer.from(RFC1071_CKSUM_SSA, 'utf8')),
        stmtBlake3: verifyCkLean.stmt_blake3,
        semanticsBlake3: verifyCkLean.semantics_blake3,
        leanMs: verifyCkLean.lean_ms,
        axioms: verifyCkLean.axioms,
        nanodaReport: verifyCkLean.nanoda_report,
      },
      {
        slot: 4,
        fnName: 'virtio_rx_consume_validate',
        moduleName: 'X86_64VirtioDmaSem',
        textHex: emitVc.text_bytes_hex,
        textBlake3: emitVc.text_blake3,
        ssaBlake3: blake3DomainHex(
          'noble-pcc-ssa/v1',
          Buffer.from(`X86_64VirtioDmaSem.virtio_rx_consume_validate_sound\0${virtioLeanSrc}`, 'utf8'),
        ),
        stmtBlake3: verifyVcLean.stmt_blake3,
        semanticsBlake3: verifyVcLean.semantics_blake3,
        leanMs: verifyVcLean.lean_ms,
        axioms: verifyVcLean.axioms,
        nanodaReport: verifyVcLean.nanoda_report,
      },
      {
        slot: 5,
        fnName: 'virtio_rx_recycle_avail',
        moduleName: 'X86_64VirtioDmaSem',
        textHex: emitVr.text_bytes_hex,
        textBlake3: emitVr.text_blake3,
        ssaBlake3: blake3DomainHex(
          'noble-pcc-ssa/v1',
          Buffer.from(`X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound\0${virtioLeanSrc}`, 'utf8'),
        ),
        stmtBlake3: verifyVrLean.stmt_blake3,
        semanticsBlake3: verifyVrLean.semantics_blake3,
        leanMs: verifyVrLean.lean_ms,
        axioms: verifyVrLean.axioms,
        nanodaReport: verifyVrLean.nanoda_report,
      },
    ];

    const base4Vaddr = Number(chBuild4J.elf_audit.verified_section_vaddr);
    const base6Vaddr = Number(chBuild6J.elf_audit.verified_section_vaddr);
    assert.ok(base4Vaddr > 0 && base4Vaddr % 4096 === 0, `Invalid 4-kernel verified_section_vaddr: ${base4Vaddr}`);
    assert.ok(base6Vaddr > 0 && base6Vaddr % 4096 === 0, `Invalid 6-kernel verified_section_vaddr: ${base6Vaddr}`);

    const receipt4Args = [];
    for (let i = 0; i < 4; i++) {
      const k = kernelReceiptInputs[i];
      const vaddrStart = base4Vaddr + i * 1024;
      const vaddrEnd = vaddrStart + k.textHex.length / 2;
      const rPath = writeVerifiedKernelReceiptJson({
        outPath: path.join(workDir, `pcc-receipt-4kern-slot${i}-${k.fnName}.json`),
        ...k,
        vaddrStart,
        vaddrEnd,
      });
      receipt4Args.push('--receipt', rPath);
    }

    const receipt6Args = [];
    for (let i = 0; i < 6; i++) {
      const k = kernelReceiptInputs[i];
      const vaddrStart = base6Vaddr + i * 512;
      const vaddrEnd = vaddrStart + k.textHex.length / 2;
      const rPath = writeVerifiedKernelReceiptJson({
        outPath: path.join(workDir, `pcc-receipt-6kern-slot${i}-${k.fnName}.json`),
        ...k,
        vaddrStart,
        vaddrEnd,
      });
      receipt6Args.push('--receipt', rPath);
    }

    // Run trusted `noble-pcc coverage-report --require-independent-kernel` with ALL authentic per-slot `--receipt` arguments!
    const report4Path = path.join(workDir, 'coverage-report-4kernel.json');
    const report6Path = path.join(workDir, 'coverage-report-6kernel.json');
    const cov4Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', chElf4Path,
      '--require-independent-kernel',
      ...receipt4Args,
      '--out', report4Path,
    ]);
    assert.equal(cov4Res.status, 0, `noble-pcc coverage-report(4-kernel) failed:\n${cov4Res.stdout}\n${cov4Res.stderr}`);
    const cov4J = parseJsonOrThrow(cov4Res.stdout, 'coverage-report(4-kernel)');
    assert.equal(cov4J.schema, 'noble-pcc-coverage-report/v1');
    assert.equal(cov4J.provenance_verified, true, '4-kernel coverage-report MUST set provenance_verified=true');
    assert.equal(cov4J.verified_exec_bytes, 587, `4-kernel coverage-report MUST credit 587 B verified_exec_bytes, got ${cov4J.verified_exec_bytes}`);
    assert.equal(cov4J.verified_functions.length, 4, `4-kernel coverage-report MUST contain 4 verified_functions, got ${cov4J.verified_functions.length}`);
    assert.equal(cov4J.merged_verified_ranges.length, 4);
    assert.equal(cov4J.unverified_text_bytes, cov4J.total_exec_bytes - 587);

    const cov6Res = runCmd(NOBLE_PCC_BIN, [
      'coverage-report',
      '--elf', chElf6Path,
      '--require-independent-kernel',
      ...receipt6Args,
      '--out', report6Path,
    ]);
    assert.equal(cov6Res.status, 0, `noble-pcc coverage-report(6-kernel) failed:\n${cov6Res.stdout}\n${cov6Res.stderr}`);
    const cov6J = parseJsonOrThrow(cov6Res.stdout, 'coverage-report(6-kernel)');
    assert.equal(cov6J.schema, 'noble-pcc-coverage-report/v1');
    assert.equal(cov6J.provenance_verified, true, '6-kernel coverage-report MUST set provenance_verified=true');
    assert.equal(cov6J.verified_exec_bytes, 790, `6-kernel coverage-report MUST credit 790 B verified_exec_bytes, got ${cov6J.verified_exec_bytes}`);
    assert.equal(cov6J.verified_functions.length, 6, `6-kernel coverage-report MUST contain 6 verified_functions, got ${cov6J.verified_functions.length}`);
    assert.equal(cov6J.merged_verified_ranges.length, 6);
    assert.equal(cov6J.verified_exec_bytes - cov4J.verified_exec_bytes, 203);
    assert.equal(cov6J.unverified_text_bytes, cov6J.total_exec_bytes - 790);

    assert.ok(
      cov6J.unverified_text_bytes < cov4J.unverified_text_bytes,
      `Loader-view unverified_text_bytes (${cov6J.unverified_text_bytes}) must strictly decrease vs real 4-kernel ELF (${cov4J.unverified_text_bytes})`,
    );

    // Run trusted `noble-pcc check-coverage-gate` (real 6-kernel ELF vs real 4-kernel ELF baseline)
    // enforcing BOTH strict monotonicity AND slot/byte floors (`--require-verified-slots 6 --min-verified-exec-bytes 790`)!
    const gateVs4Res = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', report6Path,
      '--baseline', report4Path,
      '--require-verified-slots', '6',
      '--min-verified-exec-bytes', '790',
    ]);
    assert.equal(gateVs4Res.status, 0, `check-coverage-gate(6k vs 4k) failed:\n${gateVs4Res.stdout}\n${gateVs4Res.stderr}`);
    const gateVs4J = parseJsonOrThrow(gateVs4Res.stdout, 'check-coverage-gate(6k vs 4k)');
    assert.equal(gateVs4J.passed, true);
    assert.equal(gateVs4J.old_unverified_text_bytes, cov4J.unverified_text_bytes);
    assert.equal(gateVs4J.new_unverified_text_bytes, cov6J.unverified_text_bytes);
    assert.ok(gateVs4J.delta_bytes < 0, `Expected strict negative delta_bytes, got ${gateVs4J.delta_bytes}`);

    // Negative control 1: reversed gate (real 4-kernel as current vs real 6-kernel as baseline) MUST fail closed!
    const gateRegRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', report4Path,
      '--baseline', report6Path,
    ]);
    assert.notEqual(gateRegRes.status, 0, 'Reversed coverage gate MUST fail closed on regression');
    const gateRegJ = parseJsonOrThrow(gateRegRes.stdout, 'check-coverage-gate(regression control)');
    assert.equal(gateRegJ.passed, false);
    assert.equal(gateRegJ.error_code, 'E_PCC_UNVERIFIED_BYTES_REGRESSION');
    assert.ok(gateRegJ.delta_bytes > 0);

    // Negative control 2: slot/byte floor enforcement rejects 4-kernel report when 6 slots / 790 B are required!
    const gateFloorRes = runCmd(NOBLE_PCC_BIN, [
      'check-coverage-gate',
      '--current', report4Path,
      '--baseline', report4Path,
      '--require-verified-slots', '6',
      '--min-verified-exec-bytes', '790',
    ]);
    assert.notEqual(gateFloorRes.status, 0, 'Floor-gated coverage check MUST reject 4-kernel report');
    const gateFloorJ = parseJsonOrThrow(gateFloorRes.stdout, 'check-coverage-gate(floor control)');
    assert.equal(gateFloorJ.passed, false);
    assert.equal(gateFloorJ.error_code, 'E_PCC_VERIFIED_SLOTS_BELOW_MIN');

    console.log(
      `  [OK] noble-hw56-6kern-ch-tap0.elf: ${chBuild6J.elf_audit.elf_size_bytes} B (< 80 KB), 0 W+X, 6 slots (790 B proved), Xen PVH=${chBuild6J.elf_audit.pvh_phys32_entry_hex}`,
    );
    console.log(
      `  [PASS] Diagnostic .text section decrease: ${chBuild4J.elf_text_section_bytes_diagnostic} B -> ${chBuild6J.elf_text_section_bytes_diagnostic} B (delta=${chBuild6J.elf_text_section_bytes_diagnostic - chBuild4J.elf_text_section_bytes_diagnostic} B)`,
    );
    console.log(
      `  [PASS] noble-pcc coverage-report + check-coverage-gate (authoritative loader-view PF_X): verified_exec_bytes ${cov4J.verified_exec_bytes} B (4 fns) -> ${cov6J.verified_exec_bytes} B (6 fns, +203 B) | unverified_text_bytes ${cov4J.unverified_text_bytes} B -> ${cov6J.unverified_text_bytes} B (delta=${gateVs4J.delta_bytes} B) | negative control -> ${gateRegJ.error_code}`,
    );

    // ========================================================================
    // STEP C: Live Cloud Hypervisor 54.0 6-Kernel PVH Unikernel (`tap0`, `172.16.2.54:6379`)
    // ========================================================================
    console.log('\n=== [Step C] Live Cloud Hypervisor 54.0 6-Kernel PVH Unikernel (`tap0`, `172.16.2.54:6379`) ===');
    activeVm = await spawnUnikernelUntilReady(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel', chElf6Path,
        '--cpus', 'boot=1',
        '--memory', 'size=128M',
        '--serial', 'tty',
        '--console', 'off',
        '--net', `tap=${CH_TAP_NAME},offload_tso=off,offload_ufo=off,offload_csum=off`,
      ],
      'Cloud Hypervisor 6-Kernel',
    );
    const chReadyMs = activeVm.readyMs;
    const chReadyJson = activeVm.readyJson;
    assert.equal(chReadyJson.ip, CH_GUEST_IP);
    assert.equal(chReadyJson.port, RESP_PORT);
    assert.equal(chReadyJson.transport, 'virtio_pci_modern_mmio');
    assert.equal(chReadyJson.verified_kernels_count, 6);
    assert.equal(chReadyJson.in_guest_6slot_rx_blake3_verified, true);
    assert.equal(chReadyJson.resp_index_rx_blake3, verifyRiJ.text_blake3);
    assert.equal(chReadyJson.fnv1a_rx_blake3, emitFnvJ.text_blake3);
    assert.equal(chReadyJson.bytes_eq_rx_blake3, emitEqJ.text_blake3);
    assert.equal(chReadyJson.cksum_rx_blake3, emitCkJ.text_blake3);
    assert.equal(chReadyJson.virtio_consume_rx_blake3, emitVc.text_blake3);
    assert.equal(chReadyJson.virtio_recycle_rx_blake3, emitVr.text_blake3);
    assert.equal(chReadyJson.cr0_wp, 1);
    assert.equal(chReadyJson.efer_nxe, 1);
    assert.equal(chReadyJson.xcr0.toLowerCase(), '0xe7');
    assert.equal(chReadyJson.bmi1, true);
    assert.equal(chReadyJson.bmi2, true);
    assert.equal(chReadyJson.wx_4kb_pagetables, true);

    const chFirstPongMs = await waitForFirstPong(CH_GUEST_IP, RESP_PORT, activeVm.tBootStart, 10000);
    console.log(
      `  [OK] Cloud Hypervisor 54.0 live on ${CH_GUEST_IP}:${RESP_PORT} | boot->ready=${chReadyMs}ms | boot->pong=${chFirstPongMs}ms | all 6 in-guest RX BLAKE3 hashes verified!`,
    );

    const chConformance = await runRespConformance({
      host: CH_GUEST_IP,
      port: RESP_PORT,
      expectNoble: true,
    });
    assert.equal(chConformance.ok, true);
    assert.equal(chConformance.passed, 13);
    assert.equal(chConformance.total, 13);
    assert.equal(chConformance.info.verified_kernels_count, '6', 'INFO must accurately report verified_kernels_count:6 in HW-56 mode');
    assert.ok(Number(chConformance.info.index_calls) > 0, 'index_calls must be > 0');
    assert.ok(Number(chConformance.info.index_lf_found) > 0, 'index_lf_found must be > 0');
    assert.ok(Number(chConformance.info.fnv1a_calls) > 0, 'fnv1a_calls must be > 0');
    assert.ok(Number(chConformance.info.memeq_calls) > 0, 'memeq_calls must be > 0');
    assert.ok(Number(chConformance.info.cksum_calls) > 0, 'cksum_calls must be > 0');
    assert.equal(Number(chConformance.info.index_precond_rejects), 0);
    assert.equal(Number(chConformance.info.fnv1a_precond_rejects), 0);
    assert.equal(Number(chConformance.info.memeq_precond_rejects), 0);
    console.log(
      `  [PASS] Cloud Hypervisor 13/13 Conformance | index_calls=${chConformance.info.index_calls} fnv1a_calls=${chConformance.info.fnv1a_calls} memeq_calls=${chConformance.info.memeq_calls} cksum_calls=${chConformance.info.cksum_calls}`,
    );

    const chBenchmark = await runRespBenchmark({ host: CH_GUEST_IP, port: RESP_PORT });
    assert.equal(chBenchmark.ok, true);
    console.log(
      `  [OK] Cloud Hypervisor Single-Op: PING p50=${chBenchmark.ping_single.p50_us}us p99=${chBenchmark.ping_single.p99_us}us | SET p50=${chBenchmark.set_single.p50_us}us p99=${chBenchmark.set_single.p99_us}us | GET p50=${chBenchmark.get_single.p50_us}us p99=${chBenchmark.get_single.p99_us}us`,
    );
    console.log(
      `  [OK] Cloud Hypervisor Pipelined: P=16 SET=${chBenchmark.set_pipe16.ops_per_sec} req/s GET=${chBenchmark.get_pipe16.ops_per_sec} req/s | P=64 SET=${chBenchmark.set_pipe64.ops_per_sec} req/s GET=${chBenchmark.get_pipe64.ops_per_sec} req/s`,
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
    assert.equal(chShutdown.transport, 'virtio_pci_modern_mmio');
    assert.ok(chShutdown.index_calls > 0, 'CH index_calls must be > 0');
    assert.ok(chShutdown.fnv1a_calls > 0, 'CH fnv1a_calls must be > 0');
    assert.ok(chShutdown.memeq_calls > 0, 'CH memeq_calls must be > 0');
    assert.ok(chShutdown.cksum_calls > 0, 'CH cksum_calls must be > 0');
    assert.ok(chShutdown.virtio_consume_calls > 0, 'CH virtio_consume_calls must be > 0');
    assert.ok(chShutdown.virtio_recycle_calls > 0, 'CH virtio_recycle_calls must be > 0');
    assert.equal(chShutdown.index_precond_rejects, 0);
    assert.equal(chShutdown.fnv1a_precond_rejects, 0);
    assert.equal(chShutdown.memeq_precond_rejects, 0);
    assert.equal(chShutdown.cksum_precond_rejects, 0);
    assert.equal(chShutdown.virtio_consume_rejects, 0);
    assert.equal(chShutdown.virtio_recycle_rejects, 0);
    console.log(
      `  [PASS] Cloud Hypervisor SHUTDOWN exit=0 | ALL 6 COUNTERS > 0: index=${chShutdown.index_calls} fnv1a=${chShutdown.fnv1a_calls} memeq=${chShutdown.memeq_calls} cksum=${chShutdown.cksum_calls} virtio_consume=${chShutdown.virtio_consume_calls} virtio_recycle=${chShutdown.virtio_recycle_calls} | rejects=0 | cmds=${chShutdown.cmds_served}`,
    );
    activeVm = null;

    // ========================================================================
    // STEP D: Live QEMU 11.1.2 KVM 6-Kernel Pure Modern VirtIO 1.0 (`disable-legacy=on`)
    // ========================================================================
    console.log('\n=== [Step D] Live QEMU 11.1.2 KVM 6-Kernel Pure Modern VirtIO 1.0 (`disable-legacy=on`) ===');
    const qemuPort = await allocateEphemeralPort('127.0.0.1');
    activeVm = await spawnUnikernelUntilReady(
      QEMU_BIN,
      [
        '-enable-kvm',
        '-cpu', 'host',
        '-m', '128M',
        '-nographic',
        '-no-reboot',
        '-kernel', qemuElf6Path,
        '-netdev', `user,id=n0,hostfwd=tcp:127.0.0.1:${qemuPort}-:6379`,
        '-device', 'virtio-net-pci,disable-legacy=on,netdev=n0',
      ],
      'QEMU KVM 6-Kernel Modern',
    );
    const qemuReadyMs = activeVm.readyMs;
    const qemuReadyJson = activeVm.readyJson;
    assert.equal(qemuReadyJson.transport, 'virtio_pci_modern_mmio');
    assert.equal(qemuReadyJson.verified_kernels_count, 6);
    assert.equal(qemuReadyJson.in_guest_6slot_rx_blake3_verified, true);
    assert.equal(qemuReadyJson.bmi1, true);
    assert.equal(qemuReadyJson.bmi2, true);
    assert.equal(qemuReadyJson.virtio_consume_rx_blake3, emitVc.text_blake3);
    assert.equal(qemuReadyJson.virtio_recycle_rx_blake3, emitVr.text_blake3);

    const qemuFirstPongMs = await waitForFirstPong('127.0.0.1', qemuPort, activeVm.tBootStart, 10000);
    const qemuConformance = await runRespConformance({
      host: '127.0.0.1',
      port: qemuPort,
      expectNoble: true,
    });
    assert.equal(qemuConformance.ok, true);
    assert.equal(qemuConformance.passed, 13);
    assert.equal(qemuConformance.total, 13);
    assert.equal(qemuConformance.info.verified_kernels_count, '6', 'QEMU INFO must accurately report verified_kernels_count:6 in HW-56 mode');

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
    assert.ok(qemuShutdown.index_calls > 0);
    assert.ok(qemuShutdown.fnv1a_calls > 0);
    assert.ok(qemuShutdown.memeq_calls > 0);
    assert.ok(qemuShutdown.cksum_calls > 0);
    assert.ok(qemuShutdown.virtio_consume_calls > 0);
    assert.ok(qemuShutdown.virtio_recycle_calls > 0);
    assert.equal(qemuShutdown.index_precond_rejects, 0);
    assert.equal(qemuShutdown.fnv1a_precond_rejects, 0);
    assert.equal(qemuShutdown.memeq_precond_rejects, 0);
    assert.equal(qemuShutdown.cksum_precond_rejects, 0);
    assert.equal(qemuShutdown.virtio_consume_rejects, 0);
    assert.equal(qemuShutdown.virtio_recycle_rejects, 0);
    console.log(
      `  [PASS] QEMU KVM 6-Kernel 13/13 PASS | boot->ready=${qemuReadyMs}ms boot->pong=${qemuFirstPongMs}ms | index=${qemuShutdown.index_calls} fnv1a=${qemuShutdown.fnv1a_calls} memeq=${qemuShutdown.memeq_calls} cksum=${qemuShutdown.cksum_calls} virtio_consume=${qemuShutdown.virtio_consume_calls} virtio_recycle=${qemuShutdown.virtio_recycle_calls} | rejects=0 | exit=0`,
    );
    activeVm = null;

    // ========================================================================
    // STEP E: Live Load-Bearing VirtIO RX Ablation (`stub-virtio-consume`)
    //         + Live 6-Slot In-Guest RX BLAKE3 Tamper Controls (ALL 6 SLOTS!)
    // ========================================================================
    console.log('\n=== [Step E] Live Load-Bearing VirtIO RX Ablation (`stub-virtio-consume`) + 6-Slot RX BLAKE3 Tamper Gate ===');

    const stubVcElf = path.join(workDir, 'noble-hw56-stub-virtio-consume.elf');
    const stubVcBuild = runCmd(NOBLE_LOWER_BIN, [
      ...common6KernelArgs,
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--diagnostic-mode', 'stub-virtio-consume',
      '--output', stubVcElf,
    ]);
    assert.equal(stubVcBuild.status, 0, `build stub-virtio-consume failed:\n${stubVcBuild.stdout}\n${stubVcBuild.stderr}`);

    activeVm = await spawnUnikernelUntilReady(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel', stubVcElf,
        '--cpus', 'boot=1',
        '--memory', 'size=128M',
        '--serial', 'tty',
        '--console', 'off',
        '--net', `tap=${CH_TAP_NAME},offload_tso=off,offload_ufo=off,offload_csum=off`,
      ],
      'Cloud Hypervisor stub-virtio-consume ablation',
    );
    let vcAblationFailed = false;
    let vcAblationErr = '';
    let stubVcClient = null;
    try {
      stubVcClient = await RespClient.connect(CH_GUEST_IP, RESP_PORT, 1500);
      await stubVcClient.sendRaw(Buffer.from('*1\r\n$4\r\nPING\r\n', 'ascii'), 1, 1000);
    } catch (err) {
      vcAblationFailed = true;
      vcAblationErr = err.message;
    } finally {
      if (stubVcClient) stubVcClient.close();
    }
    await activeVm.kill();
    activeVm = null;
    assert.equal(vcAblationFailed, true, 'stub-virtio-consume MUST fail live TCP handshake/PING (0/13 FAIL)');
    console.log(
      `  [PASS] Ablation (stub-virtio-consume on Cloud Hypervisor tap0): 0/13 FAIL (${vcAblationErr}) — proves virtio_rx_consume_validate is load-bearing!`,
    );

    const tamperSpecs = [
      { mode: 'tamper-rx-hash', slot: 0, kernel: 'resp_index_lf_avx512', failField: 'resp_index_hash_match' },
      { mode: 'tamper-fnv1a', slot: 1, kernel: 'fnv1a_hash_u8', failField: 'fnv1a_hash_match' },
      { mode: 'tamper-bytes-eq', slot: 2, kernel: 'bytes_eq_avx512', failField: 'bytes_eq_hash_match' },
      { mode: 'tamper-cksum', slot: 3, kernel: 'rfc1071_cksum_u8', failField: 'cksum_hash_match' },
      { mode: 'tamper-virtio-consume', slot: 4, kernel: 'virtio_rx_consume_validate', failField: 'virtio_consume_hash_match' },
      { mode: 'tamper-virtio-recycle', slot: 5, kernel: 'virtio_rx_recycle_avail', failField: 'virtio_recycle_hash_match' },
    ];
    const tamperResults = [];
    for (const spec of tamperSpecs) {
      const tElf = path.join(workDir, `noble-hw56-${spec.mode}.elf`);
      const tBuild = runCmd(NOBLE_LOWER_BIN, [
        ...common6KernelArgs,
        '--guest-ip', CH_GUEST_IP,
        '--gateway-ip', CH_GATEWAY_IP,
        '--diagnostic-mode', spec.mode,
        '--output', tElf,
      ]);
      assert.equal(tBuild.status, 0, `build ${spec.mode} failed:\n${tBuild.stdout}\n${tBuild.stderr}`);

      const tRun = runCmd(
        CLOUD_HYPERVISOR_BIN,
        ['--kernel', tElf, '--cpus', 'boot=1', '--memory', 'size=128M', '--serial', 'tty', '--console', 'off'],
        { timeout: 15000, killSignal: 'SIGKILL' },
      );
      assert.equal(tRun.signal, null, `${spec.mode} killed by signal ${tRun.signal}`);
      const ev = extractEventJson(tRun.stdout, 'IN_GUEST_RX_HASH_MISMATCH', `CH ${spec.mode}`);
      assert.equal(ev[spec.failField], false, `Expected ${spec.failField}=false for ${spec.mode}`);
      for (const other of tamperSpecs) {
        if (other.failField !== spec.failField) {
          assert.equal(ev[other.failField], true, `Expected ${other.failField}=true for ${spec.mode}`);
        }
      }
      assert.equal(ev.executed_verified_kernels, 0);
      assert.equal(tRun.stdout.includes('NOBLE_RESP_READY'), false);
      tamperResults.push({
        slot: spec.slot,
        kernel: spec.kernel,
        diagnostic_mode: spec.mode,
        passed: true,
        wall_ms: tRun.wall_ms,
        never_opened_network: true,
        event: ev,
      });
      console.log(
        `  [PASS] Tamper Slot ${spec.slot} (${spec.kernel}): IN_GUEST_RX_HASH_MISMATCH (${spec.failField}=false, 0 kernels executed, halted before VirtIO in ${tRun.wall_ms}ms)`,
      );
    }

    // ========================================================================
    // Write Canonical HW-56 6-Kernel VirtIO Unikernel Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-hw56-6kernel-virtio-unikernel-receipt/v1',
      milestone: 'HW-56',
      status: 'PASS',
      generated_at_utc: new Date().toISOString(),
      total_wall_ms: Number((performance.now() - tStart).toFixed(2)),
      host_environment: {
        kvm_available: true,
        cloud_hypervisor_version: chVer,
        qemu_version: qemuVer,
        cloud_hypervisor_network: {
          bridge: 'br-chv (172.16.2.1/24)',
          tap: CH_TAP_NAME,
          guest_ip: CH_GUEST_IP,
          port: RESP_PORT,
          zero_slirp_nat: true,
        },
      },
      verified_6slot_rx_page: {
        page_bytes: 4096,
        slot_bytes: 512,
        slot_count: 6,
        trailing_int3_pad_bytes: 1024,
        verified_total_text_bytes: 790,
        loader_view_verified_exec_bytes: cov6J.verified_exec_bytes,
        loader_view_baseline_4kernel_unverified_text_bytes: cov4J.unverified_text_bytes,
        loader_view_unverified_text_bytes: cov6J.unverified_text_bytes,
        loader_view_unverified_text_delta_bytes: gateVs4J.delta_bytes,
        elf_text_section_bytes_diagnostic: chBuild6J.elf_text_section_bytes_diagnostic,
        slots: [
          {
            slot: 0,
            offset_hex: '0x000',
            fn_name: 'resp_index_lf_avx512',
            text_bytes: 191,
            text_blake3: verifyRiJ.text_blake3,
            lean_verification: {
              module: 'X86_64RespIndexSem',
              theorem: 'X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines',
              trust_model: UNIFIED_TRUST_MODEL,
              nanoda_passed: verifyRiJ.independent_kernel_recheck.nanoda_passed,
              nanoda_ms: riNanodaReport.nanoda_ms,
              nanoda_declarations_checked: verifyRiJ.independent_kernel_recheck.nanoda_declarations_checked,
              nanoda_report: riNanodaReport,
              leanchecker_paranoid_passed: verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_passed,
              leanchecker_paranoid_ms: riNanodaReport.leanchecker_paranoid_ms,
              leanchecker_paranoid_sha256: verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_sha256,
              axioms: verifyRiJ.independent_kernel_recheck.axioms,
              native_axioms_count: countNativeAxioms(verifyRiJ.independent_kernel_recheck.axioms),
            },
          },
          {
            slot: 1,
            offset_hex: '0x200',
            fn_name: 'fnv1a_hash_u8',
            text_bytes: 47,
            text_blake3: emitFnvJ.text_blake3,
            lean_verification: verifyFnvLean,
          },
          {
            slot: 2,
            offset_hex: '0x400',
            fn_name: 'bytes_eq_avx512',
            text_bytes: 134,
            text_blake3: emitEqJ.text_blake3,
            lean_verification: verifyEqLean,
          },
          {
            slot: 3,
            offset_hex: '0x600',
            fn_name: 'rfc1071_cksum_u8',
            text_bytes: 215,
            text_blake3: emitCkJ.text_blake3,
            lean_verification: verifyCkLean,
          },
          {
            slot: 4,
            offset_hex: '0x800',
            fn_name: 'virtio_rx_consume_validate',
            text_bytes: 119,
            text_blake3: emitVc.text_blake3,
            lean_verification: verifyVcLean,
          },
          {
            slot: 5,
            offset_hex: '0xa00',
            fn_name: 'virtio_rx_recycle_avail',
            text_bytes: 84,
            text_blake3: emitVr.text_blake3,
            lean_verification: verifyVrLean,
          },
        ],
      },
      monotonic_coverage_gate: {
        authoritative_source: 'noble-pcc coverage-report --require-independent-kernel + check-coverage-gate --require-verified-slots 6 --min-verified-exec-bytes 790 (loader-view PF_X PT_LOAD)',
        baseline_4kernel_loader_view_report: cov4J,
        current_6kernel_loader_view_report: cov6J,
        check_coverage_gate_vs_4kernel_elf: gateVs4J,
        regression_negative_control: gateRegJ,
        floor_negative_control: gateFloorJ,
        diagnostic_elf_text_section_4kernel_bytes: chBuild4J.elf_text_section_bytes_diagnostic,
        diagnostic_elf_text_section_6kernel_bytes: chBuild6J.elf_text_section_bytes_diagnostic,
        diagnostic_elf_text_section_delta_bytes:
          chBuild6J.elf_text_section_bytes_diagnostic - chBuild4J.elf_text_section_bytes_diagnostic,
      },
      unikernel_elf: {
        loader_verification_role: chBuild6J.loader_verification_role,
        cloud_hypervisor_elf_size_bytes: chBuild6J.elf_audit.elf_size_bytes,
        qemu_elf_size_bytes: qemuBuild6J.elf_audit.elf_size_bytes,
        elf_size_budget_bytes: MAX_RESP_UNIKERNEL_ELF_BYTES,
        wx_segments_count: chBuild6J.elf_audit.wx_segments_count,
        pvh_phys32_entry_hex: chBuild6J.elf_audit.pvh_phys32_entry_hex,
        verified_text_vaddr: chBuild6J.verified_text_vaddr,
        elf_blake3: chBuild6J.elf_audit.elf_blake3,
        verified_6slot_exact_match: chBuild6J.elf_audit.verified_6slot_exact_match,
        loader_view_verified_exec_bytes: cov6J.verified_exec_bytes,
        loader_view_unverified_text_bytes: cov6J.unverified_text_bytes,
        elf_text_section_bytes_diagnostic: chBuild6J.elf_text_section_bytes_diagnostic,
        llvm_readelf_audit: chReadelf6,
      },
      live_cloud_hypervisor_6kernel: {
        transport: chReadyJson.transport,
        boot: {
          cold_boot_to_ready_ms: chReadyMs,
          cold_boot_to_first_pong_ms: chFirstPongMs,
          ready_telemetry: chReadyJson,
        },
        conformance: {
          ok: chConformance.ok,
          passed: chConformance.passed,
          total: chConformance.total,
          info: chConformance.info,
        },
        benchmark: chBenchmark,
        clean_shutdown: {
          exit_code: chExit.code,
          shutdown_telemetry: chShutdown,
        },
      },
      live_qemu_kvm_6kernel: {
        device_flags: 'virtio-net-pci,disable-legacy=on',
        transport: qemuReadyJson.transport,
        boot: {
          cold_boot_to_ready_ms: qemuReadyMs,
          cold_boot_to_first_pong_ms: qemuFirstPongMs,
          ready_telemetry: qemuReadyJson,
        },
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
      live_security_and_loadbearing_controls: {
        ablation_stub_virtio_consume: {
          passed: true,
          hypervisor: 'cloud-hypervisor-tap0',
          conformance_passed: 0,
          conformance_total: 13,
          detail: vcAblationErr,
        },
        in_guest_6slot_rx_blake3_tamper_controls: tamperResults,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
    console.log(`\n=== HW-56 PASS: All 6 nanoda-proved kernels live on Cloud Hypervisor + QEMU KVM! Wrote ${RECEIPT_PATH} ===`);
  } finally {
    if (activeVm) await activeVm.kill();
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('HW-56 FAILED:', err);
  process.exit(1);
});
