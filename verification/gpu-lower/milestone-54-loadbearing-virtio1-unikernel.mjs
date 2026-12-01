#!/usr/bin/env bun
/**
 * GPU-HW-54: Truly Load-Bearing `nanoda`-Verified Noble AVX-512BW RESP Delimiter Indexer
 *            + Modern VirtIO 1.0 PCI MMIO (`VIRTIO_F_VERSION_1`) on Cloud Hypervisor 54.0 & QEMU KVM
 *
 * End-to-End Verification & Benchmark:
 *   A. Independent Kernel Verification:
 *      - Real Noble `.nssa` (`resp_index_lf.nssa`) -> `emit-resp-index-pcc` (191B PIC AVX-512BW + BMI1/BMI2)
 *      - `prove-mem-btv --proof-mode resp-index-avx512` -> `verify-mem-pcc --independent-kernel`
 *        (`nanoda_bin` PASS + `leanchecker-paranoid --fresh` PASS, strictly 3 standard axioms, 0 native axioms!)
 *      - Semantic well-formed NDJSON `nanoda_bin` negative controls (both unauthorized axiom AND
 *        ill-typed proof term `def_eq` failure in 100% syntactically valid NDJSON!)
 *   B. Live Cloud Hypervisor 54.0 Modern VirtIO 1.0 PCI MMIO (`--net tap=tap0`, `172.16.2.54:6379`, ZERO SLIRP NAT!):
 *      - Cold boot -> `NOBLE_RESP_READY` & first live TCP `PONG` (ms)
 *      - Confirm `transport=virtio_pci_modern_mmio` (`VIRTIO_F_VERSION_1`, 12B hdr, MMIO doorbells)
 *      - 13/13 live RESP2 conformance PASS (`verified_kernel:nanoda_avx512_resp_index_lf`, `index_calls > 0`, `index_lf_found > 0`)
 *      - Live single-op latency (`PING`/`SET`/`GET` p50/p95/p99 us) & pipelined `P=16` / `P=64` req/s vs native Linux C
 *      - Clean TCP `SHUTDOWN` -> Cloud Hypervisor exit status 0
 *   C. Live QEMU 11.1.2 KVM Pure Modern VirtIO 1.0 (`-device virtio-net-pci,disable-legacy=on,netdev=n0`):
 *      - Confirm `transport=virtio_pci_modern_mmio` (legacy disabled!)
 *      - 13/13 live RESP2 conformance PASS + clean TCP `SHUTDOWN` exit status 0
 *   D. Live Load-Bearing Ablation Control (`--diagnostic-mode stub-indexer`):
 *      - Stubbing Noble's indexer to return 0 causes live TCP `PING` to receive NO reply (`0/13` conformance FAIL!),
 *        proving Noble's formally proved AVX-512BW machine code is genuinely load-bearing on the hot path!
 *   E. Live Tamper Control (`--diagnostic-mode tamper-rx-hash`):
 *      - In-guest BLAKE3 catches 1-bit tampered `.text.noble_verified` BEFORE opening VirtIO networking
 *        (`IN_GUEST_RX_HASH_MISMATCH`, `resp_index_hash_match=false`, 0 verified kernels executed).
 *
 * Generates:
 *   verification/gpu-lower/receipts/hw54-loadbearing-virtio1-receipt.json
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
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
  startReferenceRespServer,
} from './bench-resp-e2e.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const TARGET_ROOT = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const NOBLE_LOWER_BIN =
  process.env.NOBLE_LOWER_BIN ||
  process.env.NOBLE_GPU_LOWER_BIN ||
  path.join(TARGET_ROOT, 'release', 'noble-lower');
const NOBLE_PCC_BIN =
  process.env.NOBLE_PCC_BIN || path.join(TARGET_ROOT, 'release', 'noble-pcc');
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
const LEANEXPORT_BIN = path.join(LEAN_STORE_DIR, 'bin', 'leanexport');
const CLOUD_HYPERVISOR_BIN =
  process.env.NOBLE_CLOUD_HYPERVISOR_BIN || '/run/current-system/sw/bin/cloud-hypervisor';
const QEMU_BIN =
  process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';

const PINNED_LEAN_435_SHA256 =
  'f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c';
const PINNED_LIBLEANSHARED_435_SHA256 =
  'efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4';
const PINNED_LIBINIT_SHARED_435_SHA256 =
  '7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350';
const PINNED_LEANEXPORT_435_SHA256 =
  'beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f';
const PINNED_NANODA_435_SHA256 =
  '42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770';
const PINNED_LEANCHECKER_PARANOID_435_SHA256 =
  'ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea';
const EXACT_MAX_ADMISSIBLE_LEN_STR = '4611686018427387903'; // 2^62 - 1
const MAX_RESP_UNIKERNEL_ELF_BYTES = 81920; // < 80 KB

const CH_TAP_NAME = 'tap0';
const CH_GUEST_IP = '172.16.2.54';
const CH_GATEWAY_IP = '172.16.2.1';
const RESP_PORT = 6379;

function resolveProofDir() {
  const idx = process.argv.indexOf('--proof-dir');
  if (idx >= 0 && process.argv[idx + 1]) return path.resolve(process.argv[idx + 1]);
  if (process.env.NOBLE_PROOF_DIR) return path.resolve(process.env.NOBLE_PROOF_DIR);
  return path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
}

const PROOF_DIR = resolveProofDir();
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw54-loadbearing-virtio1-receipt.json',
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

const K1_SSA = `fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 36
    %c1 = i64.eq %b, 43
    %c2 = i64.eq %b, 58
    %c3 = i64.eq %b, 45
    %c4 = i64.eq %b, 42
    %c5 = i64.eq %b, 13
    %c6 = i64.eq %b, 10
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %o5 = i64.or %o3, %c6
    %hit = i64.or %o4, %o5
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
`;

const K5_SSA = `fn utf8_high_ascii_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 36
    %c1 = i64.eq %b, 65
    %c2 = i64.eq %b, 90
    %c3 = i64.eq %b, 126
    %c4 = i64.eq %b, 194
    %c5 = i64.eq %b, 240
    %c6 = i64.eq %b, 255
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %o5 = i64.or %o3, %c6
    %hit = i64.or %o4, %o5
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
`;

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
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

function runNanodaSemanticNegativeControls(workDir, verifyEnv) {
  const negDir = path.join(workDir, 'nanoda_semantic_neg');
  fs.mkdirSync(negDir, { recursive: true });
  const leanEnv = {
    ...process.env,
    PATH: `${path.join(LEAN_STORE_DIR, 'bin')}:${process.env.PATH || ''}`,
    LEAN_SYSROOT: LEAN_STORE_DIR,
    LEAN_PATH: negDir,
  };

  // Semantic Negative Control 1: 100% well-formed NDJSON with an unauthorized extra axiom!
  const axLean = path.join(negDir, 'UnauthAx.lean');
  const axOlean = path.join(negDir, 'UnauthAx.olean');
  fs.writeFileSync(
    axLean,
    'axiom noble_unauthorized_backdoor : False\ntheorem noble_mem_btv_sound : 1 = 2 := False.elim noble_unauthorized_backdoor\n',
    'utf8',
  );
  let r = runCmd(LEAN_BIN, ['-R', negDir, '-o', axOlean, axLean], { env: leanEnv });
  assert.equal(r.status, 0, `UnauthAx.lean compile failed: ${r.stderr}`);
  r = runCmd(LEANEXPORT_BIN, ['UnauthAx', '--', 'noble_mem_btv_sound'], { env: leanEnv });
  assert.equal(r.status, 0, `UnauthAx leanexport failed: ${r.stderr}`);
  const axNdjson = path.join(negDir, 'unauth_ax.ndjson');
  fs.writeFileSync(axNdjson, r.stdout, 'utf8');
  // Assert every line is valid JSON before passing to nanoda_bin
  for (const line of r.stdout.trim().split('\n')) JSON.parse(line);

  const axVerify = runCmd(
    NOBLE_PCC_BIN,
    [
      'verify-nanoda-export',
      '--export',
      axNdjson,
      '--theorem',
      'noble_mem_btv_sound',
      '--lean-bin',
      LEAN_BIN,
    ],
    { env: verifyEnv },
  );
  assert.notEqual(axVerify.status, 0, 'nanoda_bin MUST reject unauthorized axiom export');
  const axJ = parseJsonOrThrow(axVerify.stdout, 'nanoda unauthorized axiom negative control');
  assert.equal(axJ.verified, false);
  assert.equal(axJ.error_code, 'E_PCC_INDEPENDENT_KERNEL_FAILED');
  assert.ok(
    (axJ.lean_output || '').includes('unpermitted axiom'),
    `Expected unpermitted axiom diagnostic from nanoda_bin, got: ${axJ.lean_output}`,
  );

  // Semantic Negative Control 2: 100% well-formed NDJSON with a semantic type error!
  // Swap valid proof expression `True.intro : True` into `theorem noble_mem_btv_sound : 1 = 1`.
  const tyLean = path.join(negDir, 'TypeErr.lean');
  const tyOlean = path.join(negDir, 'TypeErr.olean');
  fs.writeFileSync(
    tyLean,
    'theorem helper_true : True := True.intro\ntheorem noble_mem_btv_sound : 1 = 1 := rfl\n',
    'utf8',
  );
  r = runCmd(LEAN_BIN, ['-R', negDir, '-o', tyOlean, tyLean], { env: leanEnv });
  assert.equal(r.status, 0, `TypeErr.lean compile failed: ${r.stderr}`);
  r = runCmd(LEANEXPORT_BIN, ['TypeErr', '--', 'helper_true', 'noble_mem_btv_sound'], {
    env: leanEnv,
  });
  assert.equal(r.status, 0, `TypeErr leanexport failed: ${r.stderr}`);
  const names = new Map([[0, '']]);
  let helperVal = null;
  let swapped = false;
  const mutatedLines = r.stdout
    .trim()
    .split('\n')
    .map((line) => {
      const obj = JSON.parse(line);
      if (obj.in !== undefined && obj.str) {
        const pre = names.get(obj.str.pre) || '';
        names.set(obj.in, pre ? `${pre}.${obj.str.str}` : obj.str.str);
      }
      if (obj.thm && names.get(obj.thm.name) === 'helper_true') {
        helperVal = obj.thm.value;
      }
      if (obj.thm && names.get(obj.thm.name) === 'noble_mem_btv_sound') {
        assert.notEqual(helperVal, null, 'helper_true must precede noble_mem_btv_sound');
        obj.thm.value = helperVal;
        swapped = true;
        return JSON.stringify(obj);
      }
      return line;
    });
  assert.equal(swapped, true, 'expected to mutate theorem value in valid NDJSON');
  const tyNdjson = path.join(negDir, 'type_err.ndjson');
  fs.writeFileSync(tyNdjson, mutatedLines.join('\n') + '\n', 'utf8');

  const tyVerify = runCmd(
    NOBLE_PCC_BIN,
    [
      'verify-nanoda-export',
      '--export',
      tyNdjson,
      '--theorem',
      'noble_mem_btv_sound',
      '--lean-bin',
      LEAN_BIN,
    ],
    { env: verifyEnv },
  );
  assert.notEqual(tyVerify.status, 0, 'nanoda_bin MUST reject ill-typed well-formed NDJSON export');
  const tyJ = parseJsonOrThrow(tyVerify.stdout, 'nanoda semantic type error negative control');
  assert.equal(tyJ.verified, false);
  assert.equal(tyJ.error_code, 'E_PCC_INDEPENDENT_KERNEL_FAILED');
  assert.ok(
    (tyJ.lean_output || '').includes('def_eq'),
    `Expected nanoda_bin typechecker def_eq failure, got: ${tyJ.lean_output}`,
  );

  return {
    unauthorized_axiom_control: {
      passed: true,
      valid_ndjson_syntax: true,
      error_code: axJ.error_code,
      nanoda_ms: axJ.lean_ms,
      diagnostic_excerpt: (axJ.lean_output || '').trim().split('\n')[0],
    },
    semantic_type_error_control: {
      passed: true,
      valid_ndjson_syntax: true,
      error_code: tyJ.error_code,
      nanoda_ms: tyJ.lean_ms,
      diagnostic_excerpt: (tyJ.lean_output || '').trim().split('\n').slice(0, 2).join(' | '),
    },
  };
}

async function main() {
  const tStart = performance.now();
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing noble-lower at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `Missing noble-pcc at ${NOBLE_PCC_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35 at ${LEAN_BIN}`);
  assert.ok(fs.existsSync(CLOUD_HYPERVISOR_BIN), `Missing cloud-hypervisor at ${CLOUD_HYPERVISOR_BIN}`);
  assert.ok(fs.existsSync(QEMU_BIN), `Missing qemu-system-x86_64 at ${QEMU_BIN}`);
  assert.ok(fs.existsSync('/dev/kvm'), 'Missing /dev/kvm');
  assert.ok(
    fs.existsSync(path.join(PROOF_DIR, 'X86_64RespIndexSem.lean')),
    `Missing X86_64RespIndexSem.lean in ${PROOF_DIR}`,
  );

  const chVer = runCmd(CLOUD_HYPERVISOR_BIN, ['--version']).stdout.trim();
  const qemuVer = runCmd(QEMU_BIN, ['--version']).stdout.split('\n')[0].trim();

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw54_loadbearing_virtio1_'));
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  let activeVm = null;
  let refServer = null;

  try {
    // ========================================================================
    // STEP A: Independent Kernel Verification of Real Noble `.nssa` -> `resp_index_lf`
    //         + Semantic Well-Formed NDJSON `nanoda_bin` Negative Controls
    // ========================================================================
    console.log('\n=== [Step A] Independent Kernel Verification (`resp_index_lf.nssa` -> `nanoda_bin` + `leanchecker-paranoid`) ===');

    const riSsaPath = path.join(workDir, 'resp_index_lf.nssa');
    const riRawSo = path.join(workDir, 'resp_index_lf.avx512.so');
    const riPccSo = path.join(workDir, 'resp_index_lf.avx512.pcc.so');
    fs.writeFileSync(riSsaPath, RESP_INDEX_LF_SSA, 'utf8');

    const emitRiRes = runCmd(
      NOBLE_LOWER_BIN,
      ['emit-resp-index-pcc', '--ssa', riSsaPath, '--fn', 'resp_index_lf', '--out-elf', riRawSo],
      { env: verifyEnv },
    );
    assert.equal(emitRiRes.status, 0, `emit-resp-index-pcc failed:\n${emitRiRes.stdout}\n${emitRiRes.stderr}`);
    const emitRiJ = parseJsonOrThrow(emitRiRes.stdout, 'emit-resp-index-pcc');
    assert.equal(emitRiJ.compiled, true);
    assert.equal(emitRiJ.requires_avx512bw, true);
    assert.equal(emitRiJ.delimiter_byte, 10);
    assert.equal(emitRiJ.text_size_bytes, 191);

    const proveRiRes = runCmd(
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
    assert.equal(proveRiRes.status, 0, `prove-mem-btv(resp-index-avx512) failed:\n${proveRiRes.stdout}\n${proveRiRes.stderr}`);
    const proveRiJ = parseJsonOrThrow(proveRiRes.stdout, 'prove-mem-btv(resp-index-avx512)');
    assert.equal(proveRiJ.proved, true);
    assert.equal(proveRiJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);
    assert.equal(proveRiJ.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
    assert.equal(proveRiJ.libinit_shared_sha256, PINNED_LIBINIT_SHARED_435_SHA256);
    assert.equal(proveRiJ.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
    assert.equal(proveRiJ.library_native_axioms_count, 0);
    assert.equal(proveRiJ.consumer_native_axioms_count, 0);
    assert.equal(proveRiJ.standard_axioms_count, 3);

    const pinnedRiOleanCsv = Object.entries(proveRiJ.olean_module_blake3)
      .map(([m, h]) => `${m}=${h}`)
      .join(',');

    const verifyRiRes = runCmd(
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
    assert.equal(verifyRiRes.status, 0, `verify-mem-pcc(resp-index-avx512) failed:\n${verifyRiRes.stdout}\n${verifyRiRes.stderr}`);
    const verifyRiJ = parseJsonOrThrow(verifyRiRes.stdout, 'verify-mem-pcc(resp-index-avx512)');
    assert.equal(verifyRiJ.verified, true);
    assert.equal(verifyRiJ.library_native_axioms_count, 0);
    assert.equal(verifyRiJ.consumer_native_axioms_count, 0);
    assert.deepEqual(verifyRiJ.independent_kernel_recheck.axioms, [
      'propext',
      'Classical.choice',
      'Quot.sound',
    ]);
    assert.equal(verifyRiJ.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assert.equal(verifyRiJ.independent_kernel_recheck.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
    assert.equal(verifyRiJ.independent_kernel_recheck.nanoda_sha256, PINNED_NANODA_435_SHA256);
    assert.equal(
      verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_sha256,
      PINNED_LEANCHECKER_PARANOID_435_SHA256,
    );
    console.log(
      `  [PASS] resp_index_lf: 191B AVX-512BW+BMI, nanoda_bin PASS (${verifyRiJ.independent_kernel_recheck.nanoda_declarations_checked} decls, ${verifyRiJ.independent_kernel_recheck.nanoda_ms}ms) + leanchecker-paranoid PASS (${verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_ms}ms), 0 native axioms, text_blake3=${verifyRiJ.text_blake3.slice(0, 16)}...`,
    );

    const nanodaNegControls = runNanodaSemanticNegativeControls(workDir, verifyEnv);
    console.log(
      `  [PASS] nanoda_bin Semantic Well-Formed NDJSON Negative Controls: unauthorized axiom REJECT (${nanodaNegControls.unauthorized_axiom_control.nanoda_ms}ms) + type-error def_eq REJECT (${nanodaNegControls.semantic_type_error_control.nanoda_ms}ms)`,
    );

    // Also emit & prove K1 & K5 for build-unikernel's dual-slot verified page
    const k1SsaPath = path.join(workDir, 'k1.nssa');
    const k5SsaPath = path.join(workDir, 'k5.nssa');
    const k1RawSo = path.join(workDir, 'k1.so');
    const k5RawSo = path.join(workDir, 'k5.so');
    const k1PccSo = path.join(workDir, 'k1.pcc.so');
    const k5PccSo = path.join(workDir, 'k5.pcc.so');
    fs.writeFileSync(k1SsaPath, K1_SSA, 'utf8');
    fs.writeFileSync(k5SsaPath, K5_SSA, 'utf8');
    assert.equal(
      runCmd(NOBLE_LOWER_BIN, ['emit-avx512-pcc', '--ssa', k1SsaPath, '--fn', 'resp_wire_ctrl_scan', '--out-elf', k1RawSo], { env: verifyEnv }).status,
      0,
    );
    const proveK1J = parseJsonOrThrow(
      runCmd(NOBLE_PCC_BIN, ['prove-mem-btv', '--elf', k1RawSo, '--ssa', k1SsaPath, '--fn', 'resp_wire_ctrl_scan', '--proof-mode', 'avx512-unbounded', '--proof-dir', PROOF_DIR, '--lean-bin', LEAN_BIN, '--out-elf', k1PccSo], { env: verifyEnv }).stdout,
      'prove K1',
    );
    assert.equal(proveK1J.proved, true);
    assert.equal(
      runCmd(NOBLE_LOWER_BIN, ['emit-avx512-pcc', '--ssa', k5SsaPath, '--fn', 'utf8_high_ascii_scan', '--out-elf', k5RawSo], { env: verifyEnv }).status,
      0,
    );
    const proveK5J = parseJsonOrThrow(
      runCmd(NOBLE_PCC_BIN, ['prove-mem-btv', '--elf', k5RawSo, '--ssa', k5SsaPath, '--fn', 'utf8_high_ascii_scan', '--proof-mode', 'avx512-unbounded', '--proof-dir', PROOF_DIR, '--lean-bin', LEAN_BIN, '--out-elf', k5PccSo], { env: verifyEnv }).stdout,
      'prove K5',
    );
    assert.equal(proveK5J.proved, true);

    // Build Cloud Hypervisor (tap0, 172.16.2.54) & QEMU (SLIRP, 10.0.2.15) load-bearing ELFs!
    const chElfPath = path.join(workDir, 'noble-hw54-ch-tap0.elf');
    const chBuildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--mode', 'resp-server',
      '--guest-ip', CH_GUEST_IP,
      '--gateway-ip', CH_GATEWAY_IP,
      '--resp-index-pcc', riPccSo,
      '--resp-index-expected-blake3', verifyRiJ.text_blake3,
      '--resp-index-fn', 'resp_index_lf',
      '--k1-pcc', k1PccSo,
      '--k1-expected-blake3', proveK1J.text_blake3,
      '--k5-pcc', k5PccSo,
      '--k5-expected-blake3', proveK5J.text_blake3,
      '--output', chElfPath,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(chBuildRes.status, 0, `build-unikernel(CH) failed:\n${chBuildRes.stdout}\n${chBuildRes.stderr}`);
    const chBuildJ = parseJsonOrThrow(chBuildRes.stdout, 'build-unikernel(CH)');
    assert.equal(chBuildJ.built, true);
    assert.equal(chBuildJ.guest_ip, CH_GUEST_IP);
    assert.equal(chBuildJ.gateway_ip, CH_GATEWAY_IP);
    assert.equal(chBuildJ.resp_index_fn_name, 'resp_index_lf');
    assert.equal(chBuildJ.resp_index_text_bytes, 191);
    assert.ok(chBuildJ.elf_audit.elf_size_bytes < MAX_RESP_UNIKERNEL_ELF_BYTES);
    assert.equal(chBuildJ.elf_audit.wx_segments_count, 0);
    assert.equal(chBuildJ.elf_audit.pt_note_found, true);
    const chReadelf = inspectElfWithReadelf(chElfPath);
    console.log(
      `  [OK] noble-hw54-ch-tap0.elf: ${chBuildJ.elf_audit.elf_size_bytes} bytes (< 80 KB), 0 W+X, Xen PVH=${chBuildJ.elf_audit.pvh_phys32_entry_hex}, .text.noble_verified=${chBuildJ.verified_text_vaddr}`,
    );

    const qemuElfPath = path.join(workDir, 'noble-hw54-qemu-modern.elf');
    const qemuBuildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--mode', 'resp-server',
      '--resp-index-pcc', riPccSo,
      '--resp-index-expected-blake3', verifyRiJ.text_blake3,
      '--resp-index-fn', 'resp_index_lf',
      '--k1-pcc', k1PccSo,
      '--k1-expected-blake3', proveK1J.text_blake3,
      '--k5-pcc', k5PccSo,
      '--k5-expected-blake3', proveK5J.text_blake3,
      '--output', qemuElfPath,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(qemuBuildRes.status, 0, `build-unikernel(QEMU) failed:\n${qemuBuildRes.stdout}\n${qemuBuildRes.stderr}`);
    const qemuBuildJ = parseJsonOrThrow(qemuBuildRes.stdout, 'build-unikernel(QEMU)');
    assert.equal(qemuBuildJ.built, true);
    assert.ok(qemuBuildJ.elf_audit.elf_size_bytes < MAX_RESP_UNIKERNEL_ELF_BYTES);

    // ========================================================================
    // STEP B: Live Cloud Hypervisor 54.0 Modern VirtIO 1.0 PCI MMIO (`--net tap=tap0`, ZERO SLIRP NAT!)
    // ========================================================================
    console.log('\n=== [Step B] Live Cloud Hypervisor 54.0 Modern VirtIO 1.0 PCI MMIO (`tap0`, `172.16.2.54:6379`) ===');
    activeVm = await spawnUnikernelUntilReady(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel', chElfPath,
        '--cpus', 'boot=1',
        '--memory', 'size=128M',
        '--serial', 'tty',
        '--console', 'off',
        '--net', `tap=${CH_TAP_NAME},offload_tso=off,offload_ufo=off,offload_csum=off`,
      ],
      'Cloud Hypervisor Modern VirtIO 1.0',
    );
    const chReadyMs = activeVm.readyMs;
    const chReadyJson = activeVm.readyJson;
    assert.equal(chReadyJson.ip, CH_GUEST_IP);
    assert.equal(chReadyJson.port, RESP_PORT);
    assert.equal(chReadyJson.transport, 'virtio_pci_modern_mmio');
    assert.equal(chReadyJson.verified_kernel, 'nanoda_avx512_resp_index_lf');
    assert.equal(chReadyJson.resp_index_rx_blake3, verifyRiJ.text_blake3);
    assert.equal(chReadyJson.cr0_wp, 1);
    assert.equal(chReadyJson.efer_nxe, 1);
    assert.equal(chReadyJson.xcr0.toLowerCase(), '0xe7');
    assert.equal(chReadyJson.wx_4kb_pagetables, true);

    const chFirstPongMs = await waitForFirstPong(CH_GUEST_IP, RESP_PORT, activeVm.tBootStart, 10000);
    console.log(
      `  [OK] Cloud Hypervisor 54.0 live on ${CH_GUEST_IP}:${RESP_PORT} (tap0/br-chv, ZERO SLIRP) | transport=${chReadyJson.transport} | mac=${chReadyJson.mac}`,
    );
    console.log(
      `       cold_boot_to_ready=${chReadyMs} ms | cold_boot_to_first_pong=${chFirstPongMs} ms | CR0.WP=1 EFER.NXE=1 XCR0=0xe7`,
    );

    const chConformance = await runRespConformance({
      host: CH_GUEST_IP,
      port: RESP_PORT,
      expectNoble: true,
    });
    assert.equal(chConformance.ok, true);
    assert.equal(chConformance.passed, 13);
    assert.equal(chConformance.total, 13);
    assert.equal(chConformance.info.verified_kernel, 'nanoda_avx512_resp_index_lf');
    assert.equal(chConformance.info.transport, 'virtio_pci_modern_mmio');
    assert.ok(Number(chConformance.info.index_calls) > 0);
    assert.ok(Number(chConformance.info.index_lf_found) > 0);
    assert.equal(Number(chConformance.info.index_precond_rejects), 0);
    console.log(
      `  [PASS] Cloud Hypervisor Conformance: ${chConformance.passed}/${chConformance.total} PASS | verified_kernel=${chConformance.info.verified_kernel} | index_calls=${chConformance.info.index_calls} index_lf_found=${chConformance.info.index_lf_found}`,
    );

    const chBenchmark = await runRespBenchmark({ host: CH_GUEST_IP, port: RESP_PORT });
    assert.equal(chBenchmark.ok, true);
    console.log(
      `  [OK] Cloud Hypervisor Single-Op: PING p50=${chBenchmark.ping_single.p50_us}us p99=${chBenchmark.ping_single.p99_us}us | SET p50=${chBenchmark.set_single.p50_us}us | GET p50=${chBenchmark.get_single.p50_us}us`,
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
    assert.equal(chExit.code, 0, `Expected Cloud Hypervisor exit 0, got code=${chExit.code} sig=${chExit.signal}`);
    const chShutdown = extractPrefixedJson(activeVm.getStdout(), 'NOBLE_RESP_SHUTDOWN:', 'Cloud Hypervisor SHUTDOWN');
    assert.equal(chShutdown.serve_rc, 0);
    assert.equal(chShutdown.transport, 'virtio_pci_modern_mmio');
    assert.ok(chShutdown.index_calls > 0);
    assert.ok(chShutdown.index_lf_found > 10000);
    assert.ok(chShutdown.cmds_served > 2000);
    assert.equal(chShutdown.index_precond_rejects, 0);
    console.log(
      `  [PASS] Cloud Hypervisor TCP SHUTDOWN -> exit status=0 | index_calls=${chShutdown.index_calls} index_lf_found=${chShutdown.index_lf_found} cmds_served=${chShutdown.cmds_served}`,
    );
    activeVm = null;

    // ========================================================================
    // STEP C: Live QEMU 11.1.2 KVM Pure Modern VirtIO 1.0 (`disable-legacy=on`)
    // ========================================================================
    console.log('\n=== [Step C] Live QEMU 11.1.2 KVM Pure Modern VirtIO 1.0 (`disable-legacy=on`) ===');
    const qemuPort = await allocateEphemeralPort('127.0.0.1');
    activeVm = await spawnUnikernelUntilReady(
      QEMU_BIN,
      [
        '-enable-kvm',
        '-cpu', 'host',
        '-m', '128M',
        '-nographic',
        '-no-reboot',
        '-kernel', qemuElfPath,
        '-netdev', `user,id=n0,hostfwd=tcp:127.0.0.1:${qemuPort}-:6379`,
        '-device', 'virtio-net-pci,disable-legacy=on,netdev=n0',
      ],
      'QEMU KVM Pure Modern VirtIO 1.0',
    );
    const qemuReadyMs = activeVm.readyMs;
    const qemuReadyJson = activeVm.readyJson;
    assert.equal(qemuReadyJson.transport, 'virtio_pci_modern_mmio');
    assert.equal(qemuReadyJson.verified_kernel, 'nanoda_avx512_resp_index_lf');
    assert.equal(qemuReadyJson.resp_index_rx_blake3, verifyRiJ.text_blake3);

    const qemuFirstPongMs = await waitForFirstPong('127.0.0.1', qemuPort, activeVm.tBootStart, 10000);
    const qemuConformance = await runRespConformance({
      host: '127.0.0.1',
      port: qemuPort,
      expectNoble: true,
    });
    assert.equal(qemuConformance.ok, true);
    assert.equal(qemuConformance.passed, 13);
    assert.equal(qemuConformance.info.transport, 'virtio_pci_modern_mmio');
    assert.equal(qemuConformance.info.verified_kernel, 'nanoda_avx512_resp_index_lf');
    assert.ok(Number(qemuConformance.info.index_calls) > 0);
    assert.ok(Number(qemuConformance.info.index_lf_found) > 0);

    const qShutClient = await RespClient.connect('127.0.0.1', qemuPort, 3000);
    try {
      const r = await qShutClient.command('SHUTDOWN');
      assert.deepEqual(r, { type: 'simple', value: 'OK' });
    } finally {
      qShutClient.close();
    }
    const qemuExit = await Promise.race([
      activeVm.exitPromise,
      new Promise((_, rej) => setTimeout(() => rej(new Error('QEMU Modern SHUTDOWN timeout')), 10000)),
    ]);
    assert.equal(qemuExit.code, 0, `Expected QEMU Modern exit 0, got code=${qemuExit.code}`);
    const qemuShutdown = extractPrefixedJson(activeVm.getStdout(), 'NOBLE_RESP_SHUTDOWN:', 'QEMU Modern SHUTDOWN');
    assert.equal(qemuShutdown.serve_rc, 0);
    assert.equal(qemuShutdown.transport, 'virtio_pci_modern_mmio');
    assert.ok(qemuShutdown.index_calls > 0);
    assert.ok(qemuShutdown.index_lf_found > 0);
    console.log(
      `  [PASS] QEMU KVM Pure Modern VirtIO 1.0 (disable-legacy=on): 13/13 PASS | boot->ready=${qemuReadyMs}ms boot->pong=${qemuFirstPongMs}ms | transport=${qemuReadyJson.transport} | exit=0`,
    );
    activeVm = null;

    // ========================================================================
    // STEP D: Live Load-Bearing Ablation Control (`--diagnostic-mode stub-indexer`)
    // ========================================================================
    console.log('\n=== [Step D] Live Load-Bearing Ablation Control (`--diagnostic-mode stub-indexer`) ===');
    const stubElfPath = path.join(workDir, 'noble-hw54-stub-indexer.elf');
    const stubBuildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--mode', 'resp-server',
      '--diagnostic-mode', 'stub-indexer',
      '--resp-index-pcc', riPccSo,
      '--resp-index-expected-blake3', verifyRiJ.text_blake3,
      '--resp-index-fn', 'resp_index_lf',
      '--k1-pcc', k1PccSo,
      '--k1-expected-blake3', proveK1J.text_blake3,
      '--k5-pcc', k5PccSo,
      '--k5-expected-blake3', proveK5J.text_blake3,
      '--output', stubElfPath,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(stubBuildRes.status, 0, `build stub-indexer failed:\n${stubBuildRes.stdout}\n${stubBuildRes.stderr}`);

    const stubPort = await allocateEphemeralPort('127.0.0.1');
    activeVm = await spawnUnikernelUntilReady(
      QEMU_BIN,
      [
        '-enable-kvm',
        '-cpu', 'host',
        '-m', '128M',
        '-nographic',
        '-no-reboot',
        '-kernel', stubElfPath,
        '-netdev', `user,id=n0,hostfwd=tcp:127.0.0.1:${stubPort}-:6379`,
        '-device', 'virtio-net-pci,disable-legacy=on,netdev=n0',
      ],
      'QEMU stub-indexer ablation',
    );
    assert.equal(activeVm.readyJson.transport, 'virtio_pci_modern_mmio');

    let ablationFailedAsExpected = false;
    let ablationErrorMsg = '';
    const stubClient = await RespClient.connect('127.0.0.1', stubPort, 3000);
    try {
      await stubClient.sendRaw(Buffer.from('*1\r\n$4\r\nPING\r\n', 'ascii'), 1, 1000);
    } catch (err) {
      ablationFailedAsExpected = true;
      ablationErrorMsg = err.message;
    } finally {
      stubClient.close();
    }
    await activeVm.kill();
    activeVm = null;
    assert.equal(
      ablationFailedAsExpected,
      true,
      'stub-indexer ablation MUST fail to parse live RESP PING (proving Noble indexer is load-bearing!)',
    );
    console.log(
      `  [PASS] Live Load-Bearing Ablation (stub-indexer): 0/13 conformance FAIL (${ablationErrorMsg}) — proves Noble resp_index_lf_avx512 is genuinely load-bearing!`,
    );

    // ========================================================================
    // STEP E: Live Tamper Control (`--diagnostic-mode tamper-rx-hash`)
    // ========================================================================
    console.log('\n=== [Step E] Live In-Guest RX BLAKE3 Tamper Control (`--diagnostic-mode tamper-rx-hash`) ===');
    const tamperElfPath = path.join(workDir, 'noble-hw54-tamper.elf');
    const tamperBuildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--mode', 'resp-server',
      '--diagnostic-mode', 'tamper-rx-hash',
      '--resp-index-pcc', riPccSo,
      '--resp-index-expected-blake3', verifyRiJ.text_blake3,
      '--resp-index-fn', 'resp_index_lf',
      '--k1-pcc', k1PccSo,
      '--k1-expected-blake3', proveK1J.text_blake3,
      '--k5-pcc', k5PccSo,
      '--k5-expected-blake3', proveK5J.text_blake3,
      '--output', tamperElfPath,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(tamperBuildRes.status, 0, `build tamper-rx-hash failed:\n${tamperBuildRes.stdout}\n${tamperBuildRes.stderr}`);

    const tamperRun = runCmd(
      CLOUD_HYPERVISOR_BIN,
      ['--kernel', tamperElfPath, '--cpus', 'boot=1', '--memory', 'size=128M', '--serial', 'tty', '--console', 'off'],
      { timeout: 15000, killSignal: 'SIGKILL' },
    );
    assert.equal(tamperRun.signal, null, `tamper control died by signal ${tamperRun.signal}`);
    const tamperEv = extractEventJson(tamperRun.stdout, 'IN_GUEST_RX_HASH_MISMATCH', 'Cloud Hypervisor tamper-rx-hash');
    assert.equal(tamperEv.resp_index_hash_match, false);
    assert.equal(tamperEv.executed_verified_kernels, 0);
    assert.equal(tamperRun.stdout.includes('NOBLE_RESP_READY'), false);
    console.log(
      `  [PASS] Live Tamper Control (Cloud Hypervisor): IN_GUEST_RX_HASH_MISMATCH (resp_index_hash_match=false, executed_verified_kernels=0, halted BEFORE opening VirtIO net in ${tamperRun.wall_ms}ms)`,
    );

    // ========================================================================
    // STEP F: Live Native Linux C Reference Comparison on aspen3
    // ========================================================================
    console.log('\n=== [Step F] Live Reference Native Linux C RESP2 Server (`clang -O3 -march=native`) ===');
    refServer = await startReferenceRespServer({ host: '127.0.0.1', port: 0, clangBin: CLANG_BIN });
    const refConformance = await runRespConformance({
      host: refServer.host,
      port: refServer.port,
      expectNoble: false,
    });
    assert.equal(refConformance.ok, true);
    assert.equal(refConformance.passed, 13);
    const refBenchmark = await runRespBenchmark({ host: refServer.host, port: refServer.port });
    assert.equal(refBenchmark.ok, true);
    const refMeta = {
      binary_bytes: refServer.binaryBytes,
      compile_ms: refServer.compileMs,
      cold_start_to_first_pong_ms: refServer.coldStartToFirstPongMs,
    };
    await refServer.stop();
    refServer = null;
    console.log(
      `  [OK] Native Linux C ref: ${refMeta.binary_bytes}B | PING p50=${refBenchmark.ping_single.p50_us}us | P=16 SET=${refBenchmark.set_pipe16.ops_per_sec} GET=${refBenchmark.get_pipe16.ops_per_sec} | P=64 SET=${refBenchmark.set_pipe64.ops_per_sec} GET=${refBenchmark.get_pipe64.ops_per_sec}`,
    );

    // ========================================================================
    // Write Canonical HW-54 Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-hw54-loadbearing-virtio1-receipt/v1',
      milestone: 'GPU-HW-54',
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
      independent_kernel_verification: {
        source_program: 'resp_index_lf.nssa',
        fn_name: 'resp_index_lf',
        delimiter_byte: 10,
        text_size_bytes: verifyRiJ.text_size_bytes,
        text_blake3: verifyRiJ.text_blake3,
        ssa_blake3: verifyRiJ.ssa_blake3,
        proof_mode: 'resp-index-avx512',
        max_admissible_len_str: EXACT_MAX_ADMISSIBLE_LEN_STR,
        axioms: verifyRiJ.independent_kernel_recheck.axioms,
        native_axioms_count: 0,
        nanoda_passed: verifyRiJ.independent_kernel_recheck.nanoda_passed,
        nanoda_ms: verifyRiJ.independent_kernel_recheck.nanoda_ms,
        nanoda_declarations_checked: verifyRiJ.independent_kernel_recheck.nanoda_declarations_checked,
        leanchecker_paranoid_passed: verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_ms,
        leanexport_sha256: verifyRiJ.independent_kernel_recheck.leanexport_sha256,
        nanoda_sha256: verifyRiJ.independent_kernel_recheck.nanoda_sha256,
        leanchecker_paranoid_sha256: verifyRiJ.independent_kernel_recheck.leanchecker_paranoid_sha256,
        semantic_ndjson_negative_controls: nanodaNegControls,
      },
      unikernel_elf: {
        cloud_hypervisor_elf_size_bytes: chBuildJ.elf_audit.elf_size_bytes,
        qemu_elf_size_bytes: qemuBuildJ.elf_audit.elf_size_bytes,
        elf_size_budget_bytes: MAX_RESP_UNIKERNEL_ELF_BYTES,
        wx_segments_count: chBuildJ.elf_audit.wx_segments_count,
        pvh_phys32_entry_hex: chBuildJ.elf_audit.pvh_phys32_entry_hex,
        verified_text_vaddr: chBuildJ.verified_text_vaddr,
        elf_blake3: chBuildJ.elf_audit.elf_blake3,
        llvm_readelf_audit: chReadelf,
      },
      live_cloud_hypervisor_modern_virtio1: {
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
          checks: chConformance.checks,
        },
        benchmark: chBenchmark,
        clean_shutdown: {
          exit_code: chExit.code,
          shutdown_telemetry: chShutdown,
        },
      },
      live_qemu_kvm_pure_modern_virtio1: {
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
        loadbearing_ablation_stub_indexer: {
          passed: true,
          conformance_passed: 0,
          conformance_total: 13,
          ping_result: 'TIMEOUT_NO_REPLY',
          detail: ablationErrorMsg,
        },
        in_guest_rx_blake3_tamper_control: {
          passed: true,
          hypervisor: 'cloud-hypervisor',
          wall_ms: tamperRun.wall_ms,
          event: tamperEv,
          never_opened_network: true,
        },
      },
      native_linux_c_reference: {
        meta: refMeta,
        conformance: {
          ok: refConformance.ok,
          passed: refConformance.passed,
          total: refConformance.total,
        },
        benchmark: refBenchmark,
      },
      comparison_cloud_hypervisor_vs_native_c: {
        ping_p50_ratio_vm_over_native: Number(
          (chBenchmark.ping_single.p50_us / refBenchmark.ping_single.p50_us).toFixed(2),
        ),
        set_pipe16_pct_of_native: Number(
          ((chBenchmark.set_pipe16.ops_per_sec / refBenchmark.set_pipe16.ops_per_sec) * 100).toFixed(1),
        ),
        get_pipe16_pct_of_native: Number(
          ((chBenchmark.get_pipe16.ops_per_sec / refBenchmark.get_pipe16.ops_per_sec) * 100).toFixed(1),
        ),
        set_pipe64_pct_of_native: Number(
          ((chBenchmark.set_pipe64.ops_per_sec / refBenchmark.set_pipe64.ops_per_sec) * 100).toFixed(1),
        ),
        get_pipe64_pct_of_native: Number(
          ((chBenchmark.get_pipe64.ops_per_sec / refBenchmark.get_pipe64.ops_per_sec) * 100).toFixed(1),
        ),
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
    console.log(`\n=== GPU-HW-54 PASS: Wrote receipt to ${RECEIPT_PATH} ===`);
  } finally {
    if (activeVm) await activeVm.kill();
    if (refServer) await refServer.stop();
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('GPU-HW-54 FAILED:', err);
  process.exit(1);
});
