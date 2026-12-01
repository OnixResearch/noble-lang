#!/usr/bin/env bun
/**
 * GPU-HW-53: Standalone Bare-Metal x86_64 PVH RESP2 Unikernel Serving Live TCP Traffic
 *            over QEMU KVM `virtio-net-pci` + Native Linux C Reference Comparison.
 *
 * End-to-End Flow:
 * 1. Verified Provenance Chain:
 *      emit-avx512-pcc (K1 + K5) -> prove-mem-btv (avx512-unbounded)
 *      -> verify-mem-pcc (--independent-kernel: nanoda_bin + leanchecker-paranoid, 0 native axioms!)
 *      -> build-unikernel --mode resp-server (strict W^X ELF64 < 80 KB + Xen PVH type=18 note)
 * 2. Live Bare-Metal QEMU KVM Boot with real `virtio-net-pci` (legacy BAR0) + SLIRP TCP forwarding:
 *      Measures exact cold-boot-to-NOBLE_RESP_READY ms AND cold-boot-to-first-live-TCP-PONG ms.
 * 3. Live TCP RESP2 Conformance (13/13 checks) + Latency/Pipelined Throughput Benchmark
 *      against the bare-metal Noble Unikernel (invoking nanoda-verified AVX-512 K1 on every RX chunk).
 * 4. Clean TCP `SHUTDOWN` verification (QEMU exit code 0 + NOBLE_RESP_SHUTDOWN telemetry).
 * 5. In-guest RX BLAKE3 tamper fail-closed control in `resp-server` mode.
 * 6. Side-by-side Live Reference Native Linux `clang -O3 -march=native` C RESP2 Server comparison.
 *
 * Generates:
 *   verification/gpu-lower/receipts/hw53-live-resp-unikernel-receipt.json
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
  'hw53-live-resp-unikernel-receipt.json',
);

const KERNELS = [
  {
    id: 'K1_resp_wire_ctrl_scan',
    fn_name: 'resp_wire_ctrl_scan',
    ssa: `fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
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
`,
  },
  {
    id: 'K5_utf8_high_ascii_scan',
    fn_name: 'utf8_high_ascii_scan',
    ssa: `fn utf8_high_ascii_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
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
`,
  },
];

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
      client = await RespClient.connect(host, port, Math.min(1500, deadline - Date.now()));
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

async function bootQemuRespUnikernel(elfPath, hostPort) {
  const args = [
    '-enable-kvm',
    '-cpu',
    'host',
    '-m',
    '128M',
    '-nographic',
    '-no-reboot',
    '-kernel',
    elfPath,
    '-netdev',
    `user,id=n0,hostfwd=tcp:127.0.0.1:${hostPort}-:6379`,
    '-device',
    'virtio-net-pci,disable-modern=on,netdev=n0',
  ];

  const tBootStart = process.hrtime.bigint();
  const proc = spawn(QEMU_BIN, args, {
    stdio: ['ignore', 'pipe', 'pipe'],
  });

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
        `Timed out waiting for NOBLE_RESP_READY from QEMU KVM.\nSTDOUT:\n${stdoutBuf}\nSTDERR:\n${stderrBuf}`,
      ),
    );
  }, 15000);

  const exitPromise = new Promise((resolve) => {
    proc.once('exit', (code, signal) => {
      clearTimeout(readyTimer);
      if (!readyJson) {
        rejectReady(
          new Error(
            `QEMU KVM exited early (code=${code}, signal=${signal}) before NOBLE_RESP_READY.\nSTDOUT:\n${stdoutBuf}\nSTDERR:\n${stderrBuf}`,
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
  assert.ok(fs.existsSync(QEMU_BIN), `Missing qemu-system-x86_64 at ${QEMU_BIN}`);
  assert.ok(fs.existsSync('/dev/kvm'), 'Missing /dev/kvm');

  const qemuVer = runCmd(QEMU_BIN, ['--version']).stdout.split('\n')[0].trim();

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw53_live_resp_unikernel_'));
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  let vm = null;
  let refServer = null;

  try {
    // ========================================================================
    // STEP 1: Full Verified Provenance Chain (emit -> prove -> nanoda_bin -> build-unikernel --mode resp-server)
    // ========================================================================
    console.log('\n=== [Step 1] End-to-End Provenance Chain + Build RESP Unikernel (--mode resp-server) ===');
    let pinnedOleanCsv = '';
    const certified = {};

    for (const kernel of KERNELS) {
      const ssaPath = path.join(workDir, `${kernel.id}.nssa`);
      const rawSoPath = path.join(workDir, `${kernel.id}.avx512.so`);
      const pccSoPath = path.join(workDir, `${kernel.id}.avx512.pcc.so`);
      fs.writeFileSync(ssaPath, kernel.ssa, 'utf8');

      const emitRes = runCmd(
        NOBLE_LOWER_BIN,
        ['emit-avx512-pcc', '--ssa', ssaPath, '--fn', kernel.fn_name, '--out-elf', rawSoPath],
        { env: verifyEnv },
      );
      assert.equal(
        emitRes.status,
        0,
        `emit-avx512-pcc(${kernel.id}) failed:\n${emitRes.stdout}\n${emitRes.stderr}`,
      );
      const emitJ = parseJsonOrThrow(emitRes.stdout, `emit-avx512-pcc(${kernel.id})`);
      assert.equal(emitJ.compiled, true);
      assert.equal(emitJ.requires_avx512bw, true);
      assert.equal(emitJ.text_size_bytes, 283);

      const proveRes = runCmd(
        NOBLE_PCC_BIN,
        [
          'prove-mem-btv',
          '--elf',
          rawSoPath,
          '--ssa',
          ssaPath,
          '--fn',
          kernel.fn_name,
          '--proof-mode',
          'avx512-unbounded',
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
          '--out-elf',
          pccSoPath,
        ],
        { env: verifyEnv },
      );
      assert.equal(
        proveRes.status,
        0,
        `prove-mem-btv(${kernel.id}) failed:\n${proveRes.stdout}\n${proveRes.stderr}`,
      );
      const proveJ = parseJsonOrThrow(proveRes.stdout, `prove-mem-btv(${kernel.id})`);
      assert.equal(proveJ.proved, true);
      assert.equal(proveJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);
      assert.equal(proveJ.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
      assert.equal(proveJ.libinit_shared_sha256, PINNED_LIBINIT_SHARED_435_SHA256);
      assert.equal(proveJ.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
      assert.equal(proveJ.library_native_axioms_count, 0);
      assert.equal(proveJ.consumer_native_axioms_count, 0);
      assert.equal(proveJ.standard_axioms_count, 3);

      if (!pinnedOleanCsv) {
        pinnedOleanCsv = Object.entries(proveJ.olean_module_blake3)
          .map(([m, h]) => `${m}=${h}`)
          .join(',');
      }

      const verifyRes = runCmd(
        NOBLE_PCC_BIN,
        [
          'verify-mem-pcc',
          '--elf',
          pccSoPath,
          '--expected-ssa',
          ssaPath,
          '--fn',
          kernel.fn_name,
          '--proof-mode',
          'avx512-unbounded',
          '--independent-kernel',
          '--expected-olean-blake3',
          pinnedOleanCsv,
          '--require-pinned-oleans',
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
        ],
        { env: verifyEnv },
      );
      assert.equal(
        verifyRes.status,
        0,
        `verify-mem-pcc(${kernel.id}) failed:\n${verifyRes.stdout}\n${verifyRes.stderr}`,
      );
      const verifyJ = parseJsonOrThrow(verifyRes.stdout, `verify-mem-pcc(${kernel.id})`);
      assert.equal(verifyJ.verified, true);
      assert.equal(verifyJ.library_native_axioms_count, 0);
      assert.equal(verifyJ.consumer_native_axioms_count, 0);
      assert.deepEqual(verifyJ.independent_kernel_recheck.axioms, [
        'propext',
        'Classical.choice',
        'Quot.sound',
      ]);
      assert.equal(verifyJ.independent_kernel_recheck.nanoda_passed, true);
      assert.equal(verifyJ.independent_kernel_recheck.leanchecker_paranoid_passed, true);
      assert.equal(verifyJ.independent_kernel_recheck.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
      assert.equal(verifyJ.independent_kernel_recheck.nanoda_sha256, PINNED_NANODA_435_SHA256);
      assert.equal(
        verifyJ.independent_kernel_recheck.leanchecker_paranoid_sha256,
        PINNED_LEANCHECKER_PARANOID_435_SHA256,
      );

      certified[kernel.id] = {
        fn_name: kernel.fn_name,
        pcc_so_path: pccSoPath,
        text_size_bytes: verifyJ.text_size_bytes,
        text_blake3: verifyJ.text_blake3,
        ssa_blake3: verifyJ.ssa_blake3,
        axioms: verifyJ.independent_kernel_recheck.axioms,
        nanoda_passed: verifyJ.independent_kernel_recheck.nanoda_passed,
        nanoda_declarations_checked: verifyJ.independent_kernel_recheck.nanoda_declarations_checked,
        leanchecker_paranoid_passed: verifyJ.independent_kernel_recheck.leanchecker_paranoid_passed,
      };
      console.log(
        `  [OK] ${kernel.id}: 283B AVX-512BW, nanoda_bin PASS (${verifyJ.independent_kernel_recheck.nanoda_declarations_checked} decls, 0 native axioms), text_blake3=${verifyJ.text_blake3.slice(0, 16)}...`,
      );
    }

    const k1Cert = certified.K1_resp_wire_ctrl_scan;
    const k5Cert = certified.K5_utf8_high_ascii_scan;

    const respElfPath = path.join(workDir, 'noble-resp-unikernel.elf');
    const buildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--mode',
      'resp-server',
      '--k1-pcc',
      k1Cert.pcc_so_path,
      '--k1-expected-blake3',
      k1Cert.text_blake3,
      '--k5-pcc',
      k5Cert.pcc_so_path,
      '--k5-expected-blake3',
      k5Cert.text_blake3,
      '--output',
      respElfPath,
      '--clang',
      CLANG_BIN,
      '--lld',
      LLD_BIN,
    ]);
    assert.equal(buildRes.status, 0, `build-unikernel failed:\n${buildRes.stdout}\n${buildRes.stderr}`);
    const buildJ = parseJsonOrThrow(buildRes.stdout, 'build-unikernel(--mode resp-server)');
    assert.equal(buildJ.built, true);
    assert.equal(buildJ.mode, 'resp-server');
    assert.ok(
      buildJ.elf_audit.elf_size_bytes < MAX_RESP_UNIKERNEL_ELF_BYTES,
      `RESP unikernel ELF ${buildJ.elf_audit.elf_size_bytes} bytes exceeds < ${MAX_RESP_UNIKERNEL_ELF_BYTES} budget`,
    );
    assert.equal(buildJ.elf_audit.wx_segments_count, 0);
    assert.equal(buildJ.elf_audit.pt_note_found, true);
    assert.equal(buildJ.elf_audit.verified_k1_exact_match, true);
    assert.equal(buildJ.elf_audit.verified_k5_exact_match, true);

    const readelfAudit = inspectElfWithReadelf(respElfPath);
    console.log(
      `  [OK] noble-resp-unikernel.elf: ${buildJ.elf_audit.elf_size_bytes} bytes (< 80 KB), 0 W+X segments, Xen PVH entry=${buildJ.elf_audit.pvh_phys32_entry_hex}, .text.noble_verified=${buildJ.elf_audit.verified_section_vaddr_hex}`,
    );

    // ========================================================================
    // STEP 2: Live Bare-Metal QEMU KVM Boot with Real `virtio-net-pci` TCP Forwarding
    // ========================================================================
    console.log('\n=== [Step 2] Live Bare-Metal QEMU KVM Boot + Real virtio-net-pci TCP Forwarding ===');
    const hostPort = await allocateEphemeralPort('127.0.0.1');
    vm = await bootQemuRespUnikernel(respElfPath, hostPort);
    const vmReadyMs = vm.readyMs;
    const vmReadyJson = vm.readyJson;

    assert.equal(vmReadyJson.ip, '10.0.2.15');
    assert.equal(vmReadyJson.port, 6379);
    assert.equal(vmReadyJson.k1_rx_blake3, k1Cert.text_blake3);
    assert.equal(vmReadyJson.cr0_wp, 1);
    assert.equal(vmReadyJson.efer_nxe, 1);
    assert.equal(vmReadyJson.xcr0.toLowerCase(), '0xe7');
    assert.equal(vmReadyJson.wx_4kb_pagetables, true);
    assert.match(vmReadyJson.mac, /^[0-9a-f]{2}(:[0-9a-f]{2}){5}$/);

    const coldBootToFirstPongMs = await waitForFirstPong('127.0.0.1', hostPort, vm.tBootStart, 10000);
    console.log(
      `  [OK] QEMU KVM booted & serving live TCP 127.0.0.1:${hostPort} -> 10.0.2.15:6379 | mac=${vmReadyJson.mac}`,
    );
    console.log(
      `       cold_boot_to_ready=${vmReadyMs} ms | cold_boot_to_first_pong=${coldBootToFirstPongMs} ms | CR0.WP=1 EFER.NXE=1 XCR0=0xe7`,
    );

    // ========================================================================
    // STEP 3: Live End-to-End RESP2 Conformance (13/13) + Pipelined Benchmark Against Bare-Metal Unikernel
    // ========================================================================
    console.log('\n=== [Step 3] Live E2E TCP RESP2 Conformance (13/13) + Pipelined Benchmark ===');
    const vmConformance = await runRespConformance({
      host: '127.0.0.1',
      port: hostPort,
      expectNoble: true,
    });
    assert.equal(vmConformance.ok, true);
    assert.equal(vmConformance.passed, 13, `Expected 13/13 conformance PASS, got ${vmConformance.passed}/${vmConformance.total}`);
    assert.equal(vmConformance.total, 13);
    assert.equal(vmConformance.info.verified_kernel, 'nanoda_avx512_k1');
    assert.ok(Number(vmConformance.info.k1_calls) > 0);
    assert.ok(Number(vmConformance.info.k1_ctrl_bytes) > 0);
    assert.equal(Number(vmConformance.info.k1_precond_rejects), 0);
    console.log(
      `  [PASS] Conformance: ${vmConformance.passed}/${vmConformance.total} PASS | verified_kernel=${vmConformance.info.verified_kernel} | k1_calls=${vmConformance.info.k1_calls} k1_ctrl_bytes=${vmConformance.info.k1_ctrl_bytes}`,
    );

    const vmBenchmark = await runRespBenchmark({
      host: '127.0.0.1',
      port: hostPort,
    });
    assert.equal(vmBenchmark.ok, true);
    console.log(
      `  [OK] Unikernel Single-Op: PING p50=${vmBenchmark.ping_single.p50_us}us p99=${vmBenchmark.ping_single.p99_us}us | SET p50=${vmBenchmark.set_single.p50_us}us p99=${vmBenchmark.set_single.p99_us}us | GET p50=${vmBenchmark.get_single.p50_us}us p99=${vmBenchmark.get_single.p99_us}us`,
    );
    console.log(
      `  [OK] Unikernel Pipelined: P=16 SET=${vmBenchmark.set_pipe16.ops_per_sec} req/s GET=${vmBenchmark.get_pipe16.ops_per_sec} req/s | P=64 SET=${vmBenchmark.set_pipe64.ops_per_sec} req/s GET=${vmBenchmark.get_pipe64.ops_per_sec} req/s`,
    );

    // Send live SHUTDOWN over TCP and verify clean VM exit (code 0) + NOBLE_RESP_SHUTDOWN telemetry!
    const shutClient = await RespClient.connect('127.0.0.1', hostPort, 3000);
    try {
      const shutReply = await shutClient.command('SHUTDOWN');
      assert.deepEqual(shutReply, { type: 'simple', value: 'OK' });
    } finally {
      shutClient.close();
    }

    const exitRes = await Promise.race([
      vm.exitPromise,
      new Promise((_, reject) =>
        setTimeout(() => reject(new Error('Timed out waiting for QEMU clean exit after SHUTDOWN')), 10000),
      ),
    ]);
    assert.equal(
      exitRes.code,
      0,
      `Expected QEMU clean exit status 0 after SHUTDOWN, got code=${exitRes.code} signal=${exitRes.signal}\nSTDOUT:\n${vm.getStdout()}\nSTDERR:\n${vm.getStderr()}`,
    );
    const vmShutdown = extractPrefixedJson(vm.getStdout(), 'NOBLE_RESP_SHUTDOWN:', 'QEMU SHUTDOWN');
    assert.equal(vmShutdown.serve_rc, 0);
    assert.ok(vmShutdown.k1_calls > 0, `Expected k1_calls > 0, got ${vmShutdown.k1_calls}`);
    assert.ok(vmShutdown.k1_ctrl_bytes > 0, `Expected k1_ctrl_bytes > 0, got ${vmShutdown.k1_ctrl_bytes}`);
    assert.ok(vmShutdown.cmds_served > 2000, `Expected cmds_served > 2000, got ${vmShutdown.cmds_served}`);
    assert.equal(vmShutdown.k1_precond_rejects, 0);
    console.log(
      `  [PASS] Live TCP SHUTDOWN -> QEMU exit status=0 | k1_calls=${vmShutdown.k1_calls} k1_ctrl_bytes=${vmShutdown.k1_ctrl_bytes} cmds_served=${vmShutdown.cmds_served} live_keys=${vmShutdown.live_keys}`,
    );
    vm = null;

    // Bonus Fail-Closed Control: In-guest RX BLAKE3 tamper gate halts BEFORE virtio-net init in resp-server mode!
    const tamperRespElf = path.join(workDir, 'noble-resp-tamper.elf');
    const tamperBuild = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--mode',
      'resp-server',
      '--diagnostic-mode',
      'tamper-rx-hash',
      '--k1-pcc',
      k1Cert.pcc_so_path,
      '--k1-expected-blake3',
      k1Cert.text_blake3,
      '--k5-pcc',
      k5Cert.pcc_so_path,
      '--k5-expected-blake3',
      k5Cert.text_blake3,
      '--output',
      tamperRespElf,
      '--clang',
      CLANG_BIN,
      '--lld',
      LLD_BIN,
    ]);
    assert.equal(tamperBuild.status, 0, `tamper build failed:\n${tamperBuild.stdout}\n${tamperBuild.stderr}`);
    const tamperRun = runCmd(
      QEMU_BIN,
      ['-enable-kvm', '-cpu', 'host', '-m', '128M', '-nographic', '-no-reboot', '-kernel', tamperRespElf],
      { timeout: 15000, killSignal: 'SIGKILL' },
    );
    assert.equal(tamperRun.signal, null, `tamper control died by signal ${tamperRun.signal}`);
    const tamperEv = extractEventJson(
      tamperRun.stdout,
      'IN_GUEST_RX_HASH_MISMATCH',
      'QEMU resp-server tamper-rx-hash',
    );
    assert.equal(tamperEv.k1_hash_match, false);
    assert.equal(tamperEv.executed_verified_kernels, 0);
    assert.equal(tamperRun.stdout.includes('NOBLE_RESP_READY'), false);
    console.log(
      `  [PASS] Fail-Closed Control (resp-server in-guest RX BLAKE3 tamper): IN_GUEST_RX_HASH_MISMATCH, 0 verified kernels executed, never opened network (${tamperRun.wall_ms} ms)`,
    );

    // ========================================================================
    // STEP 4: Live Reference Native Linux C RESP2 Server Comparison on aspen3
    // ========================================================================
    console.log('\n=== [Step 4] Live Reference Native Linux C RESP2 Server (clang -O3 -march=native) ===');
    refServer = await startReferenceRespServer({
      host: '127.0.0.1',
      port: 0,
      clangBin: CLANG_BIN,
    });
    const refConformance = await runRespConformance({
      host: refServer.host,
      port: refServer.port,
      expectNoble: false,
    });
    assert.equal(refConformance.ok, true);
    assert.equal(refConformance.passed, 13);
    const refBenchmark = await runRespBenchmark({
      host: refServer.host,
      port: refServer.port,
    });
    assert.equal(refBenchmark.ok, true);
    await refServer.stop();
    const refMeta = {
      binary_bytes: refServer.binaryBytes,
      compile_ms: refServer.compileMs,
      cold_start_to_first_pong_ms: refServer.coldStartToFirstPongMs,
    };
    refServer = null;

    console.log(
      `  [OK] Native Linux C ref: ${refMeta.binary_bytes} bytes | cold_start_to_first_pong=${refMeta.cold_start_to_first_pong_ms} ms | conformance=${refConformance.passed}/${refConformance.total} PASS`,
    );
    console.log(
      `  [OK] Native Linux C Single-Op: PING p50=${refBenchmark.ping_single.p50_us}us p99=${refBenchmark.ping_single.p99_us}us | SET p50=${refBenchmark.set_single.p50_us}us | GET p50=${refBenchmark.get_single.p50_us}us`,
    );
    console.log(
      `  [OK] Native Linux C Pipelined: P=16 SET=${refBenchmark.set_pipe16.ops_per_sec} req/s GET=${refBenchmark.get_pipe16.ops_per_sec} req/s | P=64 SET=${refBenchmark.set_pipe64.ops_per_sec} req/s GET=${refBenchmark.get_pipe64.ops_per_sec} req/s`,
    );

    // ========================================================================
    // Write Canonical HW-53 Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-hw53-live-resp-unikernel-receipt/v1',
      milestone: 'GPU-HW-53',
      status: 'PASS',
      generated_at_utc: new Date().toISOString(),
      total_wall_ms: Number((performance.now() - tStart).toFixed(2)),
      host_environment: {
        kvm_available: true,
        qemu_version: qemuVer,
        transport_note:
          'Noble unikernel runs in full bare-metal QEMU KVM (no Linux, no BIOS, no libc) behind QEMU userspace SLIRP NAT (`-netdev user,hostfwd=...` + `virtio-net-pci` legacy BAR0 polling), whereas the native Linux C reference runs directly over host kernel loopback (`127.0.0.1`) with zero hypervisor/VM-exit/SLIRP NAT translation overhead.',
      },
      provenance_chain: {
        zero_unverified_payload_code: true,
        k1_resp_wire_ctrl_scan: {
          fn_name: k1Cert.fn_name,
          text_size_bytes: k1Cert.text_size_bytes,
          text_blake3: k1Cert.text_blake3,
          ssa_blake3: k1Cert.ssa_blake3,
          axioms: k1Cert.axioms,
          native_axioms_count: 0,
          nanoda_passed: k1Cert.nanoda_passed,
          nanoda_declarations_checked: k1Cert.nanoda_declarations_checked,
          leanchecker_paranoid_passed: k1Cert.leanchecker_paranoid_passed,
        },
        k5_utf8_high_ascii_scan: {
          fn_name: k5Cert.fn_name,
          text_size_bytes: k5Cert.text_size_bytes,
          text_blake3: k5Cert.text_blake3,
          ssa_blake3: k5Cert.ssa_blake3,
          axioms: k5Cert.axioms,
          native_axioms_count: 0,
          nanoda_passed: k5Cert.nanoda_passed,
          nanoda_declarations_checked: k5Cert.nanoda_declarations_checked,
          leanchecker_paranoid_passed: k5Cert.leanchecker_paranoid_passed,
        },
      },
      unikernel_elf: {
        mode: buildJ.mode,
        elf_size_bytes: buildJ.elf_audit.elf_size_bytes,
        elf_size_budget_bytes: MAX_RESP_UNIKERNEL_ELF_BYTES,
        elf_blake3: buildJ.elf_audit.elf_blake3,
        pvh_phys32_entry_hex: buildJ.elf_audit.pvh_phys32_entry_hex,
        wx_segments_count: buildJ.elf_audit.wx_segments_count,
        verified_section_vaddr_hex: buildJ.elf_audit.verified_section_vaddr_hex,
        pt_load_segments: buildJ.elf_audit.pt_load_segments,
        llvm_readelf_audit: readelfAudit,
      },
      live_unikernel_qemu_kvm: {
        boot: {
          cold_boot_to_ready_ms: vmReadyMs,
          cold_boot_to_first_pong_ms: coldBootToFirstPongMs,
          ready_telemetry: vmReadyJson,
        },
        conformance: {
          ok: vmConformance.ok,
          passed: vmConformance.passed,
          total: vmConformance.total,
          info: vmConformance.info,
          checks: vmConformance.checks,
        },
        benchmark: vmBenchmark,
        clean_shutdown: {
          qemu_exit_code: exitRes.code,
          shutdown_telemetry: vmShutdown,
        },
        fail_closed_tamper_control: {
          diagnostic_mode: 'tamper-rx-hash',
          event: tamperEv.event,
          k1_hash_match: tamperEv.k1_hash_match,
          executed_verified_kernels: tamperEv.executed_verified_kernels,
          never_opened_network: true,
          wall_ms: tamperRun.wall_ms,
        },
      },
      reference_native_linux_c: {
        compiler: CLANG_BIN,
        flags: ['-std=c11', '-O3', '-march=native'],
        binary_bytes: refMeta.binary_bytes,
        compile_ms: refMeta.compile_ms,
        cold_start_to_first_pong_ms: refMeta.cold_start_to_first_pong_ms,
        conformance: {
          ok: refConformance.ok,
          passed: refConformance.passed,
          total: refConformance.total,
        },
        benchmark: refBenchmark,
      },
      side_by_side_summary: {
        noble_unikernel_elf_bytes: buildJ.elf_audit.elf_size_bytes,
        native_linux_c_binary_bytes: refMeta.binary_bytes,
        noble_cold_boot_to_ready_ms: vmReadyMs,
        noble_cold_boot_to_first_pong_ms: coldBootToFirstPongMs,
        native_cold_start_to_first_pong_ms: refMeta.cold_start_to_first_pong_ms,
        noble_ping_p50_us: vmBenchmark.ping_single.p50_us,
        noble_ping_p99_us: vmBenchmark.ping_single.p99_us,
        native_ping_p50_us: refBenchmark.ping_single.p50_us,
        native_ping_p99_us: refBenchmark.ping_single.p99_us,
        noble_set_p50_us: vmBenchmark.set_single.p50_us,
        noble_get_p50_us: vmBenchmark.get_single.p50_us,
        native_set_p50_us: refBenchmark.set_single.p50_us,
        native_get_p50_us: refBenchmark.get_single.p50_us,
        noble_pipe16_set_ops_s: vmBenchmark.set_pipe16.ops_per_sec,
        noble_pipe16_get_ops_s: vmBenchmark.get_pipe16.ops_per_sec,
        native_pipe16_set_ops_s: refBenchmark.set_pipe16.ops_per_sec,
        native_pipe16_get_ops_s: refBenchmark.get_pipe16.ops_per_sec,
        noble_pipe64_set_ops_s: vmBenchmark.set_pipe64.ops_per_sec,
        noble_pipe64_get_ops_s: vmBenchmark.get_pipe64.ops_per_sec,
        native_pipe64_set_ops_s: refBenchmark.set_pipe64.ops_per_sec,
        native_pipe64_get_ops_s: refBenchmark.get_pipe64.ops_per_sec,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
    console.log(`\n=== GPU-HW-53 PASS — Receipt written to ${RECEIPT_PATH} ===`);
    console.log(
      `  ELF=${receipt.unikernel_elf.elf_size_bytes}B (< 80 KB, 0 W+X) | boot->READY=${vmReadyMs}ms | boot->PONG=${coldBootToFirstPongMs}ms | conformance=13/13 | k1_calls=${vmShutdown.k1_calls} k1_ctrl_bytes=${vmShutdown.k1_ctrl_bytes} cmds=${vmShutdown.cmds_served}`,
    );
  } finally {
    if (vm) {
      await vm.kill();
    }
    if (refServer) {
      await refServer.stop();
    }
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
