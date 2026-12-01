#!/usr/bin/env bun
/**
 * GPU-HW-52: Bare-Metal x86_64 PVH Direct-Boot Noble Unikernel
 *            in Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM
 *
 * Zero Linux, Zero BIOS, Zero GRUB, Zero libc, Zero dlopen:
 * - End-to-end provenance chain: emit-avx512-pcc -> prove-mem-btv (avx512-unbounded)
 *   -> verify-mem-pcc (--independent-kernel: nanoda_bin + leanchecker-paranoid, 0 native axioms!)
 *   -> build-unikernel (strict W^X ELF64 < 64 KB + XEN_ELFNOTE_PHYS32_ENTRY type=18)
 * - Live bare-metal boot #1: Cloud Hypervisor 54.0 (--kernel <elf>)
 * - Live bare-metal boot #2: QEMU 11.1.2 KVM (-enable-kvm -cpu host -kernel <elf>)
 * - Hardware 4 KB W^X page tables (CR0.WP=1, EFER.NXE=1), 5x P=0 guard pages,
 *   in-guest BLAKE3 RX self-check, Ring-0 XCR0=0xE7 AVX-512BW execution of K1 & full-u8 K5
 * - 4 live fail-closed security & hardware fault controls:
 *   1. Ring-0 W^X write #PF (vector 14, write fault on .text.noble_verified)
 *   2. Ring-0 P=0 guard-page read #PF (vector 14, non-present fault on input_guard_hi)
 *   3. In-guest RX BLAKE3 tamper gate (IN_GUEST_RX_HASH_MISMATCH, 0 verified kernels executed)
 *   4. Host build-unikernel 1-bit tamper rejection (E_UNIKERNEL_TEXT_HASH_MISMATCH)
 *
 * Generates:
 *   verification/gpu-lower/receipts/hw52-pvh-unikernel-receipt.json
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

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
const BOUNDARY_LENGTHS = [0, 1, 7, 31, 32, 63, 64, 65, 127, 128, 129, 4096];
const ONE_MB = 1048576;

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
  'hw52-pvh-unikernel-receipt.json'
);

const KERNELS = [
  {
    id: 'K1_resp_wire_ctrl_scan',
    fn_name: 'resp_wire_ctrl_scan',
    matched_bytes: [10, 13, 36, 42, 43, 45, 58],
    workload: 'resp',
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
    oracleCount(buf) {
      let c = 0;
      for (let i = 0; i < buf.length; i++) {
        const b = buf[i];
        if (b === 10 || b === 13 || b === 36 || b === 42 || b === 43 || b === 45 || b === 58) c++;
      }
      return c;
    },
  },
  {
    id: 'K5_utf8_high_ascii_scan',
    fn_name: 'utf8_high_ascii_scan',
    matched_bytes: [36, 65, 90, 126, 194, 240, 255],
    workload: 'utf8',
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
    oracleCount(buf) {
      let c = 0;
      for (let i = 0; i < buf.length; i++) {
        const b = buf[i];
        if (b === 36 || b === 65 || b === 90 || b === 126 || b === 194 || b === 240 || b === 255) {
          c++;
        }
      }
      return c;
    },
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

function generateRespWireBuffer(len) {
  const buf = Buffer.alloc(len);
  const pats = [
    Buffer.from('$5\r\nhello\r\n'),
    Buffer.from('+OK\r\n'),
    Buffer.from(':42\r\n'),
    Buffer.from('-ERR bad\r\n'),
    Buffer.from('$11\r\nworld_value\r\n'),
    Buffer.from('*3\r\n$3\r\nSET\r\n$3\r\nkey\r\n$5\r\nvalue\r\n'),
  ];
  let pos = 0;
  let rng = 0x12345678 >>> 0;
  while (pos < len) {
    rng = (Math.imul(rng, 1664525) + 1013904223) >>> 0;
    const p = pats[(rng >>> 24) % pats.length];
    const take = Math.min(p.length, len - pos);
    p.copy(buf, pos, 0, take);
    pos += take;
  }
  return buf;
}

function generateUtf8FullU8Buffer(len) {
  const buf = Buffer.alloc(len);
  const pats = [
    Buffer.from([0x24, 0x41, 0x5a, 0x7e, 0xc2, 0xa9, 0xf0, 0x9f, 0x98, 0x80, 0xff]),
    Buffer.from([0x00, 0x40, 0x5b, 0x7f, 0x80, 0xc3, 0xa9, 0xf1, 0x80, 0xfe, 0x61]),
    Buffer.from('AZ~hello$world'),
    Buffer.from([0xc2, 0xb5, 0xf0, 0x90, 0x80, 0x80, 0xff, 0xfe, 0x7e, 0x41, 0x5a, 0x20]),
    Buffer.from([0x10, 0x20, 0x30, 0x42, 0x59, 0x7d, 0x90, 0xa0, 0xb0, 0xd0, 0xe0, 0xef]),
    Buffer.from([0x24, 0x39, 0x41, 0x62, 0x5a, 0x7e, 0xc2, 0x80, 0xf0, 0x9f, 0xff, 0x0a]),
  ];
  let pos = 0;
  let rng = 0x87654321 >>> 0;
  while (pos < len) {
    rng = (Math.imul(rng, 1664525) + 1013904223) >>> 0;
    const p = pats[(rng >>> 24) % pats.length];
    const take = Math.min(p.length, len - pos);
    p.copy(buf, pos, 0, take);
    pos += take;
  }
  return buf;
}

function measureHostTscGhz(workDir) {
  const srcPath = path.join(workDir, 'tsc_cal.c');
  const binPath = path.join(workDir, 'tsc_cal');
  fs.writeFileSync(
    srcPath,
    `#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stdio.h>
#include <time.h>
static inline uint64_t rdtsc_s(void) {
  uint32_t lo = 0, hi = 0;
  __asm__ volatile("lfence\\n\\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
  return ((uint64_t)hi << 32) | (uint64_t)lo;
}
int main(void) {
  struct timespec a, b, sl = {0, 50000000};
  clock_gettime(CLOCK_MONOTONIC_RAW, &a);
  uint64_t t0 = rdtsc_s();
  nanosleep(&sl, NULL);
  uint64_t t1 = rdtsc_s();
  clock_gettime(CLOCK_MONOTONIC_RAW, &b);
  double ns = (double)(b.tv_sec - a.tv_sec) * 1e9 + (double)(b.tv_nsec - a.tv_nsec);
  printf("%.6f\\n", (double)(t1 - t0) / ns);
  return 0;
}
`,
    'utf8'
  );
  const comp = runCmd(CLANG_BIN, ['-O2', srcPath, '-o', binPath]);
  assert.equal(comp.status, 0, `Failed compiling TSC calibrator: ${comp.stderr}`);
  const run = runCmd(binPath, []);
  assert.equal(run.status, 0, `Failed running TSC calibrator: ${run.stderr}`);
  const ghz = Number(run.stdout.trim());
  assert.ok(Number.isFinite(ghz) && ghz > 0.5 && ghz < 10.0, `Unexpected calibrated TSC GHz: ${run.stdout}`);
  return ghz;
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
    /Xen/.test(nt.stdout) && /0x00000012|Unknown note type:\s*\(0x00000012\)|PHYS32_ENTRY/i.test(nt.stdout);
  assert.ok(hasXenNote, `llvm-readelf -n did not confirm Xen type 0x12 PVH note:\n${nt.stdout}`);

  const verifiedSecLine = sh.stdout
    .split('\n')
    .find((l) => l.includes('.text.noble_verified'));
  assert.ok(verifiedSecLine, `Missing .text.noble_verified section in:\n${sh.stdout}`);
  assert.ok(/\bAX\b/.test(verifiedSecLine), `.text.noble_verified must be AX (not W): ${verifiedSecLine}`);

  return {
    pt_load_lines: loadLines,
    wx_pt_load_count: wxLoads.length,
    xen_pvh_note_confirmed: hasXenNote,
    verified_section_line: verifiedSecLine.trim(),
  };
}

function bootCloudHypervisor(elfPath, label) {
  const res = runCmd(
    CLOUD_HYPERVISOR_BIN,
    ['--kernel', elfPath, '--cpus', 'boot=1', '--memory', 'size=128M', '--serial', 'tty', '--console', 'off'],
    { timeout: 15000, killSignal: 'SIGKILL' }
  );
  assert.equal(
    res.signal,
    null,
    `Cloud Hypervisor (${label}) timed out or died by signal ${res.signal}\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`
  );
  return res;
}

function bootQemuKvm(elfPath, label) {
  const res = runCmd(
    QEMU_BIN,
    ['-enable-kvm', '-cpu', 'host', '-m', '128M', '-nographic', '-no-reboot', '-kernel', elfPath],
    { timeout: 15000, killSignal: 'SIGKILL' }
  );
  assert.equal(
    res.signal,
    null,
    `QEMU KVM (${label}) timed out or died by signal ${res.signal}\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`
  );
  return res;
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
  throw new Error(
    `Missing JSON event "${expectedEvent}" in ${label} serial output:\n${serialOut}`
  );
}

function verifyBootReport(report, oracles, k1B3, k5B3, tscGhz, label) {
  assert.equal(report.ring, 0, `${label}: expected Ring 0`);
  assert.equal(report.cr0_pg, 1, `${label}: CR0.PG must be 1`);
  assert.equal(report.cr0_wp, 1, `${label}: CR0.WP must be 1`);
  assert.equal(report.efer_lme, 1, `${label}: EFER.LME must be 1`);
  assert.equal(report.efer_nxe, 1, `${label}: EFER.NXE must be 1`);
  assert.equal(report.xcr0.toLowerCase(), '0xe7', `${label}: XCR0 must be 0xe7`);
  assert.equal(report.cpuid.popcnt, true);
  assert.equal(report.cpuid.osxsave, true);
  assert.equal(report.cpuid.avx2, true);
  assert.equal(report.cpuid.avx512f, true);
  assert.equal(report.cpuid.avx512bw, true);
  assert.equal(report.wx_4kb_pagetables, true);
  assert.equal(report.guard_pages_p0, 5);
  assert.equal(report.in_guest_rx_hash_verified, true);
  assert.equal(report.in_guest_k1_rx_blake3, k1B3, `${label}: in-guest K1 RX BLAKE3 mismatch`);
  assert.equal(report.in_guest_k5_rx_blake3, k5B3, `${label}: in-guest K5 RX BLAKE3 mismatch`);
  assert.equal(report.all_preconds_ok, true);
  assert.equal(report.all_out_stats_match, true);
  assert.deepEqual(report.boundary_lengths, BOUNDARY_LENGTHS);
  assert.deepEqual(report.k1_boundary_counts, oracles.k1_boundary, `${label}: K1 boundary mismatch`);
  assert.deepEqual(report.k5_boundary_counts, oracles.k5_boundary, `${label}: K5 boundary mismatch`);
  assert.equal(report.k1_1mb_count, oracles.k1_1mb, `${label}: K1 1MB mismatch`);
  assert.equal(report.k5_1mb_count, oracles.k5_1mb, `${label}: K5 1MB mismatch`);

  const k1BytesPerCycle = Number((ONE_MB / report.k1_1mb_cycles_avg).toFixed(2));
  const k5BytesPerCycle = Number((ONE_MB / report.k5_1mb_cycles_avg).toFixed(2));
  const k1GbPerSec = Number(((ONE_MB / 1e9) / (report.k1_1mb_cycles_avg / (tscGhz * 1e9))).toFixed(2));
  const k5GbPerSec = Number(((ONE_MB / 1e9) / (report.k5_1mb_cycles_avg / (tscGhz * 1e9))).toFixed(2));
  return {
    k1_bytes_per_cycle: k1BytesPerCycle,
    k5_bytes_per_cycle: k5BytesPerCycle,
    k1_est_gb_s: k1GbPerSec,
    k5_est_gb_s: k5GbPerSec,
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

  const chVer = runCmd(CLOUD_HYPERVISOR_BIN, ['--version']).stdout.trim();
  const qemuVer = runCmd(QEMU_BIN, ['--version']).stdout.split('\n')[0].trim();

  // Compute exact JS oracle answers for all 12 boundary lengths + 1 MB
  const oracles = {
    k1_boundary: BOUNDARY_LENGTHS.map((n) => KERNELS[0].oracleCount(generateRespWireBuffer(n))),
    k5_boundary: BOUNDARY_LENGTHS.map((n) => KERNELS[1].oracleCount(generateUtf8FullU8Buffer(n))),
    k1_1mb: KERNELS[0].oracleCount(generateRespWireBuffer(ONE_MB)),
    k5_1mb: KERNELS[1].oracleCount(generateUtf8FullU8Buffer(ONE_MB)),
  };

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw52_pvh_unikernel_'));
  const tscGhz = measureHostTscGhz(workDir);
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  const verifyEnv = { ...process.env, NOBLE_PCC_CACHE_DIR: privateCacheDir };

  try {
    // ========================================================================
    // PART 1: End-to-End Provenance Chain (emit -> prove -> nanoda_bin verify)
    // ========================================================================
    console.log('\n=== [Part 1] End-to-End Provenance Chain (K1 + Full-u8 K5 -> nanoda_bin) ===');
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
        { env: verifyEnv }
      );
      assert.equal(emitRes.status, 0, `emit-avx512-pcc(${kernel.id}) failed:\n${emitRes.stdout}\n${emitRes.stderr}`);
      const emitJ = parseJsonOrThrow(emitRes.stdout, `emit-avx512-pcc(${kernel.id})`);
      assert.equal(emitJ.compiled, true);
      assert.equal(emitJ.requires_avx512bw, true);
      assert.equal(emitJ.full_u8_range, true);
      assert.equal(emitJ.text_size_bytes, 283);

      const proveRes = runCmd(
        NOBLE_PCC_BIN,
        [
          'prove-mem-btv',
          '--elf', rawSoPath,
          '--ssa', ssaPath,
          '--fn', kernel.fn_name,
          '--proof-mode', 'avx512-unbounded',
          '--proof-dir', PROOF_DIR,
          '--lean-bin', LEAN_BIN,
          '--out-elf', pccSoPath,
        ],
        { env: verifyEnv }
      );
      assert.equal(proveRes.status, 0, `prove-mem-btv(${kernel.id}) failed:\n${proveRes.stdout}\n${proveRes.stderr}`);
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
          '--elf', pccSoPath,
          '--expected-ssa', ssaPath,
          '--fn', kernel.fn_name,
          '--proof-mode', 'avx512-unbounded',
          '--independent-kernel',
          '--expected-olean-blake3', pinnedOleanCsv,
          '--require-pinned-oleans',
          '--proof-dir', PROOF_DIR,
          '--lean-bin', LEAN_BIN,
        ],
        { env: verifyEnv }
      );
      assert.equal(verifyRes.status, 0, `verify-mem-pcc(${kernel.id}) failed:\n${verifyRes.stdout}\n${verifyRes.stderr}`);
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
        PINNED_LEANCHECKER_PARANOID_435_SHA256
      );

      certified[kernel.id] = {
        fn_name: kernel.fn_name,
        raw_so_path: rawSoPath,
        pcc_so_path: pccSoPath,
        text_size_bytes: verifyJ.text_size_bytes,
        text_file_offset: verifyJ.text_file_offset,
        text_blake3: verifyJ.text_blake3,
        ssa_blake3: verifyJ.ssa_blake3,
        axioms: verifyJ.independent_kernel_recheck.axioms,
        nanoda_passed: verifyJ.independent_kernel_recheck.nanoda_passed,
        nanoda_declarations_checked: verifyJ.independent_kernel_recheck.nanoda_declarations_checked,
        leanchecker_paranoid_passed: verifyJ.independent_kernel_recheck.leanchecker_paranoid_passed,
      };
      console.log(
        `  [OK] ${kernel.id}: 283B AVX-512BW, nanoda_bin PASS (${verifyJ.independent_kernel_recheck.nanoda_declarations_checked} decls, 0 native axioms), text_blake3=${verifyJ.text_blake3.slice(0, 16)}...`
      );
    }

    const k1Cert = certified.K1_resp_wire_ctrl_scan;
    const k5Cert = certified.K5_utf8_high_ascii_scan;

    // ========================================================================
    // PART 2: Build Strict W^X PVH Unikernel ELF (< 64 KB) + llvm-readelf Audit
    // ========================================================================
    console.log('\n=== [Part 2] Build Bare-Metal PVH Unikernel ELF + llvm-readelf Audit ===');
    const unikernelElfPath = path.join(workDir, 'noble-unikernel.elf');
    const buildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--k1-pcc', k1Cert.pcc_so_path,
      '--k1-expected-blake3', k1Cert.text_blake3,
      '--k5-pcc', k5Cert.pcc_so_path,
      '--k5-expected-blake3', k5Cert.text_blake3,
      '--output', unikernelElfPath,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(buildRes.status, 0, `build-unikernel failed:\n${buildRes.stdout}\n${buildRes.stderr}`);
    const buildJ = parseJsonOrThrow(buildRes.stdout, 'build-unikernel');
    assert.equal(buildJ.built, true);
    assert.ok(buildJ.elf_audit.elf_size_bytes < 65536, `ELF too large: ${buildJ.elf_audit.elf_size_bytes}`);
    assert.equal(buildJ.elf_audit.wx_segments_count, 0);
    assert.equal(buildJ.elf_audit.pt_note_found, true);
    assert.equal(buildJ.elf_audit.verified_k1_exact_match, true);
    assert.equal(buildJ.elf_audit.verified_k5_exact_match, true);

    const readelfAudit = inspectElfWithReadelf(unikernelElfPath);
    console.log(
      `  [OK] noble-unikernel.elf: ${buildJ.elf_audit.elf_size_bytes} bytes (< 64 KB), 0 W+X segments, Xen PVH entry=${buildJ.elf_audit.pvh_phys32_entry_hex}, .text.noble_verified=${buildJ.elf_audit.verified_section_vaddr_hex}`
    );

    // ========================================================================
    // PART 3: Live Bare-Metal Boot #1 — Cloud Hypervisor 54.0
    // ========================================================================
    console.log('\n=== [Part 3] Live Bare-Metal Boot #1 — Cloud Hypervisor 54.0 (Zero Linux!) ===');
    const chBoot = bootCloudHypervisor(unikernelElfPath, 'normal');
    const chReport = extractPrefixedJson(chBoot.stdout, 'NOBLE_UNIKERNEL_OK:', 'Cloud Hypervisor normal');
    const chPerf = verifyBootReport(
      chReport,
      oracles,
      k1Cert.text_blake3,
      k5Cert.text_blake3,
      tscGhz,
      'Cloud Hypervisor'
    );
    console.log(
      `  [OK] Cloud Hypervisor exited status=${chBoot.status} in ${chBoot.wall_ms} ms | Ring 0 | CR0.WP=${chReport.cr0_wp} EFER.NXE=${chReport.efer_nxe} XCR0=${chReport.xcr0}`
    );
    console.log(
      `       K1 1MB=${chReport.k1_1mb_count} (${chReport.k1_1mb_cycles_avg} cyc, ${chPerf.k1_bytes_per_cycle} B/cyc, ~${chPerf.k1_est_gb_s} GB/s @ ${tscGhz.toFixed(2)} GHz TSC)`
    );
    console.log(
      `       K5 1MB=${chReport.k5_1mb_count} (${chReport.k5_1mb_cycles_avg} cyc, ${chPerf.k5_bytes_per_cycle} B/cyc, ~${chPerf.k5_est_gb_s} GB/s @ ${tscGhz.toFixed(2)} GHz TSC)`
    );

    // ========================================================================
    // PART 4: Live Bare-Metal Boot #2 — QEMU 11.1.2 KVM (EXACT SAME ELF!)
    // ========================================================================
    console.log('\n=== [Part 4] Live Bare-Metal Boot #2 — QEMU 11.1.2 KVM (Exact Same ELF!) ===');
    const qemuBoot = bootQemuKvm(unikernelElfPath, 'normal');
    const qemuReport = extractPrefixedJson(qemuBoot.stdout, 'NOBLE_UNIKERNEL_OK:', 'QEMU KVM normal');
    const qemuPerf = verifyBootReport(
      qemuReport,
      oracles,
      k1Cert.text_blake3,
      k5Cert.text_blake3,
      tscGhz,
      'QEMU KVM'
    );
    assert.deepEqual(qemuReport.k1_boundary_counts, chReport.k1_boundary_counts);
    assert.deepEqual(qemuReport.k5_boundary_counts, chReport.k5_boundary_counts);
    assert.equal(qemuReport.k1_1mb_count, chReport.k1_1mb_count);
    assert.equal(qemuReport.k5_1mb_count, chReport.k5_1mb_count);
    console.log(
      `  [OK] QEMU KVM exited status=${qemuBoot.status} in ${qemuBoot.wall_ms} ms | 100% bit-exact parity with Cloud Hypervisor & JS oracle!`
    );
    console.log(
      `       K1 1MB=${qemuReport.k1_1mb_count} (${qemuReport.k1_1mb_cycles_avg} cyc, ${qemuPerf.k1_bytes_per_cycle} B/cyc, ~${qemuPerf.k1_est_gb_s} GB/s)`
    );
    console.log(
      `       K5 1MB=${qemuReport.k5_1mb_count} (${qemuReport.k5_1mb_cycles_avg} cyc, ${qemuPerf.k5_bytes_per_cycle} B/cyc, ~${qemuPerf.k5_est_gb_s} GB/s)`
    );

    // ========================================================================
    // PART 5: 4 Live Fail-Closed Security & Hardware Fault Controls
    // ========================================================================
    console.log('\n=== [Part 5] 4 Live Fail-Closed Security & Hardware Fault Controls ===');

    // Control 1: Live Ring-0 Hardware W^X #PF on .text.noble_verified
    const wxFaultElf = path.join(workDir, 'noble-wx-write-fault.elf');
    const wxBuild = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--k1-pcc', k1Cert.pcc_so_path,
      '--k1-expected-blake3', k1Cert.text_blake3,
      '--k5-pcc', k5Cert.pcc_so_path,
      '--k5-expected-blake3', k5Cert.text_blake3,
      '--diagnostic-mode', 'wx-write-fault',
      '--output', wxFaultElf,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(wxBuild.status, 0, `build wx-write-fault failed:\n${wxBuild.stdout}\n${wxBuild.stderr}`);
    const wxBuildJ = parseJsonOrThrow(wxBuild.stdout, 'build wx-write-fault');
    const wxDiagVerifiedVaddrHex =
      wxBuildJ.verified_text_vaddr || wxBuildJ.elf_audit.verified_section_vaddr_hex;
    const wxDiagVerifiedVaddrNum = BigInt(wxDiagVerifiedVaddrHex);
    const wxCh = bootCloudHypervisor(wxFaultElf, 'wx-write-fault');
    const wxChEv = extractEventJson(wxCh.stdout, 'HARDWARE_FAULT', 'Cloud Hypervisor wx-write-fault');
    assert.equal(wxChEv.vector, 14);
    assert.ok((wxChEv.err_code & 0x1) !== 0, 'W^X #PF must be protection violation (P=1)');
    assert.ok((wxChEv.err_code & 0x2) !== 0, 'W^X #PF must be write fault (W=1)');
    assert.equal(BigInt(wxChEv.cr2), wxDiagVerifiedVaddrNum);
    assert.equal(wxChEv.cr2.toLowerCase(), wxChEv.noble_verified_rx_addr.toLowerCase());
    assert.equal(wxChEv.cr0_wp, 1);
    assert.equal(wxChEv.executed_verified_kernels, 0);

    const wxQemu = bootQemuKvm(wxFaultElf, 'wx-write-fault');
    const wxQemuEv = extractEventJson(wxQemu.stdout, 'HARDWARE_FAULT', 'QEMU wx-write-fault');
    assert.equal(wxQemuEv.vector, 14);
    assert.ok((wxQemuEv.err_code & 0x3) === 0x3);
    assert.equal(BigInt(wxQemuEv.cr2), wxDiagVerifiedVaddrNum);
    assert.equal(wxQemuEv.cr2.toLowerCase(), wxQemuEv.noble_verified_rx_addr.toLowerCase());
    assert.equal(wxQemuEv.executed_verified_kernels, 0);
    console.log(
      `  [PASS] Control 1 (Ring-0 W^X Write #PF): vector=${wxChEv.vector}, err_code=${wxChEv.err_code}, cr2=${wxChEv.cr2} == diagnostic .text.noble_verified (${wxDiagVerifiedVaddrHex}) (CH ${wxCh.wall_ms}ms, QEMU ${wxQemu.wall_ms}ms)`
    );

    // Control 2: Live Ring-0 Hardware P=0 Guard-Page #PF on input_guard_hi
    const guardFaultElf = path.join(workDir, 'noble-guard-read-fault.elf');
    const guardBuild = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--k1-pcc', k1Cert.pcc_so_path,
      '--k1-expected-blake3', k1Cert.text_blake3,
      '--k5-pcc', k5Cert.pcc_so_path,
      '--k5-expected-blake3', k5Cert.text_blake3,
      '--diagnostic-mode', 'guard-read-fault',
      '--output', guardFaultElf,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(guardBuild.status, 0, `build guard-read-fault failed:\n${guardBuild.stdout}\n${guardBuild.stderr}`);
    const guardCh = bootCloudHypervisor(guardFaultElf, 'guard-read-fault');
    const guardChEv = extractEventJson(guardCh.stdout, 'HARDWARE_FAULT', 'Cloud Hypervisor guard-read-fault');
    assert.equal(guardChEv.vector, 14);
    assert.equal(guardChEv.err_code & 0x1, 0, 'Guard #PF must be non-present page (P=0)');
    assert.equal(guardChEv.cr2.toLowerCase(), guardChEv.input_guard_hi.toLowerCase());
    assert.equal(guardChEv.executed_verified_kernels, 0);

    const guardQemu = bootQemuKvm(guardFaultElf, 'guard-read-fault');
    const guardQemuEv = extractEventJson(guardQemu.stdout, 'HARDWARE_FAULT', 'QEMU guard-read-fault');
    assert.equal(guardQemuEv.vector, 14);
    assert.equal(guardQemuEv.err_code & 0x1, 0);
    assert.equal(guardQemuEv.cr2.toLowerCase(), guardQemuEv.input_guard_hi.toLowerCase());
    assert.equal(guardQemuEv.executed_verified_kernels, 0);
    console.log(
      `  [PASS] Control 2 (Ring-0 P=0 Guard Read #PF): vector=${guardChEv.vector}, err_code=${guardChEv.err_code}, cr2=${guardChEv.cr2} == input_guard_hi (CH ${guardCh.wall_ms}ms, QEMU ${guardQemu.wall_ms}ms)`
    );

    // Control 3: Live In-Guest RX BLAKE3 Tamper Gate
    const tamperElf = path.join(workDir, 'noble-tamper-rx-hash.elf');
    const tamperBuild = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--k1-pcc', k1Cert.pcc_so_path,
      '--k1-expected-blake3', k1Cert.text_blake3,
      '--k5-pcc', k5Cert.pcc_so_path,
      '--k5-expected-blake3', k5Cert.text_blake3,
      '--diagnostic-mode', 'tamper-rx-hash',
      '--output', tamperElf,
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.equal(tamperBuild.status, 0, `build tamper-rx-hash failed:\n${tamperBuild.stdout}\n${tamperBuild.stderr}`);
    const tamperCh = bootCloudHypervisor(tamperElf, 'tamper-rx-hash');
    const tamperChEv = extractEventJson(
      tamperCh.stdout,
      'IN_GUEST_RX_HASH_MISMATCH',
      'Cloud Hypervisor tamper-rx-hash'
    );
    assert.equal(tamperChEv.k1_hash_match, false);
    assert.equal(tamperChEv.k5_hash_match, true);
    assert.equal(tamperChEv.executed_verified_kernels, 0);
    assert.notEqual(tamperChEv.actual_k1_blake3, tamperChEv.expected_k1_blake3);

    const tamperQemu = bootQemuKvm(tamperElf, 'tamper-rx-hash');
    const tamperQemuEv = extractEventJson(
      tamperQemu.stdout,
      'IN_GUEST_RX_HASH_MISMATCH',
      'QEMU tamper-rx-hash'
    );
    assert.equal(tamperQemuEv.k1_hash_match, false);
    assert.equal(tamperQemuEv.executed_verified_kernels, 0);
    console.log(
      `  [PASS] Control 3 (In-Guest RX BLAKE3 Tamper Gate): IN_GUEST_RX_HASH_MISMATCH, executed_verified_kernels=0 (CH ${tamperCh.wall_ms}ms, QEMU ${tamperQemu.wall_ms}ms)`
    );

    // Control 4: Host build-unikernel 1-bit K1.pcc.so Tamper Rejection (+ unproved .so check)
    const mutatedK1Path = path.join(workDir, 'K1_tampered_1bit.pcc.so');
    const k1Buf = Buffer.from(fs.readFileSync(k1Cert.pcc_so_path));
    k1Buf[k1Cert.text_file_offset] ^= 0x01;
    fs.writeFileSync(mutatedK1Path, k1Buf);

    const hostTamperRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--k1-pcc', mutatedK1Path,
      '--k1-expected-blake3', k1Cert.text_blake3,
      '--k5-pcc', k5Cert.pcc_so_path,
      '--k5-expected-blake3', k5Cert.text_blake3,
      '--output', path.join(workDir, 'should_not_exist.elf'),
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.notEqual(hostTamperRes.status, 0, 'Host build-unikernel must reject 1-bit tampered K1.pcc.so');
    const hostTamperJ = parseJsonOrThrow(hostTamperRes.stdout, 'host tamper rejection');
    assert.equal(hostTamperJ.built, false);
    assert.equal(hostTamperJ.error_code, 'E_UNIKERNEL_TEXT_HASH_MISMATCH');
    assert.equal(fs.existsSync(path.join(workDir, 'should_not_exist.elf')), false);

    // Bonus check: raw unproved .so rejected with E_UNIKERNEL_UNVERIFIED_PAYLOAD
    const hostUnprovedRes = runCmd(NOBLE_LOWER_BIN, [
      'build-unikernel',
      '--k1-pcc', k1Cert.raw_so_path,
      '--k1-expected-blake3', k1Cert.text_blake3,
      '--k5-pcc', k5Cert.pcc_so_path,
      '--k5-expected-blake3', k5Cert.text_blake3,
      '--output', path.join(workDir, 'should_not_exist_unproved.elf'),
      '--clang', CLANG_BIN,
      '--lld', LLD_BIN,
    ]);
    assert.notEqual(hostUnprovedRes.status, 0);
    const hostUnprovedJ = parseJsonOrThrow(hostUnprovedRes.stdout, 'host unproved rejection');
    assert.equal(hostUnprovedJ.built, false);
    assert.equal(hostUnprovedJ.error_code, 'E_UNIKERNEL_UNVERIFIED_PAYLOAD');
    console.log(
      `  [PASS] Control 4 (Host build-unikernel Tamper Rejection): 1-bit flip -> ${hostTamperJ.error_code}; unproved .so -> ${hostUnprovedJ.error_code}`
    );

    // ========================================================================
    // Write Canonical Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-hw52-pvh-unikernel-receipt/v1',
      milestone: 'GPU-HW-52',
      status: 'PASS',
      generated_at_utc: new Date().toISOString(),
      total_wall_ms: Number((performance.now() - tStart).toFixed(2)),
      host_environment: {
        kvm_available: true,
        cloud_hypervisor_version: chVer,
        qemu_version: qemuVer,
        tsc_nominal_ghz: Number(tscGhz.toFixed(3)),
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
        elf_size_bytes: buildJ.elf_audit.elf_size_bytes,
        under_64kb: buildJ.elf_audit.elf_size_bytes < 65536,
        elf_blake3: buildJ.elf_audit.elf_blake3,
        pvh_phys32_entry_hex: buildJ.elf_audit.pvh_phys32_entry_hex,
        verified_section_vaddr_hex: buildJ.elf_audit.verified_section_vaddr_hex,
        wx_segments_count: buildJ.elf_audit.wx_segments_count,
        pt_load_segments: buildJ.elf_audit.pt_load_segments,
        llvm_readelf_audit: readelfAudit,
      },
      live_boots: {
        cloud_hypervisor: {
          exit_status: chBoot.status,
          boot_to_exit_wall_ms: chBoot.wall_ms,
          guest_report: chReport,
          bare_metal_throughput: chPerf,
        },
        qemu_kvm: {
          exit_status: qemuBoot.status,
          boot_to_exit_wall_ms: qemuBoot.wall_ms,
          guest_report: qemuReport,
          bare_metal_throughput: qemuPerf,
        },
        cross_hypervisor_bit_exact_parity: true,
      },
      security_controls: {
        control_1_ring0_wx_write_pf: {
          passed: true,
          diagnostic_verified_text_vaddr_hex: wxDiagVerifiedVaddrHex,
          cloud_hypervisor: { wall_ms: wxCh.wall_ms, event: wxChEv },
          qemu_kvm: { wall_ms: wxQemu.wall_ms, event: wxQemuEv },
        },
        control_2_ring0_p0_guard_read_pf: {
          passed: true,
          cloud_hypervisor: { wall_ms: guardCh.wall_ms, event: guardChEv },
          qemu_kvm: { wall_ms: guardQemu.wall_ms, event: guardQemuEv },
        },
        control_3_in_guest_rx_blake3_tamper_gate: {
          passed: true,
          cloud_hypervisor: { wall_ms: tamperCh.wall_ms, event: tamperChEv },
          qemu_kvm: { wall_ms: tamperQemu.wall_ms, event: tamperQemuEv },
        },
        control_4_host_build_tamper_rejection: {
          passed: true,
          tampered_1bit_error_code: hostTamperJ.error_code,
          unproved_so_error_code: hostUnprovedJ.error_code,
        },
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
    console.log(`\n=== GPU-HW-52 PASS: Wrote receipt to ${RECEIPT_PATH} ===`);
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('GPU-HW-52 FAILED:', err);
  process.exit(1);
});
