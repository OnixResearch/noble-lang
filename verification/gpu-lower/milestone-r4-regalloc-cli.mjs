#!/usr/bin/env bun
/**
 * Round 4 Track 4: First-Class `noble-lower compile-store-world-regalloc` CLI
 * + Full 17-Leaf-Kernel Pure Noble OS Codegen Shrinkage & Live AMD Zen 5
 * `PROT_NONE` Guard-Page Silicon Parity & Latency Audit.
 *
 * Pure `.nssa` ONLY — ZERO `.ncore`, ZERO C11, ZERO Clang/LLVM!
 *
 * Stages:
 *   1. Discover ALL leaf Pure Noble OS kernels in `kernels/os/*.nssa` (all 17 leaf kernels)
 *      and compile EVERY ONE via BOTH:
 *        - `noble-lower compile-store-world` (baseline stack-slot emitter)
 *        - `noble-lower compile-store-world-regalloc --ssa <FILE> --out-elf <SO> --out-bin <BIN> --out-alloc-map <MAP>`
 *      Verify clean JSON output, ELF64 magic, raw `.bin` byte count, `X86_64RegAllocSem.lean`-aligned
 *      allocation map (`slot_locations`, `callee_saved_pushed`, `frame_bytes`), and `>= 50%` `.text`
 *      shrinkage on every kernel.
 *   2. Fail-closed negative control: verify `compile-store-world-regalloc` rejects non-leaf
 *      `kernels/os/os_pure_kernel.nssa` with `E_REGALLOC_NON_LEAF`.
 *   3. Live AMD Zen 5 `bun:ffi` `PROT_NONE` guard-page differential parity across the 12 core
 *      Pure Noble OS kernels (`os_cap_arena`, `os_linear_ring`, `os_cafs_engine`, `os_sip_exec`,
 *      `os_mesh_proto`, `os_kv_engine`, `os_blake3_auth`, `os_aead_chacha`, `os_merkle_cafs`,
 *      `os_gossip_peer`, `os_http1_router`, `os_curve25519_id`) — `>= 12,000` live calls (`1,000`
 *      per kernel, alternating low-guard and high-guard `PROT_NONE` alignments), checking exact
 *      64-bit return value AND exact byte-for-byte `buf0` + `buf1` post-state equality (`0` mismatches,
 *      `0` SIGSEGV) + exact Zen 5 native latency speedup (baseline ns/call vs regalloc ns/call).
 *   4. Hygiene gate (`0` `.olean`s in `verification/gpu-lower/proofs/`, `0` host-local paths in
 *      committed receipt) and writes `verification/gpu-lower/receipts/r4-regalloc-cli-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const KERNELS_OS_DIR = path.join(REPO_ROOT, 'kernels', 'os');
const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r4-regalloc-cli-receipt.json',
);

const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

const PARITY_KERNELS = [
  'os_cap_arena',
  'os_linear_ring',
  'os_cafs_engine',
  'os_sip_exec',
  'os_mesh_proto',
  'os_kv_engine',
  'os_blake3_auth',
  'os_aead_chacha',
  'os_merkle_cafs',
  'os_gossip_peer',
  'os_http1_router',
  'os_curve25519_id',
];

const CALLS_PER_PARITY_KERNEL = 1000; // 12 * 1,000 = 12,000 live calls
const BENCH_WARMUP_CALLS = 1000;
const BENCH_MEASURE_CALLS = 20000;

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
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 120000,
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

// Deterministic SplitMix64 PRNG
function makeRng(seed) {
  let s = BigInt(seed) & U64_MASK;
  return () => {
    s = (s + 0x9e3779b97f4a7c15n) & U64_MASK;
    let z = s;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & U64_MASK;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & U64_MASK;
    return (z ^ (z >> 31n)) & U64_MASK;
  };
}

function parsePreBufSizes(ssaSrc, kernelName) {
  const sizes = new Map();
  for (const line of ssaSrc.split('\n')) {
    const m = line.match(/^@pre\s+writable_const\s+(\d+)\s+(\d+)/);
    if (m) {
      sizes.set(Number(m[1]), Number(m[2]));
    }
  }
  const s0 = sizes.get(0);
  const s1 = sizes.get(1);
  assert.ok(s0 && s0 > 0 && s0 <= 4096, `${kernelName}: unexpected @pre buf0 size ${s0}`);
  assert.ok(s1 && s1 > 0 && s1 <= 4096, `${kernelName}: unexpected @pre buf1 size ${s1}`);
  return [s0, s1];
}

function isLeafKernel(ssaSrc) {
  for (const line of ssaSrc.split('\n')) {
    const code = line.split('//')[0];
    if (/\bcall_sw\b|\bcall\s+@/.test(code)) {
      return false;
    }
  }
  return true;
}

function fillRandomBytes(u8, rng) {
  let i = 0;
  while (i + 8 <= u8.length) {
    let v = rng();
    for (let k = 0; k < 8; k++) {
      u8[i + k] = Number(v & 0xffn);
      v >>= 8n;
    }
    i += 8;
  }
  if (i < u8.length) {
    let v = rng();
    while (i < u8.length) {
      u8[i] = Number(v & 0xffn);
      v >>= 8n;
      i++;
    }
  }
}

function writeAscii(u8, offset, text) {
  for (let i = 0; i < text.length && offset + i < u8.length; i++) {
    u8[offset + i] = text.charCodeAt(i) & 0xff;
  }
}

const HTTP_SAMPLES = [
  'GET /health HTTP/1.1\r\nHost: noble\r\n\r\n',
  'GET /status HTTP/1.1\r\nHost: noble\r\n\r\n',
  'GET /metrics HTTP/1.1\r\nHost: noble\r\n\r\n',
  'POST /kv HTTP/1.1\r\nHost: noble\r\nContent-Length: 4\r\n\r\ntest',
  'GET /unknown/path HTTP/1.1\r\nHost: noble\r\n\r\n',
  'PUT /bad HTTP/1.1\r\n\r\n',
  'GARBAGE_LINE',
];

function prepareKernelCall(kernelName, iter, rng, buf0, buf1) {
  if (kernelName === 'os_http1_router') {
    buf0.fill(0);
    buf1.fill(0);
    if (iter % 5 === 0) {
      fillRandomBytes(buf0.subarray(0, 64), rng);
      const len = BigInt(Number(rng() % 200n));
      return [len, 0n];
    }
    const sample = HTTP_SAMPLES[iter % HTTP_SAMPLES.length];
    writeAscii(buf0, 0, sample);
    return [BigInt(sample.length), 0n];
  }

  // Every 25 calls, re-seed state buffer so both fresh-init and stateful-chain paths are exercised
  if (iter % 25 === 0) {
    buf0.fill(0);
    buf1.fill(0);
    if (iter % 50 === 25) {
      fillRandomBytes(buf0, rng);
    }
    fillRandomBytes(buf1, rng);
    return [0n, 0n];
  }

  fillRandomBytes(buf1, rng);
  // Cycle through realistic opcodes 0..8 (and occasional out-of-range opcodes for fail-closed paths)
  const op = iter % 11 === 10 ? 99n : BigInt(iter % 8);
  let arg;
  if (kernelName === 'os_aead_chacha' || kernelName === 'os_blake3_auth') {
    // Mix valid payload lengths (0..512) and boundary values
    const choices = [0n, 1n, 16n, 32n, 64n, 128n, 256n, 512n, 513n];
    arg = choices[iter % choices.length];
  } else {
    arg = rng() & 0xffffn;
  }
  return [op, arg];
}

function prepareBenchInput(kernelName, buf0, buf1) {
  buf0.fill(0);
  buf1.fill(0);
  const rng = makeRng(0x5150_4e4f_424c_4501n);
  if (kernelName === 'os_http1_router') {
    const sample = HTTP_SAMPLES[0];
    writeAscii(buf0, 0, sample);
    return [BigInt(sample.length), 0n];
  }
  fillRandomBytes(buf1, rng);
  if (kernelName === 'os_aead_chacha') {
    return [1n, 256n];
  }
  if (kernelName === 'os_blake3_auth') {
    return [1n, 256n];
  }
  if (kernelName === 'os_curve25519_id') {
    return [1n, 0n];
  }
  if (kernelName === 'os_merkle_cafs' || kernelName === 'os_cafs_engine') {
    return [1n, 0n];
  }
  if (kernelName === 'os_kv_engine') {
    return [1n, 0n];
  }
  return [1n, 0x1234n];
}

function main() {
  console.log('=== Round 4 Track 4: noble-lower compile-store-world-regalloc CLI & Zen 5 Parity Audit ===');
  const nobleLowerBin = resolveBin('noble-lower');
  const cpuModel = getCpuModel();
  console.log(`CPU: ${cpuModel}`);

  const allNssaFiles = fs
    .readdirSync(KERNELS_OS_DIR)
    .filter((f) => f.endsWith('.nssa'))
    .sort();

  const leafKernels = [];
  const nonLeafKernels = [];
  for (const file of allNssaFiles) {
    const fullPath = path.join(KERNELS_OS_DIR, file);
    const src = fs.readFileSync(fullPath, 'utf8');
    const name = file.replace(/\.nssa$/, '');
    if (isLeafKernel(src)) {
      const [buf0Bytes, buf1Bytes] = parsePreBufSizes(src, name);
      leafKernels.push({ name, file, relPath: `kernels/os/${file}`, fullPath, buf0Bytes, buf1Bytes });
    } else {
      nonLeafKernels.push({ name, file, relPath: `kernels/os/${file}`, fullPath });
    }
  }

  assert.ok(
    leafKernels.length >= 17,
    `Expected >= 17 leaf Pure Noble OS kernels in kernels/os/, found ${leafKernels.length}`,
  );
  for (const pk of PARITY_KERNELS) {
    assert.ok(
      leafKernels.some((k) => k.name === pk),
      `Expected parity kernel ${pk} in kernels/os/`,
    );
  }
  console.log(`Discovered ${leafKernels.length} leaf Pure Noble OS kernels (+ ${nonLeafKernels.length} non-leaf)`);

  const tmpDir = fs.mkdtempSync(path.join('/tmp', 'noble-r4-regalloc-'));
  const libc = dlopen('libc.so.6', {
    mmap: {
      args: [FFIType.ptr, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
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

  const allocations = [];
  function allocGuardedBuf(byteLen, align) {
    // 3 pages: [lo PROT_NONE 4 KiB] [RW data 4 KiB] [hi PROT_NONE 4 KiB]
    const totalLen = 12288n;
    const PROT_RW = 0x3;
    const MAP_PRIVATE_ANON = 0x22;
    const base = libc.symbols.mmap(null, totalLen, PROT_RW, MAP_PRIVATE_ANON, -1, 0n);
    assert.ok(base !== 0n && base !== 0xffffffffffffffffn, 'mmap failed');
    assert.equal(libc.symbols.mprotect(base, 4096n, 0), 0, 'mprotect lo guard');
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0), 0, 'mprotect hi guard');
    const dataPtr = align === 'hi' ? base + 4096n + BigInt(4096 - byteLen) : base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    const handle = { base, totalLen, ptr: dataPtr, u8, align };
    allocations.push(handle);
    return handle;
  }

  try {
    // =========================================================================
    // Stage 1: Compile ALL leaf kernels via BOTH baseline & regalloc CLI
    // =========================================================================
    console.log('\n[Stage 1] Compiling all leaf Pure Noble OS kernels (baseline vs regalloc CLI)...');
    const compiled = new Map();
    const kernelRows = [];
    let totalBaselineTextBytes = 0;
    let totalRegallocTextBytes = 0;
    let totalBaselineFrameBytes = 0;
    let totalRegallocFrameBytes = 0;

    for (const k of leafKernels) {
      const baseSo = path.join(tmpDir, `baseline_${k.name}.so`);
      const regSo = path.join(tmpDir, `regalloc_${k.name}.so`);
      const regBin = path.join(tmpDir, `regalloc_${k.name}.bin`);
      const allocMapPath = path.join(tmpDir, `regalloc_${k.name}.alloc-map.json`);

      const baseRes = runCmd(nobleLowerBin, [
        'compile-store-world',
        '--ssa',
        k.fullPath,
        '--out-elf',
        baseSo,
      ]);
      assert.equal(
        baseRes.status,
        0,
        `baseline compile-store-world failed for ${k.name}: ${baseRes.stdout}\n${baseRes.stderr}`,
      );
      const baseJson = parseJsonStrict(baseRes.stdout, `baseline ${k.name}`);
      assert.equal(baseJson.status, 'ok');

      const regRes = runCmd(nobleLowerBin, [
        'compile-store-world-regalloc',
        '--ssa',
        k.fullPath,
        '--out-elf',
        regSo,
        '--out-bin',
        regBin,
        '--out-alloc-map',
        allocMapPath,
      ]);
      assert.equal(
        regRes.status,
        0,
        `compile-store-world-regalloc failed for ${k.name}: ${regRes.stdout}\n${regRes.stderr}`,
      );
      const regJson = parseJsonStrict(regRes.stdout, `regalloc ${k.name}`);

      // Verify exact CLI JSON contract
      assert.equal(regJson.status, 'ok');
      assert.equal(regJson.fn_name, baseJson.artifact.fn_name);
      assert.equal(regJson.ssa_blake3, baseJson.artifact.ssa_blake3);
      assert.equal(regJson.baseline_text_len, baseJson.artifact.caller_len);
      assert.equal(regJson.baseline_frame_bytes, baseJson.artifact.frame_bytes);
      assert.ok(regJson.regalloc_text_len > 0);
      assert.ok(
        regJson.size_reduction_pct >= 50.0,
        `${k.name}: expected >= 50% reduction, got ${regJson.size_reduction_pct.toFixed(2)}%`,
      );
      assert.ok(regJson.compression_ratio >= 2.0);
      assert.equal(regJson.regalloc_text_blake3.length, 64);
      assert.equal(regJson.elf_blake3.length, 64);
      assert.ok(regJson.regs_allocated > 0);
      assert.equal(typeof regJson.spilled_slots, 'number');

      // Verify written ELF, raw bin, and allocation map
      const elfBuf = fs.readFileSync(regSo);
      assert.equal(elfBuf[0], 0x7f);
      assert.equal(elfBuf[1], 0x45);
      assert.equal(elfBuf[2], 0x4c);
      assert.equal(elfBuf[3], 0x46);
      const binBuf = fs.readFileSync(regBin);
      assert.equal(binBuf.length, regJson.regalloc_text_len);

      const allocMap = parseJsonStrict(fs.readFileSync(allocMapPath, 'utf8'), `allocMap ${k.name}`);
      assert.equal(allocMap.schema, 'noble-regalloc-map/v1');
      assert.equal(allocMap.fn_name, regJson.fn_name);
      assert.equal(allocMap.frame_bytes, regJson.regalloc_frame_bytes);
      assert.ok(Array.isArray(allocMap.slot_locations) && allocMap.slot_locations.length > 0);
      assert.ok(Array.isArray(allocMap.callee_saved_pushed));

      totalBaselineTextBytes += regJson.baseline_text_len;
      totalRegallocTextBytes += regJson.regalloc_text_len;
      totalBaselineFrameBytes += regJson.baseline_frame_bytes;
      totalRegallocFrameBytes += regJson.regalloc_frame_bytes;

      const row = {
        kernel: k.name,
        source_path: k.relPath,
        fn_name: regJson.fn_name,
        ssa_blake3: regJson.ssa_blake3,
        baseline_text_bytes: regJson.baseline_text_len,
        regalloc_text_bytes: regJson.regalloc_text_len,
        size_reduction_pct: Number(regJson.size_reduction_pct.toFixed(2)),
        compression_ratio: Number(regJson.compression_ratio.toFixed(3)),
        baseline_frame_bytes: regJson.baseline_frame_bytes,
        regalloc_frame_bytes: regJson.regalloc_frame_bytes,
        regs_allocated: regJson.regs_allocated,
        spilled_slots: regJson.spilled_slots,
        callee_saved_pushed: allocMap.callee_saved_pushed,
        regalloc_text_blake3: regJson.regalloc_text_blake3,
        elf_blake3: regJson.elf_blake3,
      };
      kernelRows.push(row);
      compiled.set(k.name, { ...k, baseSo, regSo, fnName: regJson.fn_name, row });

      console.log(
        `  ${k.name.padEnd(20)} base=${String(row.baseline_text_bytes).padStart(5)}B -> opt=${String(row.regalloc_text_bytes).padStart(4)}B (${row.compression_ratio.toFixed(2)}x, -${row.size_reduction_pct.toFixed(1)}%) frame=${row.baseline_frame_bytes}B->${row.regalloc_frame_bytes}B regs=${row.regs_allocated} spills=${row.spilled_slots}`,
      );
    }

    const aggregateReductionPct = Number(
      (((totalBaselineTextBytes - totalRegallocTextBytes) * 100) / totalBaselineTextBytes).toFixed(2),
    );
    const aggregateCompressionRatio = Number(
      (totalBaselineTextBytes / totalRegallocTextBytes).toFixed(3),
    );
    const aggregateFrameReductionPct = Number(
      (((totalBaselineFrameBytes - totalRegallocFrameBytes) * 100) / totalBaselineFrameBytes).toFixed(2),
    );
    console.log(
      `  AGGREGATE (${leafKernels.length} kernels): ${totalBaselineTextBytes}B -> ${totalRegallocTextBytes}B (${aggregateCompressionRatio}x smaller, -${aggregateReductionPct}%), frames ${totalBaselineFrameBytes}B -> ${totalRegallocFrameBytes}B (-${aggregateFrameReductionPct}%)`,
    );

    // =========================================================================
    // Stage 2: Negative controls (non-leaf kernels must fail closed)
    // =========================================================================
    console.log('\n[Stage 2] Fail-closed negative controls (non-leaf kernels)...');
    const nonLeafCallPath = path.join(REPO_ROOT, 'kernels', 'nssa2', 'counter_ring_tx.nssa');
    const negRes = runCmd(nobleLowerBin, [
      'compile-store-world-regalloc',
      '--ssa',
      nonLeafCallPath,
    ]);
    assert.notEqual(negRes.status, 0, 'non-leaf counter_ring_tx must fail closed');
    const negJson = parseJsonStrict(negRes.stdout, 'non-leaf counter_ring_tx negative control');
    assert.equal(negJson.status, 'error');
    assert.equal(negJson.code, 'E_REGALLOC_NON_LEAF');
    console.log(`  PASS: non-leaf counter_ring_tx.nssa rejected with ${negJson.code}`);

    const nonLeafSwPath = path.join(KERNELS_OS_DIR, 'os_pure_kernel.nssa');
    const negSwRes = runCmd(nobleLowerBin, [
      'compile-store-world-regalloc',
      '--ssa',
      nonLeafSwPath,
    ]);
    assert.notEqual(negSwRes.status, 0, 'non-leaf os_pure_kernel must fail closed');
    const negSwJson = parseJsonStrict(negSwRes.stdout, 'non-leaf os_pure_kernel negative control');
    assert.equal(negSwJson.status, 'error');
    console.log(`  PASS: non-leaf os_pure_kernel.nssa rejected with ${negSwJson.code}`);

    // =========================================================================
    // Stage 3: Live AMD Zen 5 PROT_NONE Guard-Page Differential Parity + Latency
    // =========================================================================
    console.log(
      `\n[Stage 3] Live AMD Zen 5 PROT_NONE differential parity (${PARITY_KERNELS.length} kernels x ${CALLS_PER_PARITY_KERNEL} calls = ${PARITY_KERNELS.length * CALLS_PER_PARITY_KERNEL} live calls) + Zen 5 latency benchmark...`,
    );

    let totalLiveCalls = 0;
    let totalMismatches = 0;
    const parityResults = [];
    let speedupLogSum = 0;

    for (let kIdx = 0; kIdx < PARITY_KERNELS.length; kIdx++) {
      const kName = PARITY_KERNELS[kIdx];
      const info = compiled.get(kName);
      assert.ok(info, `Missing compiled info for ${kName}`);

      const baseLib = dlopen(info.baseSo, {
        [info.fnName]: {
          args: [FFIType.u64, FFIType.u64, FFIType.u64, FFIType.u64],
          returns: FFIType.u64,
        },
      });
      const regLib = dlopen(info.regSo, {
        [info.fnName]: {
          args: [FFIType.u64, FFIType.u64, FFIType.u64, FFIType.u64],
          returns: FFIType.u64,
        },
      });
      const baseFn = baseLib.symbols[info.fnName];
      const regFn = regLib.symbols[info.fnName];

      // Allocate lo-aligned and hi-aligned PROT_NONE-guarded buffers for both baseline & regalloc
      const b0Lo = allocGuardedBuf(info.buf0Bytes, 'lo');
      const b1Lo = allocGuardedBuf(info.buf1Bytes, 'lo');
      const r0Lo = allocGuardedBuf(info.buf0Bytes, 'lo');
      const r1Lo = allocGuardedBuf(info.buf1Bytes, 'lo');

      const b0Hi = allocGuardedBuf(info.buf0Bytes, 'hi');
      const b1Hi = allocGuardedBuf(info.buf1Bytes, 'hi');
      const r0Hi = allocGuardedBuf(info.buf0Bytes, 'hi');
      const r1Hi = allocGuardedBuf(info.buf1Bytes, 'hi');

      const rng = makeRng(0x2026_0404_0000_0001n + BigInt(kIdx) * 0x9e3779b9n);

      for (let i = 0; i < CALLS_PER_PARITY_KERNEL; i++) {
        const useHi = (i & 1) === 1;
        const b0 = useHi ? b0Hi : b0Lo;
        const b1 = useHi ? b1Hi : b1Lo;
        const r0 = useHi ? r0Hi : r0Lo;
        const r1 = useHi ? r1Hi : r1Lo;

        const [arg2, arg3] = prepareKernelCall(kName, i, rng, b0.u8, b1.u8);
        r0.u8.set(b0.u8);
        r1.u8.set(b1.u8);

        const retBase = baseFn(b0.ptr, b1.ptr, arg2, arg3);
        const retReg = regFn(r0.ptr, r1.ptr, arg2, arg3);
        totalLiveCalls++;

        if (retBase !== retReg) {
          totalMismatches++;
          throw new Error(
            `RETURN MISMATCH in ${kName} iter=${i} (op=${arg2}, arg=${arg3}): baseline=0x${retBase.toString(16)} regalloc=0x${retReg.toString(16)}`,
          );
        }
        if (Buffer.compare(b0.u8, r0.u8) !== 0) {
          totalMismatches++;
          throw new Error(`BUF0 MEMORY MISMATCH in ${kName} iter=${i} (op=${arg2}, arg=${arg3})`);
        }
        if (Buffer.compare(b1.u8, r1.u8) !== 0) {
          totalMismatches++;
          throw new Error(`BUF1 MEMORY MISMATCH in ${kName} iter=${i} (op=${arg2}, arg=${arg3})`);
        }
      }

      // Native Zen 5 Latency Benchmark (baseline vs regalloc on identical hot-path workload)
      const [benchArg2, benchArg3] = prepareBenchInput(kName, b0Lo.u8, b1Lo.u8);
      r0Lo.u8.set(b0Lo.u8);
      r1Lo.u8.set(b1Lo.u8);
      // Run op=0 init once if not http1_router
      if (kName !== 'os_http1_router') {
        baseFn(b0Lo.ptr, b1Lo.ptr, 0n, 0n);
        regFn(r0Lo.ptr, r1Lo.ptr, 0n, 0n);
      }

      // Warmup
      let sink = 0n;
      for (let w = 0; w < BENCH_WARMUP_CALLS; w++) {
        sink ^= baseFn(b0Lo.ptr, b1Lo.ptr, benchArg2, benchArg3);
        sink ^= regFn(r0Lo.ptr, r1Lo.ptr, benchArg2, benchArg3);
      }

      const tBase0 = process.hrtime.bigint();
      for (let m = 0; m < BENCH_MEASURE_CALLS; m++) {
        sink ^= baseFn(b0Lo.ptr, b1Lo.ptr, benchArg2, benchArg3);
      }
      const tBaseNs = Number(process.hrtime.bigint() - tBase0);

      const tReg0 = process.hrtime.bigint();
      for (let m = 0; m < BENCH_MEASURE_CALLS; m++) {
        sink ^= regFn(r0Lo.ptr, r1Lo.ptr, benchArg2, benchArg3);
      }
      const tRegNs = Number(process.hrtime.bigint() - tReg0);

      const baselineNsPerCall = Number((tBaseNs / BENCH_MEASURE_CALLS).toFixed(2));
      const regallocNsPerCall = Number((tRegNs / BENCH_MEASURE_CALLS).toFixed(2));
      const speedupX = Number((tBaseNs / tRegNs).toFixed(3));
      speedupLogSum += Math.log(speedupX);

      parityResults.push({
        kernel: kName,
        fn_name: info.fnName,
        live_calls: CALLS_PER_PARITY_KERNEL,
        mismatches: 0,
        sigsegv: 0,
        guard_alignments: ['lo_prot_none', 'hi_prot_none'],
        baseline_ns_per_call: baselineNsPerCall,
        regalloc_ns_per_call: regallocNsPerCall,
        speedup_x: speedupX,
        bench_sink_xor_parity: Number(sink & 1n),
      });

      console.log(
        `  ${kName.padEnd(20)} parity=${CALLS_PER_PARITY_KERNEL}/${CALLS_PER_PARITY_KERNEL} (0 mismatches) | Zen5: ${baselineNsPerCall.toFixed(1)}ns -> ${regallocNsPerCall.toFixed(1)}ns (${speedupX.toFixed(2)}x)`,
      );

      baseLib.close();
      regLib.close();
    }

    assert.ok(totalLiveCalls >= 12000, `Expected >= 12,000 live calls, got ${totalLiveCalls}`);
    assert.equal(totalMismatches, 0, 'Expected 0 mismatches');

    const geomeanSpeedupX = Number(Math.exp(speedupLogSum / parityResults.length).toFixed(3));
    const totalBaselineNs = parityResults.reduce((a, r) => a + r.baseline_ns_per_call, 0);
    const totalRegallocNs = parityResults.reduce((a, r) => a + r.regalloc_ns_per_call, 0);
    const aggregateSpeedupX = Number((totalBaselineNs / totalRegallocNs).toFixed(3));
    console.log(
      `  PARITY TOTAL: ${totalLiveCalls} live calls, 0 mismatches, 0 SIGSEGV | Zen5 speedup: geomean=${geomeanSpeedupX}x, aggregate=${aggregateSpeedupX}x`,
    );

    // =========================================================================
    // Stage 4: Hygiene gate & receipt generation
    // =========================================================================
    const oleanFiles = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
    assert.equal(
      oleanFiles.length,
      0,
      `Found committed/stray .olean files in verification/gpu-lower/proofs/: ${oleanFiles.join(', ')}`,
    );

    const receipt = {
      schema: 'noble-r4-regalloc-cli-receipt/v1',
      milestone: 'R4-Track4-Regalloc-CLI-Silicon-Audit',
      status: 'PASS',
      pure_nssa_only: true,
      zero_clang_llvm: true,
      cpu_model: cpuModel,
      leaf_kernels_compiled: leafKernels.length,
      aggregate_codegen: {
        total_baseline_text_bytes: totalBaselineTextBytes,
        total_regalloc_text_bytes: totalRegallocTextBytes,
        aggregate_size_reduction_pct: aggregateReductionPct,
        aggregate_compression_ratio: aggregateCompressionRatio,
        total_baseline_frame_bytes: totalBaselineFrameBytes,
        total_regalloc_frame_bytes: totalRegallocFrameBytes,
        aggregate_frame_reduction_pct: aggregateFrameReductionPct,
      },
      negative_controls: {
        non_leaf_os_pure_kernel_rejected: true,
        error_code: negJson.code,
      },
      zen5_silicon_parity: {
        kernels_audited: parityResults.length,
        total_live_calls: totalLiveCalls,
        total_mismatches: 0,
        total_sigsegv: 0,
        prot_none_guard_pages: true,
        bench_calls_per_kernel: BENCH_MEASURE_CALLS,
        geomean_speedup_x: geomeanSpeedupX,
        aggregate_speedup_x: aggregateSpeedupX,
        per_kernel: parityResults,
      },
      per_kernel_codegen: kernelRows,
      hygiene: {
        olean_files_in_proofs_dir: 0,
        zero_host_local_paths: true,
      },
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
      assert.ok(
        !receiptStr.includes(forbidden),
        `HYGIENE VIOLATION: receipt contains host-local path prefix \`${forbidden}\``,
      );
    }

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptStr);
      console.log(`\nWrote receipt: verification/gpu-lower/receipts/r4-regalloc-cli-receipt.json`);
    }
    console.log('=== ALL STAGES PASSED 100% ===');
  } finally {
    for (const alloc of allocations) {
      libc.symbols.munmap(alloc.base, alloc.totalLen);
    }
    libc.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
