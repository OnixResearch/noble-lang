#!/usr/bin/env bun
/**
 * Milestone R4 Track 1:
 * Pure Noble SSA Verified 2D Framebuffer Compositor + `gpu:` Capability-Gated Compute Scheme
 * (`kernels/os/os_gpu_compositor.nssa`, `os_gpu_compositor_exec`).
 *
 * End-to-End 3-Stage Verification Harness:
 *   - Stage 1: Compile directly to x86-64 ELF64 via `noble-lower compile-store-world`
 *              (0 Clang/LLVM, `<= 4,096 B` `.text` — single 4 KiB W^X RX page).
 *   - Stage 2: Independently prove down to exact loader-view machine bytes via
 *              `noble-pcc verify-store-world-pcc --independent-kernel --olean-dir /tmp/noble-r4-gpu-oleans`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3: Live AMD Zen 5 `bun:ffi` direct W^X RX execution with `PROT_NONE` guard pages flush
 *              against `%disp` (4096 B) and `%io` (64 B) in both `hi` and `lo` alignments:
 *              `5,000` live calls verified bit-for-bit against an independent pure-JS reference model:
 *                * OOB rejection (`-90` `ERR_FB_OOB`) with zero state mutation
 *                * Cross-SIP pixel isolation (`-30` `ERR_CAP_DENIED`) with zero pixel tampering
 *                * Exact RGBA32 rectangle compositing at `1088 + (row*16 + col)*4`
 *                * `gpu:` `CAP_EXEC (0x08)` enforcement (`-30`) + bounds (`-90`) + deterministic tensor step
 *                * Surface snapshot migration + zero split-brain ownership transfer
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r4-gpu-display-receipt.json
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_gpu_compositor.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r4-gpu-display-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;
const U32_MASK = 0xffffffffn;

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

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(PERMITTED_AXIOMS.has(ax), `${label}: forbidden axiom ${ax}`);
  }
}

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, BigInt(val) & U64_MASK, true);
}

function readU32LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getUint32(off, true);
}

function writeU32LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint32(off, Number(BigInt(val) & U32_MASK) >>> 0, true);
}

class SplitMix64 {
  constructor(seed) {
    this.state = BigInt(seed) & U64_MASK;
  }
  nextU64() {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & U64_MASK;
    let z = this.state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & U64_MASK;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & U64_MASK;
    return (z ^ (z >> 31n)) & U64_MASK;
  }
  nextInt(maxExclusive) {
    return Number(this.nextU64() % BigInt(maxExclusive));
  }
}

// ============================================================================
// Independent Pure-JS Reference Model: `os_gpu_compositor_exec`
// ============================================================================

function refGpuCompositorExec(disp, io, op, arg) {
  const opU = BigInt(op) & U64_MASK;
  const argU = BigInt(arg) & U64_MASK;

  const a0 = readU64LE(io, 0);
  const a1 = readU64LE(io, 8);
  const a2 = readU64LE(io, 16);
  const a3 = readU64LE(io, 24);
  const a4 = readU64LE(io, 32);
  const a5 = readU64LE(io, 40);
  const a6 = readU64LE(io, 48);
  const a7 = readU64LE(io, 56);

  const idOk = a0 < 8n;
  const slotOff = Number((a0 << 6n) & 0x1c0n);
  const surfBase = 64 + slotOff;
  const jobBase = 576 + slotOff;

  if (opU === 1n) {
    // CREATE_SURFACE
    const x = a2;
    const y = a3;
    const w = a4;
    const h = a5;
    const valid =
      idOk &&
      x < 16n &&
      y < 16n &&
      w >= 1n &&
      w <= 16n &&
      h >= 1n &&
      h <= 16n &&
      x + w <= 16n &&
      y + h <= 16n;
    if (!valid) return -90n;

    const prevAct = readU64LE(disp, surfBase + 0);
    const prevOwn = readU64LE(disp, surfBase + 8);
    if (prevAct !== 0n && prevOwn !== a1) return -30n;

    writeU64LE(disp, 0, 16n);
    writeU64LE(disp, 8, 16n);
    if (prevAct === 0n) {
      writeU64LE(disp, 16, (readU64LE(disp, 16) + 1n) & U64_MASK);
    }
    writeU64LE(disp, surfBase + 0, 1n);
    writeU64LE(disp, surfBase + 8, a1);
    writeU64LE(disp, surfBase + 16, x);
    writeU64LE(disp, surfBase + 24, y);
    writeU64LE(disp, surfBase + 32, w);
    writeU64LE(disp, surfBase + 40, h);
    writeU64LE(disp, surfBase + 48, a6 & U32_MASK);
    writeU64LE(disp, surfBase + 56, a7);
    return 0n;
  }

  if (opU === 2n) {
    // UPDATE_AND_COMPOSITE (%arg = caller_sip)
    const active = readU64LE(disp, surfBase + 0);
    const owner = readU64LE(disp, surfBase + 8);
    if (!idOk || active !== 1n || owner !== argU) return -30n;

    const sx = readU64LE(disp, surfBase + 16);
    const sy = readU64LE(disp, surfBase + 24);
    const sw = readU64LE(disp, surfBase + 32);
    const sh = readU64LE(disp, surfBase + 40);
    const newRgba = a1 & U32_MASK;

    writeU64LE(disp, surfBase + 48, newRgba);
    writeU64LE(disp, 40, (readU64LE(disp, 40) + 1n) & U64_MASK);

    for (let r = 0n; r < sh; r++) {
      const row = (sy + r) & U64_MASK;
      for (let c = 0n; c < sw; c++) {
        const col = (sx + c) & U64_MASK;
        const pixOff = Number((((row << 4n) + col) << 2n) & 0x3fcn);
        writeU32LE(disp, 1088 + pixOff, newRgba);
      }
    }
    return (sw * sh) & U64_MASK;
  }

  if (opU === 3n) {
    // SUBMIT_GPU_JOB
    const capMask = a2;
    if ((capMask & 0x08n) !== 0x08n) return -30n;
    const tensorElems = a4;
    const costBudget = a6;
    if (
      !idOk ||
      tensorElems < 1n ||
      tensorElems > 4096n ||
      costBudget < 1n ||
      costBudget > 100000n
    ) {
      return -90n;
    }

    const kernelHashLo = a3;
    const inputWord = a5;
    const resultWord = ((inputWord * tensorElems) & U64_MASK) ^ kernelHashLo;

    writeU64LE(disp, jobBase + 0, 2n); // DONE
    writeU64LE(disp, jobBase + 8, a1); // owner_sip
    writeU64LE(disp, jobBase + 16, capMask);
    writeU64LE(disp, jobBase + 24, kernelHashLo);
    writeU64LE(disp, jobBase + 32, tensorElems);
    writeU64LE(disp, jobBase + 40, inputWord);
    writeU64LE(disp, jobBase + 48, resultWord);
    writeU64LE(disp, jobBase + 56, costBudget);

    writeU64LE(disp, 24, (readU64LE(disp, 24) + 1n) & U64_MASK);
    writeU64LE(disp, 32, (readU64LE(disp, 32) + 1n) & U64_MASK);
    return 0n;
  }

  if (opU === 4n) {
    // MIGRATE_SURFACE_SNAPSHOT
    const active = readU64LE(disp, surfBase + 0);
    const owner = readU64LE(disp, surfBase + 8);
    if (!idOk || active !== 1n || owner !== a1) return -30n;

    const mx = readU64LE(disp, surfBase + 16);
    const my = readU64LE(disp, surfBase + 24);
    const mw = readU64LE(disp, surfBase + 32);
    const mh = readU64LE(disp, surfBase + 40);
    const mcol = readU64LE(disp, surfBase + 48);
    const mz = readU64LE(disp, surfBase + 56);

    writeU64LE(io, 16, mx);
    writeU64LE(io, 24, my);
    writeU64LE(io, 32, mw);
    writeU64LE(io, 40, mh);
    writeU64LE(io, 48, mcol);
    writeU64LE(io, 56, mz);
    writeU64LE(disp, surfBase + 8, a2);
    return 0n;
  }

  return -2n;
}

// ============================================================================
// Main Harness
// ============================================================================

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const cpuModel = getCpuModel();

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r4-gpu-work-'));
  const oleanDir = '/tmp/noble-r4-gpu-oleans';
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(oleanDir, { recursive: true });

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

  const mappedRegions = [];
  function mmapOrThrow(len, prot) {
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mappedRegions.push({ ptr: p, len: BigInt(len) });
    return p;
  }

  function allocGuarded(byteLen, align) {
    assert.ok(byteLen <= 4096, 'guarded buffer exceeds single 4 KiB page');
    const base = mmapOrThrow(3 * 4096, 3 /* PROT_READ|PROT_WRITE */);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0 /* PROT_NONE */), 0, 'mprotect lo guard');
    assert.equal(
      libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */),
      0,
      'mprotect hi guard',
    );
    const dataPtr = align === 'hi' ? base + 4096n + BigInt(4096 - byteLen) : base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8, align };
  }

  function mapVerifiedWxPage(verifiedCodeBuf) {
    assert.ok(verifiedCodeBuf.length > 0 && verifiedCodeBuf.length <= 4096);
    const codePage = mmapOrThrow(4096, 3 /* PROT_READ|PROT_WRITE */);
    const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
    codeU8.fill(0xcc); // INT3 trap padding
    codeU8.set(verifiedCodeBuf, 0);
    assert.equal(
      libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */),
      0,
      'mprotect code RX failed',
    );
    return new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  try {
    const stem = 'os_gpu_compositor_exec';
    const elfPath = path.join(tmpDir, `${stem}.so`);
    const witnessPath = path.join(tmpDir, `${stem}.witness.json`);
    const binPath = path.join(tmpDir, `${stem}.bin`);
    const tamperedElfPath = path.join(tmpDir, `${stem}.tampered.so`);

    // ========================================================================
    // Stage 1: `noble-lower compile-store-world` (0 Clang, <= 4,096 B `.text`)
    // ========================================================================
    console.log('\n=== [Stage 1] Compile `kernels/os/os_gpu_compositor.nssa` (0 Clang, <= 4096 B) ===');
    const compRes = runCmd(nobleLowerBin, [
      'compile-store-world',
      '--ssa',
      SSA_PATH,
      '--out-elf',
      elfPath,
      '--out-witness',
      witnessPath,
      '--out-bin',
      binPath,
    ]);
    assert.equal(
      compRes.status,
      0,
      `compile-store-world failed (rc=${compRes.status}):\n${compRes.stderr}\n${compRes.stdout}`,
    );
    const compJson = parseJsonStrict(compRes.stdout, 'compile-store-world');
    assert.equal(compJson.status, 'ok');
    const art = compJson.artifact;
    assert.equal(art.fn_name, stem);
    assert.equal(art.call_site_count, 0);
    assert.ok(
      art.linked_text_len > 0 && art.linked_text_len <= 4096,
      `linked_text_len ${art.linked_text_len} B MUST fit single 4 KiB W^X RX page (<= 4096 B)`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);
    console.log(
      `[Stage 1 PASS] ${stem}: text=${art.linked_text_len} B (<= 4096 B) | stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | ssa_b3=${art.ssa_blake3.slice(0, 16)}... | raw_b3=${art.raw_linked_text_blake3.slice(0, 16)}... | ${compRes.wall_ms} ms`,
    );

    // ========================================================================
    // Stage 2: `noble-pcc verify-store-world-pcc --independent-kernel` + tamper
    // ========================================================================
    console.log(
      '\n=== [Stage 2] Dual-Kernel PCC Proof (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid) ===',
    );
    const pccRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      SSA_PATH,
      '--elf',
      elfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      oleanDir,
      '--independent-kernel',
    ]);
    assert.equal(
      pccRes.status,
      0,
      `verify-store-world-pcc failed (rc=${pccRes.status}):\n${pccRes.stderr}\n${pccRes.stdout}`,
    );
    const pccJson = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc');
    assert.equal(pccJson.status, 'verified');
    assert.equal(pccJson.verified, true);
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccJson.fn_name, stem);
    assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
    assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
    assert.equal(pccJson.linked_text_blake3, art.linked_text_blake3);
    assert.equal(pccJson.linked_text_len, art.linked_text_len);
    assertPureAxioms(pccJson.axioms, stem);
    assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
    assert.equal(pccJson.inclusive_resource_verified, true);
    assert.ok(pccJson.independent_kernel_recheck, 'missing independent_kernel_recheck');
    assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assertPureAxioms(pccJson.independent_kernel_recheck.axioms, `${stem} recheck`);

    const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
    assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0, 'verified hex != raw .bin');

    const pinsCsv = Object.entries(pccJson.authenticated_base_olean_pins || {})
      .map(([mod, hex]) => `${mod}=${hex}`)
      .join(',');
    assert.ok(pinsCsv.length > 0, 'missing authenticated_base_olean_pins');

    // Stage 2b: 1-bit ELF `.text` tamper negative control -> `E_PCC_SW_BYTES_MISMATCH`
    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, 'could not locate raw linked text bytes in ELF');
    const tamperedElf = Buffer.from(origElf);
    const bitFlipOffsetInText = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + bitFlipOffsetInText] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      SSA_PATH,
      '--elf',
      tamperedElfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      oleanDir,
      '--require-pinned-oleans',
      '--expected-olean-blake3',
      pinsCsv,
      '--independent-kernel',
    ]);
    assert.notEqual(negRes.status, 0, '1-bit tampered ELF MUST fail closed!');
    const negJson = parseJsonStrict(negRes.stdout, 'tampered verify-store-world-pcc');
    assert.equal(negJson.verified, false);
    assert.equal(
      negJson.error_code,
      'E_PCC_SW_BYTES_MISMATCH',
      `expected E_PCC_SW_BYTES_MISMATCH, got ${negJson.error_code}`,
    );

    console.log(
      `[Stage 2 PASS] ${stem}: Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | wall=${pccRes.wall_ms} ms | 1-bit ELF tamper rejected (${negJson.error_code}, ${negRes.wall_ms} ms)`,
    );

    // ========================================================================
    // Stage 3: Live AMD Zen 5 `bun:ffi` W^X RX + `PROT_NONE` Fuzz (5,000 calls)
    // ========================================================================
    console.log(
      '\n=== [Stage 3] Live AMD Zen 5 `bun:ffi` PROT_NONE Fuzz: `os_gpu_compositor_exec` (5,000 calls) ===',
    );
    const tLive = performance.now();
    const execKernel = mapVerifiedWxPage(verifiedCodeBuf);

    const dispHi = allocGuarded(4096, 'hi');
    const dispLo = allocGuarded(4096, 'lo');
    const ioHi = allocGuarded(64, 'hi');
    const ioLo = allocGuarded(64, 'lo');
    const refDisp = new Uint8Array(4096);
    const refIo = new Uint8Array(64);

    let totalCalls = 0;
    let hiCalls = 0;
    let loCalls = 0;
    let oobRejected = 0;
    let crossSipRejected = 0;
    let gpuCapRejected = 0;
    let gpuJobsCompleted = 0;
    let compositeCalls = 0;
    let totalPixelsWritten = 0;
    let migrateCalls = 0;
    let invalidOpRejected = 0;

    function runChecked(dBuf, iBuf, op, arg, label) {
      refDisp.set(dBuf.u8);
      refIo.set(iBuf.u8);
      const expectedRc = refGpuCompositorExec(refDisp, refIo, BigInt(op), BigInt(arg));
      const actualRc = execKernel(dBuf.ptr, iBuf.ptr, BigInt(op), BigInt(arg));
      totalCalls++;
      if (dBuf.align === 'hi') hiCalls++;
      else loCalls++;
      assert.equal(actualRc, expectedRc, `${label}: rc mismatch (actual=${actualRc}, exp=${expectedRc})`);
      assert.equal(Buffer.compare(dBuf.u8, refDisp), 0, `${label}: %disp mismatch`);
      assert.equal(Buffer.compare(iBuf.u8, refIo), 0, `${label}: %io mismatch`);
      return actualRc;
    }

    function setIo(iBuf, w0, w1 = 0n, w2 = 0n, w3 = 0n, w4 = 0n, w5 = 0n, w6 = 0n, w7 = 0n) {
      writeU64LE(iBuf.u8, 0, w0);
      writeU64LE(iBuf.u8, 8, w1);
      writeU64LE(iBuf.u8, 16, w2);
      writeU64LE(iBuf.u8, 24, w3);
      writeU64LE(iBuf.u8, 32, w4);
      writeU64LE(iBuf.u8, 40, w5);
      writeU64LE(iBuf.u8, 48, w6);
      writeU64LE(iBuf.u8, 56, w7);
    }

    // --- Suite 1: CREATE_SURFACE valid + OOB rejection (-90) with ZERO mutation ---
    dispHi.u8.fill(0);
    ioHi.u8.fill(0);
    const oobCases = [
      [8n, 100n, 0n, 0n, 4n, 4n, 0xff0000ffn, 1n], // surf_id == 8
      [U64_MASK, 100n, 0n, 0n, 4n, 4n, 0xff0000ffn, 1n], // surf_id == -1
      [0n, 100n, 0n, 0n, 0n, 4n, 0xff0000ffn, 1n], // w == 0
      [0n, 100n, 0n, 0n, 4n, 0n, 0xff0000ffn, 1n], // h == 0
      [0n, 100n, 0n, 0n, 17n, 4n, 0xff0000ffn, 1n], // w == 17
      [0n, 100n, 0n, 0n, 4n, 17n, 0xff0000ffn, 1n], // h == 17
      [0n, 100n, 16n, 0n, 1n, 1n, 0xff0000ffn, 1n], // x == 16
      [0n, 100n, 0n, 16n, 1n, 1n, 0xff0000ffn, 1n], // y == 16
      [0n, 100n, 15n, 0n, 2n, 1n, 0xff0000ffn, 1n], // x + w == 17
      [0n, 100n, 0n, 10n, 1n, 7n, 0xff0000ffn, 1n], // y + h == 17
      [0n, 100n, U64_MASK, 0n, 1n, 1n, 0xff0000ffn, 1n], // u64 wrap x + w == 0
      [0n, 100n, 1n, 0n, U64_MASK, 1n, 0xff0000ffn, 1n], // u64 wrap w
    ];
    const snapBeforeOob = new Uint8Array(dispHi.u8);
    for (let i = 0; i < oobCases.length; i++) {
      setIo(ioHi, ...oobCases[i]);
      const rc = runChecked(dispHi, ioHi, 1n, 0n, `create_oob_${i}`);
      assert.equal(rc, -90n);
      assert.equal(Buffer.compare(dispHi.u8, snapBeforeOob), 0, `OOB case ${i} mutated %disp!`);
      oobRejected++;
    }

    // Create 3 isolated SIP surfaces: SIP 101 (surf 0), SIP 202 (surf 1), SIP 303 (surf 7 edge)
    setIo(ioHi, 0n, 101n, 2n, 3n, 4n, 5n, 0x11223344n, 10n);
    assert.equal(runChecked(dispHi, ioHi, 1n, 0n, 'create_s0'), 0n);
    // P1-10 regression: cross-SIP CREATE_SURFACE on live surface 0 MUST fail closed (-30, 0 mutation)
    const snapBeforeHijack = new Uint8Array(dispHi.u8);
    setIo(ioHi, 0n, 202n, 0n, 0n, 8n, 8n, 0xdeadbeefn, 99n);
    assert.equal(runChecked(dispHi, ioHi, 1n, 0n, 'create_s0_cross_sip_hijack_denied'), -30n);
    assert.equal(Buffer.compare(dispHi.u8, snapBeforeHijack), 0, 'cross-SIP CREATE_SURFACE mutated %disp!');
    crossSipRejected++;
    setIo(ioHi, 1n, 202n, 10n, 10n, 6n, 6n, 0x55667788n, 20n);
    assert.equal(runChecked(dispHi, ioHi, 1n, 0n, 'create_s1'), 0n);
    setIo(ioHi, 7n, 303n, 0n, 0n, 16n, 1n, 0xaabbccddn, 30n);
    assert.equal(runChecked(dispHi, ioHi, 1n, 0n, 'create_s7'), 0n);
    assert.equal(readU64LE(dispHi.u8, 0), 16n);
    assert.equal(readU64LE(dispHi.u8, 8), 16n);
    assert.equal(readU64LE(dispHi.u8, 16), 3n);

    // --- Suite 2: UPDATE_AND_COMPOSITE strict SIP isolation + exact RGBA32 pixel writes ---
    // Cross-SIP tampering: SIP 202 tries to composite SIP 101's surface 0 -> -30, 0 mutation!
    const snapBeforeTamper = new Uint8Array(dispHi.u8);
    setIo(ioHi, 0n, 0xdeadbeefn);
    assert.equal(runChecked(dispHi, ioHi, 2n, 202n, 'cross_sip_tamper_0'), -30n);
    assert.equal(Buffer.compare(dispHi.u8, snapBeforeTamper), 0, 'cross-SIP tamper mutated %disp!');
    crossSipRejected++;

    // Inactive surface 4 -> -30
    setIo(ioHi, 4n, 0xdeadbeefn);
    assert.equal(runChecked(dispHi, ioHi, 2n, 101n, 'inactive_surf_4'), -30n);
    crossSipRejected++;

    // OOB surface 8 -> -30
    setIo(ioHi, 8n, 0xdeadbeefn);
    assert.equal(runChecked(dispHi, ioHi, 2n, 101n, 'oob_surf_8'), -30n);
    crossSipRejected++;

    // Authorized composite by SIP 101 on surface 0: rect [2..6) x [3..8) = 20 pixels
    setIo(ioHi, 0n, 0xff00aa55n);
    const px0 = runChecked(dispHi, ioHi, 2n, 101n, 'composite_s0');
    assert.equal(px0, 20n);
    compositeCalls++;
    totalPixelsWritten += Number(px0);
    for (let row = 0; row < 16; row++) {
      for (let col = 0; col < 16; col++) {
        const got = readU32LE(dispHi.u8, 1088 + (row * 16 + col) * 4);
        const inside = col >= 2 && col < 6 && row >= 3 && row < 8;
        assert.equal(got, inside ? 0xff00aa55 : 0, `pixel (${col},${row}) mismatch`);
      }
    }

    // Authorized composite by SIP 202 on surface 1: rect [10..16) x [10..16) = 36 pixels
    setIo(ioHi, 1n, 0x12345678n);
    const px1 = runChecked(dispHi, ioHi, 2n, 202n, 'composite_s1');
    assert.equal(px1, 36n);
    compositeCalls++;
    totalPixelsWritten += Number(px1);
    assert.equal(readU32LE(dispHi.u8, 1088 + (15 * 16 + 15) * 4), 0x12345678);
    assert.equal(readU32LE(dispHi.u8, 1088 + (3 * 16 + 2) * 4), 0xff00aa55); // SIP 101 intact!
    assert.equal(readU64LE(dispHi.u8, 40), 2n); // frame_seq == 2

    // --- Suite 3: SUBMIT_GPU_JOB capability enforcement + bounds + deterministic tensor step ---
    const snapBeforeGpuDeny = new Uint8Array(dispHi.u8);
    for (const badCap of [0x00n, 0x01n, 0x07n, 0xf7n]) {
      setIo(ioHi, 0n, 101n, badCap, 0xabcdef01n, 64n, 7n, 1000n);
      assert.equal(runChecked(dispHi, ioHi, 3n, 0n, `gpu_cap_deny_${badCap}`), -30n);
      assert.equal(Buffer.compare(dispHi.u8, snapBeforeGpuDeny), 0, 'gpu cap deny mutated %disp!');
      gpuCapRejected++;
    }

    const gpuOobCases = [
      [8n, 101n, 0x08n, 0x1111n, 64n, 7n, 1000n], // job_id == 8
      [0n, 101n, 0x08n, 0x1111n, 0n, 7n, 1000n], // tensor_elems == 0
      [0n, 101n, 0x08n, 0x1111n, 4097n, 7n, 1000n], // tensor_elems == 4097
      [0n, 101n, 0x08n, 0x1111n, 64n, 7n, 0n], // cost_budget == 0
      [0n, 101n, 0x08n, 0x1111n, 64n, 7n, 100001n], // cost_budget == 100001
    ];
    for (let i = 0; i < gpuOobCases.length; i++) {
      setIo(ioHi, ...gpuOobCases[i]);
      assert.equal(runChecked(dispHi, ioHi, 3n, 0n, `gpu_oob_${i}`), -90n);
      assert.equal(Buffer.compare(dispHi.u8, snapBeforeGpuDeny), 0, 'gpu OOB mutated %disp!');
      oobRejected++;
    }

    // Valid GPU job submission (edge tensor_elems = 4096, cost_budget = 100000)
    const kh = 0x9e3779b97f4a7c15n;
    const inp = 0x123456789abcdef0n;
    setIo(ioHi, 3n, 101n, 0x0fn, kh, 4096n, inp, 100000n);
    assert.equal(runChecked(dispHi, ioHi, 3n, 0n, 'gpu_job_valid_3'), 0n);
    gpuJobsCompleted++;
    const job3Base = 576 + 3 * 64;
    assert.equal(readU64LE(dispHi.u8, job3Base + 0), 2n); // DONE
    assert.equal(readU64LE(dispHi.u8, job3Base + 48), ((inp * 4096n) & U64_MASK) ^ kh);
    assert.equal(readU64LE(dispHi.u8, 24), 1n);
    assert.equal(readU64LE(dispHi.u8, 32), 1n);

    // --- Suite 4: MIGRATE_SURFACE_SNAPSHOT + zero split-brain ownership transfer ---
    // Wrong caller SIP 202 trying to migrate SIP 101's surface 0 -> -30
    setIo(ioHi, 0n, 202n, 999n);
    assert.equal(runChecked(dispHi, ioHi, 4n, 0n, 'migrate_deny_wrong_sip'), -30n);
    crossSipRejected++;

    // Valid migration: SIP 101 -> SIP 555 on surface 0
    setIo(ioHi, 0n, 101n, 555n);
    assert.equal(runChecked(dispHi, ioHi, 4n, 0n, 'migrate_s0_to_555'), 0n);
    migrateCalls++;
    assert.equal(readU64LE(ioHi.u8, 16), 2n); // x
    assert.equal(readU64LE(ioHi.u8, 24), 3n); // y
    assert.equal(readU64LE(ioHi.u8, 32), 4n); // w
    assert.equal(readU64LE(ioHi.u8, 40), 5n); // h
    assert.equal(readU64LE(ioHi.u8, 48), 0xff00aa55n); // rgba
    assert.equal(readU64LE(ioHi.u8, 56), 10n); // z

    // Zero split-brain check: old owner 101 is now DENIED (-30), new owner 555 SUCCEEDS!
    setIo(ioHi, 0n, 0x00ff00ffn);
    assert.equal(runChecked(dispHi, ioHi, 2n, 101n, 'post_migrate_old_owner_denied'), -30n);
    crossSipRejected++;
    setIo(ioHi, 0n, 0x00ff00ffn);
    const pxMigrated = runChecked(dispHi, ioHi, 2n, 555n, 'post_migrate_new_owner_ok');
    assert.equal(pxMigrated, 20n);
    compositeCalls++;
    totalPixelsWritten += Number(pxMigrated);

    // Invalid op -> -2
    setIo(ioHi, 0n);
    assert.equal(runChecked(dispHi, ioHi, 99n, 0n, 'invalid_op_99'), -2n);
    invalidOpRejected++;

    // --- Suite 5: Randomized stateful fuzzing across `hi` & `lo` PROT_NONE up to 5,000 calls ---
    const rng = new SplitMix64(0x20261205_52344750n);
    dispLo.u8.set(dispHi.u8);
    ioLo.u8.fill(0);

    const TARGET_CALLS = 5000;
    const sips = [101n, 202n, 303n, 404n, 555n];

    while (totalCalls < TARGET_CALLS) {
      const useHi = (totalCalls & 1) === 0;
      const dBuf = useHi ? dispHi : dispLo;
      const iBuf = useHi ? ioHi : ioLo;
      const mode = rng.nextInt(100);

      if (mode < 25) {
        // CREATE_SURFACE (valid or OOB)
        const bad = rng.nextInt(3) === 0;
        const sid = bad && rng.nextInt(2) === 0 ? BigInt(8 + rng.nextInt(4)) : BigInt(rng.nextInt(8));
        const owner = sips[rng.nextInt(sips.length)];
        const x = BigInt(rng.nextInt(bad ? 20 : 16));
        const y = BigInt(rng.nextInt(bad ? 20 : 16));
        const maxW = x < 16n ? Number(16n - x) : 4;
        const maxH = y < 16n ? Number(16n - y) : 4;
        const w = bad ? BigInt(rng.nextInt(20)) : BigInt(1 + rng.nextInt(maxW));
        const h = bad ? BigInt(rng.nextInt(20)) : BigInt(1 + rng.nextInt(maxH));
        const rgba = rng.nextU64() & U32_MASK;
        const z = BigInt(rng.nextInt(64));
        setIo(iBuf, sid, owner, x, y, w, h, rgba, z);
        const rc = runChecked(dBuf, iBuf, 1n, 0n, `fuzz_create_${totalCalls}`);
        if (rc === -90n) oobRejected++;
      } else if (mode < 55) {
        // UPDATE_AND_COMPOSITE (authorized or cross-SIP tamper)
        const sid = BigInt(rng.nextInt(10));
        const caller = sips[rng.nextInt(sips.length)];
        const newRgba = rng.nextU64() & U32_MASK;
        setIo(iBuf, sid, newRgba);
        const rc = runChecked(dBuf, iBuf, 2n, caller, `fuzz_comp_${totalCalls}`);
        if (rc === -30n) crossSipRejected++;
        else if (rc > 0n) {
          compositeCalls++;
          totalPixelsWritten += Number(rc);
        }
      } else if (mode < 80) {
        // SUBMIT_GPU_JOB (valid, missing CAP_EXEC, or OOB)
        const jid = BigInt(rng.nextInt(10));
        const owner = sips[rng.nextInt(sips.length)];
        const capMask = rng.nextInt(4) === 0 ? BigInt(rng.nextInt(8)) : BigInt(0x08 | rng.nextInt(16));
        const khLo = rng.nextU64();
        const elems = rng.nextInt(6) === 0 ? BigInt(rng.nextInt(2) === 0 ? 0 : 4097) : BigInt(1 + rng.nextInt(4096));
        const inW = rng.nextU64();
        const bud = rng.nextInt(6) === 0 ? BigInt(rng.nextInt(2) === 0 ? 0 : 100001) : BigInt(1 + rng.nextInt(100000));
        setIo(iBuf, jid, owner, capMask, khLo, elems, inW, bud);
        const rc = runChecked(dBuf, iBuf, 3n, 0n, `fuzz_gpu_${totalCalls}`);
        if (rc === -30n) gpuCapRejected++;
        else if (rc === -90n) oobRejected++;
        else if (rc === 0n) gpuJobsCompleted++;
      } else if (mode < 95) {
        // MIGRATE_SURFACE_SNAPSHOT
        const sid = BigInt(rng.nextInt(9));
        const caller = sips[rng.nextInt(sips.length)];
        const newOwner = sips[rng.nextInt(sips.length)];
        setIo(iBuf, sid, caller, newOwner);
        const rc = runChecked(dBuf, iBuf, 4n, 0n, `fuzz_mig_${totalCalls}`);
        if (rc === -30n) crossSipRejected++;
        else if (rc === 0n) migrateCalls++;
      } else {
        // Invalid op
        const badOp = BigInt(5 + rng.nextInt(20));
        setIo(iBuf, 0n);
        const rc = runChecked(dBuf, iBuf, badOp, 0n, `fuzz_inv_${totalCalls}`);
        assert.equal(rc, -2n);
        invalidOpRejected++;
      }
    }

    const liveWallMs = Number((performance.now() - tLive).toFixed(3));
    const totalWallMs = Number((performance.now() - tStart).toFixed(3));

    console.log(
      `[Stage 3 PASS] ${totalCalls} live AMD Zen 5 PROT_NONE calls (hi=${hiCalls}, lo=${loCalls}, 0 mismatches, 0 SIGSEGV) in ${liveWallMs} ms | composites=${compositeCalls} (pixels=${totalPixelsWritten}) | gpu_jobs=${gpuJobsCompleted} | migrations=${migrateCalls} | oob_denied=${oobRejected} | cross_sip_denied=${crossSipRejected} | gpu_cap_denied=${gpuCapRejected} | inv_op=${invalidOpRejected}`,
    );

    const receipt = {
      schema: 'noble-r4-gpu-display-receipt/v1',
      milestone: 'R4-Track1-GPU-Display-NSSA',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      host_cpu: cpuModel,
      compiler_chain: 'noble-lower compile-store-world (0 Clang/LLVM, 0 .ncore, 0 C11)',
      trust_model: pccJson.trust_model,
      kernel: {
        source_relpath: 'kernels/os/os_gpu_compositor.nssa',
        fn_name: stem,
        ssa_blake3: art.ssa_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
        linked_text_blake3: art.linked_text_blake3,
        linked_text_len_bytes: art.linked_text_len,
        single_4kib_wx_page: art.linked_text_len <= 4096,
        stmt_count: art.stmt_count,
        frame_bytes: art.frame_bytes,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        compile_wall_ms: compRes.wall_ms,
      },
      pcc_verification: {
        verified: pccJson.verified,
        axioms: pccJson.axioms,
        entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
        inclusive_resource_verified: pccJson.inclusive_resource_verified,
        lean_ms: pccJson.lean_ms,
        nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
        nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
        leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
        pcc_wall_ms: pccRes.wall_ms,
        tamper_negative_control: {
          bit_flip_offset_in_text: bitFlipOffsetInText,
          verified: negJson.verified,
          error_code: negJson.error_code,
          wall_ms: negRes.wall_ms,
        },
      },
      silicon_fuzz_prot_none: {
        total_calls: totalCalls,
        hi_guard_calls: hiCalls,
        lo_guard_calls: loCalls,
        mismatches: 0,
        sigsegv_count: 0,
        composite_calls: compositeCalls,
        total_pixels_written: totalPixelsWritten,
        gpu_jobs_completed: gpuJobsCompleted,
        surface_migrations: migrateCalls,
        oob_rejected_minus90: oobRejected,
        cross_sip_rejected_minus30: crossSipRejected,
        gpu_cap_rejected_minus30: gpuCapRejected,
        invalid_op_rejected_minus2: invalidOpRejected,
        wall_ms: liveWallMs,
      },
      total_wall_ms: totalWallMs,
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !/\/home\/|\/Users\/|\/tmp\//.test(receiptStr),
      'receipt MUST NOT contain host-local absolute paths!',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptStr);
      console.log(`\n[RECEIPT] Wrote ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    }

    console.log('\n[MILESTONE R4 TRACK 1 PASS] Pure .nssa GPU Compositor + gpu: Scheme verified end-to-end!');
  } finally {
    for (const r of mappedRegions) {
      try {
        libc.symbols.munmap(r.ptr, r.len);
      } catch {
        // best-effort cleanup
      }
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
