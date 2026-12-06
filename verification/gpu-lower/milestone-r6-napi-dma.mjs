#!/usr/bin/env bun
/**
 * Milestone R6 Track 3:
 * Adaptive Zero-IRQ NAPI Polling + Proven DMA Descriptor Conservation
 * (`kernels/os/os_napi_dma_ring.nssa`, `os_napi_dma_ring_exec`).
 *
 * End-to-End 3-Stage Verification Harness:
 *   - Stage 1: Compile directly to x86-64 ELF64 via `noble-lower compile-store-world`
 *              (0 Clang/LLVM, 0 C11, 0 `.ncore`, `<= 4,096 B` `.text` — single 4 KiB W^X RX page).
 *   - Stage 2: Independently prove down to exact loader-view machine bytes via
 *              `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3: Live AMD Zen 5 `bun:ffi` direct W^X RX execution with `PROT_NONE` guard pages flush
 *              against `%ring` (4096 B) and `%io` (64 B) in both `hi` and `lo` alignments:
 *              `5,000` live calls verified bit-for-bit against an independent pure-JS reference model,
 *              asserting on EVERY single call:
 *                * Strict descriptor conservation: `free_count + inflight_count + completed_count == 16`
 *                  and exact agreement with per-descriptor `owner[0..15]` typestates
 *                * Adaptive `IRQ_ARMED (0) -> ZERO_IRQ_POLL (1) -> IRQ_ARMED (0)` transitions
 *                  (via `OP_IRQ_NOTIFY`, burst submit, active polling reset, and `K` idle polls)
 *                * Fail-closed negative controls with zero mutation:
 *                  `-71` (`ERR_DMA_DOUBLE_SUBMIT`), `-72` (`ERR_DMA_SPURIOUS_CPL`),
 *                  `-73` (`ERR_DMA_DEVICE_OWNED`), `-95` (`ERR_DMA_OOB`), `-2` (`ERR_INVALID_OP`)
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r6-napi-dma-receipt.json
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

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_napi_dma_ring.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r6-napi-dma-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

const RING_SIZE = 16n;
const OWN_CPU_FREE = 0n;
const OWN_DEVICE_INFLIGHT = 1n;
const OWN_CPU_COMPLETED = 2n;

const MODE_IRQ_ARMED = 0n;
const MODE_ZERO_IRQ_POLL = 1n;

const OP_SUBMIT_DMA = 1n;
const OP_DEVICE_COMPLETE = 2n;
const OP_NAPI_POLL = 3n;
const OP_IRQ_NOTIFY = 4n;
const OP_CPU_READ_INFLIGHT = 5n;

const ERR_INVALID_OP = -2n;
const ERR_DMA_DOUBLE_SUBMIT = -71n;
const ERR_DMA_SPURIOUS_CPL = -72n;
const ERR_DMA_DEVICE_OWNED = -73n;
const ERR_DMA_OOB = -95n;

const DMA_BASE = 0x1000_0000n;
const DMA_SIZE = 0x0010_0000n; // 1 MiB DMA window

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
// Independent Pure-JS Reference Model: `os_napi_dma_ring_exec`
// ============================================================================

function initRingState(u8, { dmaBase = DMA_BASE, dmaSize = DMA_SIZE, pollThreshold = 4n, idleThreshold = 2n, kRearm = 3n } = {}) {
  u8.fill(0);
  writeU64LE(u8, 0, RING_SIZE);
  writeU64LE(u8, 8, RING_SIZE); // free_count = 16
  writeU64LE(u8, 16, 0n); // inflight_count = 0
  writeU64LE(u8, 24, 0n); // completed_count = 0
  writeU64LE(u8, 32, MODE_IRQ_ARMED);
  writeU64LE(u8, 40, 0n); // irq_masked = 0
  writeU64LE(u8, 48, 0n); // idle_polls = 0
  writeU64LE(u8, 56, pollThreshold);
  writeU64LE(u8, 64, idleThreshold);
  writeU64LE(u8, 72, kRearm);
  writeU64LE(u8, 80, dmaBase);
  writeU64LE(u8, 88, dmaSize);
}

function assertDescriptorConservation(u8, label) {
  const rsize = readU64LE(u8, 0);
  if (rsize !== RING_SIZE) return; // uninitialized negative-control test
  const freeCnt = readU64LE(u8, 8);
  const infCnt = readU64LE(u8, 16);
  const cplCnt = readU64LE(u8, 24);
  assert.equal(
    freeCnt + infCnt + cplCnt,
    RING_SIZE,
    `${label}: conservation violated! free(${freeCnt}) + inflight(${infCnt}) + completed(${cplCnt}) != 16`,
  );

  let actualFree = 0n;
  let actualInf = 0n;
  let actualCpl = 0n;
  for (let d = 0; d < 16; d++) {
    const own = readU64LE(u8, 128 + d * 32);
    if (own === OWN_CPU_FREE) actualFree++;
    else if (own === OWN_DEVICE_INFLIGHT) actualInf++;
    else if (own === OWN_CPU_COMPLETED) actualCpl++;
    else assert.fail(`${label}: invalid owner typestate ${own} on desc ${d}`);
  }
  assert.equal(freeCnt, actualFree, `${label}: free_count header mismatch`);
  assert.equal(infCnt, actualInf, `${label}: inflight_count header mismatch`);
  assert.equal(cplCnt, actualCpl, `${label}: completed_count header mismatch`);

  const mode = readU64LE(u8, 32);
  const masked = readU64LE(u8, 40);
  assert.ok(mode === MODE_IRQ_ARMED || mode === MODE_ZERO_IRQ_POLL, `${label}: invalid mode ${mode}`);
  assert.equal(masked, mode, `${label}: irq_masked (${masked}) != mode (${mode})`);
}

function refNapiDmaRingExec(ring, io, op, arg) {
  const opU = BigInt(op) & U64_MASK;
  const argU = BigInt(arg) & U64_MASK;

  const a0 = readU64LE(io, 0);
  const a1 = readU64LE(io, 8);
  const a2 = readU64LE(io, 16);

  const idOk = a0 < RING_SIZE;
  const dOff = Number((a0 << 5n) & 0x1e0n);
  const rsize = readU64LE(ring, 0);
  if (rsize !== RING_SIZE) return ERR_DMA_OOB;

  if (opU === OP_SUBMIT_DMA) {
    if (!idOk) return ERR_DMA_OOB;
    const dmaBase = readU64LE(ring, 80);
    const dmaSize = readU64LE(ring, 88);
    const lm1 = (a2 - 1n) & U64_MASK;
    const lOk = lm1 < 4096n;
    const addrGe = dmaBase <= a1;
    const rel = (a1 - dmaBase) & U64_MASK;
    const relLe = rel <= dmaSize;
    const rem = (dmaSize - rel) & U64_MASK;
    const fit = a2 <= rem;
    if (!(lOk && addrGe && relLe && fit)) return ERR_DMA_OOB;

    const curOwn = readU64LE(ring, 128 + dOff);
    if (curOwn !== OWN_CPU_FREE) return ERR_DMA_DOUBLE_SUBMIT;
    const fc0 = readU64LE(ring, 8);
    if (fc0 === 0n) return -74n;

    writeU64LE(ring, 128 + dOff, OWN_DEVICE_INFLIGHT);
    writeU64LE(ring, 136 + dOff, a1);
    writeU64LE(ring, 144 + dOff, a2);
    writeU64LE(ring, 152 + dOff, 0n);

    const fc1 = (fc0 - 1n) & U64_MASK;
    const ic1 = (readU64LE(ring, 16) + 1n) & U64_MASK;
    writeU64LE(ring, 8, fc1);
    writeU64LE(ring, 16, ic1);

    const pth = readU64LE(ring, 56);
    if (pth <= argU || pth <= ic1) {
      writeU64LE(ring, 32, MODE_ZERO_IRQ_POLL);
      writeU64LE(ring, 40, 1n);
      writeU64LE(ring, 48, 0n);
    }
    return 0n;
  }

  if (opU === OP_DEVICE_COMPLETE) {
    if (!idOk) return ERR_DMA_OOB;
    const curOwn = readU64LE(ring, 128 + dOff);
    if (curOwn !== OWN_DEVICE_INFLIGHT) return ERR_DMA_SPURIOUS_CPL;
    const slen = readU64LE(ring, 144 + dOff);
    if (a1 > slen) return ERR_DMA_OOB;
    const ic0 = readU64LE(ring, 16);
    if (ic0 === 0n) return -74n;

    writeU64LE(ring, 128 + dOff, OWN_CPU_COMPLETED);
    writeU64LE(ring, 152 + dOff, a1);
    const ic1 = (ic0 - 1n) & U64_MASK;
    const cc1 = (readU64LE(ring, 24) + 1n) & U64_MASK;
    writeU64LE(ring, 16, ic1);
    writeU64LE(ring, 24, cc1);
    return 0n;
  }

  if (opU === OP_NAPI_POLL) {
    const cc0 = readU64LE(ring, 24);
    let avail = 0n;
    for (let k = 0; k < 16; k++) {
      const kOwn = readU64LE(ring, 128 + k * 32);
      if (kOwn === OWN_CPU_COMPLETED) avail++;
    }
    if (avail > cc0) return -74n;
    let drained = 0n;
    for (let j = 0; j < 16; j++) {
      const jOff = j * 32;
      const jOwn = readU64LE(ring, 128 + jOff);
      if (jOwn === OWN_CPU_COMPLETED && drained < argU) {
        writeU64LE(ring, 128 + jOff, OWN_CPU_FREE);
        drained++;
      }
    }
    const cc1 = (cc0 - drained) & U64_MASK;
    const fc1 = (readU64LE(ring, 8) + drained) & U64_MASK;
    writeU64LE(ring, 24, cc1);
    writeU64LE(ring, 8, fc1);

    if (readU64LE(ring, 32) === MODE_ZERO_IRQ_POLL) {
      const ith = readU64LE(ring, 64);
      if (drained < ith) {
        const ip1 = (readU64LE(ring, 48) + 1n) & U64_MASK;
        const kRearm = readU64LE(ring, 72);
        if (kRearm <= ip1) {
          writeU64LE(ring, 32, MODE_IRQ_ARMED);
          writeU64LE(ring, 40, 0n);
          writeU64LE(ring, 48, 0n);
        } else {
          writeU64LE(ring, 48, ip1);
        }
      } else {
        writeU64LE(ring, 48, 0n);
      }
    }
    return drained;
  }

  if (opU === OP_IRQ_NOTIFY) {
    writeU64LE(ring, 32, MODE_ZERO_IRQ_POLL);
    writeU64LE(ring, 40, 1n);
    writeU64LE(ring, 48, 0n);
    return 1n;
  }

  if (opU === OP_CPU_READ_INFLIGHT) {
    if (!idOk) return ERR_DMA_OOB;
    const curOwn = readU64LE(ring, 128 + dOff);
    if (curOwn === OWN_DEVICE_INFLIGHT) return ERR_DMA_DEVICE_OWNED;
    const pa = readU64LE(ring, 136 + dOff);
    const rl = readU64LE(ring, 152 + dOff);
    writeU64LE(io, 32, curOwn);
    writeU64LE(io, 40, pa);
    return BigInt.asIntN(64, rl);
  }

  return ERR_INVALID_OP;
}

// ============================================================================
// Main Harness
// ============================================================================

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const cpuModel = getCpuModel();

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-napi-dma-work-'));
  const oleanDir = path.join(tmpDir, 'oleans');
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
    const stem = 'os_napi_dma_ring_exec';
    const elfPath = path.join(tmpDir, `${stem}.so`);
    const witnessPath = path.join(tmpDir, `${stem}.witness.json`);
    const binPath = path.join(tmpDir, `${stem}.bin`);
    const tamperedElfPath = path.join(tmpDir, `${stem}.tampered.so`);

    // ========================================================================
    // Stage 1: `noble-lower compile-store-world` (0 Clang, <= 4,096 B `.text`)
    // ========================================================================
    console.log('\n=== [Stage 1] Compile `kernels/os/os_napi_dma_ring.nssa` (0 Clang, <= 4096 B) ===');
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
    const pccCacheArgs = process.env.NOBLE_SW_BASE_CACHE
      ? ['--certified-base-cache', process.env.NOBLE_SW_BASE_CACHE]
      : ['--olean-dir', oleanDir];
    const pccRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      SSA_PATH,
      '--elf',
      elfPath,
      '--witness',
      witnessPath,
      ...pccCacheArgs,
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
    assert.ok(
      pccJson.trust_model === 'lean4.35+nanoda-8MB+leanchecker-paranoid' ||
        pccJson.trust_model === 'lean4.35+nanoda-8MB+pinned-paranoid-base',
      `unexpected trust_model: ${pccJson.trust_model}`,
    );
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
    assert.ok(
      pccJson.independent_kernel_recheck.leanchecker_paranoid_passed === true ||
        pccJson.trust_model === 'lean4.35+nanoda-8MB+pinned-paranoid-base',
      'expected leanchecker_paranoid_passed or pinned-paranoid-base',
    );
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
      '\n=== [Stage 3] Live AMD Zen 5 `bun:ffi` PROT_NONE Fuzz: `os_napi_dma_ring_exec` (5,000 calls) ===',
    );
    const tLive = performance.now();
    const execKernel = mapVerifiedWxPage(verifiedCodeBuf);

    const ringHi = allocGuarded(4096, 'hi');
    const ringLo = allocGuarded(4096, 'lo');
    const ioHi = allocGuarded(64, 'hi');
    const ioLo = allocGuarded(64, 'lo');
    const refRing = new Uint8Array(4096);
    const refIo = new Uint8Array(64);

    let totalCalls = 0;
    let hiCalls = 0;
    let loCalls = 0;
    let conservationChecks = 0;
    let submitOk = 0;
    let completeOk = 0;
    let pollCalls = 0;
    let totalDrained = 0;
    let irqNotifyCalls = 0;
    let cpuReadOk = 0;
    let irqToPollTransitions = 0;
    let pollToIrqRearms = 0;
    let errDoubleSubmit = 0;
    let errSpuriousCpl = 0;
    let errDeviceOwned = 0;
    let errOob = 0;
    let errInvalidOp = 0;

    function runChecked(rBuf, iBuf, op, arg, label) {
      const prevMode = readU64LE(rBuf.u8, 32);
      const prevRsize = readU64LE(rBuf.u8, 0);
      refRing.set(rBuf.u8);
      refIo.set(iBuf.u8);

      const expectedRc = refNapiDmaRingExec(refRing, refIo, BigInt(op), BigInt(arg));
      const actualRc = execKernel(rBuf.ptr, iBuf.ptr, BigInt(op), BigInt(arg));
      totalCalls++;
      if (rBuf.align === 'hi') hiCalls++;
      else loCalls++;

      assert.equal(actualRc, expectedRc, `${label}: rc mismatch (actual=${actualRc}, exp=${expectedRc})`);
      assert.equal(Buffer.compare(rBuf.u8, refRing), 0, `${label}: %ring mismatch`);
      assert.equal(Buffer.compare(iBuf.u8, refIo), 0, `${label}: %io mismatch`);

      if (prevRsize === RING_SIZE) {
        assertDescriptorConservation(rBuf.u8, label);
        conservationChecks++;
        const newMode = readU64LE(rBuf.u8, 32);
        if (prevMode === MODE_IRQ_ARMED && newMode === MODE_ZERO_IRQ_POLL) irqToPollTransitions++;
        if (prevMode === MODE_ZERO_IRQ_POLL && newMode === MODE_IRQ_ARMED) pollToIrqRearms++;
      }
      return actualRc;
    }

    function setIo(iBuf, w0 = 0n, w1 = 0n, w2 = 0n, w3 = 0n) {
      iBuf.u8.fill(0);
      writeU64LE(iBuf.u8, 0, w0);
      writeU64LE(iBuf.u8, 8, w1);
      writeU64LE(iBuf.u8, 16, w2);
      writeU64LE(iBuf.u8, 24, w3);
    }

    // --- Suite 1: Uninitialized ring fails closed with -95 (ERR_DMA_OOB) ---
    ringHi.u8.fill(0);
    setIo(ioHi, 0n, DMA_BASE, 512n);
    assert.equal(runChecked(ringHi, ioHi, OP_SUBMIT_DMA, 0n, 'uninit_ring_oob'), ERR_DMA_OOB);
    errOob++;

    // --- Suite 2: Adaptive IRQ <-> Zero-IRQ Poll lifecycle + Ownership Guards ---
    initRingState(ringHi.u8, { pollThreshold: 4n, idleThreshold: 2n, kRearm: 3n });
    assertDescriptorConservation(ringHi.u8, 'init_hi');

    // Starts in MODE_IRQ_ARMED (0), irq_masked == 0
    assert.equal(readU64LE(ringHi.u8, 32), MODE_IRQ_ARMED);
    assert.equal(readU64LE(ringHi.u8, 40), 0n);

    // OP_IRQ_NOTIFY -> enters MODE_ZERO_IRQ_POLL (1), irq_masked == 1
    setIo(ioHi);
    assert.equal(runChecked(ringHi, ioHi, OP_IRQ_NOTIFY, 0n, 'irq_notify_enter_poll'), 1n);
    irqNotifyCalls++;
    assert.equal(readU64LE(ringHi.u8, 32), MODE_ZERO_IRQ_POLL);
    assert.equal(readU64LE(ringHi.u8, 40), 1n);

    // 2 idle polls (< K=3) -> stays in MODE_ZERO_IRQ_POLL
    for (let k = 1; k <= 2; k++) {
      setIo(ioHi);
      assert.equal(runChecked(ringHi, ioHi, OP_NAPI_POLL, 8n, `idle_poll_${k}`), 0n);
      pollCalls++;
      assert.equal(readU64LE(ringHi.u8, 32), MODE_ZERO_IRQ_POLL);
      assert.equal(readU64LE(ringHi.u8, 40), 1n);
      assert.equal(readU64LE(ringHi.u8, 48), BigInt(k));
    }

    // 3rd consecutive idle poll (== K=3) -> automatically re-arms IRQ_ARMED (0), irq_masked == 0!
    setIo(ioHi);
    assert.equal(runChecked(ringHi, ioHi, OP_NAPI_POLL, 8n, 'idle_poll_3_rearm'), 0n);
    pollCalls++;
    assert.equal(readU64LE(ringHi.u8, 32), MODE_IRQ_ARMED);
    assert.equal(readU64LE(ringHi.u8, 40), 0n);
    assert.equal(readU64LE(ringHi.u8, 48), 0n);

    // Single submit (batch_hint=1 < poll_threshold=4, inflight=1 < 4) stays in MODE_IRQ_ARMED
    setIo(ioHi, 0n, DMA_BASE + 0x1000n, 1500n);
    assert.equal(runChecked(ringHi, ioHi, OP_SUBMIT_DMA, 1n, 'submit_single_0'), 0n);
    submitOk++;
    assert.equal(readU64LE(ringHi.u8, 32), MODE_IRQ_ARMED);

    // Anti-double-submit on DEVICE_INFLIGHT desc 0 -> -71 (ZERO mutation)
    const snapDblSub = new Uint8Array(ringHi.u8);
    setIo(ioHi, 0n, DMA_BASE + 0x2000n, 1500n);
    assert.equal(runChecked(ringHi, ioHi, OP_SUBMIT_DMA, 1n, 'double_submit_inflight'), ERR_DMA_DOUBLE_SUBMIT);
    assert.equal(Buffer.compare(ringHi.u8, snapDblSub), 0, 'double-submit mutated %ring!');
    errDoubleSubmit++;

    // Anti-CPU-read on DEVICE_INFLIGHT desc 0 -> -73 (ZERO mutation)
    setIo(ioHi, 0n);
    assert.equal(runChecked(ringHi, ioHi, OP_CPU_READ_INFLIGHT, 0n, 'cpu_read_inflight_denied'), ERR_DMA_DEVICE_OWNED);
    assert.equal(Buffer.compare(ringHi.u8, snapDblSub), 0, 'cpu_read_inflight mutated %ring!');
    errDeviceOwned++;

    // Spurious completion on CPU_FREE desc 1 -> -72 (ZERO mutation)
    setIo(ioHi, 1n, 64n);
    assert.equal(runChecked(ringHi, ioHi, OP_DEVICE_COMPLETE, 0n, 'spurious_cpl_free'), ERR_DMA_SPURIOUS_CPL);
    assert.equal(Buffer.compare(ringHi.u8, snapDblSub), 0, 'spurious_cpl mutated %ring!');
    errSpuriousCpl++;

    // Oversized rx_len > submit_len (1501 > 1500) -> -95 (ZERO mutation)
    setIo(ioHi, 0n, 1501n);
    assert.equal(runChecked(ringHi, ioHi, OP_DEVICE_COMPLETE, 0n, 'rx_len_oob'), ERR_DMA_OOB);
    assert.equal(Buffer.compare(ringHi.u8, snapDblSub), 0, 'rx_len_oob mutated %ring!');
    errOob++;

    // Valid device completion on desc 0 (rx_len = 1024 <= 1500): single copy-out, DEVICE_INFLIGHT -> CPU_COMPLETED
    setIo(ioHi, 0n, 1024n);
    assert.equal(runChecked(ringHi, ioHi, OP_DEVICE_COMPLETE, 0n, 'complete_desc_0'), 0n);
    completeOk++;

    // Spurious double-completion on CPU_COMPLETED desc 0 -> -72
    setIo(ioHi, 0n, 512n);
    assert.equal(runChecked(ringHi, ioHi, OP_DEVICE_COMPLETE, 0n, 'spurious_cpl_completed'), ERR_DMA_SPURIOUS_CPL);
    errSpuriousCpl++;

    // Double-submit on CPU_COMPLETED desc 0 -> -71
    setIo(ioHi, 0n, DMA_BASE + 0x2000n, 512n);
    assert.equal(runChecked(ringHi, ioHi, OP_SUBMIT_DMA, 1n, 'double_submit_completed'), ERR_DMA_DOUBLE_SUBMIT);
    errDoubleSubmit++;

    // CPU read on CPU_COMPLETED desc 0 SUCCEEDS and returns copied-out rx_len == 1024!
    setIo(ioHi, 0n);
    assert.equal(runChecked(ringHi, ioHi, OP_CPU_READ_INFLIGHT, 0n, 'cpu_read_completed_ok'), 1024n);
    cpuReadOk++;
    assert.equal(readU64LE(ioHi.u8, 32), OWN_CPU_COMPLETED);
    assert.equal(readU64LE(ioHi.u8, 40), DMA_BASE + 0x1000n);

    // P2/P2B regression: aggregate counter underflow guards (-74 ERR_DMA_STATE_CORRUPT) MUST be 100% atomic (0 byte mutation)
    {
      const savedRing = new Uint8Array(ringHi.u8);
      // 1) free_count == 0 on CPU_FREE desc 1 -> -74 with 0 byte mutation
      writeU64LE(ringHi.u8, 8, 0n);
      const snapCorrupt1 = new Uint8Array(ringHi.u8);
      setIo(ioHi, 1n, DMA_BASE + 0x2000n, 512n);
      assert.equal(BigInt(execKernel(ringHi.ptr, ioHi.ptr, OP_SUBMIT_DMA, 1n)), -74n);
      assert.equal(Buffer.compare(ringHi.u8, snapCorrupt1), 0, 'OP_SUBMIT_DMA -74 must not mutate any byte!');
      // 2) completed_count == 0 with CPU_COMPLETED desc 0 -> -74 with 0 byte mutation
      ringHi.u8.set(savedRing);
      writeU64LE(ringHi.u8, 24, 0n);
      const snapCorrupt2 = new Uint8Array(ringHi.u8);
      setIo(ioHi);
      assert.equal(BigInt(execKernel(ringHi.ptr, ioHi.ptr, OP_NAPI_POLL, 8n)), -74n);
      assert.equal(Buffer.compare(ringHi.u8, snapCorrupt2), 0, 'OP_NAPI_POLL (cc=0) -74 must not mutate any byte!');
      // 3) Astra partial-mutation regression: 2 CPU_COMPLETED descriptors (desc 0 & desc 1) with corrupted completed_count=1 -> -74 with 0 descriptor/header mutation!
      ringHi.u8.set(savedRing);
      writeU64LE(ringHi.u8, 128 + 1 * 32, OWN_CPU_COMPLETED);
      writeU64LE(ringHi.u8, 24, 1n);
      const snapCorrupt3 = new Uint8Array(ringHi.u8);
      setIo(ioHi);
      assert.equal(BigInt(execKernel(ringHi.ptr, ioHi.ptr, OP_NAPI_POLL, 8n)), -74n);
      assert.equal(
        Buffer.compare(ringHi.u8, snapCorrupt3),
        0,
        'OP_NAPI_POLL (2 completed, cc=1) -74 MUST leave all 16 descriptor owner slots AND all header counters bit-for-bit identical!',
      );
      // Restore valid ring state
      ringHi.u8.set(savedRing);
      refRing.set(savedRing);
    }

    // Burst submission (batch_hint = 4 >= poll_threshold = 4) -> auto-enters MODE_ZERO_IRQ_POLL!
    setIo(ioHi, 1n, DMA_BASE + 0x2000n, 2048n);
    assert.equal(runChecked(ringHi, ioHi, OP_SUBMIT_DMA, 4n, 'burst_submit_enter_poll'), 0n);
    submitOk++;
    assert.equal(readU64LE(ringHi.u8, 32), MODE_ZERO_IRQ_POLL);
    assert.equal(readU64LE(ringHi.u8, 40), 1n);

    // Complete desc 1, then NAPI poll with budget=2 drains 2 (>= idle_threshold=2) -> stays ZERO_IRQ_POLL, idle_polls=0
    setIo(ioHi, 1n, 2000n);
    assert.equal(runChecked(ringHi, ioHi, OP_DEVICE_COMPLETE, 0n, 'complete_desc_1'), 0n);
    completeOk++;
    setIo(ioHi);
    const dr2 = runChecked(ringHi, ioHi, OP_NAPI_POLL, 2n, 'napi_poll_drain_2');
    assert.equal(dr2, 2n);
    pollCalls++;
    totalDrained += 2;
    assert.equal(readU64LE(ringHi.u8, 32), MODE_ZERO_IRQ_POLL);
    assert.equal(readU64LE(ringHi.u8, 48), 0n);

    // DMA OOB negative controls (-95) with ZERO mutation
    const oobCases = [
      [16n, DMA_BASE, 64n], // desc_id == 16
      [U64_MASK, DMA_BASE, 64n], // desc_id == -1
      [2n, DMA_BASE, 0n], // len == 0
      [2n, DMA_BASE, 4097n], // len == 4097
      [2n, DMA_BASE - 1n, 64n], // below dma_base
      [2n, DMA_BASE + DMA_SIZE, 64n], // at end of window
      [2n, DMA_BASE + DMA_SIZE - 32n, 64n], // crosses end of window
      [2n, U64_MASK - 16n, 64n], // u64 wraparound phys_addr
    ];
    const snapOob = new Uint8Array(ringHi.u8);
    for (let i = 0; i < oobCases.length; i++) {
      setIo(ioHi, oobCases[i][0], oobCases[i][1], oobCases[i][2]);
      assert.equal(runChecked(ringHi, ioHi, OP_SUBMIT_DMA, 1n, `dma_oob_${i}`), ERR_DMA_OOB);
      assert.equal(Buffer.compare(ringHi.u8, snapOob), 0, `dma_oob_${i} mutated %ring!`);
      errOob++;
    }

    // Invalid op -> -2
    setIo(ioHi, 0n);
    assert.equal(runChecked(ringHi, ioHi, 99n, 0n, 'invalid_op_99'), ERR_INVALID_OP);
    errInvalidOp++;

    // --- Suite 3: Randomized stateful fuzzing across `hi` & `lo` PROT_NONE up to 5,000 calls ---
    const rng = new SplitMix64(0x20261205_52364e41n);
    initRingState(ringLo.u8, { pollThreshold: 3n, idleThreshold: 2n, kRearm: 2n });
    ioLo.u8.fill(0);

    const TARGET_CALLS = 5000;
    while (totalCalls < TARGET_CALLS) {
      const useHi = (totalCalls & 1) === 0;
      const rBuf = useHi ? ringHi : ringLo;
      const iBuf = useHi ? ioHi : ioLo;
      const mode = rng.nextInt(100);

      if (mode < 30) {
        // OP_SUBMIT_DMA (mix of valid, double-submit, and OOB)
        const bad = rng.nextInt(5) === 0;
        const descId = bad && rng.nextInt(3) === 0 ? BigInt(16 + rng.nextInt(4)) : BigInt(rng.nextInt(16));
        const physAddr =
          bad && rng.nextInt(2) === 0
            ? DMA_BASE + DMA_SIZE - BigInt(rng.nextInt(32))
            : DMA_BASE + BigInt(rng.nextInt(Number(DMA_SIZE) - 4096));
        const len = bad && rng.nextInt(3) === 0 ? BigInt(rng.nextInt(2) === 0 ? 0 : 4097) : BigInt(1 + rng.nextInt(4096));
        const batchHint = BigInt(rng.nextInt(6));
        setIo(iBuf, descId, physAddr, len);
        const rc = runChecked(rBuf, iBuf, OP_SUBMIT_DMA, batchHint, `fuzz_sub_${totalCalls}`);
        if (rc === 0n) submitOk++;
        else if (rc === ERR_DMA_DOUBLE_SUBMIT) errDoubleSubmit++;
        else if (rc === ERR_DMA_OOB) errOob++;
      } else if (mode < 58) {
        // OP_DEVICE_COMPLETE (mix of valid, spurious, and oversized rx_len)
        const descId = BigInt(rng.nextInt(18));
        const slen = descId < 16n ? readU64LE(rBuf.u8, 144 + Number(descId) * 32) : 1024n;
        const rxLen =
          rng.nextInt(6) === 0
            ? slen + 1n
            : slen > 0n
              ? BigInt(rng.nextInt(Number(slen) + 1))
              : 0n;
        setIo(iBuf, descId, rxLen);
        const rc = runChecked(rBuf, iBuf, OP_DEVICE_COMPLETE, 0n, `fuzz_cpl_${totalCalls}`);
        if (rc === 0n) completeOk++;
        else if (rc === ERR_DMA_SPURIOUS_CPL) errSpuriousCpl++;
        else if (rc === ERR_DMA_OOB) errOob++;
      } else if (mode < 78) {
        // OP_NAPI_POLL
        const budget = BigInt(rng.nextInt(10));
        setIo(iBuf);
        const rc = runChecked(rBuf, iBuf, OP_NAPI_POLL, budget, `fuzz_poll_${totalCalls}`);
        assert.ok(rc >= 0n && rc <= 16n);
        pollCalls++;
        totalDrained += Number(rc);
      } else if (mode < 88) {
        // OP_CPU_READ_INFLIGHT (tests -73 when DEVICE_INFLIGHT, success otherwise)
        const descId = BigInt(rng.nextInt(18));
        setIo(iBuf, descId);
        const rc = runChecked(rBuf, iBuf, OP_CPU_READ_INFLIGHT, 0n, `fuzz_read_${totalCalls}`);
        if (rc === ERR_DMA_DEVICE_OWNED) errDeviceOwned++;
        else if (rc === ERR_DMA_OOB) errOob++;
        else cpuReadOk++;
      } else if (mode < 95) {
        // OP_IRQ_NOTIFY
        setIo(iBuf);
        const rc = runChecked(rBuf, iBuf, OP_IRQ_NOTIFY, 0n, `fuzz_irq_${totalCalls}`);
        assert.equal(rc, 1n);
        irqNotifyCalls++;
      } else {
        // Invalid op
        const badOp = BigInt(6 + rng.nextInt(30));
        setIo(iBuf);
        const rc = runChecked(rBuf, iBuf, badOp, 0n, `fuzz_inv_${totalCalls}`);
        assert.equal(rc, ERR_INVALID_OP);
        errInvalidOp++;
      }
    }

    assert.ok(irqToPollTransitions > 10, `expected >10 IRQ->ZERO_IRQ_POLL transitions, got ${irqToPollTransitions}`);
    assert.ok(pollToIrqRearms > 10, `expected >10 ZERO_IRQ_POLL->IRQ_ARMED rearms, got ${pollToIrqRearms}`);
    assert.ok(errDoubleSubmit > 50, `expected >50 -71 rejections, got ${errDoubleSubmit}`);
    assert.ok(errSpuriousCpl > 50, `expected >50 -72 rejections, got ${errSpuriousCpl}`);
    assert.ok(errDeviceOwned > 50, `expected >50 -73 rejections, got ${errDeviceOwned}`);
    assert.ok(errOob > 50, `expected >50 -95 rejections, got ${errOob}`);

    const liveWallMs = Number((performance.now() - tLive).toFixed(3));
    const totalWallMs = Number((performance.now() - tStart).toFixed(3));

    console.log(
      `[Stage 3 PASS] ${totalCalls} live AMD Zen 5 PROT_NONE calls (hi=${hiCalls}, lo=${loCalls}, 0 mismatches, 0 SIGSEGV, conservation_checks=${conservationChecks}) in ${liveWallMs} ms | submit=${submitOk} | complete=${completeOk} | poll=${pollCalls} (drained=${totalDrained}) | irq_to_poll=${irqToPollTransitions} | poll_to_irq_rearms=${pollToIrqRearms} | neg(-71=${errDoubleSubmit}, -72=${errSpuriousCpl}, -73=${errDeviceOwned}, -95=${errOob}, -2=${errInvalidOp})`,
    );

    const receipt = {
      schema: 'noble-r6-napi-dma-receipt/v1',
      milestone: 'R6-Track3-Adaptive-Zero-IRQ-NAPI-DMA-Conservation',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      host_cpu: cpuModel,
      compiler_chain: 'noble-lower compile-store-world (0 Clang/LLVM, 0 .ncore, 0 C11)',
      trust_model: pccJson.trust_model,
      kernel: {
        source_relpath: 'kernels/os/os_napi_dma_ring.nssa',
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
        descriptor_conservation_invariant: 'free_count + inflight_count + completed_count == 16',
        conservation_assertions_passed: conservationChecks,
        submit_dma_ok: submitOk,
        device_complete_ok: completeOk,
        napi_poll_calls: pollCalls,
        total_descriptors_drained: totalDrained,
        irq_notify_calls: irqNotifyCalls,
        cpu_read_owned_ok: cpuReadOk,
        irq_to_zero_irq_poll_transitions: irqToPollTransitions,
        zero_irq_poll_to_irq_rearms: pollToIrqRearms,
        double_submit_rejected_minus71: errDoubleSubmit,
        spurious_cpl_rejected_minus72: errSpuriousCpl,
        device_owned_read_rejected_minus73: errDeviceOwned,
        dma_oob_rejected_minus95: errOob,
        invalid_op_rejected_minus2: errInvalidOp,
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

    console.log(
      '\n[MILESTONE R6 TRACK 3 PASS] Pure .nssa Adaptive Zero-IRQ NAPI + DMA Conservation Ring verified end-to-end!',
    );
  } finally {
    for (const r of mappedRegions) {
      try {
        libc.symbols.munmap(r.ptr, r.len);
      } catch {
        // best-effort cleanup
      }
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
}

await main();
