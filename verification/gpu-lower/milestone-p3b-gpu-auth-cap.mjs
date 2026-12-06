#!/usr/bin/env bun
/**
 * Phase 3B Track 3:
 * Capability-Authenticated GPU Compositor Kernel (`kernels/os/os_gpu_compositor_auth.nssa`,
 * `os_gpu_compositor_auth_exec`, `<= 4,096 B`) closing Astra P1-10 Caller-Identity Impersonation.
 *
 * End-to-End 3-Stage Verification Harness:
 *   - Stage 1: Compile directly to x86-64 ELF64 via `noble-lower compile-store-world`
 *              (0 Clang/LLVM, `<= 4,096 B` `.text` — single 4 KiB W^X RX page) and independently
 *              prove down to exact loader-view machine bytes via
 *              `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 2: Live AMD Zen 5 `bun:ffi` direct W^X RX execution with `PROT_NONE` guard pages flush
 *              against `%disp` (4096 B) and `%io` (64 B) in both `hi` and `lo` alignments:
 *              `5,000` live calls verified bit-for-bit against an independent pure-JS reference model:
 *                * Non-kernel OP_KERNEL_GRANT_CAP rejected `-30` (0 mutation)
 *                * Invalid/revoked/OOB cap handles rejected `-30` (0 mutation)
 *                * Surface creation binds owner SOLELY from kernel cap table (ignoring spoofed `%io[1]`)
 *                * Live slot creation (even same owner!) rejected `-31` (`ERR_SURFACE_SLOT_LIVE`, 0 mutation)
 *                * Cross-SIP impersonation on RECONFIG/DRAW/DESTROY/COMPOSITE rejected `-30` (0 mutation)
 *                * Stale generational handle after destroy+recreate rejected `-32` (`ERR_STALE_GENERATION`, 0 mutation)
 *                * Valid authenticated owner draw + composite produces exact RGBA32 pixels
 *   - Stage 3: Write committed receipt (zero host-local paths):
 *              verification/gpu-lower/receipts/p3b-gpu-auth-cap-receipt.json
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

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_gpu_compositor_auth.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'p3b-gpu-auth-cap-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;
const U32_MASK = 0xffffffffn;

const KERNEL_AUTH_TOKEN = 0x4b45524en;
const OP_KERNEL_GRANT_CAP = 0n;
const OP_CREATE_SURFACE = 1n;
const OP_RECONFIG_SURFACE = 2n;
const OP_DRAW_RECT = 3n;
const OP_DESTROY_SURFACE = 4n;
const OP_COMPOSITE = 5n;

const RIGHT_CREATE = 0x01n;
const RIGHT_RECONFIG = 0x02n;
const RIGHT_DRAW = 0x04n;
const RIGHT_DESTROY = 0x08n;
const RIGHT_COMPOSITE = 0x10n;
const RIGHTS_ALL = RIGHT_CREATE | RIGHT_RECONFIG | RIGHT_DRAW | RIGHT_DESTROY | RIGHT_COMPOSITE;

const ERR_INVALID_OP = -2n;
const ERR_CAP_DENIED = -30n;
const ERR_SURFACE_SLOT_LIVE = -31n;
const ERR_STALE_GENERATION = -32n;
const ERR_FB_OOB = -90n;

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
// Independent Pure-JS Reference Model: `os_gpu_compositor_auth_exec`
// ============================================================================

function refGpuCompositorAuthExec(disp, io, op, callerCapId) {
  const opU = BigInt(op) & U64_MASK;
  const capIdU = BigInt(callerCapId) & U64_MASK;

  const a0 = readU64LE(io, 0);
  const a1 = readU64LE(io, 8);
  const a2 = readU64LE(io, 16);
  const a3 = readU64LE(io, 24);
  const a4 = readU64LE(io, 32);
  const a5 = readU64LE(io, 40);
  const a6 = readU64LE(io, 48);

  if (opU === OP_KERNEL_GRANT_CAP) {
    if (capIdU !== KERNEL_AUTH_TOKEN) return ERR_CAP_DENIED;
    if (a0 >= 16n || a1 >= 2n) return ERR_FB_OOB;
    const capBase = 64 + Number((a0 << 5n) & 0x1e0n);
    const prevGen = readU64LE(disp, capBase + 24);
    writeU64LE(disp, capBase + 0, a1);
    writeU64LE(disp, capBase + 8, a2);
    writeU64LE(disp, capBase + 16, a3);
    writeU64LE(disp, capBase + 24, (prevGen + 1n) & U64_MASK);
    return 0n;
  }

  const opM1 = (opU - 1n) & U64_MASK;
  if (opM1 >= 5n) return ERR_INVALID_OP;

  // Authenticate caller capability from kernel cap_table
  if (capIdU >= 16n) return ERR_CAP_DENIED;
  const capBase = 64 + Number((capIdU << 5n) & 0x1e0n);
  const capVal = readU64LE(disp, capBase + 0);
  const authOwn = readU64LE(disp, capBase + 8);
  const capRts = readU64LE(disp, capBase + 16);
  const reqBit = 1n << opM1;
  if (capVal !== 1n || (capRts & reqBit) === 0n) return ERR_CAP_DENIED;

  if (a0 >= 8n) return ERR_FB_OOB;
  const surfBase = 576 + Number((a0 << 6n) & 0x1c0n);
  const sLive = readU64LE(disp, surfBase + 0);
  const sOwn = readU64LE(disp, surfBase + 8);
  const sGen = readU64LE(disp, surfBase + 16);

  const rectOk =
    a2 < 16n &&
    a3 < 16n &&
    a4 >= 1n &&
    a4 <= 16n &&
    a5 >= 1n &&
    a5 <= 16n &&
    a2 + a4 <= 16n &&
    a3 + a5 <= 16n;

  if (opU === OP_CREATE_SURFACE) {
    if (!rectOk) return ERR_FB_OOB;
    if (sLive !== 0n) return ERR_SURFACE_SLOT_LIVE;
    const newGen = (sGen + 1n) & U64_MASK;
    writeU64LE(disp, surfBase + 0, 1n);
    writeU64LE(disp, surfBase + 8, authOwn);
    writeU64LE(disp, surfBase + 16, newGen);
    writeU64LE(disp, surfBase + 24, a2);
    writeU64LE(disp, surfBase + 32, a3);
    writeU64LE(disp, surfBase + 40, a4);
    writeU64LE(disp, surfBase + 48, a5);
    writeU64LE(disp, surfBase + 56, a6 & U32_MASK);
    return newGen;
  }

  // ops 2..5: live == 1, generation == expected_gen (a1), owner == authOwn
  if (sLive !== 1n || sGen !== a1) return ERR_STALE_GENERATION;
  if (sOwn !== authOwn) return ERR_CAP_DENIED;

  if (opU === OP_RECONFIG_SURFACE) {
    if (!rectOk) return ERR_FB_OOB;
    writeU64LE(disp, surfBase + 24, a2);
    writeU64LE(disp, surfBase + 32, a3);
    writeU64LE(disp, surfBase + 40, a4);
    writeU64LE(disp, surfBase + 48, a5);
    writeU64LE(disp, surfBase + 56, a6 & U32_MASK);
    return 0n;
  }

  if (opU === OP_DRAW_RECT) {
    writeU64LE(disp, surfBase + 56, a2 & U32_MASK);
    return 0n;
  }

  if (opU === OP_DESTROY_SURFACE) {
    writeU64LE(disp, surfBase + 0, 0n);
    return 0n;
  }

  // OP_COMPOSITE (op == 5)
  const sx = readU64LE(disp, surfBase + 24);
  const sy = readU64LE(disp, surfBase + 32);
  const sw = BigInt(disp[surfBase + 40]);
  const sh = BigInt(disp[surfBase + 48]);
  const scol = readU64LE(disp, surfBase + 56);
  for (let r = 0n; r < sh; r++) {
    const row = (sy + r) & U64_MASK;
    for (let c = 0n; c < sw; c++) {
      const col = (sx + c) & U64_MASK;
      const pixOff = Number((((row << 4n) + col) << 2n) & 0x3fcn);
      writeU32LE(disp, 1088 + pixOff, scol);
    }
  }
  return (sw * sh) & U64_MASK;
}

// ============================================================================
// Main Harness
// ============================================================================

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const cpuModel = getCpuModel();

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-p3b-gpu-auth-work-'));
  const oleanDir = '/tmp/noble-p3b-gpu-auth-oleans';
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
    codeU8.fill(0xcc);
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
    const stem = 'os_gpu_compositor_auth_exec';
    const elfPath = path.join(tmpDir, `${stem}.so`);
    const witnessPath = path.join(tmpDir, `${stem}.witness.json`);
    const binPath = path.join(tmpDir, `${stem}.bin`);
    const tamperedElfPath = path.join(tmpDir, `${stem}.tampered.so`);

    // ========================================================================
    // Stage 1: Compile + Dual-Kernel PCC Verification + 1-Bit ELF Tamper Control
    // ========================================================================
    console.log(
      '\n=== [Stage 1] Compile `kernels/os/os_gpu_compositor_auth.nssa` (0 Clang, <= 4096 B) + Dual-Kernel PCC ===',
    );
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

    // 1-bit ELF `.text` tamper negative control -> `E_PCC_SW_BYTES_MISMATCH`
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
      `[Stage 1 PASS] ${stem}: text=${art.linked_text_len} B (<= 4096 B) | stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | tamper=${negJson.error_code}`,
    );

    // ========================================================================
    // Stage 2: Live AMD Zen 5 `bun:ffi` W^X RX + `PROT_NONE` Fuzz (5,000 calls)
    // ========================================================================
    console.log(
      '\n=== [Stage 2] Live AMD Zen 5 `bun:ffi` PROT_NONE Fuzz: `os_gpu_compositor_auth_exec` (5,000 calls) ===',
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
    let capDeniedCount = 0;
    let liveSlotDeniedCount = 0;
    let staleGenDeniedCount = 0;
    let oobDeniedCount = 0;
    let compositeCalls = 0;
    let totalPixelsWritten = 0;

    function runChecked(dBuf, iBuf, op, callerCapId, label) {
      refDisp.set(dBuf.u8);
      refIo.set(iBuf.u8);
      const expectedRc = refGpuCompositorAuthExec(refDisp, refIo, BigInt(op), BigInt(callerCapId));
      const actualRc = execKernel(dBuf.ptr, iBuf.ptr, BigInt(op), BigInt(callerCapId));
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

    dispHi.u8.fill(0);
    ioHi.u8.fill(0);

    // 1. Non-kernel OP_KERNEL_GRANT_CAP rejected -30 (0 mutation)
    const snap0 = new Uint8Array(dispHi.u8);
    setIo(ioHi, 0n, 1n, 101n, RIGHTS_ALL);
    assert.equal(runChecked(dispHi, ioHi, OP_KERNEL_GRANT_CAP, 0n, 'non_kernel_grant_denied'), ERR_CAP_DENIED);
    assert.equal(Buffer.compare(dispHi.u8, snap0), 0, 'non-kernel grant mutated %disp!');
    capDeniedCount++;

    // 2. Invalid/ungranted/OOB cap handles rejected -30 (0 mutation)
    for (const badCap of [0n, 5n, 16n, U64_MASK, KERNEL_AUTH_TOKEN]) {
      setIo(ioHi, 0n, 101n, 0n, 0n, 4n, 4n, 0xff0000ffn);
      assert.equal(runChecked(dispHi, ioHi, OP_CREATE_SURFACE, badCap, `bad_cap_${badCap}`), ERR_CAP_DENIED);
      assert.equal(Buffer.compare(dispHi.u8, snap0), 0, `bad_cap_${badCap} mutated %disp!`);
      capDeniedCount++;
    }

    // Grant caps: cap 0 -> SIP 101 (ALL), cap 1 -> SIP 202 (ALL), cap 2 -> SIP 101 (CREATE only)
    setIo(ioHi, 0n, 1n, 101n, RIGHTS_ALL);
    assert.equal(runChecked(dispHi, ioHi, OP_KERNEL_GRANT_CAP, KERNEL_AUTH_TOKEN, 'grant_cap0_sip101'), 0n);
    setIo(ioHi, 1n, 1n, 202n, RIGHTS_ALL);
    assert.equal(runChecked(dispHi, ioHi, OP_KERNEL_GRANT_CAP, KERNEL_AUTH_TOKEN, 'grant_cap1_sip202'), 0n);
    setIo(ioHi, 2n, 1n, 101n, RIGHT_CREATE);
    assert.equal(runChecked(dispHi, ioHi, OP_KERNEL_GRANT_CAP, KERNEL_AUTH_TOKEN, 'grant_cap2_sip101_create'), 0n);

    // 3. OP_CREATE_SURFACE binds owner SOLELY from cap_table (ignores spoofed owner 999 in %io[1]!)
    setIo(ioHi, 0n, 999n /* spoofed owner */, 2n, 3n, 4n, 5n, 0x11223344n);
    const gen1 = runChecked(dispHi, ioHi, OP_CREATE_SURFACE, 0n /* cap 0 -> SIP 101 */, 'create_s0_sip101');
    assert.equal(gen1, 1n);
    assert.equal(readU64LE(dispHi.u8, 576 + 8), 101n, 'surface owner MUST be authenticated cap owner 101, not spoofed 999!');

    // 4. Attempt to OP_CREATE_SURFACE over live slot (even by SAME owner SIP 101!) rejected -31 (0 mutation)
    const snapLive = new Uint8Array(dispHi.u8);
    setIo(ioHi, 0n, 101n, 0n, 0n, 8n, 8n, 0xdeadbeefn);
    assert.equal(runChecked(dispHi, ioHi, OP_CREATE_SURFACE, 0n, 'create_over_live_same_owner'), ERR_SURFACE_SLOT_LIVE);
    assert.equal(Buffer.compare(dispHi.u8, snapLive), 0, 'create over live slot mutated %disp!');
    liveSlotDeniedCount++;

    // 5. Cross-SIP impersonation (SIP-202 cap 1 on SIP-101's surface 0, even with 101 stuffed in %io!) -> -30, 0 mutation
    const snapImp = new Uint8Array(dispHi.u8);
    setIo(ioHi, 0n, gen1, 0n, 0n, 2n, 2n, 0xdeadbeefn, 101n);
    assert.equal(runChecked(dispHi, ioHi, OP_RECONFIG_SURFACE, 1n, 'imp_reconfig_sip202'), ERR_CAP_DENIED);
    setIo(ioHi, 0n, gen1, 0xdeadbeefn, 101n);
    assert.equal(runChecked(dispHi, ioHi, OP_DRAW_RECT, 1n, 'imp_draw_sip202'), ERR_CAP_DENIED);
    setIo(ioHi, 0n, gen1, 101n);
    assert.equal(runChecked(dispHi, ioHi, OP_DESTROY_SURFACE, 1n, 'imp_destroy_sip202'), ERR_CAP_DENIED);
    setIo(ioHi, 0n, gen1, 101n);
    assert.equal(runChecked(dispHi, ioHi, OP_COMPOSITE, 1n, 'imp_composite_sip202'), ERR_CAP_DENIED);
    assert.equal(Buffer.compare(dispHi.u8, snapImp), 0, 'cross-SIP impersonation mutated %disp!');
    capDeniedCount += 4;

    // Missing right bit: cap 2 (SIP 101, RIGHT_CREATE only) cannot DRAW -> -30, 0 mutation
    setIo(ioHi, 0n, gen1, 0xdeadbeefn);
    assert.equal(runChecked(dispHi, ioHi, OP_DRAW_RECT, 2n, 'missing_right_draw'), ERR_CAP_DENIED);
    assert.equal(Buffer.compare(dispHi.u8, snapImp), 0, 'missing right mutated %disp!');
    capDeniedCount++;

    // 6. Valid authenticated owner DRAW + COMPOSITE produces exact RGBA32 pixels!
    setIo(ioHi, 0n, gen1, 0xff00aa55n);
    assert.equal(runChecked(dispHi, ioHi, OP_DRAW_RECT, 0n, 'auth_draw_s0'), 0n);
    setIo(ioHi, 0n, gen1);
    const px0 = runChecked(dispHi, ioHi, OP_COMPOSITE, 0n, 'auth_composite_s0');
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

    // 7. Destroy + recreate -> stale generational handle (gen1) rejected -32 (0 mutation)!
    setIo(ioHi, 0n, gen1);
    assert.equal(runChecked(dispHi, ioHi, OP_DESTROY_SURFACE, 0n, 'destroy_s0_gen1'), 0n);
    setIo(ioHi, 0n, 0n, 1n, 1n, 3n, 3n, 0x12345678n);
    const gen2 = runChecked(dispHi, ioHi, OP_CREATE_SURFACE, 0n, 'recreate_s0_gen2');
    assert.equal(gen2, 2n);

    const snapStale = new Uint8Array(dispHi.u8);
    setIo(ioHi, 0n, gen1 /* STALE */, 0xdeadbeefn);
    assert.equal(runChecked(dispHi, ioHi, OP_DRAW_RECT, 0n, 'stale_gen_draw'), ERR_STALE_GENERATION);
    setIo(ioHi, 0n, gen1 /* STALE */);
    assert.equal(runChecked(dispHi, ioHi, OP_DESTROY_SURFACE, 0n, 'stale_gen_destroy'), ERR_STALE_GENERATION);
    assert.equal(Buffer.compare(dispHi.u8, snapStale), 0, 'stale generation mutated %disp!');
    staleGenDeniedCount += 2;

    // 8. Cap revocation immediately denies subsequent ops (-30, 0 mutation)
    setIo(ioHi, 2n, 0n /* valid = 0 */, 101n, 0n);
    assert.equal(runChecked(dispHi, ioHi, OP_KERNEL_GRANT_CAP, KERNEL_AUTH_TOKEN, 'revoke_cap2'), 0n);
    const snapRev = new Uint8Array(dispHi.u8);
    setIo(ioHi, 3n, 0n, 0n, 0n, 2n, 2n, 0x11111111n);
    assert.equal(runChecked(dispHi, ioHi, OP_CREATE_SURFACE, 2n, 'revoked_cap2_denied'), ERR_CAP_DENIED);
    assert.equal(Buffer.compare(dispHi.u8, snapRev), 0, 'revoked cap mutated %disp!');
    capDeniedCount++;

    // 9. Randomized stateful fuzzing across `hi` & `lo` PROT_NONE up to 5,000 calls
    const rng = new SplitMix64(0x20261206_50334233n);
    dispLo.u8.set(dispHi.u8);
    ioLo.u8.fill(0);

    const TARGET_CALLS = 5000;
    const sips = [101n, 202n, 303n, 404n];

    while (totalCalls < TARGET_CALLS) {
      const useHi = (totalCalls & 1) === 0;
      const dBuf = useHi ? dispHi : dispLo;
      const iBuf = useHi ? ioHi : ioLo;
      const mode = rng.nextInt(100);

      if (mode < 10) {
        // OP_KERNEL_GRANT_CAP (valid or non-kernel)
        const isKern = rng.nextInt(3) !== 0;
        const capId = BigInt(rng.nextInt(18));
        const val = BigInt(rng.nextInt(2));
        const sip = sips[rng.nextInt(sips.length)];
        const rts = BigInt(rng.nextInt(32));
        setIo(iBuf, capId, val, sip, rts);
        const rc = runChecked(
          dBuf,
          iBuf,
          OP_KERNEL_GRANT_CAP,
          isKern ? KERNEL_AUTH_TOKEN : BigInt(rng.nextInt(16)),
          `fuzz_grant_${totalCalls}`,
        );
        if (rc === ERR_CAP_DENIED) capDeniedCount++;
        else if (rc === ERR_FB_OOB) oobDeniedCount++;
      } else if (mode < 30) {
        // OP_CREATE_SURFACE
        const bad = rng.nextInt(4) === 0;
        const sid = BigInt(rng.nextInt(bad ? 10 : 8));
        const spoofOwn = sips[rng.nextInt(sips.length)];
        const x = BigInt(rng.nextInt(bad ? 20 : 16));
        const y = BigInt(rng.nextInt(bad ? 20 : 16));
        const maxW = x < 16n ? Number(16n - x) : 4;
        const maxH = y < 16n ? Number(16n - y) : 4;
        const w = bad ? BigInt(rng.nextInt(20)) : BigInt(1 + rng.nextInt(maxW));
        const h = bad ? BigInt(rng.nextInt(20)) : BigInt(1 + rng.nextInt(maxH));
        const rgba = rng.nextU64() & U32_MASK;
        const cap = BigInt(rng.nextInt(18));
        setIo(iBuf, sid, spoofOwn, x, y, w, h, rgba);
        const rc = runChecked(dBuf, iBuf, OP_CREATE_SURFACE, cap, `fuzz_create_${totalCalls}`);
        if (rc === ERR_CAP_DENIED) capDeniedCount++;
        else if (rc === ERR_SURFACE_SLOT_LIVE) liveSlotDeniedCount++;
        else if (rc === ERR_FB_OOB) oobDeniedCount++;
      } else if (mode < 50) {
        // OP_RECONFIG_SURFACE
        const sid = BigInt(rng.nextInt(9));
        const curGen = sid < 8n ? readU64LE(dBuf.u8, 576 + Number(sid) * 64 + 16) : 1n;
        const gen = rng.nextInt(4) === 0 ? curGen + 1n : curGen;
        const x = BigInt(rng.nextInt(16));
        const y = BigInt(rng.nextInt(16));
        const w = BigInt(1 + rng.nextInt(Number(16n - x)));
        const h = BigInt(1 + rng.nextInt(Number(16n - y)));
        const rgba = rng.nextU64() & U32_MASK;
        const cap = BigInt(rng.nextInt(18));
        setIo(iBuf, sid, gen, x, y, w, h, rgba);
        const rc = runChecked(dBuf, iBuf, OP_RECONFIG_SURFACE, cap, `fuzz_reconfig_${totalCalls}`);
        if (rc === ERR_CAP_DENIED) capDeniedCount++;
        else if (rc === ERR_STALE_GENERATION) staleGenDeniedCount++;
        else if (rc === ERR_FB_OOB) oobDeniedCount++;
      } else if (mode < 70) {
        // OP_DRAW_RECT
        const sid = BigInt(rng.nextInt(9));
        const curGen = sid < 8n ? readU64LE(dBuf.u8, 576 + Number(sid) * 64 + 16) : 1n;
        const gen = rng.nextInt(4) === 0 ? curGen + 1n : curGen;
        const rgba = rng.nextU64() & U32_MASK;
        const cap = BigInt(rng.nextInt(18));
        setIo(iBuf, sid, gen, rgba);
        const rc = runChecked(dBuf, iBuf, OP_DRAW_RECT, cap, `fuzz_draw_${totalCalls}`);
        if (rc === ERR_CAP_DENIED) capDeniedCount++;
        else if (rc === ERR_STALE_GENERATION) staleGenDeniedCount++;
        else if (rc === ERR_FB_OOB) oobDeniedCount++;
      } else if (mode < 85) {
        // OP_COMPOSITE
        const sid = BigInt(rng.nextInt(9));
        const curGen = sid < 8n ? readU64LE(dBuf.u8, 576 + Number(sid) * 64 + 16) : 1n;
        const gen = rng.nextInt(4) === 0 ? curGen + 1n : curGen;
        const cap = BigInt(rng.nextInt(18));
        setIo(iBuf, sid, gen);
        const rc = runChecked(dBuf, iBuf, OP_COMPOSITE, cap, `fuzz_comp_${totalCalls}`);
        if (rc === ERR_CAP_DENIED) capDeniedCount++;
        else if (rc === ERR_STALE_GENERATION) staleGenDeniedCount++;
        else if (rc === ERR_FB_OOB) oobDeniedCount++;
        else if (rc > 0n) {
          compositeCalls++;
          totalPixelsWritten += Number(rc);
        }
      } else if (mode < 96) {
        // OP_DESTROY_SURFACE
        const sid = BigInt(rng.nextInt(9));
        const curGen = sid < 8n ? readU64LE(dBuf.u8, 576 + Number(sid) * 64 + 16) : 1n;
        const gen = rng.nextInt(4) === 0 ? curGen + 1n : curGen;
        const cap = BigInt(rng.nextInt(18));
        setIo(iBuf, sid, gen);
        const rc = runChecked(dBuf, iBuf, OP_DESTROY_SURFACE, cap, `fuzz_destroy_${totalCalls}`);
        if (rc === ERR_CAP_DENIED) capDeniedCount++;
        else if (rc === ERR_STALE_GENERATION) staleGenDeniedCount++;
        else if (rc === ERR_FB_OOB) oobDeniedCount++;
      } else {
        // Invalid op
        const badOp = BigInt(6 + rng.nextInt(20));
        setIo(iBuf, 0n);
        assert.equal(runChecked(dBuf, iBuf, badOp, 0n, `fuzz_inv_${totalCalls}`), ERR_INVALID_OP);
      }
    }

    const liveWallMs = Number((performance.now() - tLive).toFixed(3));
    const totalWallMs = Number((performance.now() - tStart).toFixed(3));

    console.log(
      `[Stage 2 PASS] ${totalCalls} live AMD Zen 5 PROT_NONE calls (hi=${hiCalls}, lo=${loCalls}, 0 mismatches, 0 SIGSEGV) in ${liveWallMs} ms | composites=${compositeCalls} (pixels=${totalPixelsWritten}) | cap_denied=${capDeniedCount} | live_slot_denied=${liveSlotDeniedCount} | stale_gen_denied=${staleGenDeniedCount} | oob_denied=${oobDeniedCount}`,
    );

    const receipt = {
      schema: 'noble-p3b-gpu-auth-cap-receipt/v1',
      milestone: 'P3B-Track3-GPU-Auth-Cap-Kernel',
      closes_finding: 'Astra-P1-10-Caller-Identity-Impersonation',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      host_cpu: cpuModel,
      compiler_chain: 'noble-lower compile-store-world (0 Clang/LLVM, 0 .ncore, 0 C11)',
      trust_model: pccJson.trust_model,
      kernel: {
        source_relpath: 'kernels/os/os_gpu_compositor_auth.nssa',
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
        tamper_negative_control: {
          passed: true,
          error_code: negJson.error_code,
          bit_flip_offset_in_text: bitFlipOffsetInText,
        },
      },
      live_zen5_prot_none_fuzz: {
        total_calls: totalCalls,
        hi_guard_calls: hiCalls,
        lo_guard_calls: loCalls,
        mismatches: 0,
        sigsegv_count: 0,
        composite_calls: compositeCalls,
        total_pixels_written: totalPixelsWritten,
        cap_denied_count: capDeniedCount,
        live_slot_denied_count: liveSlotDeniedCount,
        stale_gen_denied_count: staleGenDeniedCount,
        oob_denied_count: oobDeniedCount,
        wall_ms: liveWallMs,
      },
      total_wall_ms: totalWallMs,
    };

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`);
      console.log(`\n[Stage 3 PASS] Wrote receipt: verification/gpu-lower/receipts/p3b-gpu-auth-cap-receipt.json`);
    }
  } finally {
    for (const r of mappedRegions) {
      libc.symbols.munmap(r.ptr, r.len);
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
