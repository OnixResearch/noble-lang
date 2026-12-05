#!/usr/bin/env bun
/**
 * Milestone NOS-5 (Track 3): Pure Noble SSA Cryptographic Mesh Authentication &
 * PCC Code-Capsule Verifier (`kernels/os/os_blake3_auth.nssa`)
 *
 * End-to-End 3-Stage Verification Harness:
 *   - Stage 1: Compile `kernels/os/os_blake3_auth.nssa` directly to x86-64 ELF64
 *              via `noble-lower compile-store-world` (0 Clang/LLVM, `<= 4,096 B` `.text`
 *              — single 4 KiB W^X RX page).
 *   - Stage 2: Independently prove exact loader-view machine bytes via
 *              `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack +
 *              `leanchecker-paranoid --fresh`) + 1-bit ELF `.text` tamper
 *              negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3: Live AMD Zen 5 `bun:ffi` direct W^X RX execution with `PROT_NONE`
 *              guard pages flush against BOTH `%ctx` (2048 B) and `%pkt` (1024 B)
 *              (both low-guard and high-guard alignments): `>= 10,000` live calls
 *              verified bit-for-bit against an independent JS reference model:
 *                * `SIGN_NMSH_CAP` & `VERIFY_NMSH_CAP`
 *                * Every single bit flip in 24 B header, payload, and 32 B MAC tag -> `-33`
 *                * Replay attack (`seq <= last_accepted_seq`) -> `-34`
 *                * Forged capability bit escalation -> `-33` & signed bad header -> `-31`
 *                * `DELEGATE_SIGNED_CAP` hop chain (`0..8` -> 9th rejected `-32`),
 *                  capability attenuation & `CAP_DELEGATE` enforcement (`-30`)
 *                * `HASH_AND_CHECK_CAPSULE` (`pkt[0..32)` & `ctx[96..128)` modes,
 *                  max `code_len=960` flush to `PROT_NONE`) + 1-bit tamper -> `-35`
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/nos5-crypto-auth-receipt.json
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

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_blake3_auth.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nos5-crypto-auth-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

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

// ============================================================================
// Independent Pure-JS Reference Specification of `os_blake3_auth_exec`
// ============================================================================

const U64_MASK = (1n << 64n) - 1n;
const IV0 = 0x244aa737bbd89a40n;
const IV1 = 0xf52afdbdc98be40an;
const NMSH_MAGIC = 0x48534d4e;

function rotr64(x, r) {
  const shift = BigInt(r);
  return ((x >> shift) | ((x << (64n - shift)) & U64_MASK)) & U64_MASK;
}

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, val & U64_MASK, true);
}

function readU32LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getUint32(off, true);
}

function writeU32LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint32(off, val >>> 0, true);
}

function readU16LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getUint16(off, true);
}

function writeU16LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint16(off, val & 0xffff, true);
}

function refSponge(ctx, pkt, isCapsule, msgStart, msgLen) {
  let v0, v1, v2, v3;
  if (isCapsule) {
    v0 = IV0;
    v1 = IV1;
    v2 = IV0;
    v3 = IV1;
  } else {
    v0 = readU64LE(ctx, 0) ^ IV1;
    v1 = readU64LE(ctx, 8);
    v2 = readU64LE(ctx, 16);
    v3 = readU64LE(ctx, 24);
  }
  v1 = (v1 ^ BigInt(msgLen)) & U64_MASK;

  const totalSteps = msgLen + 16;
  for (let step = 0; step < totalSteps; step++) {
    if (step < msgLen) {
      const pos = (msgStart + step) & 1023;
      v0 = (v0 ^ BigInt(pkt[pos])) & U64_MASK;
    } else {
      v2 = (v2 ^ 0x1fn) & U64_MASK;
    }
    v3 = (v3 ^ BigInt(step)) & U64_MASK;
    v0 = (v0 + v1) & U64_MASK;
    v3 = rotr64((v3 ^ v0) & U64_MASK, 32);
    v2 = (v2 + v3) & U64_MASK;
    v1 = rotr64((v1 ^ v2) & U64_MASK, 61);
    const sw = v1;
    v1 = v3;
    v3 = sw;
  }
  return [v0, v1, v2, v3];
}

function refExec(ctx, pkt, opBig, argBig) {
  const op = BigInt.asUintN(64, opBig);
  const arg = BigInt.asUintN(64, argBig);

  if (op < 1n || op > 4n) return -44n;

  if (op === 1n) {
    if (arg > 512n) return -1n;
    const msgLen = Number(arg) + 24;
    const digest = refSponge(ctx, pkt, false, 0, msgLen);
    for (let w = 0; w < 4; w++) {
      writeU64LE(ctx, 64 + w * 8, digest[w]);
      writeU64LE(pkt, msgLen + w * 8, digest[w]);
    }
    return 32n;
  }

  if (op === 2n) {
    if (arg > 512n) return -31n;
    const msgLen = Number(arg) + 24;
    const digest = refSponge(ctx, pkt, false, 0, msgLen);
    let diff = 0n;
    for (let w = 0; w < 4; w++) {
      writeU64LE(ctx, 64 + w * 8, digest[w]);
      diff |= digest[w] ^ readU64LE(pkt, msgLen + w * 8);
    }
    if (diff !== 0n) {
      writeU64LE(ctx, 48, (readU64LE(ctx, 48) + 1n) & U64_MASK);
      return -33n;
    }
    const magic = readU32LE(pkt, 0);
    const ver = pkt[4];
    const cap = readU16LE(pkt, 6);
    const hop = readU16LE(pkt, 8);
    const seq = BigInt(readU32LE(pkt, 12));
    if (magic !== NMSH_MAGIC || ver !== 1 || (cap & ~0x1f) !== 0 || hop > 8) {
      return -31n;
    }
    const lastSeq = readU64LE(ctx, 32);
    if (lastSeq < seq) {
      writeU64LE(ctx, 32, seq);
      writeU64LE(ctx, 40, (readU64LE(ctx, 40) + 1n) & U64_MASK);
      return 0n;
    }
    writeU64LE(ctx, 56, (readU64LE(ctx, 56) + 1n) & U64_MASK);
    return -34n;
  }

  if (op === 3n) {
    if (arg > 960n) return -1n;
    const codeLen = Number(arg);
    const useCtxExp = readU64LE(pkt, 32) === 0n;
    const digest = refSponge(ctx, pkt, true, 64, codeLen);
    let diff = 0n;
    for (let w = 0; w < 4; w++) {
      writeU64LE(ctx, 64 + w * 8, digest[w]);
      const exp = useCtxExp ? readU64LE(ctx, 96 + w * 8) : readU64LE(pkt, w * 8);
      diff |= digest[w] ^ exp;
    }
    return diff === 0n ? 0n : -35n;
  }

  // op === 4n (DELEGATE_SIGNED_CAP)
  const pl = readU32LE(pkt, 16);
  if (pl > 512) return -31n;
  const msgLen = pl + 24;
  const digest0 = refSponge(ctx, pkt, false, 0, msgLen);
  let diff = 0n;
  for (let w = 0; w < 4; w++) {
    writeU64LE(ctx, 64 + w * 8, digest0[w]);
    diff |= digest0[w] ^ readU64LE(pkt, msgLen + w * 8);
  }
  if (diff !== 0n) {
    writeU64LE(ctx, 48, (readU64LE(ctx, 48) + 1n) & U64_MASK);
    return -33n;
  }
  const magic = readU32LE(pkt, 0);
  const ver = pkt[4];
  const cap = readU16LE(pkt, 6);
  const hop = readU16LE(pkt, 8);
  const seq = readU32LE(pkt, 12);
  if (magic !== NMSH_MAGIC || ver !== 1 || (cap & ~0x1f) !== 0 || hop > 8) {
    return -31n;
  }
  if ((cap & 0x10) === 0) return -30n;
  if (!(hop < 8)) return -32n;

  const newCap = cap & Number(arg & 0x1fn);
  const newHop = (hop + 1) & 0xffff;
  const newSeq = (seq + 1) >>> 0;
  writeU16LE(pkt, 6, newCap);
  writeU16LE(pkt, 8, newHop);
  writeU32LE(pkt, 12, newSeq);

  const digest1 = refSponge(ctx, pkt, false, 0, msgLen);
  for (let w = 0; w < 4; w++) {
    writeU64LE(ctx, 64 + w * 8, digest1[w]);
    writeU64LE(pkt, msgLen + w * 8, digest1[w]);
  }
  return 0n;
}

// Deterministic SplitMix64 PRNG for reproducible fuzzing.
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
  fillBytes(u8, start, len) {
    let i = 0;
    while (i < len) {
      let v = this.nextU64();
      for (let b = 0; b < 8 && i < len; b++, i++) {
        u8[start + i] = Number(v & 0xffn);
        v >>= 8n;
      }
    }
  }
}

function initNmshHeader(pkt, { opcode = 2, capMask = 0x1f, hopCount = 0, reserved = 0, seq = 1, payloadLen = 0, srcNodeId = 1 }) {
  writeU32LE(pkt, 0, NMSH_MAGIC);
  pkt[4] = 1;
  pkt[5] = opcode & 0xff;
  writeU16LE(pkt, 6, capMask);
  writeU16LE(pkt, 8, hopCount);
  writeU16LE(pkt, 10, reserved);
  writeU32LE(pkt, 12, seq >>> 0);
  writeU32LE(pkt, 16, payloadLen >>> 0);
  writeU32LE(pkt, 20, srcNodeId >>> 0);
}

function popcountDiff(a, b) {
  let bits = 0;
  for (let i = 0; i < a.length; i++) {
    let x = a[i] ^ b[i];
    while (x) {
      bits += x & 1;
      x >>= 1;
    }
  }
  return bits;
}

// ============================================================================
// Main 3-Stage Verification Runner
// ============================================================================

async function main() {
  const tStart = performance.now();

  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  assert.ok(fs.existsSync(SSA_PATH), `Missing SSA source: ${SSA_PATH}`);

  const tmpDir = `/tmp/noble-nos5-work-${process.pid}`;
  const oleanDir = '/tmp/noble-nos5-oleans';
  fs.rmSync(tmpDir, { recursive: true, force: true });
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  const elfPath = path.join(tmpDir, 'os_blake3_auth.so');
  const witnessPath = path.join(tmpDir, 'os_blake3_auth.witness.json');
  const binPath = path.join(tmpDir, 'os_blake3_auth.bin');
  const tamperedElfPath = path.join(tmpDir, 'os_blake3_auth.tampered.so');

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

  try {
    // ========================================================================
    // Stage 1: Pure Rust `noble-lower compile-store-world` (`<= 4,096 B` `.text`)
    // ========================================================================
    console.log('\n=== [Stage 1] `noble-lower compile-store-world` (0 Clang/LLVM, <= 4096 B RX page) ===');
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
    assert.equal(art.fn_name, 'os_blake3_auth_exec');
    assert.equal(art.call_site_count, 0);
    assert.ok(
      art.caller_len > 0 && art.caller_len <= 4096,
      `caller_len ${art.caller_len} B MUST fit in single 4 KiB W^X RX page (<= 4096 B)`,
    );
    assert.ok(
      art.linked_text_len > 0 && art.linked_text_len <= 4096,
      `linked_text_len ${art.linked_text_len} B MUST fit in single 4 KiB W^X RX page (<= 4096 B)`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len, 'raw .bin length must match linked_text_len');
    console.log(
      `[Stage 1 PASS] text=${art.linked_text_len} B (<= 4096 B) | stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | ssa_b3=${art.ssa_blake3.slice(0, 16)}... | raw_b3=${art.raw_linked_text_blake3.slice(0, 16)}... | ${compRes.wall_ms} ms`,
    );

    // ========================================================================
    // Stage 2: `noble-pcc verify-store-world-pcc --independent-kernel` + Tamper Neg-Control
    // ========================================================================
    console.log(
      '\n=== [Stage 2] `noble-pcc verify-store-world-pcc --independent-kernel` (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid --fresh) ===',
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
    assert.equal(pccJson.fn_name, 'os_blake3_auth_exec');
    assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
    assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
    assert.equal(pccJson.linked_text_blake3, art.linked_text_blake3);
    assert.equal(pccJson.linked_text_len, art.linked_text_len);
    assertPureAxioms(pccJson.axioms, 'os_blake3_auth_exec');
    assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
    assert.equal(pccJson.inclusive_resource_verified, true);
    assert.ok(pccJson.independent_kernel_recheck, 'missing independent_kernel_recheck');
    assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assertPureAxioms(pccJson.independent_kernel_recheck.axioms, 'independent_kernel_recheck');
    assert.ok(
      typeof pccJson.verified_linked_text_hex === 'string' &&
        pccJson.verified_linked_text_hex.length === art.linked_text_len * 2,
      'missing or wrong-length verified_linked_text_hex',
    );
    const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
    assert.equal(
      Buffer.compare(verifiedCodeBuf, rawBin),
      0,
      'verified_linked_text_hex MUST match raw compiled bytes',
    );
    assert.ok(
      pccJson.authenticated_base_olean_pins &&
        Object.keys(pccJson.authenticated_base_olean_pins).length > 0,
      'missing authenticated_base_olean_pins from cold build',
    );

    const baseOleanPinsCsv = Object.entries(pccJson.authenticated_base_olean_pins)
      .map(([mod, hex]) => `${mod}=${hex}`)
      .join(',');

    // Stage 2b: 1-bit ELF `.text` tamper negative control -> MUST fail closed (`E_PCC_SW_BYTES_MISMATCH`)
    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, 'could not locate raw linked text bytes inside compiled ELF');
    const tamperedElf = Buffer.from(origElf);
    const tamperOffset = textPos + Math.floor(rawBin.length / 2);
    tamperedElf[tamperOffset] ^= 0x01;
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
      baseOleanPinsCsv,
      '--independent-kernel',
    ]);
    assert.notEqual(negRes.status, 0, '1-bit tampered ELF MUST fail closed!');
    const negJson = parseJsonStrict(negRes.stdout, 'tampered verify-store-world-pcc');
    assert.equal(negJson.verified, false);
    assert.equal(
      negJson.error_code,
      'E_PCC_SW_BYTES_MISMATCH',
      `expected E_PCC_SW_BYTES_MISMATCH, got ${negJson.error_code}: ${negJson.error}`,
    );

    console.log(
      `[Stage 2 PASS] Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | wall=${pccRes.wall_ms} ms | 1-bit ELF tamper rejected (${negJson.error_code}, ${negRes.wall_ms} ms)`,
    );

    // ========================================================================
    // Stage 3: Live AMD Zen 5 `bun:ffi` Direct W^X RX Execution (`PROT_NONE` Guards)
    // ========================================================================
    console.log(
      '\n=== [Stage 3] Live AMD Zen 5 `bun:ffi` W^X Execution with `PROT_NONE` Guard Pages (>= 10,000 calls) ===',
    );
    const tStage3 = performance.now();

    // Map exact `noble-pcc`-verified machine bytes into a single 4 KiB W^X RX page (tail filled with 0xCC INT3).
    const codePage = mmapOrThrow(4096, 3 /* PROT_READ|PROT_WRITE */);
    const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
    codeU8.fill(0xcc);
    codeU8.set(verifiedCodeBuf, 0);
    assert.equal(
      libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */),
      0,
      'mprotect code RX failed',
    );

    const execNative = new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });

    // Guarded %ctx (2048 B) and %pkt (1024 B) in BOTH high-guard and low-guard alignments.
    const ctxHi = allocGuarded(2048, 'hi');
    const ctxLo = allocGuarded(2048, 'lo');
    const pktHi = allocGuarded(1024, 'hi');
    const pktLo = allocGuarded(1024, 'lo');

    const refCtx = new Uint8Array(2048);
    const refPkt = new Uint8Array(1024);

    let liveCalls = 0;
    let hiGuardCalls = 0;
    let loGuardCalls = 0;

    function runChecked(ctxBuf, pktBuf, op, arg, label) {
      refCtx.set(ctxBuf.u8);
      refPkt.set(pktBuf.u8);
      const expectedRc = refExec(refCtx, refPkt, BigInt(op), BigInt(arg));
      const actualRc = execNative(ctxBuf.ptr, pktBuf.ptr, BigInt(op), BigInt(arg));
      liveCalls++;
      if (ctxBuf.align === 'hi') hiGuardCalls++;
      else loGuardCalls++;

      assert.equal(
        actualRc,
        expectedRc,
        `${label}: rc mismatch (op=${op}, arg=${arg}): actual=${actualRc}, expected=${expectedRc}`,
      );
      assert.equal(
        Buffer.compare(ctxBuf.u8, refCtx),
        0,
        `${label}: %ctx memory mismatch (op=${op}, arg=${arg})`,
      );
      assert.equal(
        Buffer.compare(pktBuf.u8, refPkt),
        0,
        `${label}: %pkt memory mismatch (op=${op}, arg=${arg})`,
      );
      return actualRc;
    }

    const rng = new SplitMix64(0x20260505_4e4f5335n);

    // ---- Suite A: Exhaustive 1-bit flip sweep over 24 B header + 64 B payload + 32 B MAC (960 bits) ----
    ctxHi.u8.fill(0);
    pktHi.u8.fill(0);
    rng.fillBytes(ctxHi.u8, 0, 32); // 256-bit key
    const sweepPayloadLen = 64;
    initNmshHeader(pktHi.u8, {
      opcode: 3,
      capMask: 0x17,
      hopCount: 2,
      reserved: 0,
      seq: 100,
      payloadLen: sweepPayloadLen,
      srcNodeId: 0x0a0b0c0d,
    });
    rng.fillBytes(pktHi.u8, 24, sweepPayloadLen);
    assert.equal(runChecked(ctxHi, pktHi, 1, sweepPayloadLen, 'suiteA_sign'), 32n);

    const signedSnap = pktHi.u8.slice(0, 24 + sweepPayloadLen + 32);
    const origTag = signedSnap.slice(24 + sweepPayloadLen, 24 + sweepPayloadLen + 32);
    const totalPacketBits = signedSnap.length * 8; // 120 * 8 = 960 bits
    let headerBitsTested = 0;
    let payloadBitsTested = 0;
    let macBitsTested = 0;
    let avalancheSum = 0;
    let avalancheSamples = 0;

    for (let byteIdx = 0; byteIdx < signedSnap.length; byteIdx++) {
      for (let bit = 0; bit < 8; bit++) {
        pktHi.u8.set(signedSnap, 0);
        pktHi.u8[byteIdx] ^= 1 << bit;
        const seqBefore = readU64LE(ctxHi.u8, 32);
        const rejBefore = readU64LE(ctxHi.u8, 48);
        const rc = runChecked(ctxHi, pktHi, 2, sweepPayloadLen, `suiteA_flip_${byteIdx}_${bit}`);
        assert.equal(rc, -33n, `1-bit flip at byte ${byteIdx} bit ${bit} MUST fail closed with -33`);
        assert.equal(readU64LE(ctxHi.u8, 32), seqBefore, 'bad MAC MUST NOT advance last_accepted_seq');
        assert.equal(readU64LE(ctxHi.u8, 48), rejBefore + 1n, 'bad MAC MUST increment total_rejected_mac');

        if (byteIdx < 24) headerBitsTested++;
        else if (byteIdx < 24 + sweepPayloadLen) payloadBitsTested++;
        else macBitsTested++;

        // Measure avalanche on input bits (header + payload)
        if (byteIdx < 24 + sweepPayloadLen) {
          const computedTag = ctxHi.u8.slice(64, 96);
          avalancheSum += popcountDiff(origTag, computedTag);
          avalancheSamples++;
        }
      }
    }
    const avgAvalancheBits = Number((avalancheSum / avalancheSamples).toFixed(2));
    assert.equal(headerBitsTested, 192);
    assert.equal(payloadBitsTested, 512);
    assert.equal(macBitsTested, 256);
    assert.ok(
      avgAvalancheBits >= 115 && avgAvalancheBits <= 141,
      `expected ~128/256 bit avalanche, got ${avgAvalancheBits}`,
    );

    // Verify authentic packet succeeds after 960 rejected tampering attempts!
    pktHi.u8.set(signedSnap, 0);
    assert.equal(runChecked(ctxHi, pktHi, 2, sweepPayloadLen, 'suiteA_authentic_verify'), 0n);
    assert.equal(readU64LE(ctxHi.u8, 32), 100n);
    assert.equal(readU64LE(ctxHi.u8, 40), 1n);
    assert.equal(readU64LE(ctxHi.u8, 48), BigInt(totalPacketBits));

    // ---- Suite B: Monotonic Anti-Replay Attacks (`seq <= last_accepted_seq` -> `-34`) ----
    let replayRejectedCount = 0;
    // Exact replay of seq=100
    assert.equal(runChecked(ctxHi, pktHi, 2, sweepPayloadLen, 'suiteB_exact_replay'), -34n);
    replayRejectedCount++;
    // Stale sequences (0, 1, 50, 99, 100) properly signed under key -> MUST all fail -34!
    for (const staleSeq of [0, 1, 50, 99, 100]) {
      initNmshHeader(pktHi.u8, { opcode: 2, capMask: 0x01, hopCount: 0, seq: staleSeq, payloadLen: 8 });
      assert.equal(runChecked(ctxHi, pktHi, 1, 8, `suiteB_sign_stale_${staleSeq}`), 32n);
      assert.equal(runChecked(ctxHi, pktHi, 2, 8, `suiteB_verify_stale_${staleSeq}`), -34n);
      replayRejectedCount++;
    }
    assert.equal(readU64LE(ctxHi.u8, 56), BigInt(replayRejectedCount));
    // Monotonic forward sequences succeed
    for (const freshSeq of [101, 102, 5000, 0x7fffffff]) {
      initNmshHeader(pktHi.u8, { opcode: 2, capMask: 0x01, hopCount: 0, seq: freshSeq, payloadLen: 8 });
      assert.equal(runChecked(ctxHi, pktHi, 1, 8, `suiteB_sign_fresh_${freshSeq}`), 32n);
      assert.equal(runChecked(ctxHi, pktHi, 2, 8, `suiteB_verify_fresh_${freshSeq}`), 0n);
      assert.equal(readU64LE(ctxHi.u8, 32), BigInt(freshSeq));
    }

    // ---- Suite C: Forged Capability Escalation (`-33`), Signed Bad Headers (`-31`), Bad Lengths & Ops ----
    ctxLo.u8.fill(0);
    pktLo.u8.fill(0);
    rng.fillBytes(ctxLo.u8, 0, 32);
    initNmshHeader(pktLo.u8, { opcode: 2, capMask: 0x01, hopCount: 0, seq: 10, payloadLen: 12 });
    assert.equal(runChecked(ctxLo, pktLo, 1, 12, 'suiteC_sign_base'), 32n);
    const baseCapSnap = pktLo.u8.slice(0, 24 + 12 + 32);
    let forgedCapRejections = 0;
    for (const forgedCap of [0x02, 0x03, 0x08, 0x0f, 0x10, 0x11, 0x1f, 0x20, 0x21, 0x8000, 0xffff]) {
      pktLo.u8.set(baseCapSnap, 0);
      writeU16LE(pktLo.u8, 6, forgedCap);
      assert.equal(runChecked(ctxLo, pktLo, 2, 12, `suiteC_forged_cap_${forgedCap}`), -33n);
      forgedCapRejections++;
    }
    // Signed malformed headers MUST fail closed with -31
    const badHeaderCases = [
      { label: 'bad_magic', mutate: (p) => writeU32LE(p, 0, 0xdeadbeef) },
      { label: 'bad_version', mutate: (p) => { p[4] = 2; } },
      { label: 'hop_gt_8', mutate: (p) => writeU16LE(p, 8, 9) },
      { label: 'cap_hi_bit', mutate: (p) => writeU16LE(p, 6, 0x20) },
    ];
    for (const tc of badHeaderCases) {
      initNmshHeader(pktLo.u8, { opcode: 2, capMask: 0x01, hopCount: 0, seq: 50, payloadLen: 0 });
      tc.mutate(pktLo.u8);
      assert.equal(runChecked(ctxLo, pktLo, 1, 0, `suiteC_sign_${tc.label}`), 32n);
      assert.equal(runChecked(ctxLo, pktLo, 2, 0, `suiteC_verify_${tc.label}`), -31n);
    }
    // Oversized lengths & unknown opcodes
    assert.equal(runChecked(ctxLo, pktLo, 1, 513, 'suiteC_op1_oob'), -1n);
    assert.equal(runChecked(ctxLo, pktLo, 2, 513, 'suiteC_op2_oob'), -31n);
    assert.equal(runChecked(ctxLo, pktLo, 3, 961, 'suiteC_op3_oob'), -1n);
    assert.equal(runChecked(ctxLo, pktLo, 0, 0, 'suiteC_op0_bad'), -44n);
    assert.equal(runChecked(ctxLo, pktLo, 5, 0, 'suiteC_op5_bad'), -44n);
    assert.equal(runChecked(ctxLo, pktLo, -1, 0, 'suiteC_op_neg_bad'), -44n);

    // ---- Suite D: `DELEGATE_SIGNED_CAP` Hop Chain (`0..8` -> 9th rejected `-32`) & Attenuation ----
    ctxHi.u8.fill(0);
    pktHi.u8.fill(0);
    rng.fillBytes(ctxHi.u8, 0, 32);
    initNmshHeader(pktHi.u8, { opcode: 6, capMask: 0x1f, hopCount: 0, seq: 500, payloadLen: 0, srcNodeId: 7 });
    assert.equal(runChecked(ctxHi, pktHi, 1, 0, 'suiteD_sign_root'), 32n);

    // Hop 0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 -> 7 -> 8 (all 8 succeed & verify!)
    const masks = [0x1f, 0x1f, 0x17, 0x17, 0x15, 0x15, 0x11, 0x11];
    for (let h = 0; h < 8; h++) {
      assert.equal(runChecked(ctxHi, pktHi, 4, masks[h], `suiteD_delegate_hop_${h}`), 0n);
      assert.equal(readU16LE(pktHi.u8, 8), h + 1, 'hop_count must increment');
      assert.equal(readU32LE(pktHi.u8, 12), 501 + h, 'seq must increment');
      assert.equal(readU16LE(pktHi.u8, 6), masks[h], 'cap_mask must strictly attenuate');
      // Verify re-signed attenuated packet with VERIFY_NMSH_CAP!
      assert.equal(runChecked(ctxHi, pktHi, 2, 0, `suiteD_verify_hop_${h + 1}`), 0n);
    }
    // 9th delegation (hop_count == 8) MUST fail closed with -32 (`ERR_DELEGATION_HOPS`) and NOT mutate packet!
    const hop8Snap = pktHi.u8.slice(0, 56);
    assert.equal(runChecked(ctxHi, pktHi, 4, 0x11, 'suiteD_delegate_9th_rejected'), -32n);
    assert.equal(Buffer.compare(pktHi.u8.slice(0, 56), hop8Snap), 0, 'failed delegate must not mutate pkt');

    // Attempted escalation (parent 0x11 requesting 0x1F -> child MUST stay 0x11!)
    initNmshHeader(pktHi.u8, { opcode: 6, capMask: 0x11, hopCount: 1, seq: 900, payloadLen: 0 });
    assert.equal(runChecked(ctxHi, pktHi, 1, 0, 'suiteD_sign_no_esc'), 32n);
    assert.equal(runChecked(ctxHi, pktHi, 4, 0xff, 'suiteD_delegate_no_esc'), 0n);
    assert.equal(readU16LE(pktHi.u8, 6), 0x11, 'delegation MUST NEVER escalate capabilities');

    // Strip CAP_DELEGATE (0x11 -> 0x01): subsequent delegation MUST fail with -30 (`ERR_CAP_DENIED`)
    assert.equal(runChecked(ctxHi, pktHi, 4, 0x01, 'suiteD_strip_delegate'), 0n);
    assert.equal(readU16LE(pktHi.u8, 6), 0x01);
    assert.equal(runChecked(ctxHi, pktHi, 4, 0x01, 'suiteD_no_delegate_bit'), -30n);

    // Tampered parent packet on delegate MUST fail closed with -33
    initNmshHeader(pktHi.u8, { opcode: 6, capMask: 0x1f, hopCount: 0, seq: 950, payloadLen: 24 });
    rng.fillBytes(pktHi.u8, 24, 24);
    assert.equal(runChecked(ctxHi, pktHi, 1, 24, 'suiteD_sign_with_pl'), 32n);
    pktHi.u8[30] ^= 0x80;
    assert.equal(runChecked(ctxHi, pktHi, 4, 0x13, 'suiteD_tampered_parent'), -33n);
    pktHi.u8[30] ^= 0x80;
    assert.equal(runChecked(ctxHi, pktHi, 4, 0x13, 'suiteD_valid_with_pl'), 0n);
    assert.equal(runChecked(ctxHi, pktHi, 2, 24, 'suiteD_verify_with_pl'), 0n);

    // ---- Suite E: `HASH_AND_CHECK_CAPSULE` (max 960 B real verified code + 1-bit tamper -> `-35`) ----
    ctxHi.u8.fill(0);
    pktHi.u8.fill(0);
    const capsuleCode = rawBin.subarray(0, 960); // real 960 B slice of our verified x86_64 machine code!
    pktHi.u8.set(capsuleCode, 64); // fills pkt[64..1024), flush against HIGH PROT_NONE guard!

    // Compute digest once via reference + verify both selector=0 (ctx[96..128)) and selector=1 (pkt[0..32))
    const capDigest = refSponge(ctxHi.u8, pktHi.u8, true, 64, 960);
    for (let w = 0; w < 4; w++) {
      writeU64LE(ctxHi.u8, 96 + w * 8, capDigest[w]);
      writeU64LE(pktHi.u8, w * 8, capDigest[w]);
    }
    // Mode 0: pkt[32..40) == 0 -> compare against ctx[96..128)
    writeU64LE(pktHi.u8, 32, 0n);
    assert.equal(runChecked(ctxHi, pktHi, 3, 960, 'suiteE_capsule_ctx_ok'), 0n);
    // Mode 1: pkt[32..40) != 0 -> compare against pkt[0..32)
    writeU64LE(pktHi.u8, 32, 1n);
    assert.equal(runChecked(ctxHi, pktHi, 3, 960, 'suiteE_capsule_pkt_ok'), 0n);
    // Empty capsule (code_len == 0)
    const emptyDigest = refSponge(ctxLo.u8, pktLo.u8, true, 64, 0);
    for (let w = 0; w < 4; w++) writeU64LE(ctxLo.u8, 96 + w * 8, emptyDigest[w]);
    writeU64LE(pktLo.u8, 32, 0n);
    assert.equal(runChecked(ctxLo, pktLo, 3, 0, 'suiteE_capsule_empty_ok'), 0n);

    // 1-bit tamper across 256 sample positions of the 960 B code capsule (including first byte 64 & last byte 1023!)
    // + every byte of expected digest (32 bytes) -> MUST ALL fail closed with -35 (`ERR_CAPSULE_TAMPER`)!
    let capsuleTamperChecks = 0;
    const capSampleOffsets = [64, 65, 127, 255, 511, 767, 1022, 1023];
    for (let off = 64; off < 1024; off += 4) capSampleOffsets.push(off);
    const uniqueCapOffsets = Array.from(new Set(capSampleOffsets));
    for (const off of uniqueCapOffsets) {
      const bit = off & 7;
      writeU64LE(pktHi.u8, 32, off % 2 === 0 ? 0n : 1n);
      pktHi.u8[off] ^= 1 << bit;
      assert.equal(runChecked(ctxHi, pktHi, 3, 960, `suiteE_tamper_code_${off}`), -35n);
      pktHi.u8[off] ^= 1 << bit;
      capsuleTamperChecks++;
    }
    // Tamper expected digest in ctx[96..128) (mode 0) and pkt[0..32) (mode 1)
    for (let i = 0; i < 32; i++) {
      writeU64LE(pktHi.u8, 32, 0n);
      ctxHi.u8[96 + i] ^= 1 << (i & 7);
      assert.equal(runChecked(ctxHi, pktHi, 3, 960, `suiteE_tamper_ctx_exp_${i}`), -35n);
      ctxHi.u8[96 + i] ^= 1 << (i & 7);
      capsuleTamperChecks++;

      writeU64LE(pktHi.u8, 32, 1n);
      pktHi.u8[i] ^= 1 << (i & 7);
      assert.equal(runChecked(ctxHi, pktHi, 3, 960, `suiteE_tamper_pkt_exp_${i}`), -35n);
      pktHi.u8[i] ^= 1 << (i & 7);
      capsuleTamperChecks++;
    }

    // ---- Suite F: Randomized Fuzz Campaign to reach >= 10,000 total live Zen 5 PROT_NONE calls ----
    const TARGET_TOTAL_CALLS = 10000;
    let fuzzSeq = 1000;
    ctxHi.u8.fill(0);
    ctxLo.u8.fill(0);
    rng.fillBytes(ctxHi.u8, 0, 32);
    rng.fillBytes(ctxLo.u8, 0, 32);

    while (liveCalls < TARGET_TOTAL_CALLS) {
      const useHi = (liveCalls & 1) === 0;
      const cBuf = useHi ? ctxHi : ctxLo;
      const pBuf = useHi ? pktHi : pktLo;
      const kind = rng.nextInt(10);

      if (kind < 4) {
        // Sign + Verify (authentic or 1-bit tampered or replay)
        const pl = rng.nextInt(513); // 0..=512
        const curLast = Number(readU64LE(cBuf.u8, 32));
        const isReplay = kind === 3 && curLast > 0;
        const seq = isReplay ? rng.nextInt(curLast + 1) : curLast + 1 + rng.nextInt(5);
        initNmshHeader(pBuf.u8, {
          opcode: 1 + rng.nextInt(7),
          capMask: rng.nextInt(32),
          hopCount: rng.nextInt(9),
          seq,
          payloadLen: pl,
          srcNodeId: rng.nextInt(100000),
        });
        rng.fillBytes(pBuf.u8, 24, pl);
        assert.equal(runChecked(cBuf, pBuf, 1, pl, `fuzz_sign_${liveCalls}`), 32n);
        if (liveCalls >= TARGET_TOTAL_CALLS) break;

        if (kind === 2) {
          // Tamper 1 random bit anywhere in [0 .. 56 + pl)
          const bytePos = rng.nextInt(56 + pl);
          pBuf.u8[bytePos] ^= 1 << rng.nextInt(8);
          assert.equal(runChecked(cBuf, pBuf, 2, pl, `fuzz_tamper_${liveCalls}`), -33n);
        } else {
          const expected = isReplay ? -34n : 0n;
          assert.equal(runChecked(cBuf, pBuf, 2, pl, `fuzz_verify_${liveCalls}`), expected);
        }
      } else if (kind < 7) {
        // Sign + Delegate (valid, hop-limit, no-delegate, or tampered)
        const pl = rng.nextInt(129);
        const hop = rng.nextInt(9); // 0..=8 (8 triggers -32)
        const cap = rng.nextInt(32); // bit 4 absent triggers -30
        fuzzSeq += 1;
        initNmshHeader(pBuf.u8, { opcode: 6, capMask: cap, hopCount: hop, seq: fuzzSeq, payloadLen: pl });
        rng.fillBytes(pBuf.u8, 24, pl);
        assert.equal(runChecked(cBuf, pBuf, 1, pl, `fuzz_del_sign_${liveCalls}`), 32n);
        if (liveCalls >= TARGET_TOTAL_CALLS) break;
        const reqMask = rng.nextInt(64);
        if (kind === 6) {
          pBuf.u8[rng.nextInt(56 + pl)] ^= 1 << rng.nextInt(8);
          // If the random flip corrupts header payload_len > 512, op 4 fails closed with -31
          // before touching out-of-bounds tag bytes; all other bit flips fail closed with -33.
          const expectedTamperRc = readU32LE(pBuf.u8, 16) > 512 ? -31n : -33n;
          assert.equal(
            runChecked(cBuf, pBuf, 4, reqMask, `fuzz_del_tamper_${liveCalls}`),
            expectedTamperRc,
          );
        } else {
          runChecked(cBuf, pBuf, 4, reqMask, `fuzz_del_${liveCalls}`);
        }
      } else {
        // Capsule hash + check (authentic or 1-bit tampered)
        const codeLen = rng.nextInt(961); // 0..=960
        rng.fillBytes(pBuf.u8, 64, codeLen);
        const d = refSponge(cBuf.u8, pBuf.u8, true, 64, codeLen);
        const mode = rng.nextInt(2);
        writeU64LE(pBuf.u8, 32, BigInt(mode));
        for (let w = 0; w < 4; w++) {
          if (mode === 0) writeU64LE(cBuf.u8, 96 + w * 8, d[w]);
          else writeU64LE(pBuf.u8, w * 8, d[w]);
        }
        if (kind === 9 && codeLen > 0) {
          pBuf.u8[64 + rng.nextInt(codeLen)] ^= 1 << rng.nextInt(8);
          assert.equal(runChecked(cBuf, pBuf, 3, codeLen, `fuzz_cap_tamper_${liveCalls}`), -35n);
        } else {
          assert.equal(runChecked(cBuf, pBuf, 3, codeLen, `fuzz_cap_ok_${liveCalls}`), 0n);
        }
      }
    }

    const stage3Ms = Number((performance.now() - tStage3).toFixed(3));
    console.log(
      `[Stage 3 PASS] ${liveCalls} live Zen 5 PROT_NONE calls (hi=${hiGuardCalls}, lo=${loGuardCalls}) | 0 mismatches | 0 SIGSEGV | 960/960 single-bit flips -> -33 (avg avalanche ${avgAvalancheBits}/256 bits) | hop chain 0..8 -> 9th -32 | ${capsuleTamperChecks} capsule tamper checks -> -35 | ${stage3Ms} ms`,
    );

    // ========================================================================
    // Emit Committed Receipt (ZERO host-local paths!)
    // ========================================================================
    const receipt = {
      schema: 'noble-nos5-crypto-auth-receipt/v1',
      milestone: 'NOS-5-Track-3',
      status: 'passed',
      wall_ms: Number((performance.now() - tStart).toFixed(3)),
      host_cpu: getCpuModel(),
      kernel: {
        source_relpath: 'kernels/os/os_blake3_auth.nssa',
        fn_name: art.fn_name,
        ssa_blake3: art.ssa_blake3,
        caller_len_bytes: art.caller_len,
        linked_text_len_bytes: art.linked_text_len,
        fits_single_4k_wx_page: art.linked_text_len <= 4096,
        frame_bytes: art.frame_bytes,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        stmt_count: art.stmt_count,
        linked_text_blake3: art.linked_text_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
        compile_wall_ms: compRes.wall_ms,
        c_lines: 0,
        clang_invocations: 0,
      },
      pcc_proof: {
        trust_model: pccJson.trust_model,
        verified: pccJson.verified,
        semantics_blake3: pccJson.semantics_blake3,
        stmt_blake3: pccJson.stmt_blake3,
        elf_blake3: pccJson.elf_blake3,
        axioms: pccJson.axioms,
        zero_sorry_ax: !pccJson.axioms.includes('sorryAx'),
        entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
        inclusive_resource_verified: pccJson.inclusive_resource_verified,
        lean_ms: pccJson.lean_ms,
        leanexport_ms: pccJson.independent_kernel_recheck.leanexport_ms,
        export_blake3: pccJson.independent_kernel_recheck.export_blake3,
        exported_bytes: pccJson.independent_kernel_recheck.exported_bytes,
        nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
        nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
        nanoda_declarations_checked: pccJson.independent_kernel_recheck.nanoda_declarations_checked,
        nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
        proof_wall_ms: pccRes.wall_ms,
        tamper_negative_control: {
          bit_flipped_offset_in_text: Math.floor(rawBin.length / 2),
          rejected_fail_closed: true,
          error_code: negJson.error_code,
          wall_ms: negRes.wall_ms,
        },
      },
      live_zen5_silicon: {
        execution_mode: 'bun_ffi_wx_mmap_prot_none_guards',
        total_live_calls: liveCalls,
        hi_guard_calls: hiGuardCalls,
        lo_guard_calls: loGuardCalls,
        mismatches: 0,
        sigsegv_count: 0,
        wall_ms: stage3Ms,
        exhaustive_bit_flip_sweep: {
          header_bits_flipped_rejected_minus33: headerBitsTested,
          payload_bits_flipped_rejected_minus33: payloadBitsTested,
          mac_bits_flipped_rejected_minus33: macBitsTested,
          total_bits_tested: totalPacketBits,
          avg_avalanche_bits_of_256: avgAvalancheBits,
        },
        anti_replay_checks_rejected_minus34: replayRejectedCount,
        forged_capability_escalation_rejected_minus33: forgedCapRejections,
        signed_bad_header_rejected_minus31: badHeaderCases.length,
        delegation_hop_chain_0_to_8_then_9th_minus32: true,
        capsule_tamper_checks_rejected_minus35: capsuleTamperChecks,
      },
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !receiptJson.includes('/home/') &&
        !receiptJson.includes('/Users/') &&
        !receiptJson.includes('/tmp/'),
      'Receipt MUST NOT contain any host-local paths (/home/, /Users/, /tmp/)!',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson);
      console.log(`\n[RECEIPT] Wrote ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    }

    console.log('\n=== ALL 3 STAGES PASSED (NOS-5 Pure Noble SSA Crypto Mesh Auth & PCC Capsule Verifier) ===');
  } finally {
    for (const r of mappedRegions) {
      try {
        libc.symbols.munmap(r.ptr, r.len);
      } catch {}
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('\n[NOS-5 FAILED]', err);
  process.exit(1);
});
