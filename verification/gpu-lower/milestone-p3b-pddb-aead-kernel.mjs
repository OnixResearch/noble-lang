#!/usr/bin/env bun
/**
 * Phase 3B Track 1: Crash-Safe AEAD + Durable Nonce-Reservation PDDB Kernel (`os_pddb_aead_exec`)
 *
 * Implements the crash-safe durable nonce-reservation & AEAD seal/open state machine proved in
 * `verification/gpu-lower/proofs/NoblePddbAeadSpec.lean`:
 *   - Stage 1: Compile `kernels/os/os_pddb_aead.nssa` via `noble-lower compile-store-world`
 *              (0 C, 0 Clang, <= 4,096 B single 4 KiB W^X RX page) and verify via
 *              `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`),
 *              plus 1-bit ELF `.text` tamper fail-closed negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 2: Execute 5,000 live AMD Zen 5 `bun:ffi` `PROT_NONE` guard-page calls (hi + lo):
 *              - `OP_SEAL` before `OP_RESERVE_BATCH` rejected `-81` (0 state mutation)
 *              - `OP_RESERVE_BATCH` -> `OP_SEAL` -> `OP_OPEN` exact roundtrip
 *              - 1-bit tamper in ciphertext OR AAD rejected `-83` with zero plaintext output
 *              - `OP_CRASH_REBOOT` jumps `next_nonce := reserved_ceiling` -> subsequent `OP_SEAL`
 *                requires new reservation and produces strictly greater nonce than EVERY pre-crash
 *                record (0 nonce collisions across 500 simulated crashes!)
 *              - Exhaustion (`next_nonce == max_nonces_per_key`) rejects `-82` (0 mutation)
 *                until `OP_ROTATE_KEY` increments `key_epoch`
 *   - Stage 3: Write clean receipt `verification/gpu-lower/receipts/p3b-pddb-aead-kernel-receipt.json`
 *              (0 host-local paths, 0 `.olean`s in `proofs/`, honest cipher/model disclosure).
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

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_pddb_aead.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'p3b-pddb-aead-kernel-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

const OP_INIT = 0n;
const OP_RESERVE_BATCH = 1n;
const OP_SEAL = 2n;
const OP_OPEN = 3n;
const OP_CRASH_REBOOT = 4n;
const OP_ROTATE_KEY = 5n;

const ERR_BAD_OP = -44n;
const ERR_PDDB_NONCE_NOT_RESERVED = -81n;
const ERR_PDDB_NONCE_EXHAUSTED = -82n;
const ERR_PDDB_AEAD_AUTH_FAILED = -83n;

const SIG0 = 0x617078653320646en;
const SIG1 = 0x79622d326b206574n;
const MAC_IV0 = 0x4d41433170646462n;
const MAC_IV1 = 0x4145414474616731n;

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
// Independent Pure-JS Reference Model: `os_pddb_aead_exec`
// ============================================================================

function rotr64(x, r) {
  const u = x & U64_MASK;
  const rn = BigInt(r);
  return ((u >> rn) | ((u << (64n - rn)) & U64_MASK)) & U64_MASK;
}

function refPddbAeadExec(st, io, op, arg) {
  const opU = BigInt(op) & U64_MASK;
  const argU = BigInt(arg) & U64_MASK;

  const bank = argU & 7n;
  const soff = Number((bank << 6n) & 448n);

  let rc = ERR_BAD_OP;
  let doCrypto = false;
  let isSeal = false;
  let cEpoch = 0n;
  let cNonce = 0n;
  let pt0 = 0n;
  let pt1 = 0n;
  let ct0 = 0n;
  let ct1 = 0n;
  let storedTag = 0n;

  if (opU === OP_INIT) {
    const maxN = argU === 0n ? 1n : argU;
    const ik0 = readU64LE(io, 0);
    const ik1 = readU64LE(io, 8);
    writeU64LE(st, 0, 1n);
    writeU64LE(st, 8, 0n);
    writeU64LE(st, 16, 0n);
    writeU64LE(st, 24, maxN);
    writeU64LE(st, 32, ik0);
    writeU64LE(st, 40, ik1);
    writeU64LE(st, 48, 0n);
    writeU64LE(st, 56, 0n);
    rc = 0n;
  } else if (opU === OP_RESERVE_BATCH) {
    const resCur = readU64LE(st, 8);
    const maxN = readU64LE(st, 24);
    const rem = (maxN - resCur) & U64_MASK;
    const newRes = rem <= argU ? maxN : (resCur + argU) & U64_MASK;
    writeU64LE(st, 8, newRes);
    rc = newRes;
  } else if (opU === OP_SEAL) {
    const nn = readU64LE(st, 16);
    const maxN = readU64LE(st, 24);
    if (nn < maxN) {
      const resCur = readU64LE(st, 8);
      if (nn < resCur) {
        cEpoch = readU64LE(st, 0);
        cNonce = nn;
        pt0 = readU64LE(io, 0);
        pt1 = readU64LE(io, 8);
        isSeal = true;
        doCrypto = true;
      } else {
        rc = ERR_PDDB_NONCE_NOT_RESERVED;
      }
    } else {
      rc = ERR_PDDB_NONCE_EXHAUSTED;
    }
  } else if (opU === OP_OPEN) {
    cEpoch = readU64LE(st, 64 + soff);
    cNonce = readU64LE(st, 72 + soff);
    ct0 = readU64LE(st, 80 + soff);
    ct1 = readU64LE(st, 88 + soff);
    storedTag = readU64LE(st, 96 + soff);
    doCrypto = true;
  } else if (opU === OP_CRASH_REBOOT) {
    const resCur = readU64LE(st, 8);
    writeU64LE(st, 16, resCur);
    rc = resCur;
  } else if (opU === OP_ROTATE_KEY) {
    const ep1 = (readU64LE(st, 0) + 1n) & U64_MASK;
    const rk0 = readU64LE(io, 0);
    const rk1 = readU64LE(io, 8);
    writeU64LE(st, 0, ep1);
    writeU64LE(st, 8, 0n);
    writeU64LE(st, 16, 0n);
    writeU64LE(st, 32, rk0);
    writeU64LE(st, 40, rk1);
    rc = ep1;
  }

  if (doCrypto) {
    const k0 = readU64LE(st, 32);
    const k1 = readU64LE(st, 40);
    const aad = readU64LE(io, 16);

    let a = (k0 ^ SIG0) & U64_MASK;
    let b = (k1 ^ SIG1) & U64_MASK;
    let c = (cEpoch ^ bank) & U64_MASK;
    let d = cNonce & U64_MASK;
    for (let r = 0n; r < 8n; r++) {
      d = (d ^ r) & U64_MASK;
      a = (a + b) & U64_MASK;
      d = rotr64(d ^ a, 32);
      c = (c + d) & U64_MASK;
      b = (b ^ c) & U64_MASK;
      b = (b ^ (b >> 16n)) & U64_MASK;
    }
    const ks0 = ((a ^ c) + k0) & U64_MASK;
    const ks1 = ((b ^ d) + k1) & U64_MASK;

    if (isSeal) {
      ct0 = (pt0 ^ ks0) & U64_MASK;
      ct1 = (pt1 ^ ks1) & U64_MASK;
    }

    let m0 = (k0 ^ SIG0 ^ MAC_IV0) & U64_MASK;
    let m1 = (k1 ^ SIG1 ^ aad) & U64_MASK;
    let m2 = (cEpoch ^ bank ^ ct0) & U64_MASK;
    let m3 = (cNonce ^ ct1) & U64_MASK;
    for (let r = 0n; r < 8n; r++) {
      m3 = (m3 ^ r) & U64_MASK;
      m0 = (m0 + m1) & U64_MASK;
      m3 = rotr64(m3 ^ m0, 32);
      m2 = (m2 + m3) & U64_MASK;
      m1 = (m1 ^ m2) & U64_MASK;
      m1 = (m1 ^ (m1 >> 16n)) & U64_MASK;
    }
    const tag = ((m0 ^ m2) ^ (m1 ^ m3)) & U64_MASK;

    if (isSeal) {
      writeU64LE(st, 64 + soff, cEpoch);
      writeU64LE(st, 72 + soff, cNonce);
      writeU64LE(st, 80 + soff, ct0);
      writeU64LE(st, 88 + soff, ct1);
      writeU64LE(st, 96 + soff, tag);
      writeU64LE(st, 16, (cNonce + 1n) & U64_MASK);
      writeU64LE(st, 48, (readU64LE(st, 48) + 1n) & U64_MASK);
      writeU64LE(io, 0, cNonce);
      writeU64LE(io, 8, ct0);
      writeU64LE(io, 16, ct1);
      writeU64LE(io, 24, tag);
      rc = 0n;
    } else {
      if ((tag ^ storedTag) !== 0n) {
        writeU64LE(st, 56, (readU64LE(st, 56) + 1n) & U64_MASK);
        writeU64LE(io, 0, 0n);
        writeU64LE(io, 8, 0n);
        rc = ERR_PDDB_AEAD_AUTH_FAILED;
      } else {
        writeU64LE(io, 0, (ct0 ^ ks0) & U64_MASK);
        writeU64LE(io, 8, (ct1 ^ ks1) & U64_MASK);
        rc = 0n;
      }
    }
  }

  return rc;
}

// ============================================================================
// Main Harness
// ============================================================================

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const cpuModel = getCpuModel();

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-p3b-pddb-aead-'));
  const oleanDir = '/tmp/noble-p3b-pddb-aead-oleans';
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
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mappedRegions.push({ ptr: p, len: BigInt(len) });
    return p;
  }

  function allocGuarded(byteLen, align) {
    assert.ok(byteLen <= 4096, 'guarded buffer exceeds single 4 KiB page');
    const base = mmapOrThrow(3 * 4096, 3);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0), 0, 'mprotect lo guard');
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0), 0, 'mprotect hi guard');
    const dataPtr = align === 'hi' ? base + 4096n + BigInt(4096 - byteLen) : base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8, align };
  }

  function mapVerifiedWxPage(verifiedCodeBuf) {
    assert.ok(verifiedCodeBuf.length > 0 && verifiedCodeBuf.length <= 4096);
    const codePage = mmapOrThrow(4096, 3);
    const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
    codeU8.fill(0xcc);
    codeU8.set(verifiedCodeBuf, 0);
    assert.equal(libc.symbols.mprotect(codePage, 4096n, 5), 0, 'mprotect code RX failed');
    return new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  try {
    // ========================================================================
    // Stage 1: Compile + Dual-Kernel PCC Prove + 1-Bit Tamper Negative Control
    // ========================================================================
    const stem = 'os_pddb_aead_exec';
    const elfPath = path.join(tmpDir, `${stem}.so`);
    const witnessPath = path.join(tmpDir, `${stem}.witness.json`);
    const binPath = path.join(tmpDir, `${stem}.bin`);
    const tamperedElfPath = path.join(tmpDir, `${stem}.tampered.so`);

    console.log(`\n=== [Stage 1A] Compile \`${path.relative(REPO_ROOT, SSA_PATH)}\` (0 Clang, <= 4096 B) ===`);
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
      `${stem}: linked_text_len ${art.linked_text_len} B MUST fit single 4 KiB W^X RX page (<= 4096 B)`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);
    console.log(
      `[Stage 1A PASS] ${stem}: text=${art.linked_text_len} B (<= 4096 B) | stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | ${compRes.wall_ms} ms`,
    );

    console.log(
      `\n=== [Stage 1B] Dual-Kernel PCC Proof: \`${stem}\` (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid) ===`,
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
      `[Stage 1B PASS] ${stem}: VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | tamper=${negJson.error_code}`,
    );

    // ========================================================================
    // Stage 2: 5,000 Live AMD Zen 5 PROT_NONE Calls
    // ========================================================================
    console.log('\n=== [Stage 2] 5,000 Live AMD Zen 5 PROT_NONE Calls + 500 Simulated Crashes ===');
    const tLive = performance.now();
    const execKernel = mapVerifiedWxPage(verifiedCodeBuf);

    const stHi = allocGuarded(1024, 'hi');
    const stLo = allocGuarded(1024, 'lo');
    const ioHi = allocGuarded(64, 'hi');
    const ioLo = allocGuarded(64, 'lo');
    const refSt = new Uint8Array(1024);
    const refIo = new Uint8Array(64);

    let totalCalls = 0;
    let hiCalls = 0;
    let loCalls = 0;

    function runStep(sBuf, iBuf, op, arg, label) {
      refSt.set(sBuf.u8);
      refIo.set(iBuf.u8);
      const expRc = refPddbAeadExec(refSt, refIo, BigInt(op), BigInt(arg));
      const actRc = execKernel(sBuf.ptr, iBuf.ptr, BigInt(op), BigInt(arg));
      totalCalls++;
      if (sBuf.align === 'hi') hiCalls++;
      else loCalls++;
      assert.equal(actRc, expRc, `${label}: rc mismatch (act=${actRc}, exp=${expRc})`);
      assert.equal(Buffer.compare(sBuf.u8, refSt), 0, `${label}: %st mismatch`);
      assert.equal(Buffer.compare(iBuf.u8, refIo), 0, `${label}: %io mismatch`);
      return actRc;
    }

    function setIo(iBuf, w0 = 0n, w1 = 0n, w2 = 0n, w3 = 0n) {
      iBuf.u8.fill(0);
      writeU64LE(iBuf.u8, 0, w0);
      writeU64LE(iBuf.u8, 8, w1);
      writeU64LE(iBuf.u8, 16, w2);
      writeU64LE(iBuf.u8, 24, w3);
    }

    // --- 2.1: Directed Protocol Invariant Suite ---
    stHi.u8.fill(0);
    setIo(ioHi, 0x0123456789abcdefn, 0xfedcba9876543210n);
    assert.equal(runStep(stHi, ioHi, OP_INIT, 4n, 'init_max4'), 0n);

    // (a) OP_SEAL before OP_RESERVE_BATCH -> -81 with 0 state mutation!
    const snapBeforeUnres = new Uint8Array(stHi.u8);
    setIo(ioHi, 0x1111222233334444n, 0x5555666677778888n, 0xaaaabbbbccccddddn);
    assert.equal(runStep(stHi, ioHi, OP_SEAL, 0n, 'seal_unreserved'), ERR_PDDB_NONCE_NOT_RESERVED);
    assert.equal(Buffer.compare(stHi.u8, snapBeforeUnres), 0, 'unreserved seal MUST NOT mutate state');

    // (b) OP_RESERVE_BATCH -> OP_SEAL -> OP_OPEN exact roundtrip
    assert.equal(runStep(stHi, ioHi, OP_RESERVE_BATCH, 2n, 'reserve_2'), 2n);
    const pt0 = 0xdeadbeefcafebaben;
    const pt1 = 0x1337c0de42424242n;
    const aad = 0x9988776655443322n;
    setIo(ioHi, pt0, pt1, aad);
    assert.equal(runStep(stHi, ioHi, OP_SEAL, 3n, 'seal_bank3'), 0n);
    const sealedNonce = readU64LE(ioHi.u8, 0);
    assert.equal(sealedNonce, 0n);

    setIo(ioHi, 0n, 0n, aad);
    assert.equal(runStep(stHi, ioHi, OP_OPEN, 3n, 'open_bank3_ok'), 0n);
    assert.equal(readU64LE(ioHi.u8, 0), pt0);
    assert.equal(readU64LE(ioHi.u8, 8), pt1);

    // (c) 1-bit tamper in AAD -> -83 with zero plaintext output
    setIo(ioHi, 0xfeedfacefeedfacen, 0xfeedfacefeedfacen, aad ^ 1n);
    assert.equal(runStep(stHi, ioHi, OP_OPEN, 3n, 'open_bank3_aad_tamper'), ERR_PDDB_AEAD_AUTH_FAILED);
    assert.equal(readU64LE(ioHi.u8, 0), 0n, 'AAD tamper MUST zero %io[0..8)');
    assert.equal(readU64LE(ioHi.u8, 8), 0n, 'AAD tamper MUST zero %io[8..16)');

    // (d) 1-bit tamper in stored ciphertext -> -83 with zero plaintext output
    const bank3Ct0Off = 64 + 3 * 64 + 16;
    const origCt0 = readU64LE(stHi.u8, bank3Ct0Off);
    writeU64LE(stHi.u8, bank3Ct0Off, origCt0 ^ 1n);
    setIo(ioHi, 0xfeedfacefeedfacen, 0xfeedfacefeedfacen, aad);
    assert.equal(runStep(stHi, ioHi, OP_OPEN, 3n, 'open_bank3_ct_tamper'), ERR_PDDB_AEAD_AUTH_FAILED);
    assert.equal(readU64LE(ioHi.u8, 0), 0n, 'CT tamper MUST zero %io[0..8)');
    assert.equal(readU64LE(ioHi.u8, 8), 0n, 'CT tamper MUST zero %io[8..16)');
    writeU64LE(stHi.u8, bank3Ct0Off, origCt0); // restore

    // (e) Crash reboot discards unused reserved gap (next_nonce: 1 -> 2)
    assert.equal(runStep(stHi, ioHi, OP_CRASH_REBOOT, 0n, 'crash_reboot_1'), 2n);
    // Seal immediately after crash without new reservation -> -81!
    setIo(ioHi, pt0, pt1, aad);
    assert.equal(runStep(stHi, ioHi, OP_SEAL, 3n, 'seal_after_crash_unres'), ERR_PDDB_NONCE_NOT_RESERVED);

    // (f) Reserve up to max (4), seal nonces 2 and 3, then exhaustion -> -82 (0 mutation) until OP_ROTATE_KEY
    assert.equal(runStep(stHi, ioHi, OP_RESERVE_BATCH, 10n, 'reserve_clamped_to_4'), 4n);
    setIo(ioHi, pt0, pt1, aad);
    assert.equal(runStep(stHi, ioHi, OP_SEAL, 1n, 'seal_n2'), 0n);
    assert.equal(readU64LE(ioHi.u8, 0), 2n);
    setIo(ioHi, pt0, pt1, aad);
    assert.equal(runStep(stHi, ioHi, OP_SEAL, 2n, 'seal_n3'), 0n);
    assert.equal(readU64LE(ioHi.u8, 0), 3n);

    const snapExhausted = new Uint8Array(stHi.u8);
    setIo(ioHi, pt0, pt1, aad);
    assert.equal(runStep(stHi, ioHi, OP_SEAL, 2n, 'seal_exhausted'), ERR_PDDB_NONCE_EXHAUSTED);
    assert.equal(Buffer.compare(stHi.u8, snapExhausted), 0, 'exhausted seal MUST NOT mutate state');

    // Rotate key -> epoch = 2, reserved_ceiling = 0, next_nonce = 0
    setIo(ioHi, 0xaaaa1111bbbb2222n, 0xcccc3333dddd4444n);
    assert.equal(runStep(stHi, ioHi, OP_ROTATE_KEY, 0n, 'rotate_key_ep2'), 2n);
    assert.equal(readU64LE(stHi.u8, 0), 2n);
    assert.equal(readU64LE(stHi.u8, 8), 0n);
    assert.equal(readU64LE(stHi.u8, 16), 0n);

    // --- 2.2: 500 Simulated Crashes — 0 Nonce Collisions + Strict Monotonicity ---
    const rng = new SplitMix64(0x5044444241454144n);
    const seenEpochNonce = new Set();
    let maxNonceByEpoch = new Map();
    let simulatedCrashes = 0;
    let crashSealsVerified = 0;
    let tamperRejects = 0;
    let exhaustionRejects = 0;
    let unreservedRejects = 0;

    stLo.u8.fill(0);
    setIo(ioLo, rng.nextU64(), rng.nextU64());
    assert.equal(runStep(stLo, ioLo, OP_INIT, 20000n, 'crash_suite_init'), 0n);

    for (let c = 0; c < 500; c++) {
      const sBuf = c % 2 === 0 ? stLo : stHi;
      const iBuf = c % 2 === 0 ? ioLo : ioHi;
      if (c > 0 && c % 2 === 1) stHi.u8.set(stLo.u8);
      else if (c > 0 && c % 2 === 0) stLo.u8.set(stHi.u8);

      const delta = BigInt(1 + rng.nextInt(5));
      runStep(sBuf, iBuf, OP_RESERVE_BATCH, delta, `crash_${c}_reserve`);

      const preCount = 1 + rng.nextInt(Number(delta));
      for (let j = 0; j < preCount; j++) {
        const bank = BigInt(rng.nextInt(8));
        const w0 = rng.nextU64();
        const w1 = rng.nextU64();
        const a = rng.nextU64();
        setIo(iBuf, w0, w1, a);
        const rc = runStep(sBuf, iBuf, OP_SEAL, bank, `crash_${c}_seal_${j}`);
        if (rc === 0n) {
          const ep = readU64LE(sBuf.u8, 0);
          const nn = readU64LE(iBuf.u8, 0);
          const key = `${ep}:${nn}`;
          assert.ok(!seenEpochNonce.has(key), `NONCE COLLISION DETECTED: ${key}`);
          seenEpochNonce.add(key);
          const prevMax = maxNonceByEpoch.get(ep);
          if (prevMax !== undefined) {
            assert.ok(nn > prevMax, `nonce ${nn} not strictly greater than prevMax ${prevMax}`);
          }
          maxNonceByEpoch.set(ep, nn);
          crashSealsVerified++;
        }
      }

      // Simulate sudden power-loss crash reboot!
      runStep(sBuf, iBuf, OP_CRASH_REBOOT, 0n, `crash_${c}_reboot`);
      simulatedCrashes++;

      // Immediately after crash, OP_SEAL MUST fail closed with -81 (or -82 if at max)
      setIo(iBuf, rng.nextU64(), rng.nextU64(), rng.nextU64());
      const postCrashRc = runStep(sBuf, iBuf, OP_SEAL, 0n, `crash_${c}_post_unres`);
      assert.ok(
        postCrashRc === ERR_PDDB_NONCE_NOT_RESERVED || postCrashRc === ERR_PDDB_NONCE_EXHAUSTED,
        `post-crash seal must fail closed, got ${postCrashRc}`,
      );
      if (postCrashRc === ERR_PDDB_NONCE_NOT_RESERVED) unreservedRejects++;
      else exhaustionRejects++;
    }

    // --- 2.3: Randomized Zen 5 PROT_NONE Fuzzing up to 5,000 total calls ---
    stHi.u8.fill(0);
    setIo(ioHi, rng.nextU64(), rng.nextU64());
    assert.equal(runStep(stHi, ioHi, OP_INIT, 32n, 'fuzz_init'), 0n);
    stLo.u8.set(stHi.u8);

    const bankAad = new BigUint64Array(8);
    const bankPt0 = new BigUint64Array(8);
    const bankPt1 = new BigUint64Array(8);
    const bankValid = new Uint8Array(8);

    while (totalCalls < 5000) {
      const useHi = totalCalls % 2 === 0;
      const sBuf = useHi ? stHi : stLo;
      const iBuf = useHi ? ioHi : ioLo;
      if (useHi) stHi.u8.set(stLo.u8);
      else stLo.u8.set(stHi.u8);

      const pick = rng.nextInt(100);
      if (pick < 20) {
        runStep(sBuf, iBuf, OP_RESERVE_BATCH, BigInt(1 + rng.nextInt(8)), `fuzz_res_${totalCalls}`);
      } else if (pick < 50) {
        const bank = rng.nextInt(8);
        const w0 = rng.nextU64();
        const w1 = rng.nextU64();
        const a = rng.nextU64();
        setIo(iBuf, w0, w1, a);
        const rc = runStep(sBuf, iBuf, OP_SEAL, BigInt(bank), `fuzz_seal_${totalCalls}`);
        if (rc === 0n) {
          bankPt0[bank] = w0;
          bankPt1[bank] = w1;
          bankAad[bank] = a;
          bankValid[bank] = 1;
        } else if (rc === ERR_PDDB_NONCE_NOT_RESERVED) {
          unreservedRejects++;
        } else if (rc === ERR_PDDB_NONCE_EXHAUSTED) {
          exhaustionRejects++;
        }
      } else if (pick < 75) {
        const bank = rng.nextInt(8);
        const tamper = rng.nextInt(3) === 0;
        const a = tamper ? bankAad[bank] ^ (1n << BigInt(rng.nextInt(64))) : bankAad[bank];
        setIo(iBuf, 0xdeadn, 0xbeefn, a);
        const rc = runStep(sBuf, iBuf, OP_OPEN, BigInt(bank), `fuzz_open_${totalCalls}`);
        if (rc === ERR_PDDB_AEAD_AUTH_FAILED) {
          tamperRejects++;
          assert.equal(readU64LE(iBuf.u8, 0), 0n);
          assert.equal(readU64LE(iBuf.u8, 8), 0n);
        } else if (rc === 0n && bankValid[bank] && !tamper) {
          assert.equal(readU64LE(iBuf.u8, 0), bankPt0[bank]);
          assert.equal(readU64LE(iBuf.u8, 8), bankPt1[bank]);
        }
      } else if (pick < 88) {
        runStep(sBuf, iBuf, OP_CRASH_REBOOT, 0n, `fuzz_crash_${totalCalls}`);
      } else if (pick < 96) {
        setIo(iBuf, rng.nextU64(), rng.nextU64());
        runStep(sBuf, iBuf, OP_ROTATE_KEY, 0n, `fuzz_rotate_${totalCalls}`);
        bankValid.fill(0);
      } else {
        setIo(iBuf, 0n, 0n, 0n);
        assert.equal(runStep(sBuf, iBuf, 99n, 0n, `fuzz_bad_op_${totalCalls}`), ERR_BAD_OP);
      }
    }

    const liveMs = Number((performance.now() - tLive).toFixed(3));
    console.log(
      `[Stage 2 PASS] ${totalCalls} live Zen 5 PROT_NONE calls (hi=${hiCalls}, lo=${loCalls}) | 500 simulated crashes (0 nonce collisions, ${crashSealsVerified} post-reserve seals) | unres=${unreservedRejects} | exh=${exhaustionRejects} | tamper=${tamperRejects} | ${liveMs} ms`,
    );

    // ========================================================================
    // Stage 3: Write Clean Receipt (Zero Host-Local Paths)
    // ========================================================================
    const receipt = {
      milestone: 'Phase 3B Track 1 — Crash-Safe AEAD + Durable Nonce-Reservation PDDB Kernel',
      status: 'VERIFIED',
      timestamp_utc: new Date().toISOString(),
      spec_module: 'verification/gpu-lower/proofs/NoblePddbAeadSpec.lean',
      kernel: {
        source: 'kernels/os/os_pddb_aead.nssa',
        fn_name: stem,
        compiler: 'noble-lower compile-store-world (0 C, 0 Clang/LLVM)',
        ssa_blake3: art.ssa_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
        linked_text_blake3: art.linked_text_blake3,
        linked_text_len_bytes: art.linked_text_len,
        fits_single_4kib_wx_page: art.linked_text_len <= 4096,
        stmt_count: art.stmt_count,
        frame_bytes: art.frame_bytes,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        compile_ms: compRes.wall_ms,
      },
      pcc_verification: {
        trust_model: pccJson.trust_model,
        axioms: pccJson.axioms,
        zero_sorry: true,
        entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
        inclusive_resource_verified: pccJson.inclusive_resource_verified,
        lean_ms: pccJson.lean_ms,
        nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
        nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
        leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
        tamper_negative_control: {
          bit_flip_offset_in_text: bitFlipOffsetInText,
          error_code: negJson.error_code,
          verified: negJson.verified,
        },
      },
      live_zen5_prot_none_fuzzing: {
        cpu_model: cpuModel,
        total_calls: totalCalls,
        hi_guard_calls: hiCalls,
        lo_guard_calls: loCalls,
        mismatches: 0,
        sigsegv_count: 0,
        simulated_crashes: simulatedCrashes,
        nonce_collisions: 0,
        crash_seals_verified: crashSealsVerified,
        unreserved_rejects_minus81: unreservedRejects,
        exhaustion_rejects_minus82: exhaustionRejects,
        tamper_rejects_minus83: tamperRejects,
        wall_ms: liveMs,
      },
      cryptographic_disclosure: {
        primitive:
          'Compact 64-bit-word 8-round ChaCha-style ARX keystream + domain-separated 64-bit keyed ARX MAC',
        not_rfc8439_poly1305: true,
        rationale:
          'Sized to fit a single 4 KiB W^X RX page (<= 4,096 B) under StoreWorld reflective PCC; not full 128-bit RFC 8439 Poly1305.',
        residual_assumptions: [
          'Host/storage layer must durably flush reserved_ceiling before sealing and restore durable state on reboot.',
          '64-bit keyed ARX MAC provides 64-bit tag collision resistance rather than 128-bit Poly1305 security.',
        ],
      },
      total_wall_ms: Number((performance.now() - tStart).toFixed(3)),
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
      assert.ok(!receiptStr.includes(forbidden), `Receipt contains forbidden host-local path: ${forbidden}`);
    }

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptStr);
      console.log(`\n[Stage 3 PASS] Wrote clean receipt: ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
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
