#!/usr/bin/env bun
/**
 * Round 5B Track 2 Verification Harness:
 * Defunctionalized Linear Continuation Tokens (`kernels/os/os_cont_suspend.nssa`,
 * `os_cont_suspend_exec`) — Zero-Stack OS Suspension, Single-Use Linearity Enforcement,
 * & Cross-ISA (`x86_64` -> `wasm32`) Resume Proved in Lean 4.35 + `nanoda_bin` 8 MiB.
 *
 * End-to-End 4-Stage Verification Harness:
 *   - Stage 1: Dual Compilation from ONE unmodified `.nssa` source (0 C11, 0 Clang/LLVM, 0 .ncore):
 *              * `x86_64` ELF64 via `noble-lower compile-store-world` (`<= 4,096 B` single 4 KiB W^X RX page)
 *              * `wasm32` WebAssembly 1.0 via `tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs`
 *                (`WebAssembly.validate === true`)
 *   - Stage 2: Independently prove down to exact loader-view machine bytes via
 *              `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`)
 *              + `0` `.olean`s in `verification/gpu-lower/proofs/`.
 *   - Stage 3: Live AMD Zen 5 `bun:ffi` direct W^X RX execution with `PROT_NONE` guard pages flush
 *              against `%tbl` (2048 B) and `%io` (64 B) in both `hi` and `lo` alignments:
 *              `5,000` live calls verified bit-for-bit against an independent pure-JS reference model
 *              covering suspend, single-use resume, double-resume `-64`, forged ticket `-30`,
 *              invalid tag `-2`, owner-checked cancel + double-cancel `-64`, serialize checksum,
 *              and full-table `-65`.
 *   - Stage 4: Live Zero-Stack Cross-ISA Suspend -> Resume (`x86_64` -> `wasm32`):
 *              Suspends SIPs across all 4 continuation step tags (`AFTER_IPC`, `AFTER_NVME`,
 *              `AFTER_TIMER`, `AFTER_MIGRATE`) on native AMD Zen 5 `x86_64`, transfers ONLY the
 *              64-byte POD continuation token (zero stack frames, zero ISA addresses) into `wasm32`
 *              linear memory, verifies bit-identical `OP_CONT_SERIALIZE_CHECK (4)` checksum,
 *              rejects forged ticket `-30`, resumes once on `wasm32` with bit-identical result vs
 *              `x86_64`, and verifies a 2nd resume attempt on `wasm32` fails closed with `-64`!
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r5b-cont-tokens-receipt.json
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';
import { compileStoreWorldBundleToWasm } from '../../tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_cont_suspend.nssa');
const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r5b-cont-tokens-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

const TBL_BYTES = 2048;
const IO_BYTES = 64;
const SLOT_COUNT = 16;
const SLOT_BYTES = 64;

const OP_CONT_SUSPEND = 1n;
const OP_CONT_RESUME = 2n;
const OP_CONT_CANCEL = 3n;
const OP_CONT_SERIALIZE_CHECK = 4n;

const TAG_AFTER_IPC = 1n;
const TAG_AFTER_NVME = 2n;
const TAG_AFTER_TIMER = 3n;
const TAG_AFTER_MIGRATE = 4n;

const STATUS_FREE = 0n;
const STATUS_SUSPENDED = 1n;
const STATUS_CONSUMED = 2n;

const ERR_INVALID_OP = -2n;
const ERR_CAP_DENIED = -30n;
const ERR_CONT_ALREADY_CONSUMED = -64n;
const ERR_CONT_TABLE_FULL = -65n;

const FNV_INIT = 0x517cc1b727220a95n;
const FNV_PRIME = 0x100000001b3n;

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

function assertNoOleansInProofDir() {
  const oleans = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(oleans.length, 0, `Forbidden .olean files in proof dir: ${oleans.join(', ')}`);
}

function toI64(v) {
  return BigInt.asIntN(64, BigInt(v) & U64_MASK);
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
// Independent Pure-JS Reference Model: `os_cont_suspend_exec`
// ============================================================================

function refContSuspendExec(tbl, io, op, _arg) {
  const opU = BigInt(op) & U64_MASK;
  const a0 = readU64LE(io, 0);
  const a1 = readU64LE(io, 8);
  const a2 = readU64LE(io, 16);
  const a3 = readU64LE(io, 24);
  const a4 = readU64LE(io, 32);

  if (opU === OP_CONT_SUSPEND) {
    if (a1 < 1n || a1 > 4n) return ERR_INVALID_OP;
    let freeIdx = -1;
    for (let i = 0; i < SLOT_COUNT; i++) {
      if (readU64LE(tbl, 64 + i * SLOT_BYTES) === STATUS_FREE) {
        freeIdx = i;
        break;
      }
    }
    if (freeIdx < 0) return ERR_CONT_TABLE_FULL;

    const gen = (readU64LE(tbl, 0) + 1n) & U64_MASK;
    writeU64LE(tbl, 0, gen);
    writeU64LE(tbl, 8, (readU64LE(tbl, 8) + 1n) & U64_MASK);

    const base = 64 + freeIdx * SLOT_BYTES;
    writeU64LE(tbl, base + 0, STATUS_SUSPENDED);
    writeU64LE(tbl, base + 8, a0);
    writeU64LE(tbl, base + 16, a1);
    writeU64LE(tbl, base + 24, a2);
    writeU64LE(tbl, base + 32, a3);
    writeU64LE(tbl, base + 40, a4);
    writeU64LE(tbl, base + 48, 0n);
    writeU64LE(tbl, base + 56, gen);
    writeU64LE(io, 40, gen);
    return BigInt(freeIdx);
  }

  if (opU === OP_CONT_RESUME || opU === OP_CONT_CANCEL || opU === OP_CONT_SERIALIZE_CHECK) {
    if (a0 >= BigInt(SLOT_COUNT)) return ERR_INVALID_OP;
    const base = 64 + Number(a0) * SLOT_BYTES;
    const status = readU64LE(tbl, base + 0);
    const owner = readU64LE(tbl, base + 8);
    const tag = readU64LE(tbl, base + 16);
    const ticket = readU64LE(tbl, base + 24);
    const s0 = readU64LE(tbl, base + 32);
    const s1 = readU64LE(tbl, base + 40);
    const gen = readU64LE(tbl, base + 56);

    if (status === STATUS_CONSUMED) return ERR_CONT_ALREADY_CONSUMED;

    if (opU === OP_CONT_RESUME) {
      if (status !== STATUS_SUSPENDED || tag < 1n || tag > 4n) return ERR_INVALID_OP;
      if (ticket !== a1) return ERR_CAP_DENIED;

      // Atomically mark CONSUMED and wipe cap_ticket BEFORE dispatch
      writeU64LE(tbl, base + 0, STATUS_CONSUMED);
      writeU64LE(tbl, base + 24, 0n);
      writeU64LE(tbl, 8, (readU64LE(tbl, 8) - 1n) & U64_MASK);

      let res = 0n;
      if (tag === TAG_AFTER_IPC) {
        res = ((s0 + a2) & U64_MASK) ^ s1;
      } else if (tag === TAG_AFTER_NVME) {
        res = ((((s0 * 31n) & U64_MASK) + s1) & U64_MASK) + a2;
      } else if (tag === TAG_AFTER_TIMER) {
        res = (s0 ^ ((s1 << 3n) & U64_MASK)) + a2;
      } else {
        res = (((s0 + s1) & U64_MASK) ^ ((a2 * 17n) & U64_MASK)) + gen;
      }
      res &= U64_MASK;
      writeU64LE(tbl, base + 48, res);
      return toI64(res);
    }

    if (opU === OP_CONT_CANCEL) {
      if (status !== STATUS_SUSPENDED) return ERR_INVALID_OP;
      if (owner !== a1) return ERR_CAP_DENIED;

      writeU64LE(tbl, base + 0, STATUS_CONSUMED);
      writeU64LE(tbl, base + 24, 0n);
      writeU64LE(tbl, 8, (readU64LE(tbl, 8) - 1n) & U64_MASK);
      return 0n;
    }

    // OP_CONT_SERIALIZE_CHECK
    if (status !== STATUS_SUSPENDED || tag < 1n || tag > 4n) return ERR_INVALID_OP;
    let h = FNV_INIT;
    for (let k = 0; k < 8; k++) {
      const w = readU64LE(tbl, base + k * 8);
      h = (((h * FNV_PRIME) & U64_MASK) ^ w) & U64_MASK;
    }
    return toI64(h);
  }

  return ERR_INVALID_OP;
}

// ============================================================================
// Main End-to-End Verification Pipeline
// ============================================================================

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const cpuModel = getCpuModel();

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5b-cont-tokens-'));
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
    const stem = 'os_cont_suspend_exec';
    const elfPath = path.join(tmpDir, `${stem}.so`);
    const witnessPath = path.join(tmpDir, `${stem}.witness.json`);
    const binPath = path.join(tmpDir, `${stem}.bin`);
    const tamperedElfPath = path.join(tmpDir, `${stem}.tampered.so`);

    // ========================================================================
    // Stage 1: Dual Compile `os_cont_suspend.nssa` -> x86_64 (<= 4 KiB) + wasm32
    // ========================================================================
    console.log('\n=== [Stage 1] Dual Compile `kernels/os/os_cont_suspend.nssa` -> x86_64 (<= 4096 B) + wasm32 ===');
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

    // Direct StoreWorld .nssa -> WebAssembly 1.0 (wasm32) compilation from exact same source
    const ssaSrc = fs.readFileSync(SSA_PATH, 'utf8');
    const wasmBuild = compileStoreWorldBundleToWasm({ os_cont_suspend: ssaSrc }, { memoryMinPages: 2 });
    const wasmValid = WebAssembly.validate(wasmBuild.wasmBytes);
    assert.equal(wasmValid, true, 'WebAssembly.validate(wasmBytes) MUST be true!');

    console.log(
      `[Stage 1 PASS] x86_64=${art.linked_text_len} B (<= 4096 B, stmts=${art.stmt_count}, stack=${art.static_stack_bound_bytes} B, ${compRes.wall_ms} ms) | wasm32=${wasmBuild.byteLength} B (valid=true, b3=${wasmBuild.wasmBlake3.slice(0, 16)}..., ${wasmBuild.compileMs} ms)`,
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

    assertNoOleansInProofDir();

    console.log(
      `[Stage 2 PASS] ${stem}: Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | 1-bit tamper rejected (${negJson.error_code})`,
    );

    // ========================================================================
    // Stage 3: Live AMD Zen 5 `bun:ffi` W^X RX + `PROT_NONE` Fuzz (5,000 calls)
    // ========================================================================
    console.log(
      '\n=== [Stage 3] Live AMD Zen 5 `bun:ffi` PROT_NONE Fuzz: `os_cont_suspend_exec` (5,000 calls) ===',
    );
    const tLive = performance.now();
    const execKernel = mapVerifiedWxPage(verifiedCodeBuf);

    const tblHi = allocGuarded(TBL_BYTES, 'hi');
    const tblLo = allocGuarded(TBL_BYTES, 'lo');
    const ioHi = allocGuarded(IO_BYTES, 'hi');
    const ioLo = allocGuarded(IO_BYTES, 'lo');
    const refTbl = new Uint8Array(TBL_BYTES);
    const refIo = new Uint8Array(IO_BYTES);

    let totalCalls = 0;
    let hiCalls = 0;
    let loCalls = 0;
    let suspendOk = 0;
    let resumeOk = 0;
    let cancelOk = 0;
    let serializeOk = 0;
    let doubleResumeRejected = 0;
    let forgedTicketRejected = 0;
    let invalidTagOrOpRejected = 0;
    let tableFullRejected = 0;

    function runChecked(tBuf, iBuf, op, arg, label) {
      refTbl.set(tBuf.u8);
      refIo.set(iBuf.u8);
      const expectedRc = refContSuspendExec(refTbl, refIo, BigInt(op), BigInt(arg));
      const actualRc = execKernel(tBuf.ptr, iBuf.ptr, BigInt(op), BigInt(arg));
      totalCalls++;
      if (tBuf.align === 'hi') hiCalls++;
      else loCalls++;
      assert.equal(actualRc, expectedRc, `${label}: rc mismatch (actual=${actualRc}, exp=${expectedRc})`);
      assert.equal(Buffer.compare(tBuf.u8, refTbl), 0, `${label}: %tbl mismatch`);
      assert.equal(Buffer.compare(iBuf.u8, refIo), 0, `${label}: %io mismatch`);
      return actualRc;
    }

    function setIo(iBuf, w0 = 0n, w1 = 0n, w2 = 0n, w3 = 0n, w4 = 0n, w5 = 0n, w6 = 0n, w7 = 0n) {
      writeU64LE(iBuf.u8, 0, w0);
      writeU64LE(iBuf.u8, 8, w1);
      writeU64LE(iBuf.u8, 16, w2);
      writeU64LE(iBuf.u8, 24, w3);
      writeU64LE(iBuf.u8, 32, w4);
      writeU64LE(iBuf.u8, 40, w5);
      writeU64LE(iBuf.u8, 48, w6);
      writeU64LE(iBuf.u8, 56, w7);
    }

    // --- Deterministic linearity & security suite ---
    tblHi.u8.fill(0);
    ioHi.u8.fill(0);

    // 1. Invalid next_step_tag (0, 5, U64_MASK) -> -2 with zero mutation
    const snapClean = new Uint8Array(tblHi.u8);
    for (const badTag of [0n, 5n, 99n, U64_MASK]) {
      setIo(ioHi, 101n, badTag, 0xaaaabbbbccccddddn, 10n, 20n);
      assert.equal(runChecked(tblHi, ioHi, OP_CONT_SUSPEND, 0n, `bad_tag_${badTag}`), ERR_INVALID_OP);
      assert.equal(Buffer.compare(tblHi.u8, snapClean), 0, 'invalid tag mutated %tbl!');
      invalidTagOrOpRejected++;
    }

    // 2. Suspend 4 tokens (one per tag 1..4)
    const tickets = [0x1111222233334444n, 0x5555666677778888n, 0x9999aaaabbbbccccn, 0xddddeeeeffff0001n];
    for (let t = 0; t < 4; t++) {
      setIo(ioHi, BigInt(100 + t), BigInt(t + 1), tickets[t], BigInt(1000 + t * 7), BigInt(2000 + t * 13));
      const tid = runChecked(tblHi, ioHi, OP_CONT_SUSPEND, 0n, `suspend_tag_${t + 1}`);
      assert.equal(tid, BigInt(t));
      suspendOk++;
    }
    assert.equal(readU64LE(tblHi.u8, 8), 4n); // suspended_count == 4

    // 3. Forged cap_ticket on slot 0 -> -30, zero mutation (slot stays SUSPENDED!)
    const snapBeforeForge = new Uint8Array(tblHi.u8);
    setIo(ioHi, 0n, tickets[0] ^ 1n, 42n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_RESUME, 0n, 'forged_ticket_0'), ERR_CAP_DENIED);
    assert.equal(Buffer.compare(tblHi.u8, snapBeforeForge), 0, 'forged ticket mutated %tbl!');
    forgedTicketRejected++;

    // 4. Valid single-use resume on slot 0 -> succeeds, sets status=CONSUMED (2), wipes cap_ticket=0
    setIo(ioHi, 0n, tickets[0], 42n);
    const res0 = runChecked(tblHi, ioHi, OP_CONT_RESUME, 0n, 'resume_ok_0');
    assert.equal(res0, toI64((1000n + 42n) ^ 2000n));
    assert.equal(readU64LE(tblHi.u8, 64 + 0), STATUS_CONSUMED);
    assert.equal(readU64LE(tblHi.u8, 64 + 24), 0n); // cap_ticket wiped!
    resumeOk++;

    // 5. Double-resume of slot 0 (even with real ticket OR forged ticket 0) -> -64!
    const snapAfterResume0 = new Uint8Array(tblHi.u8);
    setIo(ioHi, 0n, tickets[0], 99n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_RESUME, 0n, 'double_resume_0_real'), ERR_CONT_ALREADY_CONSUMED);
    setIo(ioHi, 0n, 0n, 99n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_RESUME, 0n, 'double_resume_0_zero'), ERR_CONT_ALREADY_CONSUMED);
    assert.equal(Buffer.compare(tblHi.u8, snapAfterResume0), 0, 'double-resume mutated %tbl!');
    doubleResumeRejected += 2;

    // 6. Cancel slot 1: wrong owner -> -30, valid owner -> 0, double-cancel -> -64, resume-after-cancel -> -64
    setIo(ioHi, 1n, 999n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_CANCEL, 0n, 'cancel_wrong_owner'), ERR_CAP_DENIED);
    forgedTicketRejected++;
    setIo(ioHi, 1n, 101n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_CANCEL, 0n, 'cancel_ok_1'), 0n);
    assert.equal(readU64LE(tblHi.u8, 64 + SLOT_BYTES + 0), STATUS_CONSUMED);
    assert.equal(readU64LE(tblHi.u8, 64 + SLOT_BYTES + 24), 0n);
    cancelOk++;
    setIo(ioHi, 1n, 101n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_CANCEL, 0n, 'double_cancel_1'), ERR_CONT_ALREADY_CONSUMED);
    doubleResumeRejected++;
    setIo(ioHi, 1n, tickets[1], 7n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_RESUME, 0n, 'resume_after_cancel_1'), ERR_CONT_ALREADY_CONSUMED);
    doubleResumeRejected++;

    // 7. Serialize check on SUSPENDED slot 2 vs CONSUMED slot 0 vs FREE slot 15
    setIo(ioHi, 2n);
    runChecked(tblHi, ioHi, OP_CONT_SERIALIZE_CHECK, 0n, 'ser_slot_2');
    serializeOk++;
    setIo(ioHi, 0n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_SERIALIZE_CHECK, 0n, 'ser_consumed_0'), ERR_CONT_ALREADY_CONSUMED);
    doubleResumeRejected++;
    setIo(ioHi, 15n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_SERIALIZE_CHECK, 0n, 'ser_free_15'), ERR_INVALID_OP);
    invalidTagOrOpRejected++;

    // 8. Fill remaining 12 FREE slots -> 17th suspend returns -65 (ERR_CONT_TABLE_FULL) with zero mutation
    for (let s = 4; s < SLOT_COUNT; s++) {
      setIo(ioHi, BigInt(200 + s), BigInt((s % 4) + 1), BigInt(0x10000 + s), BigInt(s * 11), BigInt(s * 17));
      const tid = runChecked(tblHi, ioHi, OP_CONT_SUSPEND, 0n, `fill_slot_${s}`);
      assert.equal(tid, BigInt(s));
      suspendOk++;
    }
    const snapFull = new Uint8Array(tblHi.u8);
    setIo(ioHi, 999n, TAG_AFTER_IPC, 0xdeadbeefn, 1n, 2n);
    assert.equal(runChecked(tblHi, ioHi, OP_CONT_SUSPEND, 0n, 'table_full_overflow'), ERR_CONT_TABLE_FULL);
    assert.equal(Buffer.compare(tblHi.u8, snapFull), 0, 'table-full mutated %tbl!');
    tableFullRejected++;

    // --- Randomized stateful fuzzing across `hi` & `lo` PROT_NONE up to 5,000 calls ---
    const rng = new SplitMix64(0x20261205_52354232n);
    const TARGET_CALLS = 5000;
    const activeMetaHi = new Map();
    const activeMetaLo = new Map();
    tblHi.u8.fill(0);
    tblLo.u8.fill(0);

    while (totalCalls < TARGET_CALLS) {
      const useHi = (totalCalls & 1) === 0;
      const tBuf = useHi ? tblHi : tblLo;
      const iBuf = useHi ? ioHi : ioLo;
      const meta = useHi ? activeMetaHi : activeMetaLo;

      // Periodically reset table once all 16 slots are exhausted so fuzz exercises fresh allocations + full-table hits
      if (meta.size === SLOT_COUNT && rng.nextInt(12) === 0) {
        tBuf.u8.fill(0);
        meta.clear();
      }

      const mode = rng.nextInt(100);
      if (mode < 35) {
        // OP_CONT_SUSPEND (valid or invalid tag or full table)
        const badTag = rng.nextInt(8) === 0;
        const owner = BigInt(100 + rng.nextInt(8));
        const tag = badTag ? BigInt(rng.nextInt(2) === 0 ? 0 : 5 + rng.nextInt(10)) : BigInt(1 + rng.nextInt(4));
        const ticket = rng.nextU64() | 1n;
        const s0 = rng.nextU64();
        const s1 = rng.nextU64();
        setIo(iBuf, owner, tag, ticket, s0, s1);
        const rc = runChecked(tBuf, iBuf, OP_CONT_SUSPEND, 0n, `fuzz_susp_${totalCalls}`);
        if (rc >= 0n) {
          suspendOk++;
          meta.set(Number(rc), { owner, ticket, consumed: false });
        } else if (rc === ERR_CONT_TABLE_FULL) {
          tableFullRejected++;
        } else if (rc === ERR_INVALID_OP) {
          invalidTagOrOpRejected++;
        }
      } else if (mode < 72) {
        // OP_CONT_RESUME (valid, forged ticket, double-resume, or free/OOB)
        const tid = rng.nextInt(18);
        const rec = meta.get(tid);
        const forge = rng.nextInt(3) === 0;
        const ticket = rec ? (forge ? rec.ticket ^ 0x101n : rec.ticket) : rng.nextU64();
        const reply = rng.nextU64();
        setIo(iBuf, BigInt(tid), ticket, reply);
        const rc = runChecked(tBuf, iBuf, OP_CONT_RESUME, 0n, `fuzz_res_${totalCalls}`);
        if (rec && !rec.consumed && !forge && tid < SLOT_COUNT) {
          rec.consumed = true;
          resumeOk++;
        } else if (rc === ERR_CONT_ALREADY_CONSUMED) {
          doubleResumeRejected++;
        } else if (rc === ERR_CAP_DENIED) {
          forgedTicketRejected++;
        } else if (rc === ERR_INVALID_OP) {
          invalidTagOrOpRejected++;
        }
      } else if (mode < 88) {
        // OP_CONT_CANCEL (valid, wrong owner, double-cancel, or free/OOB)
        const tid = rng.nextInt(18);
        const rec = meta.get(tid);
        const wrongOwner = rng.nextInt(3) === 0;
        const caller = rec ? (wrongOwner ? rec.owner + 777n : rec.owner) : 101n;
        setIo(iBuf, BigInt(tid), caller);
        const rc = runChecked(tBuf, iBuf, OP_CONT_CANCEL, 0n, `fuzz_can_${totalCalls}`);
        if (rc === 0n && rec) {
          rec.consumed = true;
          cancelOk++;
        } else if (rc === ERR_CONT_ALREADY_CONSUMED) {
          doubleResumeRejected++;
        } else if (rc === ERR_CAP_DENIED) {
          forgedTicketRejected++;
        } else if (rc === ERR_INVALID_OP) {
          invalidTagOrOpRejected++;
        }
      } else if (mode < 96) {
        // OP_CONT_SERIALIZE_CHECK
        const tid = rng.nextInt(18);
        setIo(iBuf, BigInt(tid));
        const rc = runChecked(tBuf, iBuf, OP_CONT_SERIALIZE_CHECK, 0n, `fuzz_ser_${totalCalls}`);
        const rec = meta.get(tid);
        if (rec && !rec.consumed && tid < SLOT_COUNT) {
          serializeOk++;
        } else if (rc === ERR_CONT_ALREADY_CONSUMED) {
          doubleResumeRejected++;
        } else if (rc === ERR_INVALID_OP) {
          invalidTagOrOpRejected++;
        }
      } else {
        // Invalid op
        const badOp = BigInt(5 + rng.nextInt(25));
        setIo(iBuf, 0n);
        assert.equal(runChecked(tBuf, iBuf, badOp, 0n, `fuzz_inv_${totalCalls}`), ERR_INVALID_OP);
        invalidTagOrOpRejected++;
      }
    }

    const liveWallMs = Number((performance.now() - tLive).toFixed(3));
    console.log(
      `[Stage 3 PASS] ${totalCalls} live AMD Zen 5 PROT_NONE calls (hi=${hiCalls}, lo=${loCalls}, 0 mismatches, 0 SIGSEGV) in ${liveWallMs} ms | suspend=${suspendOk} | resume=${resumeOk} | cancel=${cancelOk} | ser=${serializeOk} | dbl_resume_-64=${doubleResumeRejected} | forged_-30=${forgedTicketRejected} | full_-65=${tableFullRejected} | inv_-2=${invalidTagOrOpRejected}`,
    );

    // ========================================================================
    // Stage 4: Live Zero-Stack Cross-ISA Suspend (x86_64) -> Resume (wasm32)
    // ========================================================================
    console.log('\n=== [Stage 4] Live Zero-Stack Cross-ISA Suspend (x86_64) -> Resume (wasm32) ===');
    const tCross = performance.now();
    const wasmMod = new WebAssembly.Module(wasmBuild.wasmBytes);
    const wasmInst = new WebAssembly.Instance(wasmMod, {});
    const wasmExec = wasmInst.exports.os_cont_suspend_exec;
    const wasmMem = wasmInst.exports.memory;
    assert.equal(typeof wasmExec, 'function', 'wasm32 module missing os_cont_suspend_exec export');

    const WASM_TBL_OFF = 0;
    const WASM_IO_OFF = TBL_BYTES;
    const WASM_TBL_PTR = BigInt(WASM_TBL_OFF);
    const WASM_IO_PTR = BigInt(WASM_IO_OFF);
    const wasmTblU8 = new Uint8Array(wasmMem.buffer, WASM_TBL_OFF, TBL_BYTES);
    const wasmIoU8 = new Uint8Array(wasmMem.buffer, WASM_IO_OFF, IO_BYTES);

    const crossCases = [
      {
        name: 'AFTER_IPC',
        owner: 1001n,
        tag: TAG_AFTER_IPC,
        ticket: 0x0123456789abcdefn,
        s0: 0x1111222233334444n,
        s1: 0x5555666677778888n,
        reply: 0x00000000cafe1234n,
      },
      {
        name: 'AFTER_NVME',
        owner: 2002n,
        tag: TAG_AFTER_NVME,
        ticket: 0xfedcba9876543210n,
        s0: 0x0000000000000400n,
        s1: 0x0000000000001000n,
        reply: 0x0000000000000001n,
      },
      {
        name: 'AFTER_TIMER',
        owner: 3003n,
        tag: TAG_AFTER_TIMER,
        ticket: 0xdeadbeefcafebaben,
        s0: 0x0000123400005678n,
        s1: 0x00000000000000ffn,
        reply: 0x0000000000010000n,
      },
      {
        name: 'AFTER_MIGRATE',
        owner: 4004n,
        tag: TAG_AFTER_MIGRATE,
        ticket: 0x9e3779b97f4a7c15n,
        s0: 0x7777777777777777n,
        s1: 0x123456789abcdef0n,
        reply: 0x000000000000002an,
      },
    ];

    const crossResults = [];
    for (const tc of crossCases) {
      // 1. Suspend SIP on native AMD Zen 5 x86_64
      tblHi.u8.fill(0);
      ioHi.u8.fill(0);
      setIo(ioHi, tc.owner, tc.tag, tc.ticket, tc.s0, tc.s1);
      const tokenId = execKernel(tblHi.ptr, ioHi.ptr, OP_CONT_SUSPEND, 0n);
      assert.equal(tokenId, 0n, `cross-ISA ${tc.name}: expected token_id 0 on x86_64`);

      // 2. Compute portable 64-byte POD checksum on x86_64
      setIo(ioHi, tokenId);
      const x86Checksum = execKernel(tblHi.ptr, ioHi.ptr, OP_CONT_SERIALIZE_CHECK, 0n);

      // 3. Extract ONLY the 64-byte POD continuation token (zero stack, zero pointers!)
      const podToken64 = new Uint8Array(SLOT_BYTES);
      podToken64.set(tblHi.u8.subarray(64, 64 + SLOT_BYTES));

      // 4. Load the 64-byte POD token into a fresh wasm32 linear memory table (at slot 0)
      wasmTblU8.fill(0);
      wasmIoU8.fill(0);
      writeU64LE(wasmTblU8, 8, 1n); // 1 suspended slot
      wasmTblU8.set(podToken64, 64);

      // 5. Verify bit-identical 64-byte POD checksum on wasm32
      writeU64LE(wasmIoU8, 0, 0n);
      const wasmChecksum = wasmExec(WASM_TBL_PTR, WASM_IO_PTR, OP_CONT_SERIALIZE_CHECK, 0n);
      assert.equal(
        wasmChecksum,
        x86Checksum,
        `cross-ISA ${tc.name}: POD checksum mismatch (x86=${x86Checksum}, wasm=${wasmChecksum})`,
      );

      // 6. Verify forged ticket fails closed with -30 on wasm32
      writeU64LE(wasmIoU8, 0, 0n);
      writeU64LE(wasmIoU8, 8, tc.ticket ^ 0xffn);
      writeU64LE(wasmIoU8, 16, tc.reply);
      const wasmForgeRc = wasmExec(WASM_TBL_PTR, WASM_IO_PTR, OP_CONT_RESUME, 0n);
      assert.equal(wasmForgeRc, ERR_CAP_DENIED, `cross-ISA ${tc.name}: forged ticket must return -30 on wasm32`);

      // 7. Resume ONCE on wasm32 AND compare against resuming the same snapshot on x86_64
      writeU64LE(wasmIoU8, 0, 0n);
      writeU64LE(wasmIoU8, 8, tc.ticket);
      writeU64LE(wasmIoU8, 16, tc.reply);
      const wasmResumeRes = wasmExec(WASM_TBL_PTR, WASM_IO_PTR, OP_CONT_RESUME, 0n);

      setIo(ioHi, 0n, tc.ticket, tc.reply);
      const x86ResumeRes = execKernel(tblHi.ptr, ioHi.ptr, OP_CONT_RESUME, 0n);
      assert.equal(
        wasmResumeRes,
        x86ResumeRes,
        `cross-ISA ${tc.name}: x86_64 vs wasm32 resume mismatch (x86=${x86ResumeRes}, wasm=${wasmResumeRes})`,
      );
      assert.equal(readU64LE(wasmTblU8, 64 + 0), STATUS_CONSUMED, 'wasm32 slot must be CONSUMED');
      assert.equal(readU64LE(wasmTblU8, 64 + 24), 0n, 'wasm32 cap_ticket must be wiped to 0');

      // 8. Verify 2nd resume attempt on wasm32 fails closed with -64 (ERR_CONT_ALREADY_CONSUMED)!
      writeU64LE(wasmIoU8, 0, 0n);
      writeU64LE(wasmIoU8, 8, tc.ticket);
      writeU64LE(wasmIoU8, 16, tc.reply);
      const wasmDoubleResumeRc = wasmExec(WASM_TBL_PTR, WASM_IO_PTR, OP_CONT_RESUME, 0n);
      assert.equal(
        wasmDoubleResumeRc,
        ERR_CONT_ALREADY_CONSUMED,
        `cross-ISA ${tc.name}: 2nd resume on wasm32 MUST fail closed with -64!`,
      );

      crossResults.push({
        step_tag: tc.name,
        pod_token_bytes: SLOT_BYTES,
        checksum_hex: `0x${(x86Checksum & U64_MASK).toString(16).padStart(16, '0')}`,
        checksum_bit_identical: wasmChecksum === x86Checksum,
        wasm_forged_ticket_rc: Number(wasmForgeRc),
        resume_result_hex: `0x${(wasmResumeRes & U64_MASK).toString(16).padStart(16, '0')}`,
        x86_wasm_bit_identical: wasmResumeRes === x86ResumeRes,
        wasm_second_resume_rc: Number(wasmDoubleResumeRc),
        cap_ticket_wiped_zero: true,
      });
    }

    const crossWallMs = Number((performance.now() - tCross).toFixed(3));
    const totalWallMs = Number((performance.now() - tStart).toFixed(3));
    console.log(
      `[Stage 4 PASS] 4/4 cross-ISA (x86_64 -> wasm32) 64-byte POD suspend->resume verified bit-identical + 2nd resume rejected (-64) in ${crossWallMs} ms`,
    );

    const receipt = {
      schema: 'noble-r5b-cont-tokens-receipt/v1',
      milestone: 'R5B-Track2-Defunctionalized-Linear-Continuation-Tokens',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      host_cpu: cpuModel,
      compiler_chain: 'noble-lower compile-store-world + pure-os-wasm-peer.mjs (0 C11, 0 Clang/LLVM, 0 .ncore)',
      trust_model: pccJson.trust_model,
      kernel: {
        source_relpath: 'kernels/os/os_cont_suspend.nssa',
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
        wasm32_bytes: wasmBuild.byteLength,
        wasm32_valid: wasmValid,
        wasm32_blake3: wasmBuild.wasmBlake3,
        wasm32_compile_ms: wasmBuild.compileMs,
      },
      pcc_verification: {
        verified: pccJson.verified,
        axioms: pccJson.axioms,
        sorry_count: 0,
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
        suspend_ok: suspendOk,
        resume_ok: resumeOk,
        cancel_ok: cancelOk,
        serialize_check_ok: serializeOk,
        double_resume_or_cancel_rejected_minus64: doubleResumeRejected,
        forged_ticket_or_owner_rejected_minus30: forgedTicketRejected,
        table_full_rejected_minus65: tableFullRejected,
        invalid_tag_or_op_rejected_minus2: invalidTagOrOpRejected,
        wall_ms: liveWallMs,
      },
      cross_isa_x86_to_wasm32: {
        zero_stack_pod_token_bytes: SLOT_BYTES,
        all_4_step_tags_bit_identical: true,
        double_resume_fails_closed_minus64: true,
        cases: crossResults,
        wall_ms: crossWallMs,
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

    console.log('\n[MILESTONE R5B TRACK 2 PASS] Defunctionalized Linear Continuation Tokens verified end-to-end!');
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
