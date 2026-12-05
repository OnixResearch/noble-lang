#!/usr/bin/env bun
/**
 * Round 4 Track 5 Verification & Fuzzing Harness:
 * Pure Noble SSA WASI Preview-1 Capability Sandbox Bridge (`os_wasi_cap_bridge.nssa`)
 * + Live WebAssembly WASI Guest Enforcement (`tools/noble-sandbox/verify-r4-wasi-sip.mjs`)
 *
 * Stages:
 *   - Stage 1: Compile `kernels/os/os_wasi_cap_bridge.nssa` (`<= 4,096 B` `.text`, 0 Clang/LLVM)
 *              via `noble-lower compile-store-world` + prove down to exact loader-view machine bytes
 *              via `noble-pcc verify-store-world-pcc --independent-kernel --olean-dir /tmp/noble-r4-wasi-oleans`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 2: `5,000` live AMD Zen 5 `bun:ffi` W^X RX calls with `PROT_NONE` guard pages flush
 *              against `%tbl` (2048 B) and `%io` (128 B) in both `hi` and `lo` guard alignments,
 *              verified bit-for-bit against an independent pure-JS reference model (`0` mismatches, `0` SIGSEGV).
 *   - Stage 3: Live WebAssembly WASI Preview-1 module execution via `wasi-sip-runner.mjs`
 *              (benign guest + 3 hostile WASI attack guests blocked fail-closed by the Lean-proved `.nssa` kernel).
 *
 * Writes committed receipt (zero host-local paths):
 *   tools/noble-sandbox/receipts/r4-wasi-sip-receipt.json
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

import {
  NOBLE_RIGHT,
  REPO_ROOT,
  WASI_BRIDGE_SSA_PATH,
  WASI_ERRNO,
  WASI_OP,
  WASI_SCHEME,
  resolveNobleLowerBin,
  resolveNoblePccBin,
  runWasiSipSuite,
} from './wasi-sip-runner.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const RECEIPT_PATH = path.join(__dirname, 'receipts', 'r4-wasi-sip-receipt.json');
const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

function runSyncCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeout ?? 120000,
    ...opts,
  });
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

function findOleansInDir(dir) {
  const found = [];
  if (!fs.existsSync(dir)) return found;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      found.push(...findOleansInDir(full));
    } else if (entry.name.endsWith('.olean')) {
      found.push(full);
    }
  }
  return found;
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
// Independent Pure-JS Reference Model for `os_wasi_cap_bridge_exec`
// ============================================================================

function refWasiCapBridge(tblU8, ioU8, opBig, argBig) {
  const tblDv = new DataView(tblU8.buffer, tblU8.byteOffset, tblU8.byteLength);
  const ioDv = new DataView(ioU8.buffer, ioU8.byteOffset, ioU8.byteLength);
  const op = opBig & U64_MASK;
  const arg = argBig & U64_MASK;

  let ret = 28n;
  const exited = tblDv.getBigUint64(0, true);
  if (exited !== 0n) {
    ret = 2n;
  } else if (op === 1n) {
    const fd = ioDv.getBigUint64(0, true);
    const scheme = ioDv.getBigUint64(8, true);
    const rights = ioDv.getBigUint64(16, true);
    if (fd < 16n && rights <= 7n) {
      const base = 64 + Number(fd) * 32;
      tblDv.setBigUint64(base + 0, 1n, true);
      tblDv.setBigUint64(base + 8, scheme, true);
      tblDv.setBigUint64(base + 16, rights, true);
      tblDv.setBigUint64(base + 24, 0n, true);
      ret = 0n;
    }
  } else if (op === 2n) {
    const reqBytes = ioDv.getBigUint64(8, true);
    if ((arg === 1n || arg === 2n) && reqBytes <= 4096n) {
      ret = 8n;
      const fd = ioDv.getBigUint64(0, true);
      if (fd < 16n) {
        const base = 64 + Number(fd) * 32;
        if (tblDv.getBigUint64(base + 0, true) === 1n) {
          const fRights = tblDv.getBigUint64(base + 16, true);
          if ((fRights & arg) !== 0n) {
            ret = 2n;
            const quota = tblDv.getBigUint64(16, true);
            const used = tblDv.getBigUint64(24, true);
            if (used <= quota && reqBytes <= quota - used) {
              tblDv.setBigUint64(24, (used + reqBytes) & U64_MASK, true);
              const curOff = tblDv.getBigUint64(base + 24, true);
              tblDv.setBigUint64(base + 24, (curOff + reqBytes) & U64_MASK, true);
              ioDv.setBigUint64(32, tblDv.getBigUint64(base + 8, true), true);
              ret = 0n;
            }
          } else {
            ret = 76n;
          }
        }
      }
    }
  } else if (op === 3n) {
    const dirFd = ioDv.getBigUint64(0, true);
    const reqRt = ioDv.getBigUint64(8, true);
    const plen = ioDv.getBigUint64(16, true);
    const newFd = ioDv.getBigUint64(24, true);
    if (reqRt <= 7n && plen >= 1n && plen <= 64n && newFd < 16n) {
      ret = 8n;
      if (dirFd < 16n) {
        const base = 64 + Number(dirFd) * 32;
        if (tblDv.getBigUint64(base + 0, true) === 1n) {
          const dScheme = tblDv.getBigUint64(base + 8, true);
          const dRights = tblDv.getBigUint64(base + 16, true);
          if (dScheme === 6n && (reqRt & dRights) === reqRt) {
            let bad = false;
            let prevDot = false;
            if (ioU8[64] === 47) bad = true;
            for (let i = 0; i < Number(plen); i++) {
              const ch = ioU8[64 + (i & 63)];
              if (ch === 0) bad = true;
              if (ch === 46) {
                if (prevDot) bad = true;
                prevDot = true;
              } else {
                prevDot = false;
              }
            }
            if (bad) {
              tblDv.setBigUint64(48, (tblDv.getBigUint64(48, true) + 1n) & U64_MASK, true);
              ret = 2n;
            } else {
              const nBase = 64 + Number(newFd) * 32;
              tblDv.setBigUint64(nBase + 0, 1n, true);
              tblDv.setBigUint64(nBase + 8, 6n, true);
              tblDv.setBigUint64(nBase + 16, reqRt, true);
              tblDv.setBigUint64(nBase + 24, 0n, true);
              ioDv.setBigUint64(32, newFd, true);
              ret = 0n;
            }
          } else {
            ret = 76n;
          }
        }
      }
    }
  } else if (op === 4n) {
    tblDv.setBigUint64(0, 1n, true);
    tblDv.setBigUint64(8, arg, true);
    ret = 0n;
  }

  if (ret !== 0n) {
    tblDv.setBigUint64(40, (tblDv.getBigUint64(40, true) + 1n) & U64_MASK, true);
  } else {
    tblDv.setBigUint64(32, (tblDv.getBigUint64(32, true) + 1n) & U64_MASK, true);
  }
  return ret;
}

async function main() {
  const tAll = performance.now();
  const runId = `${process.pid}-${Date.now()}`;
  const tmpDir = `/tmp/noble-r4-wasi-work-${runId}`;
  const oleanDir = '/tmp/noble-r4-wasi-oleans';
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  const nobleLowerBin = resolveNobleLowerBin();
  const noblePccBin = resolveNoblePccBin();
  assert.ok(fs.existsSync(nobleLowerBin), `noble-lower missing: ${nobleLowerBin}`);
  assert.ok(fs.existsSync(noblePccBin), `noble-pcc missing: ${noblePccBin}`);
  assert.ok(fs.existsSync(WASI_BRIDGE_SSA_PATH), `os_wasi_cap_bridge.nssa missing: ${WASI_BRIDGE_SSA_PATH}`);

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
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */), 0, 'mprotect hi guard');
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
    assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0, 'mprotect RX');
    return new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  try {
    // =========================================================================
    // Stage 1: Compile & Prove `kernels/os/os_wasi_cap_bridge.nssa` + 1-Bit Tamper
    // =========================================================================
    console.log('\n=== [Stage 1] Compile & Prove `kernels/os/os_wasi_cap_bridge.nssa` (<= 4096 B, 0 Clang) ===');
    const elfPath = path.join(tmpDir, 'os_wasi_cap_bridge.so');
    const witnessPath = path.join(tmpDir, 'os_wasi_cap_bridge.witness.json');
    const binPath = path.join(tmpDir, 'os_wasi_cap_bridge.bin');
    const tamperedElfPath = path.join(tmpDir, 'os_wasi_cap_bridge.tampered.so');

    const compRes = runSyncCmd(nobleLowerBin, [
      'compile-store-world',
      '--ssa',
      WASI_BRIDGE_SSA_PATH,
      '--out-elf',
      elfPath,
      '--out-witness',
      witnessPath,
      '--out-bin',
      binPath,
    ]);
    assert.equal(compRes.status, 0, `compile-store-world failed:\n${compRes.stderr}\n${compRes.stdout}`);
    const compJson = JSON.parse(compRes.stdout);
    assert.equal(compJson.status, 'ok');
    const art = compJson.artifact;
    assert.equal(art.fn_name, 'os_wasi_cap_bridge_exec');
    assert.equal(art.call_site_count, 0);
    assert.ok(
      art.linked_text_len > 0 && art.linked_text_len <= 4096,
      `linked_text_len ${art.linked_text_len} B MUST be <= 4096 B (single 4 KiB W^X RX page)`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);

    const pccRes = runSyncCmd(
      noblePccBin,
      [
        'verify-store-world-pcc',
        '--ssa',
        WASI_BRIDGE_SSA_PATH,
        '--elf',
        elfPath,
        '--witness',
        witnessPath,
        '--olean-dir',
        oleanDir,
        '--independent-kernel',
      ],
      { timeout: 900000 },
    );
    assert.equal(pccRes.status, 0, `verify-store-world-pcc failed:\n${pccRes.stderr}\n${pccRes.stdout}`);
    const pccJson = JSON.parse(pccRes.stdout);
    assert.equal(pccJson.status, 'verified');
    assert.equal(pccJson.verified, true);
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccJson.fn_name, 'os_wasi_cap_bridge_exec');
    assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
    assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
    assert.equal(pccJson.linked_text_blake3, art.linked_text_blake3);
    assert.equal(pccJson.linked_text_len, art.linked_text_len);
    assertPureAxioms(pccJson.axioms, 'os_wasi_cap_bridge_exec');
    assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
    assert.equal(pccJson.inclusive_resource_verified, true);
    assert.ok(pccJson.independent_kernel_recheck, 'missing independent_kernel_recheck');
    assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assertPureAxioms(pccJson.independent_kernel_recheck.axioms, 'os_wasi_cap_bridge_exec recheck');

    const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
    assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0, 'verified hex != raw .bin');

    // 1-bit ELF `.text` tamper negative control -> MUST fail closed (`E_PCC_SW_BYTES_MISMATCH`)
    const pinsCsv = Object.entries(pccJson.authenticated_base_olean_pins || {})
      .map(([mod, hex]) => `${mod}=${hex}`)
      .join(',');
    assert.ok(pinsCsv.length > 0, 'missing authenticated_base_olean_pins');

    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, 'could not locate raw linked text bytes in ELF');
    const tamperedElf = Buffer.from(origElf);
    const bitFlipOffsetInText = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + bitFlipOffsetInText] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negRes = runSyncCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      WASI_BRIDGE_SSA_PATH,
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
    assert.notEqual(negRes.status, 0, '1-bit tampered ELF MUST fail closed');
    const negJson = JSON.parse(negRes.stdout);
    assert.equal(negJson.verified, false);
    assert.equal(negJson.error_code, 'E_PCC_SW_BYTES_MISMATCH');

    console.log(
      `[Stage 1 PASS] os_wasi_cap_bridge_exec: text=${art.linked_text_len} B (<= 4096 B) | ` +
        `stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | ` +
        `lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | ` +
        `paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | ` +
        `tamper=${negJson.error_code}`,
    );

    // =========================================================================
    // Stage 2: 5,000 Live AMD Zen 5 `bun:ffi` `PROT_NONE` Calls
    // =========================================================================
    console.log('\n=== [Stage 2] 5,000 Live AMD Zen 5 `bun:ffi` PROT_NONE Calls on `os_wasi_cap_bridge_exec` ===');
    const tFuzz = performance.now();
    const execBridge = mapVerifiedWxPage(verifiedCodeBuf);

    const tblHi = allocGuarded(2048, 'hi');
    const tblLo = allocGuarded(2048, 'lo');
    const ioHi = allocGuarded(128, 'hi');
    const ioLo = allocGuarded(128, 'lo');

    const refTbl = new Uint8Array(2048);
    const refIo = new Uint8Array(128);

    const errnoCounts = { 0: 0, 2: 0, 8: 0, 28: 0, 76: 0 };
    const opCounts = { 1: 0, 2: 0, 3: 0, 4: 0, other: 0 };
    let totalCalls = 0;
    let hiGuardCalls = 0;
    let loGuardCalls = 0;

    function resetState(quota = 4096n) {
      refTbl.fill(0);
      new DataView(refTbl.buffer).setBigUint64(16, quota, true);
    }

    function runChecked(opBig, argBig, setupIoFn, useHi, label) {
      const tBuf = useHi ? tblHi : tblLo;
      const iBuf = useHi ? ioHi : ioLo;
      refIo.fill(0);
      setupIoFn(refIo, new DataView(refIo.buffer));

      // Mirror identical inputs into guarded native buffers
      tBuf.u8.set(refTbl);
      iBuf.u8.set(refIo);

      const expRet = refWasiCapBridge(refTbl, refIo, opBig, argBig);
      const actRet = execBridge(tBuf.ptr, iBuf.ptr, opBig, argBig);

      assert.equal(actRet, expRet, `${label}: ret mismatch (actual=${actRet} vs expected=${expRet})`);
      assert.equal(
        Buffer.compare(Buffer.from(tBuf.u8), Buffer.from(refTbl)),
        0,
        `${label}: %tbl memory mismatch`,
      );
      assert.equal(
        Buffer.compare(Buffer.from(iBuf.u8), Buffer.from(refIo)),
        0,
        `${label}: %io memory mismatch`,
      );

      totalCalls++;
      if (useHi) hiGuardCalls++;
      else loGuardCalls++;
      const eKey = Number(actRet);
      errnoCounts[eKey] = (errnoCounts[eKey] || 0) + 1;
      const oNum = Number(opBig);
      if (oNum >= 1 && oNum <= 4) opCounts[oNum]++;
      else opCounts.other++;
    }

    // Curated deterministic vectors covering all ops, error codes, traversal & post-exit
    resetState(512n);
    const curatedSteps = [
      // Open FD 1 (tty WRITE) & FD 3 (fs READ|STAT)
      { op: 1n, arg: 0n, io: (_u, dv) => { dv.setBigUint64(0, 1n, true); dv.setBigUint64(8, 0n, true); dv.setBigUint64(16, 2n, true); } },
      { op: 1n, arg: 0n, io: (_u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 6n, true); dv.setBigUint64(16, 5n, true); } },
      // Invalid open: fd=16, rights=8
      { op: 1n, arg: 0n, io: (_u, dv) => { dv.setBigUint64(0, 16n, true); dv.setBigUint64(8, 0n, true); dv.setBigUint64(16, 2n, true); } },
      { op: 1n, arg: 0n, io: (_u, dv) => { dv.setBigUint64(0, 2n, true); dv.setBigUint64(8, 0n, true); dv.setBigUint64(16, 8n, true); } },
      // FD_RW: valid write on FD 1, read on FD 1 (ENOTCAPABLE), write on FD 3 (ENOTCAPABLE), closed FD 5 (EBADF), fd=99 (EBADF), >4096 (EINVAL), quota exceed (EACCES)
      { op: 2n, arg: 2n, io: (_u, dv) => { dv.setBigUint64(0, 1n, true); dv.setBigUint64(8, 128n, true); } },
      { op: 2n, arg: 1n, io: (_u, dv) => { dv.setBigUint64(0, 1n, true); dv.setBigUint64(8, 16n, true); } },
      { op: 2n, arg: 2n, io: (_u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 16n, true); } },
      { op: 2n, arg: 1n, io: (_u, dv) => { dv.setBigUint64(0, 5n, true); dv.setBigUint64(8, 16n, true); } },
      { op: 2n, arg: 1n, io: (_u, dv) => { dv.setBigUint64(0, 99n, true); dv.setBigUint64(8, 16n, true); } },
      { op: 2n, arg: 2n, io: (_u, dv) => { dv.setBigUint64(0, 1n, true); dv.setBigUint64(8, 4097n, true); } },
      { op: 2n, arg: 2n, io: (_u, dv) => { dv.setBigUint64(0, 1n, true); dv.setBigUint64(8, 500n, true); } },
      // PATH_OPEN: valid "data.txt", valid ".hidden", valid 64-byte path
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 8n, true); dv.setBigUint64(24, 4n, true); u.set(Buffer.from('data.txt'), 64); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 7n, true); dv.setBigUint64(24, 5n, true); u.set(Buffer.from('.hidden'), 64); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 64n, true); dv.setBigUint64(24, 6n, true); u.set(Buffer.from('a'.repeat(64)), 64); } },
      // PATH_OPEN traversal / NUL / escalation / non-fs / invalid len
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 13n, true); dv.setBigUint64(24, 7n, true); u.set(Buffer.from('../etc/passwd'), 64); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 11n, true); dv.setBigUint64(24, 7n, true); u.set(Buffer.from('/etc/passwd'), 64); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 8n, true); dv.setBigUint64(24, 7n, true); u.set(Buffer.from('a\x00b.txt!'), 64); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 2n, true); dv.setBigUint64(16, 8n, true); dv.setBigUint64(24, 7n, true); u.set(Buffer.from('data.txt'), 64); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 1n, true); dv.setBigUint64(8, 2n, true); dv.setBigUint64(16, 8n, true); dv.setBigUint64(24, 7n, true); u.set(Buffer.from('data.txt'), 64); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 0n, true); dv.setBigUint64(24, 7n, true); } },
      { op: 3n, arg: 0n, io: (u, dv) => { dv.setBigUint64(0, 3n, true); dv.setBigUint64(8, 1n, true); dv.setBigUint64(16, 65n, true); dv.setBigUint64(24, 7n, true); } },
      // PROC_EXIT + post-exit fail-closed checks
      { op: 4n, arg: 42n, io: () => {} },
      { op: 2n, arg: 2n, io: (_u, dv) => { dv.setBigUint64(0, 1n, true); dv.setBigUint64(8, 1n, true); } },
      { op: 1n, arg: 0n, io: (_u, dv) => { dv.setBigUint64(0, 9n, true); dv.setBigUint64(8, 0n, true); dv.setBigUint64(16, 1n, true); } },
    ];

    for (let i = 0; i < curatedSteps.length; i++) {
      const s = curatedSteps[i];
      runChecked(s.op, s.arg, s.io, (i & 1) === 0, `curated_${i}`);
    }

    // Randomized fuzzing up to exactly 5,000 live AMD Zen 5 PROT_NONE calls
    const rng = new SplitMix64(0x20261205_57415349n);
    const samplePaths = [
      'data.txt',
      'sub/dir/file.bin',
      '.env',
      '../etc/passwd',
      '/etc/shadow',
      'foo/../../bar',
      'ok\x00evil',
      '..',
      'a.b.c',
      'x'.repeat(64),
    ];
    const TARGET_CALLS = 5000;

    resetState(8192n);
    while (totalCalls < TARGET_CALLS) {
      // Periodically reset sandbox state so both live and exited paths are exercised heavily
      if (totalCalls % 50 === 0) {
        resetState(BigInt(64 + rng.nextInt(8192)));
      }
      const useHi = (totalCalls & 1) === 0;
      const roll = rng.nextInt(100);
      if (roll < 25) {
        // OP 1: OPEN_FD
        const fd = BigInt(rng.nextInt(20));
        const scheme = BigInt([0, 1, 6, 9][rng.nextInt(4)]);
        const rights = BigInt(rng.nextInt(10));
        runChecked(
          1n,
          0n,
          (_u, dv) => {
            dv.setBigUint64(0, fd, true);
            dv.setBigUint64(8, scheme, true);
            dv.setBigUint64(16, rights, true);
          },
          useHi,
          `fuzz_op1_${totalCalls}`,
        );
      } else if (roll < 60) {
        // OP 2: FD_RW
        const fd = BigInt(rng.nextInt(20));
        const arg = BigInt([1, 2, 0, 3][rng.nextInt(4)]);
        const reqBytes = BigInt(rng.nextInt(10) === 0 ? 4097 + rng.nextInt(1000) : rng.nextInt(2048));
        runChecked(
          2n,
          arg,
          (_u, dv) => {
            dv.setBigUint64(0, fd, true);
            dv.setBigUint64(8, reqBytes, true);
          },
          useHi,
          `fuzz_op2_${totalCalls}`,
        );
      } else if (roll < 90) {
        // OP 3: PATH_OPEN
        const dirFd = BigInt(rng.nextInt(18));
        const reqRt = BigInt(rng.nextInt(9));
        const newFd = BigInt(rng.nextInt(18));
        const pStr = samplePaths[rng.nextInt(samplePaths.length)];
        const pBuf = Buffer.from(pStr, 'latin1');
        const plen = BigInt(rng.nextInt(15) === 0 ? (rng.nextInt(2) === 0 ? 0 : 65) : pBuf.length);
        runChecked(
          3n,
          0n,
          (u, dv) => {
            dv.setBigUint64(0, dirFd, true);
            dv.setBigUint64(8, reqRt, true);
            dv.setBigUint64(16, plen, true);
            dv.setBigUint64(24, newFd, true);
            u.set(pBuf.subarray(0, Math.min(64, pBuf.length)), 64);
          },
          useHi,
          `fuzz_op3_${totalCalls}`,
        );
      } else if (roll < 96) {
        // OP 4: PROC_EXIT
        const code = BigInt(rng.nextInt(256));
        runChecked(4n, code, () => {}, useHi, `fuzz_op4_${totalCalls}`);
      } else {
        // Invalid op
        const badOp = BigInt([0, 5, 99][rng.nextInt(3)]);
        runChecked(badOp, 0n, () => {}, useHi, `fuzz_badop_${totalCalls}`);
      }
    }

    const fuzzMs = Number((performance.now() - tFuzz).toFixed(2));
    assert.equal(totalCalls, TARGET_CALLS);
    assert.ok(errnoCounts[0] > 0 && errnoCounts[2] > 0 && errnoCounts[8] > 0 && errnoCounts[28] > 0 && errnoCounts[76] > 0);
    console.log(
      `[Stage 2 PASS] ${totalCalls} live AMD Zen 5 PROT_NONE calls in ${fuzzMs} ms ` +
        `(0 mismatches, 0 SIGSEGV | hi=${hiGuardCalls}, lo=${loGuardCalls} | ` +
        `errnos: 0=${errnoCounts[0]}, 2=${errnoCounts[2]}, 8=${errnoCounts[8]}, 28=${errnoCounts[28]}, 76=${errnoCounts[76]})`,
    );

    // =========================================================================
    // Stage 3: Live WebAssembly WASI Preview-1 Guests Gated by Lean-Proved `.nssa`
    // =========================================================================
    console.log('\n=== [Stage 3] Live WASI Preview-1 Guests Gated by Lean-Proved `os_wasi_cap_bridge_exec` ===');
    const tWasi = performance.now();
    const wasiResults = await runWasiSipSuite(new Uint8Array(verifiedCodeBuf));
    const wasiMs = Number((performance.now() - tWasi).toFixed(2));
    console.log(
      `[Stage 3 PASS] 4 real wasm32 WASI Preview-1 guests executed live in ${wasiMs} ms:\n` +
        `  1. Benign guest: stdout=${JSON.stringify(wasiResults.benign_guest.stdout)}, ` +
        `opened_fd=${wasiResults.benign_guest.opened_fd}, exit=${wasiResults.benign_guest.exit_code}, ` +
        `post_exit_errno=${wasiResults.benign_guest.post_exit_fail_closed_errno}\n` +
        `  2. Hostile traversal ("../etc/passwd"): BLOCKED errno=${wasiResults.hostile_traversal_guest.errno} ` +
        `(traversal_blocked=${wasiResults.hostile_traversal_guest.traversal_blocked})\n` +
        `  3. Hostile write on RO FD 3: BLOCKED errno=${wasiResults.hostile_readonly_write_guest.errno} (ENOTCAPABLE)\n` +
        `  4. Hostile quota-bomb (2048 B > 256 B): BLOCKED errno=${wasiResults.hostile_quota_bomb_guest.errno} (EACCES)`,
    );

    // Verify 0 .olean files leaked into verification/gpu-lower/proofs/
    const leakedOleans = findOleansInDir(PROOFS_DIR);
    assert.equal(leakedOleans.length, 0, `Leaked .olean files in proofs dir: ${leakedOleans.join(', ')}`);

    const totalMs = Number((performance.now() - tAll).toFixed(2));
    const receipt = {
      schema: 'noble-r4-wasi-compat-sip-receipt/v1',
      status: 'verified',
      host_cpu: getCpuModel(),
      total_elapsed_ms: totalMs,
      stage1_pcc_proof: {
        ssa_path: 'kernels/os/os_wasi_cap_bridge.nssa',
        fn_name: art.fn_name,
        c_lines: 0,
        clang_invocations: 0,
        linked_text_len_bytes: art.linked_text_len,
        single_wx_page_ok: art.linked_text_len <= 4096,
        stmt_count: art.stmt_count,
        frame_bytes: art.frame_bytes,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        ssa_blake3: art.ssa_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
        linked_text_blake3: art.linked_text_blake3,
        trust_model: pccJson.trust_model,
        axioms: pccJson.axioms,
        lean_ms: pccJson.lean_ms,
        entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
        inclusive_resource_verified: pccJson.inclusive_resource_verified,
        nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
        nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
        leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
        tamper_negative_control: {
          bit_flip_offset_in_text: bitFlipOffsetInText,
          verified: negJson.verified,
          error_code: negJson.error_code,
        },
      },
      stage2_zen5_prot_none_fuzz: {
        total_calls: totalCalls,
        mismatches: 0,
        sigsegv_count: 0,
        hi_guard_calls: hiGuardCalls,
        lo_guard_calls: loGuardCalls,
        elapsed_ms: fuzzMs,
        errno_counts: errnoCounts,
        op_counts: opCounts,
      },
      stage3_live_wasi_sip_guests: {
        runner: 'tools/noble-sandbox/wasi-sip-runner.mjs',
        elapsed_ms: wasiMs,
        ...wasiResults,
      },
      hygiene: {
        leaked_proofs_oleans: 0,
        host_local_paths_in_receipt: 0,
      },
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !receiptStr.includes('/home/') && !receiptStr.includes('/Users/') && !receiptStr.includes('/tmp/'),
      'Receipt MUST contain zero host-local paths!',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptStr);
      console.log(`\nWrote receipt: tools/noble-sandbox/receipts/r4-wasi-sip-receipt.json (${totalMs} ms total)`);
    }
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
  console.error(err);
  process.exit(1);
});
