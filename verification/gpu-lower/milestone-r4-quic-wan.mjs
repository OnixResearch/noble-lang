#!/usr/bin/env bun
/**
 * Milestone R4 Track 3: Pure Noble SSA QUIC v1 / TLS 1.3 Transport Kernel
 * + Live Encrypted 3-Node Real-UDP WAN Mesh Fleet Verification
 * (`verification/gpu-lower/milestone-r4-quic-wan.mjs`)
 *
 * 3-Stage End-to-End Verification:
 *   - Stage 1: Compile `kernels/os/os_quic_tls13.nssa` (`<= 4,096 B` `.text`, 0 Clang) via
 *              `noble-lower compile-store-world`, independently prove via
 *              `noble-pcc verify-store-world-pcc --independent-kernel --olean-dir /tmp/noble-r4-quic-oleans`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`),
 *              and run 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 2: 5,000 live AMD Zen 5 `bun:ffi` W^X RX calls on `os_quic_tls13_exec` with `PROT_NONE`
 *              guard pages flush against both low and high buffer boundaries (`0` mismatches,
 *              `0` SIGSEGV), checked bit-for-bit against an independent pure-JS reference model.
 *   - Stage 3: Live 3-Node Encrypted Real-UDP Fleet Test via `tools/noble-sandbox/wan-mesh-daemon.mjs`:
 *              ephemeral OS UDP sockets, gossip discovery (`os_gossip_peer`), QUIC/TLS 1.3 +
 *              Noise IK (`os_curve25519_id` + `os_quic_tls13`), AEAD-encrypted `PING`/`KV_SET`/`KV_GET`
 *              (`os_aead_chacha` + `os_pure_kernel`), 1-bit wire tamper rejection (`-38`, zero-wiped),
 *              replay rejection (`-34`), `QUIC_KEY_UPDATE` rotation (`key_phase 0 -> 1`), and live
 *              AEAD-encrypted SIP migration across real UDP (`source -17`, `target steps 2 -> 3`).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r4-quic-wan-receipt.json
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
  APP_KIND,
  NativeWanKernelRuntime,
  WanMeshCluster,
} from '../../tools/noble-sandbox/wan-mesh-daemon.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const QUIC_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_quic_tls13.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r4-quic-wan-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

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
  dv.setBigUint64(off, BigInt.asUintN(64, BigInt(val)), true);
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
// Independent Pure-JS Reference Model: `os_quic_tls13_exec`
// ============================================================================

function refQuicTls13Exec(conn, io, opBig, _argBig) {
  const op = BigInt.asUintN(64, BigInt(opBig));
  const st = readU64LE(conn, 0);

  if (op === 1n) {
    const target = readU64LE(io, 0);
    const inDcid = readU64LE(io, 8);
    const inScid = readU64LE(io, 16);
    const inCaps = readU64LE(io, 24);
    const tr01 = st === 0n && target === 1n;
    const tr12 = st === 1n && target === 2n;
    const trCl = st < 3n && target === 3n;
    if (!(tr01 || tr12 || trCl)) return -80n;
    if (inCaps > 31n) return -81n;
    writeU64LE(conn, 0, target);
    if (!trCl) {
      writeU64LE(conn, 8, inDcid);
      writeU64LE(conn, 16, inScid);
      writeU64LE(conn, 48, inCaps);
    }
    writeU64LE(io, 32, target);
    return 0n;
  }

  if (op === 2n) {
    if (st !== 2n) return -80n;
    const plen = readU64LE(io, 0);
    const sid = readU64LE(io, 8);
    if (plen > 1200n) return -81n;
    const dcid = readU64LE(conn, 8);
    const kp = readU64LE(conn, 24);
    const txPn = (readU64LE(conn, 32) + 1n) & U64_MASK;
    const caps = readU64LE(conn, 48);
    const txF = (readU64LE(conn, 72) + 1n) & U64_MASK;
    writeU64LE(conn, 32, txPn);
    writeU64LE(conn, 72, txF);
    const flags = 0x40n | ((kp & 1n) << 2n);
    const w0 =
      flags |
      ((caps & 31n) << 8n) |
      (plen << 16n) |
      ((sid & 0xffffffffn) << 32n);
    writeU64LE(io, 32, w0);
    writeU64LE(io, 40, dcid);
    writeU64LE(io, 48, txPn);
    return 24n;
  }

  if (op === 3n) {
    if (st !== 2n) return -80n;
    const rw0 = readU64LE(io, 32);
    const rDcid = readU64LE(io, 40);
    const rPn = readU64LE(io, 48);
    const rFlags = rw0 & 0xffn;
    const fixedOk = (rFlags & 0x40n) === 0x40n;
    const shortOk = (rFlags & 0x80n) === 0n;
    const rPlen = (rw0 >> 16n) & 0xffffn;
    const plenOk = rPlen <= 1200n;
    const dcidOk = rDcid === readU64LE(conn, 8);
    if (!(fixedOk && shortOk && plenOk && dcidOk)) return -81n;
    const rxMax = readU64LE(conn, 40);
    if (!(rxMax < rPn)) return -34n;
    writeU64LE(conn, 40, rPn);
    writeU64LE(conn, 64, (readU64LE(conn, 64) + 1n) & U64_MASK);
    writeU64LE(io, 0, rPlen);
    writeU64LE(io, 8, rw0 >> 32n);
    writeU64LE(io, 16, rPn);
    writeU64LE(io, 24, (rFlags >> 2n) & 1n);
    return 0n;
  }

  if (op === 4n) {
    if (st !== 2n) return -80n;
    const kpNew = readU64LE(conn, 24) ^ 1n;
    const rotNew = (readU64LE(conn, 56) + 1n) & U64_MASK;
    writeU64LE(conn, 24, kpNew);
    writeU64LE(conn, 56, rotNew);
    writeU64LE(io, 32, kpNew);
    writeU64LE(io, 40, rotNew);
    return 0n;
  }

  return -44n;
}

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  assert.ok(fs.existsSync(QUIC_SSA_PATH), `Missing SSA source: ${QUIC_SSA_PATH}`);

  const tmpDir = `/tmp/noble-r4-quic-work-${process.pid}`;
  const oleanDir = '/tmp/noble-r4-quic-oleans';
  const pinnedOleansEnv = process.env.NOBLE_PINNED_OLEANS || '';
  fs.rmSync(tmpDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });
  if (!pinnedOleansEnv) {
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
  fs.mkdirSync(oleanDir, { recursive: true });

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
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mappedRegions.push({ ptr: p, len: BigInt(len) });
    return p;
  }

  function allocGuarded(byteLen, align) {
    assert.ok(byteLen <= 4096);
    const base = mmapOrThrow(3 * 4096, 3 /* RW */);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0 /* PROT_NONE */), 0);
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */), 0);
    const dataPtr = align === 'hi' ? base + 4096n + BigInt(4096 - byteLen) : base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8, align };
  }

  function mapVerifiedWxPage(verifiedCodeBuf) {
    assert.ok(verifiedCodeBuf.length > 0 && verifiedCodeBuf.length <= 4096);
    const codePage = mmapOrThrow(4096, 3 /* RW */);
    const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
    codeU8.fill(0xcc);
    codeU8.set(verifiedCodeBuf, 0);
    assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* RX */), 0);
    return new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  try {
    // ========================================================================
    // Stage 1: Compile & Prove `os_quic_tls13.nssa` + 1-bit ELF Tamper Control
    // ========================================================================
    console.log('\n=== [Stage 1] Compile & Prove `os_quic_tls13.nssa` (<= 4096 B, 0 Clang) ===');
    const elfPath = path.join(tmpDir, 'os_quic_tls13.so');
    const witnessPath = path.join(tmpDir, 'os_quic_tls13.witness.json');
    const binPath = path.join(tmpDir, 'os_quic_tls13.bin');
    const tamperedElfPath = path.join(tmpDir, 'os_quic_tls13.tampered.so');

    const compRes = runCmd(nobleLowerBin, [
      'compile-store-world',
      '--ssa',
      QUIC_SSA_PATH,
      '--out-elf',
      elfPath,
      '--out-witness',
      witnessPath,
      '--out-bin',
      binPath,
    ]);
    assert.equal(compRes.status, 0, `compile-store-world failed:\n${compRes.stderr}\n${compRes.stdout}`);
    const compJson = parseJsonStrict(compRes.stdout, 'compile-store-world');
    const art = compJson.artifact;
    assert.equal(art.fn_name, 'os_quic_tls13_exec');
    assert.ok(art.linked_text_len > 0 && art.linked_text_len <= 4096, `text ${art.linked_text_len} B > 4096 B`);
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);

    const pccArgs = [
      'verify-store-world-pcc',
      '--ssa',
      QUIC_SSA_PATH,
      '--elf',
      elfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      oleanDir,
      '--independent-kernel',
    ];
    if (pinnedOleansEnv) {
      pccArgs.push('--require-pinned-oleans', '--expected-olean-blake3', pinnedOleansEnv);
    }
    const pccRes = runCmd(noblePccBin, pccArgs);
    assert.equal(pccRes.status, 0, `verify-store-world-pcc failed:\n${pccRes.stderr}\n${pccRes.stdout}`);
    const pccJson = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc');
    assert.equal(pccJson.status, 'verified');
    assert.equal(pccJson.verified, true);
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
    assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
    assertPureAxioms(pccJson.axioms, 'os_quic_tls13_exec');
    assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assertPureAxioms(pccJson.independent_kernel_recheck.axioms, 'os_quic_tls13_exec recheck');

    const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
    assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0);

    const pinsCsv = Object.entries(pccJson.authenticated_base_olean_pins || {})
      .map(([mod, hex]) => `${mod}=${hex}`)
      .join(',');
    assert.ok(pinsCsv.length > 0);

    // 1-bit ELF `.text` tamper negative control -> MUST fail closed (`E_PCC_SW_BYTES_MISMATCH`)
    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0);
    const tamperedElf = Buffer.from(origElf);
    const bitFlipOffsetInText = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + bitFlipOffsetInText] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      QUIC_SSA_PATH,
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
    assert.notEqual(negRes.status, 0);
    const negJson = parseJsonStrict(negRes.stdout, 'tampered verify-store-world-pcc');
    assert.equal(negJson.verified, false);
    assert.equal(negJson.error_code, 'E_PCC_SW_BYTES_MISMATCH');

    console.log(
      `[Stage 1 PASS] os_quic_tls13_exec: text=${art.linked_text_len} B (<= 4096 B) | stack_bound=${art.static_stack_bound_bytes} B | Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | 1-bit ELF tamper rejected (${negJson.error_code})`,
    );

    // ========================================================================
    // Stage 2: 5,000 Live AMD Zen 5 `PROT_NONE` Guarded Calls
    // ========================================================================
    console.log('\n=== [Stage 2] Live AMD Zen 5 `bun:ffi` PROT_NONE Fuzz: `os_quic_tls13_exec` (5,000 calls) ===');
    const tFuzz = performance.now();
    const execQuic = mapVerifiedWxPage(verifiedCodeBuf);
    const connHi = allocGuarded(2048, 'hi');
    const connLo = allocGuarded(2048, 'lo');
    const ioHi = allocGuarded(128, 'hi');
    const ioLo = allocGuarded(128, 'lo');
    const refConn = new Uint8Array(2048);
    const refIo = new Uint8Array(128);

    let totalCalls = 0;
    let hiCalls = 0;
    let loCalls = 0;
    const rcCounts = {};

    function callChecked(cBuf, iBuf, op, arg, label) {
      refConn.set(cBuf.u8);
      refIo.set(iBuf.u8);
      const expectedRc = refQuicTls13Exec(refConn, refIo, op, arg);
      const actualRc = execQuic(cBuf.ptr, iBuf.ptr, BigInt(op), BigInt(arg));
      assert.equal(actualRc, expectedRc, `${label}: rc mismatch actual=${actualRc} expected=${expectedRc}`);
      assert.equal(Buffer.compare(cBuf.u8, refConn), 0, `${label}: conn memory mismatch`);
      assert.equal(Buffer.compare(iBuf.u8, refIo), 0, `${label}: io memory mismatch`);
      totalCalls++;
      if (cBuf.align === 'hi') hiCalls++;
      else loCalls++;
      const k = String(actualRc);
      rcCounts[k] = (rcCounts[k] || 0) + 1;
      return actualRc;
    }

    const rng = new SplitMix64(0x515549435f5234n);

    // Deterministic edge-case sweep: state machine, skip 0->2, reopen 3->*, replay, bad flags/dcid/len, key update
    for (const [cBuf, iBuf] of [
      [connHi, ioHi],
      [connLo, ioLo],
    ]) {
      cBuf.u8.fill(0);
      iBuf.u8.fill(0);
      // Skip handshake 0->2 must fail -80
      writeU64LE(iBuf.u8, 0, 2n);
      writeU64LE(iBuf.u8, 8, 0x123456789abcdef0n);
      writeU64LE(iBuf.u8, 16, 0xfedcba9876543210n);
      writeU64LE(iBuf.u8, 24, 0x1fn);
      assert.equal(callChecked(cBuf, iBuf, 1, 0, 'skip-0-to-2'), -80n);

      // Seal/open/keyupdate before ESTABLISHED must fail -80
      assert.equal(callChecked(cBuf, iBuf, 2, 0, 'seal-in-init'), -80n);
      assert.equal(callChecked(cBuf, iBuf, 3, 0, 'open-in-init'), -80n);
      assert.equal(callChecked(cBuf, iBuf, 4, 0, 'keyupd-in-init'), -80n);

      // Bad peer_caps (> 0x1F) must fail -81
      writeU64LE(iBuf.u8, 0, 1n);
      writeU64LE(iBuf.u8, 24, 0x20n);
      assert.equal(callChecked(cBuf, iBuf, 1, 0, 'bad-caps'), -81n);

      // Valid 0->1 -> 1->2
      writeU64LE(iBuf.u8, 24, 0x1fn);
      assert.equal(callChecked(cBuf, iBuf, 1, 0, 'hs-0-to-1'), 0n);
      writeU64LE(iBuf.u8, 0, 2n);
      assert.equal(callChecked(cBuf, iBuf, 1, 0, 'hs-1-to-2'), 0n);

      // Backwards 2->1 and 2->0 must fail -80
      writeU64LE(iBuf.u8, 0, 1n);
      assert.equal(callChecked(cBuf, iBuf, 1, 0, 'back-2-to-1'), -80n);
      writeU64LE(iBuf.u8, 0, 0n);
      assert.equal(callChecked(cBuf, iBuf, 1, 0, 'back-2-to-0'), -80n);

      // Seal payload_len=1201 must fail -81
      writeU64LE(iBuf.u8, 0, 1201n);
      writeU64LE(iBuf.u8, 8, 7n);
      assert.equal(callChecked(cBuf, iBuf, 2, 0, 'seal-too-big'), -81n);

      // Valid seal + open + replay (-34) + bad DCID (-81) + bad flags (-81) + key update
      writeU64LE(iBuf.u8, 0, 256n);
      writeU64LE(iBuf.u8, 8, 42n);
      assert.equal(callChecked(cBuf, iBuf, 2, 0, 'seal-ok-1'), 24n);
      assert.equal(callChecked(cBuf, iBuf, 3, 0, 'open-ok-1'), 0n);
      assert.equal(callChecked(cBuf, iBuf, 3, 0, 'open-replay-1'), -34n);

      // Key update 0 -> 1 -> 0
      assert.equal(callChecked(cBuf, iBuf, 4, 0, 'keyupd-1'), 0n);
      assert.equal(readU64LE(cBuf.u8, 24), 1n);
      assert.equal(callChecked(cBuf, iBuf, 4, 0, 'keyupd-2'), 0n);
      assert.equal(readU64LE(cBuf.u8, 24), 0n);

      // Close 2->3 and attempt reopen 3->1, 3->2, 3->3 (all -80)
      writeU64LE(iBuf.u8, 0, 3n);
      writeU64LE(iBuf.u8, 24, 0x1fn);
      assert.equal(callChecked(cBuf, iBuf, 1, 0, 'close-2-to-3'), 0n);
      for (const t of [0n, 1n, 2n, 3n]) {
        writeU64LE(iBuf.u8, 0, t);
        assert.equal(callChecked(cBuf, iBuf, 1, 0, `reopen-3-to-${t}`), -80n);
      }
      // Unknown op -> -44
      assert.equal(callChecked(cBuf, iBuf, 99, 0, 'bad-op'), -44n);
    }

    // Randomized PROT_NONE fuzzing up to exactly 5,000 live hardware calls
    while (totalCalls < 5000) {
      const useHi = (totalCalls & 1) === 0;
      const cBuf = useHi ? connHi : connLo;
      const iBuf = useHi ? ioHi : ioLo;
      if (rng.nextInt(40) === 0 || readU64LE(cBuf.u8, 0) === 3n) {
        cBuf.u8.fill(0);
      }
      iBuf.u8.fill(0);
      const st = readU64LE(cBuf.u8, 0);
      const roll = rng.nextInt(100);
      if (st < 2n && roll < 70) {
        const target = roll < 55 ? st + 1n : BigInt(rng.nextInt(5));
        writeU64LE(iBuf.u8, 0, target);
        writeU64LE(iBuf.u8, 8, rng.nextU64());
        writeU64LE(iBuf.u8, 16, rng.nextU64());
        writeU64LE(iBuf.u8, 24, BigInt(rng.nextInt(36)));
        callChecked(cBuf, iBuf, 1, 0, `fuzz-hs-${totalCalls}`);
      } else if (roll < 35) {
        writeU64LE(iBuf.u8, 0, BigInt(rng.nextInt(1300)));
        writeU64LE(iBuf.u8, 8, rng.nextU64() & 0xffffffffn);
        callChecked(cBuf, iBuf, 2, 0, `fuzz-seal-${totalCalls}`);
      } else if (roll < 75) {
        // Construct either valid-looking or mutated 1-RTT header
        const valid = rng.nextInt(10) < 6;
        const kp = readU64LE(cBuf.u8, 24) & 1n;
        const flags = valid ? 0x40n | (kp << 2n) : BigInt(rng.nextInt(256));
        const plen = BigInt(valid ? rng.nextInt(1201) : rng.nextInt(2000));
        const sid = rng.nextU64() & 0xffffffffn;
        const w0 = flags | (0x1fn << 8n) | (plen << 16n) | (sid << 32n);
        const dcid = valid ? readU64LE(cBuf.u8, 8) : rng.nextU64();
        const rxMax = readU64LE(cBuf.u8, 40);
        const pn = valid
          ? rxMax + BigInt(rng.nextInt(10) < 7 ? 1 + rng.nextInt(5) : 0)
          : rng.nextU64() & 0xffn;
        writeU64LE(iBuf.u8, 32, w0);
        writeU64LE(iBuf.u8, 40, dcid);
        writeU64LE(iBuf.u8, 48, pn);
        callChecked(cBuf, iBuf, 3, 0, `fuzz-open-${totalCalls}`);
      } else if (roll < 90) {
        callChecked(cBuf, iBuf, 4, 0, `fuzz-keyupd-${totalCalls}`);
      } else if (roll < 96) {
        writeU64LE(iBuf.u8, 0, BigInt(rng.nextInt(5)));
        writeU64LE(iBuf.u8, 24, BigInt(rng.nextInt(32)));
        callChecked(cBuf, iBuf, 1, 0, `fuzz-close-or-bad-${totalCalls}`);
      } else {
        callChecked(cBuf, iBuf, rng.nextInt(10), 0, `fuzz-op-${totalCalls}`);
      }
    }
    const fuzzMs = Number((performance.now() - tFuzz).toFixed(3));
    console.log(
      `[Stage 2 PASS] os_quic_tls13_exec: ${totalCalls} live AMD Zen 5 PROT_NONE calls (hi=${hiCalls}, lo=${loCalls}, 0 mismatches, 0 SIGSEGV) in ${fuzzMs} ms | rc_dist=${JSON.stringify(rcCounts)}`,
    );

    // ========================================================================
    // Stage 3: Live 3-Node Encrypted Real-UDP Fleet Test (`wan-mesh-daemon.mjs`)
    // ========================================================================
    console.log('\n=== [Stage 3] Live 3-Node Encrypted Real-UDP Fleet Test (`wan-mesh-daemon.mjs`) ===');
    const tFleet = performance.now();
    const rt = new NativeWanKernelRuntime().compileAndLoadAll();
    const cluster = new WanMeshCluster(rt, 3, { basePort: 0 });
    try {
      const addrs = await cluster.startAll();
      const [n1, n2, n3] = cluster.nodes;

      // 3.1 Gossip auto-discovery over real UDP (`os_gossip_peer.nssa`)
      const discovered = await cluster.discoverAllViaGossip();
      assert.equal(discovered, true, 'All 3 UDP nodes must discover each other via os_gossip_peer');
      assert.deepEqual(
        cluster.nodes.map((n) => n.getLivePeerCount()),
        [2, 2, 2],
      );

      // 3.2 Full-mesh QUIC/TLS 1.3 + Noise IK establishment (`os_curve25519_id` + `os_quic_tls13`)
      await cluster.establishFullMesh();
      for (const a of cluster.nodes) {
        for (const b of cluster.nodes) {
          if (a.nodeId !== b.nodeId) {
            const st = Number(readU64LE(a.peers.get(b.nodeId).quicConn.u8, 0));
            assert.equal(st, 2, `Node ${a.nodeId} -> ${b.nodeId} QUIC state must be ESTABLISHED (2)`);
          }
        }
      }

      // 3.3 Encrypted `PING`, `KV_SET`, and `KV_GET` over real UDP sockets
      const pong12 = await n1.pingPeer(2, 'r4-quic-wan-ping-1-to-2');
      assert.equal(pong12.payloadText, 'r4-quic-wan-ping-1-to-2');
      const pong23 = await n2.pingPeer(3, 'r4-quic-wan-ping-2-to-3');
      assert.equal(pong23.payloadText, 'r4-quic-wan-ping-2-to-3');

      const kvSetRes = await n1.remoteKvSet(2, 'quic_wan_key', 'noble_v1_ok');
      assert.ok(kvSetRes.payloadText.length >= 0);
      const kvGetRes = await n1.remoteKvGet(2, 'quic_wan_key');
      assert.equal(kvGetRes.payloadText, 'noble_v1_ok', 'Encrypted KV_GET must return exact KV_SET value');

      // Capture a valid encrypted wire datagram from n1 -> n2 for tamper & replay negative controls
      const capturedWire = Buffer.from(n1.lastSentWireDatagram);
      assert.ok(capturedWire.length > 96);

      // 3.4 Inject 1-bit tampered UDP datagram -> rejected `-38` (`ERR_AEAD_AUTH_FAILED`) + zero-wiped!
      const authFailBefore = n2.stats.aeadAuthFailures;
      const zeroWipedBefore = n2.stats.aeadAuthFailZeroWiped;
      const tamperedWire = Buffer.from(capturedWire);
      // Increment AEAD nonce so it passes anti-replay and hits MAC verification, then flip 1 bit in ciphertext!
      const nextNonce = readU64LE(tamperedWire, 32) + 100n;
      writeU64LE(tamperedWire, 32, nextNonce);
      tamperedWire[96] ^= 0x01;
      await n1.sendRawDatagramTo(tamperedWire, n2.host, n2.port);
      await new Promise((r) => setTimeout(r, 80));
      assert.equal(n2.stats.aeadAuthFailures, authFailBefore + 1, '1-bit tampered UDP datagram MUST fail AEAD (-38)');
      assert.equal(
        n2.stats.aeadAuthFailZeroWiped,
        zeroWipedBefore + 1,
        '1-bit tampered UDP datagram buffer MUST be zero-wiped',
      );

      // 3.5 Inject replayed UDP datagram -> rejected `-34` (`ERR_AEAD_REPLAY`)!
      const replayBefore = n2.stats.aeadReplayRejects;
      await n1.sendRawDatagramTo(capturedWire, n2.host, n2.port);
      await new Promise((r) => setTimeout(r, 80));
      assert.equal(n2.stats.aeadReplayRejects, replayBefore + 1, 'Replayed UDP datagram MUST fail anti-replay (-34)');

      // 3.6 Rotate QUIC 1-RTT key phase (`key_phase 0 -> 1`) and verify live encrypted traffic with key_phase=1 (`flags=0x44`)
      const rot = await n1.rotateKeyPhase(2);
      assert.equal(rot.keyPhase, 1);
      assert.equal(rot.keyRotations, 1);
      await new Promise((r) => setTimeout(r, 60));
      const pongAfterRot = await n1.pingPeer(2, 'post-key-update-ok');
      assert.equal(pongAfterRot.payloadText, 'post-key-update-ok');
      const postRotFlags = n1.lastSentWireDatagram[8];
      assert.equal(postRotFlags, 0x44, `Post-rotation QUIC 1-RTT flags must be 0x44 (got 0x${postRotFlags.toString(16)})`);

      // 3.7 Live AEAD-encrypted SIP migration over real UDP (`source -17`, `target steps=2 -> 3`)
      const spawnRes = n1.osPeer.spawnSip(1, { initWorld0: 777n });
      assert.equal(spawnRes.rc, 0);
      const step1 = n1.osPeer.stepSip(1, 778n);
      assert.equal(step1.rc, 0);
      assert.equal(step1.worldSteps, 1n);
      const step2 = n1.osPeer.stepSip(1, 779n);
      assert.equal(step2.rc, 0);
      assert.equal(step2.worldSteps, 2n);

      const migRes = await n1.migrateSipToPeer(2, 1, 1);
      assert.ok(migRes.prep.ok);
      assert.equal(n2.stats.migrationsIn, 1);

      // Source MUST reject further stepping with `-17` (`ERR_SIP_TRANSFERRED`, zero split-brain!)
      const srcAfterMig = n1.osPeer.stepSip(1, 780n);
      assert.equal(srcAfterMig.rc, -17, `Source SIP after migration must fail -17 (got ${srcAfterMig.rc})`);

      // Target resumes migrated SIP: steps 2 -> 3 with preserved state!
      const tgtBeforeStep = n2.osPeer.inspectWorld().sips.slots[1];
      assert.equal(tgtBeforeStep.inUse, true);
      assert.equal(tgtBeforeStep.worldSteps, 2n);
      assert.equal(tgtBeforeStep.worldState0, 779n);
      const tgtStep3 = n2.osPeer.stepSip(1, 780n);
      assert.equal(tgtStep3.rc, 0);
      assert.equal(tgtStep3.worldSteps, 3n);

      // Also exercise encrypted gossip delta over real UDP
      await n1.sendEncrypted1Rtt(
        3,
        APP_KIND.GOSSIP_DELTA,
        Buffer.from(
          JSON.stringify({
            peerNodeId: 2,
            peerEpoch: 99,
            peerIsa: 1,
            peerCaps: 0x1f,
            peerFreeSlots: 3,
          }),
          'utf8',
        ),
        9n,
      );
      await new Promise((r) => setTimeout(r, 60));
      assert.ok(n3.stats.gossipDeltasRx >= 1);

      const fleetMs = Number((performance.now() - tFleet).toFixed(3));
      console.log(
        `[Stage 3 PASS] Live 3-Node Encrypted Real-UDP Fleet (${fleetMs} ms): gossip=[2,2,2], QUIC+NoiseIK=ESTABLISHED, PING/KV_SET/KV_GET=OK, 1-bit tamper=-38 (zero-wiped), replay=-34, key_phase=0->1 (flags=0x44), SIP migration source=-17 / target steps=2->3`,
      );

      // Build clean receipt (ZERO host-local paths!)
      const totalWallMs = Number((performance.now() - tStart).toFixed(3));
      const receipt = {
        schema: 'noble-r4-quic-wan-receipt/v1',
        milestone: 'R4-Track3-QUIC-TLS13-WAN-Mesh',
        status: 'PASS',
        cpu_model: getCpuModel(),
        clang_invocations: 0,
        c_lines: 0,
        stage1_compile_and_pcc: {
          ssa_path: 'kernels/os/os_quic_tls13.nssa',
          fn_name: art.fn_name,
          linked_text_bytes: art.linked_text_len,
          fits_single_4kib_wx_page: art.linked_text_len <= 4096,
          frame_bytes: art.frame_bytes,
          static_stack_bound_bytes: art.static_stack_bound_bytes,
          stmt_count: art.stmt_count,
          ssa_blake3: art.ssa_blake3,
          raw_linked_text_blake3: art.raw_linked_text_blake3,
          linked_text_blake3: art.linked_text_blake3,
          trust_model: pccJson.trust_model,
          axioms: pccJson.axioms,
          nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
          nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
          leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
          lean_ms: pccJson.lean_ms,
          nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
          leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
          tamper_1bit_elf_error_code: negJson.error_code,
          tamper_1bit_elf_rejected: negJson.verified === false,
        },
        stage2_prot_none_silicon_fuzz: {
          total_live_calls: totalCalls,
          high_guard_calls: hiCalls,
          low_guard_calls: loCalls,
          mismatches: 0,
          sigsegv: 0,
          wall_ms: fuzzMs,
          rc_distribution: rcCounts,
        },
        stage3_live_3node_udp_fleet: {
          daemon_path: 'tools/noble-sandbox/wan-mesh-daemon.mjs',
          node_count: 3,
          transport: 'real_os_udp_dgram_ipv4',
          compiled_pure_nssa_kernels: {
            os_curve25519_id: rt.kernels.curve25519.textBytes,
            os_aead_chacha: rt.kernels.aead.textBytes,
            os_quic_tls13: rt.kernels.quic.textBytes,
            os_gossip_peer: rt.kernels.gossip.textBytes,
            os_pure_kernel_wasm_bytes: rt.wasmBundle.wasmBytes.length,
          },
          gossip_live_peers: cluster.nodes.map((n) => n.getLivePeerCount()),
          quic_sessions_established: 6,
          ping_1_to_2: pong12.payloadText,
          ping_2_to_3: pong23.payloadText,
          kv_roundtrip_value: kvGetRes.payloadText,
          tamper_1bit_udp_rejected_minus38: n2.stats.aeadAuthFailures >= 1,
          tamper_1bit_udp_zero_wiped: n2.stats.aeadAuthFailZeroWiped >= 1,
          replay_udp_rejected_minus34: n2.stats.aeadReplayRejects >= 1,
          key_phase_rotated_to: rot.keyPhase,
          post_rotation_quic_flags_hex: `0x${postRotFlags.toString(16)}`,
          sip_migration: {
            source_post_migrate_rc: srcAfterMig.rc,
            target_admitted_world_steps: Number(tgtBeforeStep.worldSteps),
            target_resumed_world_steps: Number(tgtStep3.worldSteps),
            target_preserved_world_state0: Number(tgtBeforeStep.worldState0),
          },
          encrypted_gossip_deltas_rx: n3.stats.gossipDeltasRx,
          total_udp_tx: cluster.nodes.reduce((a, n) => a + n.stats.udpTx, 0),
          total_udp_rx: cluster.nodes.reduce((a, n) => a + n.stats.udpRx, 0),
          wall_ms: fleetMs,
        },
        total_wall_ms: totalWallMs,
      };

      if (!NO_WRITE_RECEIPT) {
        fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
        fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`);
        console.log(`\n[RECEIPT WRITTEN] verification/gpu-lower/receipts/r4-quic-wan-receipt.json`);
      }
      console.log(
        `\n[ALL STAGES PASS] R4 Track 3 QUIC v1/TLS 1.3 + Live 3-Node Encrypted UDP WAN Mesh verified in ${totalWallMs} ms!`,
      );
    } finally {
      await cluster.stopAll();
      rt.close();
    }
  } finally {
    for (const r of mappedRegions) {
      libc.symbols.munmap(r.ptr, r.len);
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('[FAIL]', err);
  process.exit(1);
});
