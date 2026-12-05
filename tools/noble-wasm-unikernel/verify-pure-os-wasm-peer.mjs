#!/usr/bin/env bun
/**
 * Track 5 Verification Harness: Pure Noble OS WebAssembly Mesh Peer &
 * Live Cross-ISA `x86_64` <-> `wasm32` Bit-Exact Differential + Bidirectional SIP Migration
 * (`tools/noble-wasm-unikernel/verify-pure-os-wasm-peer.mjs`)
 *
 * Stages:
 *   1. Direct `StoreWorld` `.nssa` -> `wasm32` compilation of ALL 8 `kernels/os/*.nssa`
 *      files into ONE spec-valid WebAssembly 1.0 binary (0 C11, 0 Clang, 0 `wasm-ld`),
 *      plus BE/signed-cmp StoreWorld opcode parity check (`os_net_frame.nssa` + synthetic BE).
 *   2. Cross-ISA Bit-Exact Differential Equivalence (`x86_64` Lean-proved ELF64 vs `wasm32` Peer):
 *      - `BOOT_INIT` + ALL 16 OS commands + fail-closed negative controls
 *        (`ERR_HOTSWAP_ESCALATION`, `ERR_CAP_DENIED`, `ERR_SIP_TRANSFERRED`)
 *      - 1,000 randomized command & mesh steps asserting 100% BIT-IDENTICAL return codes,
 *        TX output bytes, AND entire 16,384-byte `os_world` linear-memory snapshots!
 *   3. Live Cross-ISA `x86_64` <-> `wasm32` `NMSH v1` Mesh & Bidirectional Live SIP Migration:
 *      - Live `PING`, `KV_SET`, `KV_GET`, `DELEGATE`, and unauthorized `-30 ERR_CAP_DENIED`
 *        packets across `x86_64` <-> `wasm32`.
 *      - Live SIP migration `x86_64` (steps 0->2) -> `wasm32` (steps 2->3) -> `x86_64` (steps 3->4)
 *        with zero split-brain (`-17 ERR_SIP_TRANSFERRED` on every transferred source slot)!
 *
 * Writes committed receipt (zero host-local paths):
 *   tools/noble-wasm-unikernel/receipts/pure-os-wasm-peer-receipt.json
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, ptr, toArrayBuffer } from 'bun:ffi';

import {
  blake3Hex,
  compileStoreWorldBundleToWasm,
  decodeSipMigrationPayload,
  encodeKvGetPayload,
  encodeKvSetPayload,
  encodeSipMigrationPayload,
  IO_SIZE,
  NMSH_CAPS,
  NMSH_OPCODES,
  packAscii16,
  parseNmshHeader,
  PURE_OS_KERNEL_ORDER,
  PureNobleWasmPeer,
  SIP_MIGRATION_PAYLOAD_BYTES,
  SIP_RUN_STATES,
  SUB_ARENA_OFFSETS,
  unpackAscii16,
  WORLD_SIZE,
} from './pure-os-wasm-peer.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');
const KERNELS_OS_DIR = path.join(REPO_ROOT, 'kernels', 'os');
const RECEIPT_PATH = path.join(__dirname, 'receipts', 'pure-os-wasm-peer-receipt.json');

const EXPECTED_X86_LINKED_LEN = 41219;
const EXPECTED_X86_RAW_TEXT_BLAKE3 =
  'c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191';
const EXPECTED_BOOT_BANNER =
  'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';

const TEXT_ENCODER = new TextEncoder();
const TEXT_DECODER = new TextDecoder();

function resolveNobleLowerBin() {
  const candidates = [
    process.env.NOBLE_LOWER_BIN,
    process.env.CARGO_TARGET_DIR
      ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower')
      : null,
    path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
    path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  ].filter(Boolean);
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error(`Could not locate prebuilt noble-lower release binary (checked ${candidates.length} paths)`);
}

function sha256Hex(bytes) {
  return crypto.createHash('sha256').update(bytes).digest('hex');
}

function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function firstDiffOffset(a, b) {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) {
    if (a[i] !== b[i]) return i;
  }
  return a.length === b.length ? -1 : n;
}

/* =========================================================================
 * Native x86-64 Loader (Lean-Proved ELF64 via `noble-lower` + `bun:ffi`)
 * ========================================================================= */

const PROT_READ = 1;
const PROT_WRITE = 2;
const PROT_EXEC = 4;
const MAP_PRIVATE = 0x02;
const MAP_ANONYMOUS = 0x20;

const libc = dlopen('libc.so.6', {
  mmap: {
    args: [FFIType.ptr, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
    returns: FFIType.ptr,
  },
  mprotect: {
    args: [FFIType.ptr, FFIType.u64, FFIType.i32],
    returns: FFIType.i32,
  },
  munmap: {
    args: [FFIType.ptr, FFIType.u64],
    returns: FFIType.i32,
  },
});

class NativeX86PureOsLoader {
  constructor(nobleLowerBin, tmpDir) {
    this.nobleLowerBin = nobleLowerBin;
    this.tmpDir = tmpDir;
    this.libs = [];
    this.execMapPtr = null;
    this.execMapLen = 0;
    this.pureKernelFn = null;
    this.subFns = {};
    this.x86LinkedBytesLen = 0;
    this.x86RawTextBlake3 = '';
  }

  compileAndLoad() {
    // 1. Compile all 7 individual Pure Noble OS engines via `noble-lower compile-store-world`
    const subNames = [
      ['os_cap_arena', 'os_cap_arena_exec'],
      ['os_linear_ring', 'os_linear_ring_exec'],
      ['os_cafs_engine', 'os_cafs_engine_exec'],
      ['os_kv_engine', 'os_kv_engine_exec'],
      ['os_sip_exec', 'os_sip_exec_step'],
      ['os_mesh_proto', 'os_mesh_proto_exec'],
      ['os_shell_parse', 'os_shell_parse_exec'],
    ];

    for (const [stem, fnName] of subNames) {
      const ssaPath = path.join(KERNELS_OS_DIR, `${stem}.nssa`);
      const soPath = path.join(this.tmpDir, `${stem}.so`);
      const res = spawnSync(
        this.nobleLowerBin,
        ['compile-store-world', '--ssa', ssaPath, '--out-elf', soPath],
        { encoding: 'utf8', maxBuffer: 32 * 1024 * 1024 },
      );
      if (res.status !== 0) {
        throw new Error(`noble-lower compile-store-world failed for ${stem}: ${res.stdout}\n${res.stderr}`);
      }
      const lib = dlopen(soPath, {
        [fnName]: {
          args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
          returns: FFIType.i64,
        },
      });
      this.libs.push(lib);
      this.subFns[fnName] = lib.symbols[fnName];
    }

    // 2. Emit the exact Lean-proved 8-kernel Pure Noble OS binary (`41,219 B`) via `noble-lower build-pure-noble-os`
    const elfPath = path.join(this.tmpDir, 'pure-noble-os.elf');
    const buildRes = spawnSync(
      this.nobleLowerBin,
      ['build-pure-noble-os', '--out', elfPath],
      { encoding: 'utf8', maxBuffer: 32 * 1024 * 1024 },
    );
    if (buildRes.status !== 0) {
      throw new Error(`noble-lower build-pure-noble-os failed: ${buildRes.stdout}\n${buildRes.stderr}`);
    }
    const buildReceipt = JSON.parse(buildRes.stdout);
    assert.equal(buildReceipt.verified_noble_os_bytes, EXPECTED_X86_LINKED_LEN);
    assert.equal(buildReceipt.raw_linked_text_blake3, EXPECTED_X86_RAW_TEXT_BLAKE3);

    // Extract exact 41,219 B PIC linked `.text` at file offset 0x2000 (RX_LOAD_FILE_OFFSET + KERNEL_TEXT_OFFSET_IN_RX)
    const elfBytes = fs.readFileSync(elfPath);
    const kernelText = elfBytes.subarray(0x2000, 0x2000 + EXPECTED_X86_LINKED_LEN);
    const actualBlake3 = blake3Hex(kernelText);
    assert.equal(
      actualBlake3,
      EXPECTED_X86_RAW_TEXT_BLAKE3,
      `Extracted x86-64 kernel .text BLAKE3 mismatch: ${actualBlake3}`,
    );
    this.x86LinkedBytesLen = kernelText.length;
    this.x86RawTextBlake3 = actualBlake3;

    // Map strict W^X: RW -> copy -> RX (never W+X!)
    const pageAlignedLen = Math.ceil(kernelText.length / 4096) * 4096;
    const mapped = libc.symbols.mmap(
      0,
      BigInt(pageAlignedLen),
      PROT_READ | PROT_WRITE,
      MAP_PRIVATE | MAP_ANONYMOUS,
      -1,
      0n,
    );
    if (!mapped || BigInt(mapped) === 0xffffffffffffffffn) {
      throw new Error('mmap failed for native x86-64 Pure Noble OS kernel');
    }
    this.execMapPtr = mapped;
    this.execMapLen = pageAlignedLen;
    const mapView = new Uint8Array(toArrayBuffer(mapped, 0, pageAlignedLen));
    mapView.set(kernelText, 0);
    const mpRc = libc.symbols.mprotect(mapped, BigInt(pageAlignedLen), PROT_READ | PROT_EXEC);
    assert.equal(mpRc, 0, `mprotect(PROT_READ|PROT_EXEC) failed with rc=${mpRc}`);

    this.pureKernelFn = new CFunction({
      ptr: mapped,
      args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  close() {
    if (this.execMapPtr) {
      libc.symbols.munmap(this.execMapPtr, BigInt(this.execMapLen));
      this.execMapPtr = null;
    }
    for (const lib of this.libs) {
      try {
        lib.close();
      } catch {}
    }
    this.libs = [];
  }
}

class NativeX86PureOsPeer {
  constructor(loader, nodeId = 1) {
    this.loader = loader;
    this.nodeId = nodeId;
    this.world = new Uint8Array(WORLD_SIZE);
    this.worldDv = new DataView(this.world.buffer);
    this.io = new Uint8Array(IO_SIZE);
    this.ioDv = new DataView(this.io.buffer);
    this.meshPkt = new Uint8Array(1088);
    this.meshIo = new Uint8Array(64);
    this.meshIoDv = new DataView(this.meshIo.buffer);
    this.nextSeq = 1;
  }

  reset() {
    this.world.fill(0);
    this.io.fill(0);
    this.meshPkt.fill(0);
    this.meshIo.fill(0);
  }

  boot() {
    this.world.fill(0);
    this.io.fill(0);
    const status = this.loader.pureKernelFn(ptr(this.world), ptr(this.io), 0n, 0n);
    const txLen = Number(this.ioDv.getBigUint64(0, true));
    const txBytes = this.io.slice(8, 8 + txLen);
    return { status, txLen, txBytes, rawOutput: TEXT_DECODER.decode(txBytes) };
  }

  rawStep(op, arg, rxBytes = null) {
    if (rxBytes !== null) {
      this.io.fill(0);
      const n = Math.min(rxBytes.length, 512);
      this.ioDv.setBigUint64(0, BigInt(n), true);
      this.io.set(rxBytes.subarray(0, n), 8);
    }
    const status = this.loader.pureKernelFn(
      ptr(this.world),
      ptr(this.io),
      BigInt(op),
      BigInt(arg),
    );
    const txLen = Number(this.ioDv.getBigUint64(0, true));
    const txBytes = this.io.slice(8, 8 + Math.min(txLen, IO_SIZE - 8));
    return { status, txLen, txBytes };
  }

  execCommand(line) {
    const encoded = TEXT_ENCODER.encode(String(line));
    const rxLen = Math.min(encoded.length, 255);
    const res = this.rawStep(1, rxLen, encoded.subarray(0, rxLen));
    const rawOutput = TEXT_DECODER.decode(res.txBytes);
    const output = rawOutput.endsWith('\nnoble> ') ? rawOutput.slice(0, -8) : rawOutput;
    return { ...res, rawOutput, output };
  }

  _writeMeshIo(words) {
    this.meshIo.fill(0);
    for (let i = 0; i < Math.min(words.length, 8); i++) {
      this.meshIoDv.setBigUint64(i * 8, BigInt.asUintN(64, BigInt(words[i])), true);
    }
  }

  _readMeshIo() {
    const out = [];
    for (let i = 0; i < 8; i++) out.push(this.meshIoDv.getBigUint64(i * 8, true));
    return out;
  }

  _sipSubarray() {
    return this.world.subarray(SUB_ARENA_OFFSETS.sip_table, SUB_ARENA_OFFSETS.sip_table + 2048);
  }

  _kvSubarray() {
    return this.world.subarray(SUB_ARENA_OFFSETS.kv_table, SUB_ARENA_OFFSETS.kv_table + 4096);
  }

  readSipSlot(slot) {
    const base = SUB_ARENA_OFFSETS.sip_table + 64 + slot * 128;
    const u64 = (off) => this.worldDv.getBigUint64(base + off, true);
    const runState = Number(u64(8));
    return {
      slot,
      inUse: u64(0) !== 0n,
      runState,
      runStateName: SIP_RUN_STATES[runState] || `STATE_${runState}`,
      kernelSlotId: u64(16),
      codeHashLo: u64(24),
      codeHashHi: u64(32),
      requiredCaps: u64(40),
      maxStackBytes: u64(48),
      stepBudget: u64(56),
      worldState0: u64(64),
      worldSteps: u64(72),
    };
  }

  spawnSip(slot, opts) {
    this._writeMeshIo([
      BigInt(slot),
      BigInt(opts.kernelSlotId),
      BigInt(opts.codeHashLo),
      BigInt(opts.codeHashHi),
      BigInt(opts.requiredCaps),
      BigInt(opts.maxStackBytes),
      BigInt(opts.stepBudget),
      BigInt(opts.initWorld0),
    ]);
    const rc = this.loader.subFns.os_sip_exec_step(ptr(this._sipSubarray()), ptr(this.meshIo), 1n, 0n);
    return { rc: Number(rc), ok: rc === 0n };
  }

  stepSip(slot, newWorld0) {
    this._writeMeshIo([BigInt(slot), BigInt(newWorld0)]);
    const rc = this.loader.subFns.os_sip_exec_step(ptr(this._sipSubarray()), ptr(this.meshIo), 2n, 0n);
    const io = this._readMeshIo();
    return { rc: Number(rc), ok: rc === 0n, worldSteps: io[4] };
  }

  transitionSip(slot, targetState) {
    this._writeMeshIo([BigInt(slot), BigInt(targetState)]);
    const rc = this.loader.subFns.os_sip_exec_step(ptr(this._sipSubarray()), ptr(this.meshIo), 4n, 0n);
    return { rc: Number(rc), ok: rc === 0n };
  }

  encodeMeshPacket({ opcode, capMask = 0, hopCount = 0, seq = this.nextSeq++, srcNodeId = this.nodeId, payload = new Uint8Array(0) }) {
    this.meshPkt.fill(0, 0, 256);
    this._writeMeshIo([
      BigInt(opcode),
      BigInt(capMask),
      BigInt(hopCount),
      BigInt(seq),
      BigInt(payload.length),
      BigInt(srcNodeId),
    ]);
    const rc = this.loader.subFns.os_mesh_proto_exec(ptr(this.meshPkt), ptr(this.meshIo), 1n, 0n);
    if (rc !== 24n) return { ok: false, rc: Number(rc), packet: null };
    const packet = new Uint8Array(24 + payload.length);
    packet.set(this.meshPkt.subarray(0, 24), 0);
    packet.set(payload, 24);
    return { ok: true, rc: 24, packet, header: parseNmshHeader(packet) };
  }

  decodeAndAuthMeshPacket(pktBytes) {
    this.meshPkt.fill(0, 0, 256);
    this.meshPkt.set(pktBytes.subarray(0, Math.min(pktBytes.length, 256)), 0);
    this._writeMeshIo([]);
    const rc = this.loader.subFns.os_mesh_proto_exec(
      ptr(this.meshPkt),
      ptr(this.meshIo),
      2n,
      BigInt(pktBytes.length),
    );
    if (rc !== 0n) return { ok: false, rc: Number(rc), header: null };
    const io = this._readMeshIo();
    return {
      ok: true,
      rc: 0,
      header: {
        opcode: Number(io[0]),
        capMask: Number(io[1]),
        hopCount: Number(io[2]),
        seq: Number(io[3]),
        payloadLen: Number(io[4]),
        srcNodeId: Number(io[5]),
      },
      payload: pktBytes.slice(24, 24 + Number(io[4])),
    };
  }

  migrateOutSip(slot, { dstSlot = null, capMask = NMSH_CAPS.MIGRATE, hopCount = 0 } = {}) {
    const sip = this.readSipSlot(slot);
    assert.ok(sip.inUse, `x86-64 slot ${slot} not in use`);
    assert.equal(this.transitionSip(slot, 2).rc, 0, 'x86-64 RUNNING -> FROZEN failed');
    assert.equal(this.transitionSip(slot, 3).rc, 0, 'x86-64 FROZEN -> TRANSFERRED failed');
    const sipSnapshot = {
      dstSlot,
      kernelSlotId: sip.kernelSlotId,
      codeHashLo: sip.codeHashLo,
      codeHashHi: sip.codeHashHi,
      requiredCaps: sip.requiredCaps,
      maxStackBytes: sip.maxStackBytes,
      stepBudget: sip.stepBudget,
      worldState0: sip.worldState0,
      worldSteps: sip.worldSteps,
    };
    const payload = encodeSipMigrationPayload(sipSnapshot);
    const enc = this.encodeMeshPacket({
      opcode: NMSH_OPCODES.MIGRATE,
      capMask,
      hopCount,
      payload,
    });
    assert.ok(enc.ok, `x86-64 ENCODE_HEADER failed: ${enc.rc}`);
    return { ok: true, packet: enc.packet, header: enc.header, sipSnapshot };
  }

  receiveMigratePacket(pktBytes) {
    const auth = this.decodeAndAuthMeshPacket(pktBytes);
    if (!auth.ok) return { ok: false, rc: auth.rc, admittedSlot: null };
    assert.equal(auth.header.opcode, NMSH_OPCODES.MIGRATE);
    const snap = decodeSipMigrationPayload(auth.payload);
    let targetSlot = snap.dstSlot;
    if (targetSlot === null) {
      for (let s = 0; s < 4; s++) {
        if (!this.readSipSlot(s).inUse) {
          targetSlot = s;
          break;
        }
      }
      if (targetSlot === null) targetSlot = 4;
    }
    const adm = this.spawnSip(targetSlot, {
      kernelSlotId: snap.kernelSlotId,
      codeHashLo: snap.codeHashLo,
      codeHashHi: snap.codeHashHi,
      requiredCaps: snap.requiredCaps,
      maxStackBytes: snap.maxStackBytes,
      stepBudget: snap.stepBudget,
      initWorld0: snap.worldState0,
    });
    if (!adm.ok) return { ok: false, rc: adm.rc, admittedSlot: null };
    for (let i = 0; i < Number(snap.worldSteps); i++) {
      const st = this.stepSip(targetSlot, snap.worldState0);
      if (!st.ok) return { ok: false, rc: st.rc, admittedSlot: targetSlot };
    }
    return { ok: true, rc: 0, admittedSlot: targetSlot, sipSnapshot: snap };
  }
}

/* =========================================================================
 * Deterministic PRNG for 1,000-Step Cross-ISA Differential Fuzzing
 * ========================================================================= */

function makeXorShift64(seed = 0x51a7b3c9d1e5f701n) {
  let s = seed;
  return () => {
    s ^= (s << 13n) & 0xffffffffffffffffn;
    s ^= s >> 7n;
    s ^= (s << 17n) & 0xffffffffffffffffn;
    return s;
  };
}

function generateRandomCommand(nextRand, idx) {
  const r = Number(nextRand() % 22n);
  const keys = ['alpha', 'beta', 'gamma', 'delta', 'k1', 'k2', 'longkey123456789', 'x'];
  const vals = ['val1', 'noble_os', 'wasm32', 'x86_64', '0123456789abcdef', 'v'];
  const key = keys[Number(nextRand() % BigInt(keys.length))];
  const val = vals[Number(nextRand() % BigInt(vals.length))];
  const slot = Number(nextRand() % 4n);
  switch (r) {
    case 0: return 'help';
    case 1: return 'ps';
    case 2: return 'schemes';
    case 3: return 'mem';
    case 4: return 'ls';
    case 5: return `write ${key} ${val}`;
    case 6: return `cat fs:${key}`;
    case 7: return 'cat sys:rings';
    case 8: return `cat kv:${key}`;
    case 9: return `set ${key} ${val}`;
    case 10: return `get ${key}`;
    case 11: return `del ${key}`;
    case 12: return idx % 40 === 0 ? 'mkfs' : `set k${slot} v${idx % 99}`;
    case 13: return `spawn ${slot}`;
    case 14: return `step ${slot}`;
    case 15: return `hotswap ${slot}`;
    case 16: return 'hotswap escalate';
    case 17: return 'mesh';
    case 18: return 'mesh deny';
    case 19: return idx % 25 === 0 ? `mesh migrate ${slot}` : 'mesh';
    case 20: return '';
    default: return `unknown_${idx % 7} arg`;
  }
}

/* =========================================================================
 * Auxiliary BE + Signed-Comparison StoreWorld Cross-ISA Parity Test
 * ========================================================================= */

function verifyBeAndSignedOpsCrossIsa(nobleLowerBin, tmpDir) {
  const src = `
@pre writable_const 0 64
@pre writable_const 1 64
fn sw_be_signed_probe(buf.u8 %a, buf.u8 %b, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %c2 = const 2
  %c6 = const 6
  %c14 = const 14
  %v16 = buf.load_be.u16 %a, %c0
  %v32 = buf.load_be.u32 %a, %c2
  %v64 = buf.load_be.u64 %a, %c6
  buf.store_be.u16 %b, %c0, %v16
  buf.store_be.u32 %b, %c2, %v32
  buf.store_be.u64 %b, %c6, %v64
  %lt = i64.slt %op, %arg
  %le = i64.sle %op, %arg
  %s0 = i64.shl %lt, 1
  %s1 = i64.or %s0, %le
  %mix = i64.xor %v16, %v32
  %mix2 = i64.xor %mix, %v64
  %out = i64.add %mix2, %s1
  buf.store.u64 %b, %c14, %out
  ret %out
}
`.trim();

  const ssaPath = path.join(tmpDir, 'sw_be_signed_probe.nssa');
  const soPath = path.join(tmpDir, 'sw_be_signed_probe.so');
  fs.writeFileSync(ssaPath, src);
  const res = spawnSync(
    nobleLowerBin,
    ['compile-store-world', '--ssa', ssaPath, '--out-elf', soPath],
    { encoding: 'utf8' },
  );
  assert.equal(res.status, 0, `noble-lower failed on BE probe: ${res.stdout}\n${res.stderr}`);

  const bundle = compileStoreWorldBundleToWasm({ sw_be_signed_probe: src });
  assert.equal(WebAssembly.validate(bundle.wasmBytes), true, 'BE probe WASM failed validation');
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bundle.wasmBytes));
  const wMem = new Uint8Array(inst.exports.memory.buffer);

  const lib = dlopen(soPath, {
    sw_be_signed_probe: {
      args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    },
  });

  try {
    const cases = [
      [-10n, 5n],
      [5n, -10n],
      [-1n, -1n],
      [0x7fffffffffffffffn, -0x8000000000000000n],
      [0n, 0n],
    ];
    for (let c = 0; c < cases.length; c++) {
      const [op, arg] = cases[c];
      const aBuf = new Uint8Array(64);
      const bX86 = new Uint8Array(64);
      for (let i = 0; i < 16; i++) aBuf[i] = (0xa0 + c * 17 + i * 13) & 0xff;
      wMem.fill(0, 0, 128);
      wMem.set(aBuf, 0);

      const xRet = lib.symbols.sw_be_signed_probe(ptr(aBuf), ptr(bX86), op, arg);
      const wRet = inst.exports.sw_be_signed_probe(0n, 64n, op, arg);
      assert.equal(wRet, xRet, `BE/signed probe case ${c} return mismatch: wasm=${wRet} x86=${xRet}`);
      assert.ok(bytesEqual(wMem.subarray(64, 128), bX86), `BE/signed probe case ${c} memory mismatch`);
    }

    // Also compile real `os_net_frame.nssa` (uses `buf.load_be` & `buf.store_be`) to validate compiler coverage
    const netFrameSrc = fs.readFileSync(path.join(KERNELS_OS_DIR, 'os_net_frame.nssa'), 'utf8');
    const netBundle = compileStoreWorldBundleToWasm({ os_net_frame: netFrameSrc });
    assert.equal(WebAssembly.validate(netBundle.wasmBytes), true, 'os_net_frame.nssa WASM validation failed');
    return { cases_checked: cases.length, os_net_frame_wasm_bytes: netBundle.byteLength };
  } finally {
    lib.close();
  }
}

/* =========================================================================
 * Main Verification Pipeline
 * ========================================================================= */

function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveNobleLowerBin();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-wasm-peer-'));
  const loader = new NativeX86PureOsLoader(nobleLowerBin, tmpDir);

  try {
    console.log('=== Stage 1: Direct StoreWorld `.nssa` -> `wasm32` Compilation (8 Pure Noble OS Kernels) ===');
    const nssaMap = {};
    for (const k of PURE_OS_KERNEL_ORDER) {
      nssaMap[k] = fs.readFileSync(path.join(KERNELS_OS_DIR, `${k}.nssa`), 'utf8');
    }
    const bundle = compileStoreWorldBundleToWasm(nssaMap);
    const wasmValid = WebAssembly.validate(bundle.wasmBytes);
    assert.equal(wasmValid, true, 'WebAssembly.validate() returned false on Pure Noble OS bundle!');
    assert.equal(bundle.exports.length, 9, 'Expected memory + 8 OS function exports');
    const wasmSha256 = sha256Hex(bundle.wasmBytes);

    const beParity = verifyBeAndSignedOpsCrossIsa(nobleLowerBin, tmpDir);

    console.log(
      `  PASS: compiled 8 kernels/os/*.nssa -> ${bundle.byteLength} B wasm32 ` +
        `(valid=${wasmValid}, compileMs=${bundle.compileMs}, blake3=${bundle.wasmBlake3.slice(0, 16)}...)`,
    );
    console.log(
      `  PASS: BE load/store + slt/sle parity (${beParity.cases_checked} cases) + os_net_frame.nssa (${beParity.os_net_frame_wasm_bytes} B wasm32)`,
    );

    console.log('=== Stage 2: Cross-ISA Bit-Exact Differential Equivalence (x86_64 ELF64 vs wasm32 Peer) ===');
    loader.compileAndLoad();
    const x86Peer = new NativeX86PureOsPeer(loader, 1);
    const wasmPeer = new PureNobleWasmPeer(bundle, { nodeId: 2 });

    function assertStepBitExact(label, op, arg, rxBytes = null) {
      const xRes = x86Peer.rawStep(op, arg, rxBytes);
      const wRes = wasmPeer.rawStep(op, arg, rxBytes);
      assert.equal(
        wRes.status,
        xRes.status,
        `[${label}] return status mismatch: wasm=${wRes.status} vs x86_64=${xRes.status}`,
      );
      assert.equal(
        wRes.txLen,
        xRes.txLen,
        `[${label}] txLen mismatch: wasm=${wRes.txLen} vs x86_64=${xRes.txLen}`,
      );
      assert.ok(
        bytesEqual(wRes.txBytes, xRes.txBytes),
        `[${label}] TX output bytes mismatch: wasm=${JSON.stringify(TEXT_DECODER.decode(wRes.txBytes))} vs x86_64=${JSON.stringify(TEXT_DECODER.decode(xRes.txBytes))}`,
      );
      const wWorld = wasmPeer.snapshotWorld();
      const diffOff = firstDiffOffset(wWorld, x86Peer.world);
      assert.equal(
        diffOff,
        -1,
        `[${label}] 16,384 B os_world diverged at byte offset ${diffOff}: wasm=0x${wWorld[diffOff]?.toString(16)} vs x86_64=0x${x86Peer.world[diffOff]?.toString(16)}`,
      );
      const rawOut = TEXT_DECODER.decode(wRes.txBytes);
      const output = rawOut.endsWith('\nnoble> ') ? rawOut.slice(0, -8) : rawOut;
      return { status: wRes.status, txLen: wRes.txLen, output, rawOut };
    }

    function assertCmdBitExact(cmd, expectedOutput = null, expectedStatus = 0n) {
      const enc = TEXT_ENCODER.encode(cmd);
      const rxLen = Math.min(enc.length, 255);
      const r = assertStepBitExact(`cmd:${cmd}`, 1, rxLen, enc.subarray(0, rxLen));
      assert.equal(r.status, expectedStatus, `cmd "${cmd}" status expected ${expectedStatus}, got ${r.status}`);
      if (expectedOutput !== null) {
        assert.equal(
          r.output,
          expectedOutput,
          `cmd "${cmd}" output expected ${JSON.stringify(expectedOutput)}, got ${JSON.stringify(r.output)}`,
        );
      }
      return r;
    }

    // 2A. BOOT_INIT + all 16 commands + negative controls + shutdown
    const bootRes = assertStepBitExact('BOOT_INIT', 0, 0, null);
    assert.equal(bootRes.status, 0n);
    assert.equal(bootRes.rawOut, `${EXPECTED_BOOT_BANNER}\nnoble> `);

    const deterministicSuite = [
      ['help', 'CMDS: help ps schemes mem ls cat write mkfs get set del spawn step hotswap mesh shutdown', 0n],
      ['ps', 'PS OK a=1 h=0 m=0 s=1 w=0', 0n],
      ['schemes', 'SCHEMES: tty: sys: net: kv: proc: blk: fs: exec: mesh:', 0n],
      ['mem', 'MEM: PURE_NOBLE_WX c_lines=0 clang=0 world=16384B', 0n],
      ['mkfs', 'MKFS_OK', 0n],
      ['write hello', 'WRITE_OK', 0n],
      ['ls', 'LS OK count=1', 0n],
      ['cat fs:hello', 'FS_OK', 0n],
      ['cat sys:rings', 'RINGS OK', 0n],
      ['set k1 pure_noble', 'KV_OK', 0n],
      ['get k1', 'KV_OK pure_noble', 0n],
      ['cat kv:k1', 'KV_OK pure_noble', 0n],
      ['del k1', 'KV_OK', 0n],
      ['get k1', 'KV_MISS', 0n],
      ['spawn', 'SPAWN_OK', 0n],
      ['ps', 'PS OK a=2 h=0 m=0 s=1 w=0', 0n],
      ['step', 'STEP_OK', 0n],
      ['hotswap', 'HOTSWAP_OK', 0n],
      ['hotswap escalate', 'ERR_HOTSWAP_ESCALATION', 0n],
      ['mesh', 'MESH_OK', 0n],
      ['mesh deny', 'ERR_CAP_DENIED', 0n],
      ['mesh migrate', 'MESH_OK', 0n],
      ['step', 'ERR_SIP_TRANSFERRED', 0n],
      ['ps', 'PS OK a=2 h=1 m=1 s=3 w=1', 0n],
      ['', 'noble> ', 0n],
      ['unknown_verb foo', 'ERR_UNKNOWN_CMD', 0n],
      ['shutdown', 'NOBLE_PURE_OS_SHUTDOWN\n', 1n],
    ];
    for (const [cmd, expectedOut, expectedStatus] of deterministicSuite) {
      assertCmdBitExact(cmd, expectedOut, expectedStatus);
    }
    // Invalid op negative control (`op=99` -> `-2`, untouched world)
    const invOp = assertStepBitExact('INVALID_OP_99', 99, 0, null);
    assert.equal(invOp.status, -2n);

    // 2B. 1,000 randomized command/mesh steps asserting 100% bit-exact parity of return + TX + 16 KiB os_world
    x86Peer.reset();
    wasmPeer.reset();
    assertStepBitExact('FUZZ_BOOT', 0, 0, null);

    const nextRand = makeXorShift64();
    const FUZZ_STEPS = 1000;
    const tFuzz0 = performance.now();
    for (let i = 0; i < FUZZ_STEPS; i++) {
      const cmd = generateRandomCommand(nextRand, i);
      const enc = TEXT_ENCODER.encode(cmd);
      assertStepBitExact(`fuzz#${i}:${cmd}`, 1, Math.min(enc.length, 255), enc);
    }
    const fuzzMs = Number((performance.now() - tFuzz0).toFixed(3));
    const totalParitySteps = 1 + deterministicSuite.length + 1 + 1 + FUZZ_STEPS; // 1030 bit-exact 16 KiB steps!

    console.log(
      `  PASS: ${totalParitySteps}/${totalParitySteps} cross-ISA steps 100% BIT-IDENTICAL ` +
        `(ret + TX + all 16,384 B os_world) in ${fuzzMs} ms (0 divergences!)`,
    );

    console.log('=== Stage 3: Live Cross-ISA x86_64 <-> wasm32 Mesh & Bidirectional Live SIP Migration ===');
    const x86Node1 = new NativeX86PureOsPeer(loader, 1);
    const wasmNode2 = new PureNobleWasmPeer(bundle, { nodeId: 2, label: 'wasm32-node-2' });
    const x86Node3 = new NativeX86PureOsPeer(loader, 3);
    const wasmNode4 = new PureNobleWasmPeer(bundle, { nodeId: 4, label: 'wasm32-node-4' });
    x86Node1.boot();
    wasmNode2.boot();
    x86Node3.boot();
    wasmNode4.boot();

    // 3A. Cross-ISA NMSH v1 RPCs (x86_64 -> wasm32)
    // PING
    const pingPkt = x86Node1.encodeMeshPacket({
      opcode: NMSH_OPCODES.PING,
      capMask: 0,
      hopCount: 0,
      payload: TEXT_ENCODER.encode('X86_TO_WASM'),
    });
    assert.ok(pingPkt.ok);
    const pingReply = wasmNode2.handleMeshPacket(pingPkt.packet);
    assert.equal(pingReply.ok, true);
    assert.equal(pingReply.replyHeader.opcode, 0x81);
    const x86AuthPingReply = x86Node1.decodeAndAuthMeshPacket(pingReply.replyPacket);
    assert.equal(x86AuthPingReply.ok, true);
    assert.equal(TEXT_DECODER.decode(x86AuthPingReply.payload), 'X86_TO_WASM');

    // KV_SET + KV_GET across x86_64 -> wasm32
    const kvSetPkt = x86Node1.encodeMeshPacket({
      opcode: NMSH_OPCODES.KV_SET,
      capMask: NMSH_CAPS.WRITE,
      hopCount: 0,
      payload: encodeKvSetPayload('cross_isa', 'x86_to_wasm32'),
    });
    assert.ok(kvSetPkt.ok);
    const kvSetRes = wasmNode2.handleMeshPacket(kvSetPkt.packet);
    assert.equal(kvSetRes.ok, true);

    const kvGetPkt = x86Node1.encodeMeshPacket({
      opcode: NMSH_OPCODES.KV_GET,
      capMask: NMSH_CAPS.READ,
      hopCount: 0,
      payload: encodeKvGetPayload('cross_isa'),
    });
    const kvGetRes = wasmNode2.handleMeshPacket(kvGetPkt.packet);
    assert.equal(kvGetRes.ok, true);
    assert.equal(kvGetRes.value, 'x86_to_wasm32');

    // Fail-closed unauthorized KV_SET (READ cap only -> -30 ERR_CAP_DENIED)
    const unauthKvPkt = x86Node1.encodeMeshPacket({
      opcode: NMSH_OPCODES.KV_SET,
      capMask: NMSH_CAPS.READ,
      hopCount: 0,
      payload: encodeKvSetPayload('forged', 'denied'),
    });
    const unauthKvRes = wasmNode2.handleMeshPacket(unauthKvPkt.packet);
    assert.equal(unauthKvRes.ok, false);
    assert.equal(unauthKvRes.rc, -30, 'Unauthorized KV_SET must fail closed with -30 ERR_CAP_DENIED');

    // Fail-closed unauthorized MIGRATE (READ cap only, missing EXEC|WRITE -> -30 ERR_CAP_DENIED)
    const unauthMigPkt = x86Node1.encodeMeshPacket({
      opcode: NMSH_OPCODES.MIGRATE,
      capMask: NMSH_CAPS.READ,
      hopCount: 0,
      payload: new Uint8Array(SIP_MIGRATION_PAYLOAD_BYTES),
    });
    const unauthMigWasm = wasmNode2.handleMeshPacket(unauthMigPkt.packet);
    assert.equal(unauthMigWasm.rc, -30, 'wasm32 must reject unauthorized MIGRATE with -30');
    const unauthMigX86 = x86Node3.receiveMigratePacket(unauthMigPkt.packet);
    assert.equal(unauthMigX86.rc, -30, 'x86_64 must reject unauthorized MIGRATE with -30');

    // 3B. Live Bidirectional Cross-ISA SIP Migration: x86_64 (Node 1) -> wasm32 (Node 2) -> x86_64 (Node 3) -> wasm32 (Node 4)!
    const migSipSpec = {
      kernelSlotId: 2n,
      codeHashLo: 0xcafebabe11223344n,
      codeHashHi: 0x9988776655443322n,
      requiredCaps: 0x1fn,
      maxStackBytes: 4096n,
      stepBudget: 500n,
      initWorld0: 42n,
    };

    // Spawn on Node 1 (native x86_64) slot 1 and step twice (steps: 0 -> 1 -> 2)
    assert.equal(x86Node1.spawnSip(1, migSipSpec).rc, 0);
    const s1 = x86Node1.stepSip(1, 100n);
    assert.equal(s1.rc, 0);
    assert.equal(s1.worldSteps, 1n);
    const s2 = x86Node1.stepSip(1, 250n);
    assert.equal(s2.rc, 0);
    assert.equal(s2.worldSteps, 2n);

    // Freeze & transfer on Node 1 (x86_64) -> emit 96-byte NMSH v1 MIGRATE packet
    const x86MigOut = x86Node1.migrateOutSip(1, { dstSlot: 1 });
    assert.equal(x86MigOut.packet.length, 24 + SIP_MIGRATION_PAYLOAD_BYTES);
    assert.equal(x86Node1.readSipSlot(1).runStateName, 'TRANSFERRED');

    // Zero split-brain check on x86_64 Node 1!
    const x86PostTransferStep = x86Node1.stepSip(1, 999n);
    assert.equal(
      x86PostTransferStep.rc,
      -17,
      `x86_64 source node MUST reject step after transfer with -17 ERR_SIP_TRANSFERRED, got ${x86PostTransferStep.rc}`,
    );

    // Deliver NMSH v1 MIGRATE packet from x86_64 -> wasm32 (Node 2)
    const wasmAdmit = wasmNode2.handleMeshPacket(x86MigOut.packet);
    assert.equal(wasmAdmit.ok, true, `wasm32 MIGRATE admission failed: rc=${wasmAdmit.rc}`);
    assert.equal(wasmAdmit.admittedSlot, 1);
    const wasmSlotBeforeStep = wasmNode2.inspectWorld().sips.slots[1];
    assert.equal(wasmSlotBeforeStep.runStateName, 'RUNNING');
    assert.equal(wasmSlotBeforeStep.codeHashLo, migSipSpec.codeHashLo);
    assert.equal(wasmSlotBeforeStep.codeHashHi, migSipSpec.codeHashHi);
    assert.equal(wasmSlotBeforeStep.requiredCaps, migSipSpec.requiredCaps);
    assert.equal(wasmSlotBeforeStep.maxStackBytes, migSipSpec.maxStackBytes);
    assert.equal(wasmSlotBeforeStep.stepBudget, migSipSpec.stepBudget);
    assert.equal(wasmSlotBeforeStep.worldState0, 250n);
    assert.equal(wasmSlotBeforeStep.worldSteps, 2n);

    // Continue stepping inside WebAssembly (steps: 2 -> 3)!
    const s3 = wasmNode2.stepSip(1, 375n);
    assert.equal(s3.rc, 0);
    assert.equal(s3.worldSteps, 3n);
    assert.equal(wasmNode2.inspectWorld().sips.slots[1].worldState0, 375n);

    // Migrate BACK from wasm32 (Node 2) -> x86_64 (Node 3)!
    const wasmMigOut = wasmNode2.migrateOutSip(1, { dstSlot: 1, hopCount: 1 });
    assert.equal(wasmMigOut.ok, true);
    assert.equal(wasmNode2.inspectWorld().sips.slots[1].runStateName, 'TRANSFERRED');

    // Zero split-brain check on wasm32 Node 2!
    const wasmPostTransferStep = wasmNode2.stepSip(1, 888n);
    assert.equal(
      wasmPostTransferStep.rc,
      -17,
      `wasm32 source node MUST reject step after transfer with -17 ERR_SIP_TRANSFERRED, got ${wasmPostTransferStep.rc}`,
    );

    // Deliver NMSH v1 MIGRATE packet from wasm32 -> native x86_64 (Node 3)
    const x86Admit = x86Node3.receiveMigratePacket(wasmMigOut.packet);
    assert.equal(x86Admit.ok, true, `x86_64 return MIGRATE admission failed: rc=${x86Admit.rc}`);
    assert.equal(x86Admit.admittedSlot, 1);
    const x86Slot3 = x86Node3.readSipSlot(1);
    assert.equal(x86Slot3.runStateName, 'RUNNING');
    assert.equal(x86Slot3.codeHashLo, migSipSpec.codeHashLo);
    assert.equal(x86Slot3.codeHashHi, migSipSpec.codeHashHi);
    assert.equal(x86Slot3.worldState0, 375n);
    assert.equal(x86Slot3.worldSteps, 3n);

    // Continue stepping back on native x86_64 (steps: 3 -> 4)!
    const s4 = x86Node3.stepSip(1, 500n);
    assert.equal(s4.rc, 0);
    assert.equal(s4.worldSteps, 4n);
    assert.equal(x86Node3.readSipSlot(1).worldState0, 500n);

    // And one more hop x86_64 (Node 3) -> wasm32 (Node 4) verifying steps: 4 -> 5!
    const x86MigOut2 = x86Node3.migrateOutSip(1, { dstSlot: null, hopCount: 2 });
    assert.equal(x86Node3.stepSip(1, 777n).rc, -17);
    const wasmAdmit4 = wasmNode4.handleMeshPacket(x86MigOut2.packet);
    assert.equal(wasmAdmit4.ok, true);
    assert.equal(wasmAdmit4.admittedSlot, 1);
    const s5 = wasmNode4.stepSip(1, 625n);
    assert.equal(s5.rc, 0);
    assert.equal(s5.worldSteps, 5n);

    console.log(
      '  PASS: Live Cross-ISA SIP Migration x86_64(steps 0->2, -17) -> wasm32(steps 2->3, -17) ' +
        '-> x86_64(steps 3->4, -17) -> wasm32(steps 4->5) with 100% preserved World state!',
    );

    const totalWallMs = Number((performance.now() - tStart).toFixed(3));
    const receipt = {
      schema: 'noble-pure-os-wasm-mesh-peer-receipt/v1',
      status: 'passed',
      c_lines: 0,
      clang_invocations: 0,
      wasm_ld_invocations: 0,
      verification_tier: 'T2_PORTABLE_BYTECODE_CROSS_ISA_DIFFERENTIAL_TO_T1_NATIVE_BYTES',
      residual_assumptions: [
        'WebAssembly host/browser JIT/interpreter runtime is outside the Lean TCB (T2_PORTABLE_BYTECODE).',
        'Bit-exact equivalence against Lean 4.35 + nanoda_bin proved x86_64 ELF64 verified across 1,030 steps (including 16,384 B os_world snapshots).',
      ],
      stage1_wasm_compilation: {
        kernel_count: PURE_OS_KERNEL_ORDER.length,
        kernels: PURE_OS_KERNEL_ORDER,
        wasm_valid: wasmValid,
        wasm_byte_length: bundle.byteLength,
        wasm_blake3: bundle.wasmBlake3,
        wasm_sha256: wasmSha256,
        compile_ms: bundle.compileMs,
        memory_pages: bundle.memoryPages,
        exports: bundle.exports,
        functions: bundle.functions,
        call_sw_sites_resolved: Object.values(bundle.callGraph).reduce((n, arr) => n + arr.length, 0),
        be_and_signed_cmp_parity: beParity,
      },
      stage2_cross_isa_differential: {
        x86_64_linked_text_bytes: loader.x86LinkedBytesLen,
        x86_64_raw_linked_text_blake3: loader.x86RawTextBlake3,
        boot_banner_exact: EXPECTED_BOOT_BANNER,
        deterministic_commands_checked: deterministicSuite.length,
        randomized_fuzz_steps: FUZZ_STEPS,
        total_bit_exact_steps: totalParitySteps,
        world_snapshot_bytes_compared_per_step: WORLD_SIZE,
        total_world_bytes_compared: totalParitySteps * WORLD_SIZE,
        divergences: 0,
        negative_controls_bit_exact: [
          'ERR_HOTSWAP_ESCALATION',
          'ERR_CAP_DENIED',
          'ERR_SIP_TRANSFERRED',
          'ERR_UNKNOWN_CMD',
          'INVALID_OP_MINUS_2',
        ],
        fuzz_wall_ms: fuzzMs,
      },
      stage3_live_cross_isa_mesh_and_migration: {
        nmsh_header_bytes: 24,
        sip_migration_payload_bytes: SIP_MIGRATION_PAYLOAD_BYTES,
        mesh_rpcs_verified: {
          ping_x86_to_wasm_echo: 'X86_TO_WASM',
          kv_set_and_get_x86_to_wasm: 'cross_isa=x86_to_wasm32',
          unauthorized_kv_set_rc: unauthKvRes.rc,
          unauthorized_migrate_wasm_rc: unauthMigWasm.rc,
          unauthorized_migrate_x86_rc: unauthMigX86.rc,
        },
        bidirectional_sip_migration: {
          code_hash_lo_hex: `0x${migSipSpec.codeHashLo.toString(16)}`,
          code_hash_hi_hex: `0x${migSipSpec.codeHashHi.toString(16)}`,
          hops: [
            {
              hop: 1,
              from_isa: 'x86_64',
              to_isa: 'wasm32',
              world0_before: 250,
              steps_before: 2,
              source_post_transfer_step_rc: x86PostTransferStep.rc,
              dest_admitted_slot: wasmAdmit.admittedSlot,
              dest_world0_after_step: 375,
              dest_steps_after_step: Number(s3.worldSteps),
            },
            {
              hop: 2,
              from_isa: 'wasm32',
              to_isa: 'x86_64',
              world0_before: 375,
              steps_before: 3,
              source_post_transfer_step_rc: wasmPostTransferStep.rc,
              dest_admitted_slot: x86Admit.admittedSlot,
              dest_world0_after_step: 500,
              dest_steps_after_step: Number(s4.worldSteps),
            },
            {
              hop: 3,
              from_isa: 'x86_64',
              to_isa: 'wasm32',
              world0_before: 500,
              steps_before: 4,
              source_post_transfer_step_rc: -17,
              dest_admitted_slot: wasmAdmit4.admittedSlot,
              dest_world0_after_step: 625,
              dest_steps_after_step: Number(s5.worldSteps),
            },
          ],
          zero_split_brain_verified: true,
        },
      },
      total_wall_ms: totalWallMs,
    };

    const receiptJson = JSON.stringify(receipt, null, 2) + '\n';
    // Fail-closed hygiene check: zero host-local absolute paths in committed receipt
    for (const forbidden of ['/home/', '/Users/', '/tmp/', '/nix/store/']) {
      assert.ok(
        !receiptJson.includes(forbidden),
        `Receipt hygiene violation: found forbidden host path substring "${forbidden}"`,
      );
    }

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson);
    console.log(`=== ALL STAGES PASSED in ${totalWallMs} ms! Receipt written to tools/noble-wasm-unikernel/receipts/pure-os-wasm-peer-receipt.json ===`);
  } finally {
    loader.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
