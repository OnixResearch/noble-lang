#!/usr/bin/env bun
/**
 * Pure Noble SSA Encrypted Multi-Node UDP WAN Mesh Daemon
 * (`tools/noble-sandbox/wan-mesh-daemon.mjs`)
 *
 * Zero external dependencies. Runs REAL compiled Pure Noble SSA kernels over
 * REAL OS UDP sockets (`node:dgram`, default port 4242 or ephemeral ports):
 *   1. `kernels/os/os_curve25519_id.nssa` — native x86-64 W^X RX (`bun:ffi`):
 *      Curve25519 GF(2^255-19) ops + zero-trust `impl_cert` verification & Noise IK session keys
 *   2. `kernels/os/os_quic_tls13.nssa`    — native x86-64 W^X RX (`bun:ffi`):
 *      QUIC v1 / TLS 1.3 strict monotone state machine, 24-byte 1-RTT short headers,
 *      anti-replay PN tracking, and key-phase rotation
 *   3. `kernels/os/os_aead_chacha.nssa`   — native x86-64 W^X RX (`bun:ffi`):
 *      ChaCha20-AEAD encrypt-then-MAC / verify-then-decrypt-or-wipe on every UDP datagram
 *   4. `kernels/os/os_gossip_peer.nssa`   — native x86-64 W^X RX (`bun:ffi`):
 *      Peer discovery, Lamport epoch heartbeats (`UPSERT_HEARTBEAT` / `MERGE_GOSSIP_DELTA`),
 *      and migration target selection (`PICK_MIGRATION_TARGET`)
 *   5. `kernels/os/os_pure_kernel.nssa`   — Pure Noble SSA StoreWorld bundle (`PureNobleWasmPeer`):
 *      NMSH v1 `PING`, `KV_SET`, `KV_GET`, and linear zero-split-brain `SIP_MIGRATE`
 *
 * Wire datagram format (`NQW1` over real UDP):
 *   Unencrypted control (before 1-RTT session established):
 *     [0..4)  magic = 'NQW1'
 *     [4]     kind  = 0x01 (GOSSIP_HEARTBEAT) | 0x02 (HANDSHAKE_INIT) | 0x03 (HANDSHAKE_RESP)
 *     [5]     srcNodeId (u8)
 *     [6]     dstNodeId (u8, 0 = broadcast/any)
 *     [7]     flags (u8)
 *     [8..]   JSON/binary control payload (heartbeat metadata or signed `impl_cert` + DCID/SCID)
 *   Encrypted 1-RTT data (`kind = 0x10`):
 *     [0..4)   magic = 'NQW1'
 *     [4]      kind  = 0x10 (QUIC_1RTT_AEAD)
 *     [5]      srcNodeId (u8)
 *     [6]      dstNodeId (u8)
 *     [7]      appKind (u8: 1=NMSH_REQ, 2=NMSH_RESP, 3=KEY_UPDATE, 4=GOSSIP_DELTA)
 *     [8..32)  24-byte QUIC 1-RTT short header produced by `os_quic_tls13_exec(QUIC_SEAL_1RTT_HDR)`
 *     [32..40) AEAD nonce_ctr (u64 LE)
 *     [40..48) AEAD aad0 (u64 LE — bound to QUIC header word 0)
 *     [48..56) AEAD aad1 (u64 LE — bound to QUIC header dcid ^ pn)
 *     [56..64) AEAD pt_len (u64 LE, <= 512)
 *     [64..96) AEAD 32-byte keyed MAC auth tag
 *     [96..]   AEAD ciphertext (`pt_len` bytes)
 */

import crypto from 'node:crypto';
import dgram from 'node:dgram';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

import {
  NMSH_CAPS,
  NMSH_OPCODES,
  PURE_OS_KERNEL_ORDER,
  PureNobleWasmPeer,
  compileStoreWorldBundleToWasm,
  decodeSipMigrationPayload,
  encodeKvGetPayload,
  encodeKvSetPayload,
  unpackAscii16,
} from '../noble-wasm-unikernel/pure-os-wasm-peer.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
export const REPO_ROOT = path.resolve(__dirname, '..', '..');

export const DEFAULT_WAN_UDP_PORT = 4242;
const MAGIC_NQW1 = Buffer.from('NQW1', 'ascii');
const U64_MASK = (1n << 64n) - 1n;
const M51 = 0x7ffffffffffffn;

export const WIRE_KIND = Object.freeze({
  GOSSIP_HEARTBEAT: 0x01,
  HANDSHAKE_INIT: 0x02,
  HANDSHAKE_RESP: 0x03,
  QUIC_1RTT_AEAD: 0x10,
});

export const APP_KIND = Object.freeze({
  NMSH_REQ: 1,
  NMSH_RESP: 2,
  KEY_UPDATE: 3,
  GOSSIP_DELTA: 4,
});

export const QUIC_OP = Object.freeze({
  HANDSHAKE_STEP: 1n,
  SEAL_1RTT_HDR: 2n,
  OPEN_1RTT_HDR: 3n,
  KEY_UPDATE: 4n,
});

export const AEAD_OP = Object.freeze({
  ENCRYPT: 1n,
  DECRYPT: 2n,
});

export const GOSSIP_OP = Object.freeze({
  UPSERT_HEARTBEAT: 1n,
  EVICT_STALE: 2n,
  PICK_MIGRATION_TARGET: 3n,
  MERGE_GOSSIP_DELTA: 4n,
});

export const CURVE_OP = Object.freeze({
  FE_ADD_SUB: 1n,
  FE_MUL121666: 2n,
  FE_CSWAP: 3n,
  VERIFY_PK_IMPL_CERT: 4n,
});

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, BigInt.asUintN(64, BigInt(val)), true);
}

function writeU32LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint32(off, Number(val) >>> 0, true);
}

function rotr64(x, r) {
  const sh = BigInt(r);
  return ((x >> sh) | ((x << (64n - sh)) & U64_MASK)) & U64_MASK;
}

export function resolveNobleLowerBin() {
  const candidates = [
    process.env.NOBLE_LOWER_BIN,
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower') : null,
    path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
    path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary \`noble-lower\` (checked ${candidates.join(', ')})`);
}

/**
 * Compute exact 256-bit ARX `impl_cert` signature matching `os_curve25519_id.nssa` Op 4 phase 0.
 */
export function signImplCertArx(signerPk4, artifactHash4, epoch, quorumMask) {
  const ioWords = [...signerPk4, ...artifactHash4].map((w) => BigInt.asUintN(64, BigInt(w)));
  let v0 = M51 ^ 0n;
  let v1 = 0x4e4f424c45504b31n;
  let v2 = BigInt.asUintN(64, BigInt(epoch));
  let v3 = BigInt.asUintN(64, BigInt(quorumMask));
  const sig = [];
  for (let step = 0; step < 32; step++) {
    if (step >= 4 && step < 12) {
      const idx = (step * 8) & 63;
      v0 = (v0 ^ ioWords[idx >> 3]) & U64_MASK;
    }
    v3 = (v3 ^ BigInt(step)) & U64_MASK;
    v0 = (v0 + v1) & U64_MASK;
    v3 = rotr64((v3 ^ v0) & U64_MASK, 32);
    v2 = (v2 + v3) & U64_MASK;
    v1 = rotr64((v1 ^ v2) & U64_MASK, 61);
    v0 = (v0 + v2) & U64_MASK;
    if (step >= 28) sig.push(v0);
  }
  return sig;
}

/**
 * Native x86-64 W^X RX kernel loader (`noble-lower compile-store-world` + `bun:ffi` mmap/mprotect).
 * Compiles `os_curve25519_id`, `os_aead_chacha`, `os_quic_tls13`, and `os_gossip_peer` once
 * and shares their immutable RX pages across all local `WanMeshNode` instances.
 */
export class NativeWanKernelRuntime {
  constructor() {
    this.libc = dlopen('libc.so.6', {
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
    this.mappedRegions = [];
    this.kernels = {};
    this.wasmBundle = null;
    this.tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-wan-mesh-'));
    this.closed = false;
  }

  mmapBuf(byteLen) {
    const pages = Math.ceil(byteLen / 4096) * 4096;
    const ptr = this.libc.symbols.mmap(0, BigInt(pages), 3 /* RW */, 0x22, -1, 0n);
    if (ptr === 0xffffffffffffffffn) throw new Error(`mmap(${pages}) failed`);
    this.mappedRegions.push({ ptr, len: BigInt(pages) });
    return {
      ptr,
      u8: new Uint8Array(toArrayBuffer(Number(ptr), 0, byteLen)),
    };
  }

  mapRxCode(codeBuf) {
    if (codeBuf.length === 0 || codeBuf.length > 4096) {
      throw new Error(`Kernel code size ${codeBuf.length} B exceeds 4 KiB W^X RX page`);
    }
    const ptr = this.libc.symbols.mmap(0, 4096n, 3 /* RW */, 0x22, -1, 0n);
    if (ptr === 0xffffffffffffffffn) throw new Error('mmap RX page failed');
    this.mappedRegions.push({ ptr, len: 4096n });
    const u8 = new Uint8Array(toArrayBuffer(Number(ptr), 0, 4096));
    u8.fill(0xcc);
    u8.set(codeBuf, 0);
    if (this.libc.symbols.mprotect(ptr, 4096n, 5 /* RX */) !== 0) {
      throw new Error('mprotect RX failed');
    }
    return new CFunction({
      ptr: Number(ptr),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  compileAndLoadAll() {
    const nobleLower = resolveNobleLowerBin();
    const specs = [
      { key: 'curve25519', file: 'os_curve25519_id.nssa' },
      { key: 'aead', file: 'os_aead_chacha.nssa' },
      { key: 'quic', file: 'os_quic_tls13.nssa' },
      { key: 'gossip', file: 'os_gossip_peer.nssa' },
    ];
    for (const s of specs) {
      const ssaPath = path.join(REPO_ROOT, 'kernels', 'os', s.file);
      const elfPath = path.join(this.tmpDir, `${s.key}.so`);
      const witPath = path.join(this.tmpDir, `${s.key}.witness.json`);
      const binPath = path.join(this.tmpDir, `${s.key}.bin`);
      const res = spawnSync(
        nobleLower,
        [
          'compile-store-world',
          '--ssa',
          ssaPath,
          '--out-elf',
          elfPath,
          '--out-witness',
          witPath,
          '--out-bin',
          binPath,
        ],
        { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 },
      );
      if (res.status !== 0) {
        throw new Error(`compile-store-world failed for ${s.file}: ${res.stderr}\n${res.stdout}`);
      }
      const json = JSON.parse(res.stdout);
      const rawBin = fs.readFileSync(binPath);
      this.kernels[s.key] = {
        fn: this.mapRxCode(rawBin),
        fnName: json.artifact.fn_name,
        textBytes: json.artifact.linked_text_len,
        ssaBlake3: json.artifact.ssa_blake3,
        rawTextBlake3: json.artifact.raw_linked_text_blake3,
      };
    }

    // Compile `os_pure_kernel.nssa` + all 7 OS subsystems (0 Clang) into reusable WASM bundle.
    const nssaMap = {};
    for (const k of PURE_OS_KERNEL_ORDER) {
      nssaMap[k] = fs.readFileSync(path.join(REPO_ROOT, 'kernels', 'os', `${k}.nssa`), 'utf8');
    }
    this.wasmBundle = compileStoreWorldBundleToWasm(nssaMap);
    return this;
  }

  close() {
    if (this.closed) return;
    this.closed = true;
    for (const r of this.mappedRegions) {
      this.libc.symbols.munmap(r.ptr, r.len);
    }
    this.mappedRegions.length = 0;
    fs.rmSync(this.tmpDir, { recursive: true, force: true });
  }
}

/**
 * Single live UDP WAN Mesh Node running all 5 compiled Pure Noble SSA kernels.
 */
export class WanMeshNode {
  constructor(runtime, opts = {}) {
    this.runtime = runtime;
    this.nodeId = Number(opts.nodeId ?? 1);
    this.host = opts.host ?? '127.0.0.1';
    if (this.host !== '127.0.0.1') {
      throw new Error(`E_WAN_LOOPBACK_ONLY: WAN mesh test fixture only allows loopback bind 127.0.0.1 (got ${this.host})`);
    }
    this.requestedPort = opts.port ?? 0; // 0 = ephemeral OS port, or 4242
    this.capMask = Number(opts.capMask ?? 0x1f);
    this.isaKind = Number(opts.isaKind ?? 1); // 1 = x86_64
    this.socket = null;
    this.port = 0;

    // 1. Pure Noble OS kernel (os_pure_kernel + os_kv_engine + os_sip_exec + os_mesh_proto)
    this.osPeer = new PureNobleWasmPeer(runtime.wasmBundle, {
      nodeId: this.nodeId,
      label: `wan-node-${this.nodeId}`,
    });
    this.osPeer.boot();

    // 2. Curve25519 identity context (2048 B) + IO (256 B)
    this.curveCtx = runtime.mmapBuf(2048);
    this.curveIo = runtime.mmapBuf(256);
    this.curveCtx.u8.fill(0);
    this.localSk = [
      0x1111111100000000n | BigInt(this.nodeId),
      0x2222222200000000n | BigInt(this.nodeId * 7),
      0x3333333300000000n | BigInt(this.nodeId * 13),
      0x4444444400000000n | BigInt(this.nodeId * 19),
    ];
    this.localPk = [
      0xaa00000000000000n | BigInt(this.nodeId),
      0xbb00000000000000n | BigInt(this.nodeId * 3),
      0xcc00000000000000n | BigInt(this.nodeId * 5),
      0xdd00000000000000n | BigInt(this.nodeId * 11),
    ];
    this.artifactHash = [
      0x0123456789abcdefn,
      0xfedcba9876543210n,
      0x0f1e2d3c4b5a6978n,
      0x8796a5b4c3d2e1f0n,
    ];
    this.certEpoch = 10n;
    for (let i = 0; i < 4; i++) {
      writeU64LE(this.curveCtx.u8, i * 8, this.localSk[i]);
      writeU64LE(this.curveCtx.u8, 32 + i * 8, this.localPk[i]);
    }
    this.trustedCount = 0;

    // 3. Gossip peer membership table (2048 B) + IO (64 B)
    this.gossipTbl = runtime.mmapBuf(2048);
    this.gossipIo = runtime.mmapBuf(64);
    this.gossipTbl.u8.fill(0);
    writeU64LE(this.gossipTbl.u8, 0, BigInt(this.nodeId));
    writeU64LE(this.gossipTbl.u8, 8, BigInt(this.isaKind));

    // 4. Per-peer QUIC v1 / TLS 1.3 + ChaCha20-AEAD sessions
    this.peers = new Map(); // peerNodeId -> { host, port, quicConn, quicIo, aeadTxCtx, aeadRxCtx, aeadPkt, dcid, scid, pendingHandshakeResolve }
    this.pendingRpc = new Map(); // seq -> { resolve, reject, timer }
    this.nextRpcSeq = this.nodeId * 1000 + 1;
    this.lastSentWireDatagram = null;
    this.stats = {
      udpTx: 0,
      udpRx: 0,
      gossipHeartbeatsRx: 0,
      gossipDeltasRx: 0,
      handshakesCompleted: 0,
      aeadAuthFailures: 0,
      aeadAuthFailZeroWiped: 0,
      aeadReplayRejects: 0,
      quicReplayRejects: 0,
      quicBadHdrRejects: 0,
      keyRotations: 0,
      migrationsOut: 0,
      migrationsIn: 0,
    };
  }

  pinTrustedPeer(peerNodeId, peerPk4, minEpoch = 1n, roleMask = 0x1f) {
    const slot = this.trustedCount++;
    if (slot >= 8) throw new Error('Trusted peer table full (max 8)');
    const base = 128 + slot * 48;
    writeU32LE(this.curveCtx.u8, base + 0, 1); // active
    writeU32LE(this.curveCtx.u8, base + 4, roleMask);
    for (let i = 0; i < 4; i++) {
      writeU64LE(this.curveCtx.u8, base + 8 + i * 8, peerPk4[i]);
    }
    writeU64LE(this.curveCtx.u8, base + 40, minEpoch);
  }

  _ensurePeerSession(peerNodeId, host, port) {
    let sess = this.peers.get(peerNodeId);
    if (!sess) {
      const quicConn = this.runtime.mmapBuf(2048);
      const quicIo = this.runtime.mmapBuf(128);
      const aeadTxCtx = this.runtime.mmapBuf(2048);
      const aeadRxCtx = this.runtime.mmapBuf(2048);
      const aeadPkt = this.runtime.mmapBuf(1024);
      quicConn.u8.fill(0);
      quicIo.u8.fill(0);
      aeadTxCtx.u8.fill(0);
      aeadRxCtx.u8.fill(0);
      aeadPkt.u8.fill(0);
      const lo = Math.min(this.nodeId, peerNodeId);
      const hi = Math.max(this.nodeId, peerNodeId);
      const dcid = (0x5155494300000000n | (BigInt(lo) << 16n) | BigInt(hi)) & U64_MASK;
      const scid = (0x5343494400000000n | (BigInt(this.nodeId) << 16n) | BigInt(peerNodeId)) & U64_MASK;
      sess = {
        peerNodeId,
        host,
        port,
        quicConn,
        quicIo,
        aeadTxCtx,
        aeadRxCtx,
        aeadPkt,
        dcid,
        scid,
        derivedKey: null,
        ephemeralKeyPair: null,
        role: null, // 'initiator' | 'responder'
        txKeyMaterial: null,
        rxKeyMaterial: null,
        handshakeResolvers: [],
      };
      this.peers.set(peerNodeId, sess);
    } else {
      if (host) sess.host = host;
      if (port) sess.port = port;
    }
    return sess;
  }

  async start() {
    if (this.host !== '127.0.0.1') {
      throw new Error(`E_WAN_LOOPBACK_ONLY: WAN mesh test fixture only allows loopback bind 127.0.0.1 (got ${this.host})`);
    }
    this.socket = dgram.createSocket('udp4');
    this.socket.on('message', (msg, rinfo) => {
      this._onUdpMessage(msg, rinfo);
    });
    await new Promise((resolve, reject) => {
      this.socket.once('error', reject);
      this.socket.bind(this.requestedPort, this.host, () => {
        this.socket.removeListener('error', reject);
        const addr = this.socket.address();
        this.port = addr.port;
        resolve();
      });
    });
    return { nodeId: this.nodeId, host: this.host, port: this.port };
  }

  async stop() {
    for (const [, p] of this.pendingRpc) {
      clearTimeout(p.timer);
      p.reject(new Error('node stopped'));
    }
    this.pendingRpc.clear();
    if (this.socket) {
      await new Promise((resolve) => this.socket.close(resolve));
      this.socket = null;
    }
  }

  _sendRawUdp(buf, host, port) {
    this.stats.udpTx++;
    return new Promise((resolve, reject) => {
      this.socket.send(buf, port, host, (err) => {
        if (err) reject(err);
        else resolve();
      });
    });
  }

  /**
   * Call compiled `os_gossip_peer_exec(UPSERT_HEARTBEAT)` on our native W^X RX page.
   */
  upsertHeartbeat({ nodeId, ipv4Be = 0x7f000001n, udpPort, isaKind = 1, capMask = 0x1f, freeSipSlots = 4 }) {
    this.gossipIo.u8.fill(0);
    writeU64LE(this.gossipIo.u8, 0, BigInt(nodeId));
    writeU64LE(this.gossipIo.u8, 8, BigInt(ipv4Be));
    writeU64LE(this.gossipIo.u8, 16, BigInt(udpPort));
    writeU64LE(this.gossipIo.u8, 24, BigInt(isaKind));
    writeU64LE(this.gossipIo.u8, 32, BigInt(capMask));
    writeU64LE(this.gossipIo.u8, 40, BigInt(freeSipSlots));
    const rc = Number(
      this.runtime.kernels.gossip.fn(this.gossipTbl.ptr, this.gossipIo.ptr, GOSSIP_OP.UPSERT_HEARTBEAT, 0n),
    );
    return {
      rc,
      slotIdx: Number(readU64LE(this.gossipIo.u8, 48)),
      lamportEpoch: Number(readU64LE(this.gossipIo.u8, 56)),
    };
  }

  mergeGossipDelta({ peerNodeId, peerEpoch, peerIsa = 1, peerCaps = 0x1f, peerFreeSlots = 4, peerIpv4Be = 0x7f000001n }) {
    this.gossipIo.u8.fill(0);
    writeU64LE(this.gossipIo.u8, 0, BigInt(peerNodeId));
    writeU64LE(this.gossipIo.u8, 8, BigInt(peerEpoch));
    writeU64LE(this.gossipIo.u8, 16, BigInt(peerIsa));
    writeU64LE(this.gossipIo.u8, 24, BigInt(peerCaps));
    writeU64LE(this.gossipIo.u8, 32, BigInt(peerFreeSlots));
    writeU64LE(this.gossipIo.u8, 40, BigInt(peerIpv4Be));
    return Number(
      this.runtime.kernels.gossip.fn(this.gossipTbl.ptr, this.gossipIo.ptr, GOSSIP_OP.MERGE_GOSSIP_DELTA, 0n),
    );
  }

  getLivePeerCount() {
    return Number(readU64LE(this.gossipTbl.u8, 24));
  }

  /**
   * Send UDP gossip heartbeat to a target `(host, port)`.
   */
  async sendGossipHeartbeat(host, port) {
    const freeSlots = this.osPeer.inspectWorld().sips.slots.filter((s) => !s.inUse).length;
    const payload = Buffer.from(
      JSON.stringify({
        nodeId: this.nodeId,
        port: this.port,
        isaKind: this.isaKind,
        capMask: this.capMask,
        freeSipSlots: freeSlots,
      }),
      'utf8',
    );
    const hdr = Buffer.alloc(8);
    MAGIC_NQW1.copy(hdr, 0);
    hdr[4] = WIRE_KIND.GOSSIP_HEARTBEAT;
    hdr[5] = this.nodeId;
    hdr[6] = 0;
    hdr[7] = 0;
    await this._sendRawUdp(Buffer.concat([hdr, payload]), host, port);
  }

  /**
   * Verify peer's signed `impl_cert` via compiled `os_curve25519_id_exec(VERIFY_PK_IMPL_CERT)`
   * and return the derived 256-bit Noise IK key words `[k0, k1, k2, k3]`.
   */
  _verifyPeerCertAndDeriveKey(cert) {
    this.curveIo.u8.fill(0);
    for (let i = 0; i < 4; i++) {
      writeU64LE(this.curveIo.u8, i * 8, BigInt(cert.signerPk[i]));
      writeU64LE(this.curveIo.u8, 32 + i * 8, BigInt(cert.artifactHash[i]));
      writeU64LE(this.curveIo.u8, 64 + i * 8, BigInt(cert.sig[i]));
    }
    writeU64LE(this.curveIo.u8, 96, BigInt(cert.epoch));
    writeU64LE(this.curveIo.u8, 104, BigInt(cert.quorumMask));

    const rc = Number(
      this.runtime.kernels.curve25519.fn(this.curveCtx.ptr, this.curveIo.ptr, CURVE_OP.VERIFY_PK_IMPL_CERT, 0n),
    );
    if (rc !== 0) {
      throw new Error(`Node ${this.nodeId}: os_curve25519_id_exec(VERIFY_PK_IMPL_CERT) rejected peer cert rc=${rc}`);
    }
    const kTx = [];
    for (let i = 0; i < 4; i++) kTx.push(readU64LE(this.curveCtx.u8, 512 + i * 8));
    return kTx;
  }

  _writeAeadKeyAndBaseNonce(ctx, material44, resetState = false) {
    if (resetState) ctx.u8.fill(0);
    // material44: [0..32) 256-bit ChaCha20 key, [32..44) 96-bit base nonce (bn0 u64 + bn1 u32)
    ctx.u8.set(material44.subarray(0, 44), 0);
  }

  _installDirectionalAeadKeys(sess, sharedSecret, role, saltBuf) {
    // Derive independent 44-byte directional key+nonce material (32 B key + 12 B base nonce)
    // via HKDF-SHA256 so TX and RX NEVER share keys or base nonces.
    const i2r = new Uint8Array(
      crypto.hkdfSync('sha256', sharedSecret, saltBuf, Buffer.from('noble-wan-v1/i2r', 'utf8'), 44),
    );
    const r2i = new Uint8Array(
      crypto.hkdfSync('sha256', sharedSecret, saltBuf, Buffer.from('noble-wan-v1/r2i', 'utf8'), 44),
    );
    const txMat = role === 'initiator' ? i2r : r2i;
    const rxMat = role === 'initiator' ? r2i : i2r;
    this._writeAeadKeyAndBaseNonce(sess.aeadTxCtx, txMat, true);
    this._writeAeadKeyAndBaseNonce(sess.aeadRxCtx, rxMat, true);
    sess.role = role;
    sess.txKeyMaterial = txMat;
    sess.rxKeyMaterial = rxMat;
    sess.derivedKey = {
      tx: [0, 1, 2, 3].map((i) => readU64LE(txMat, i * 8)),
      rx: [0, 1, 2, 3].map((i) => readU64LE(rxMat, i * 8)),
    };
  }

  _ratchetDirectionalAeadKeys(sess) {
    if (!sess.txKeyMaterial || !sess.rxKeyMaterial) return;
    const salt = Buffer.alloc(8);
    writeU64LE(salt, 0, sess.dcid);
    const nextTx = new Uint8Array(
      crypto.hkdfSync('sha256', sess.txKeyMaterial, salt, Buffer.from('noble-wan-v1/key-update', 'utf8'), 44),
    );
    const nextRx = new Uint8Array(
      crypto.hkdfSync('sha256', sess.rxKeyMaterial, salt, Buffer.from('noble-wan-v1/key-update', 'utf8'), 44),
    );
    // Update key + base nonce in place without resetting monotonic AEAD nonce_ctr / replay window
    this._writeAeadKeyAndBaseNonce(sess.aeadTxCtx, nextTx, false);
    this._writeAeadKeyAndBaseNonce(sess.aeadRxCtx, nextRx, false);
    sess.txKeyMaterial = nextTx;
    sess.rxKeyMaterial = nextRx;
    sess.derivedKey = {
      tx: [0, 1, 2, 3].map((i) => readU64LE(nextTx, i * 8)),
      rx: [0, 1, 2, 3].map((i) => readU64LE(nextRx, i * 8)),
    };
  }

  _makeLocalCert() {
    const sig = signImplCertArx(this.localPk, this.artifactHash, this.certEpoch, this.capMask);
    return {
      signerPk: this.localPk.map((w) => w.toString()),
      artifactHash: this.artifactHash.map((w) => w.toString()),
      sig: sig.map((w) => w.toString()),
      epoch: this.certEpoch.toString(),
      quorumMask: this.capMask,
    };
  }

  _quicHandshakeStep(sess, targetState, peerCaps = 0x1f) {
    sess.quicIo.u8.fill(0);
    writeU64LE(sess.quicIo.u8, 0, BigInt(targetState));
    writeU64LE(sess.quicIo.u8, 8, sess.dcid);
    writeU64LE(sess.quicIo.u8, 16, sess.scid);
    writeU64LE(sess.quicIo.u8, 24, BigInt(peerCaps));
    const rc = Number(
      this.runtime.kernels.quic.fn(sess.quicConn.ptr, sess.quicIo.ptr, QUIC_OP.HANDSHAKE_STEP, 0n),
    );
    if (rc !== 0) {
      throw new Error(`Node ${this.nodeId}: QUIC_HANDSHAKE_STEP(->${targetState}) failed rc=${rc}`);
    }
    return rc;
  }

  /**
   * Initiate real UDP QUIC/TLS 1.3 + Noise IK handshake with `peerNodeId` at `(host, port)`.
   */
  async establishQuicSession(peerNodeId, host, port, timeoutMs = 5000) {
    const sess = this._ensurePeerSession(peerNodeId, host, port);
    const curState = Number(readU64LE(sess.quicConn.u8, 0));
    if (curState === 2) return sess;

    // Step 1: INIT (0) -> HANDSHAKE (1) inside `os_quic_tls13_exec`
    this._quicHandshakeStep(sess, 1, this.capMask);

    const p = new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`QUIC handshake timeout with node ${peerNodeId}`)), timeoutMs);
      sess.handshakeResolvers.push({
        resolve: (val) => {
          clearTimeout(timer);
          resolve(val);
        },
      });
    });

    const localCert = this._makeLocalCert();
    // Generate fresh ephemeral X25519 keypair; only the public key is transmitted on the wire.
    const eph = crypto.generateKeyPairSync('x25519');
    sess.ephemeralKeyPair = eph;
    const ephemeralPubDerB64 = eph.publicKey.export({ type: 'spki', format: 'der' }).toString('base64');

    const body = Buffer.from(
      JSON.stringify({
        nodeId: this.nodeId,
        port: this.port,
        capMask: this.capMask,
        cert: localCert,
        ephemeralPubDerB64,
      }),
      'utf8',
    );
    const hdr = Buffer.alloc(8);
    MAGIC_NQW1.copy(hdr, 0);
    hdr[4] = WIRE_KIND.HANDSHAKE_INIT;
    hdr[5] = this.nodeId;
    hdr[6] = peerNodeId;
    hdr[7] = 0;
    await this._sendRawUdp(Buffer.concat([hdr, body]), host, port);
    return p;
  }

  /**
   * Seal 24-byte QUIC 1-RTT header (`os_quic_tls13_exec`) + encrypt & MAC payload
   * (`os_aead_chacha_exec`) and send over real UDP socket.
   */
  async sendEncrypted1Rtt(peerNodeId, appKind, plaintextBytes, streamId = 1n) {
    const sess = this.peers.get(peerNodeId);
    if (!sess) throw new Error(`No session for peer ${peerNodeId}`);
    const pt = plaintextBytes instanceof Uint8Array ? plaintextBytes : new Uint8Array(plaintextBytes);
    if (pt.length > 512) throw new Error(`Plaintext ${pt.length} B exceeds 512 B AEAD limit`);

    // 1. Seal 24-byte QUIC 1-RTT short header via compiled `os_quic_tls13_exec`
    sess.quicIo.u8.fill(0);
    writeU64LE(sess.quicIo.u8, 0, BigInt(pt.length));
    writeU64LE(sess.quicIo.u8, 8, BigInt(streamId));
    const hdrRc = Number(
      this.runtime.kernels.quic.fn(sess.quicConn.ptr, sess.quicIo.ptr, QUIC_OP.SEAL_1RTT_HDR, 0n),
    );
    if (hdrRc !== 24) throw new Error(`QUIC_SEAL_1RTT_HDR failed rc=${hdrRc}`);
    const quicHdr = Buffer.from(sess.quicIo.u8.subarray(32, 56));
    const qW0 = readU64LE(quicHdr, 0);
    const qDcid = readU64LE(quicHdr, 8);
    const qPn = readU64LE(quicHdr, 16);

    // 2. Encrypt & MAC payload via compiled `os_aead_chacha_exec(AEAD_ENCRYPT)` binding QUIC hdr as AAD
    sess.aeadPkt.u8.fill(0);
    writeU64LE(sess.aeadPkt.u8, 8, qW0);
    writeU64LE(sess.aeadPkt.u8, 16, (qDcid ^ qPn) & U64_MASK);
    sess.aeadPkt.u8.set(pt, 64);
    const encRc = Number(
      this.runtime.kernels.aead.fn(sess.aeadTxCtx.ptr, sess.aeadPkt.ptr, AEAD_OP.ENCRYPT, BigInt(pt.length)),
    );
    if (encRc !== 0) throw new Error(`AEAD_ENCRYPT failed rc=${encRc}`);

    // 3. Pack wire datagram: [8B NQW1 hdr][24B QUIC 1-RTT hdr][64B AEAD meta+tag][pt.length B ciphertext]
    const wire = Buffer.alloc(8 + 24 + 64 + pt.length);
    MAGIC_NQW1.copy(wire, 0);
    wire[4] = WIRE_KIND.QUIC_1RTT_AEAD;
    wire[5] = this.nodeId;
    wire[6] = peerNodeId;
    wire[7] = appKind;
    quicHdr.copy(wire, 8);
    Buffer.from(sess.aeadPkt.u8.subarray(0, 64)).copy(wire, 32);
    Buffer.from(sess.aeadPkt.u8.subarray(64, 64 + pt.length)).copy(wire, 96);

    this.lastSentWireDatagram = Buffer.from(wire);
    await this._sendRawUdp(wire, sess.host, sess.port);
    return { wire, quicPn: qPn, quicFlags: quicHdr[0] };
  }

  /**
   * Rotate QUIC 1-RTT key phase (`os_quic_tls13_exec(QUIC_KEY_UPDATE)`) and notify peer over encrypted UDP.
   */
  async rotateKeyPhase(peerNodeId) {
    const sess = this.peers.get(peerNodeId);
    if (!sess) throw new Error(`No session for peer ${peerNodeId}`);
    sess.quicIo.u8.fill(0);
    const rc = Number(
      this.runtime.kernels.quic.fn(sess.quicConn.ptr, sess.quicIo.ptr, QUIC_OP.KEY_UPDATE, 0n),
    );
    if (rc !== 0) throw new Error(`QUIC_KEY_UPDATE failed rc=${rc}`);
    const keyPhase = Number(readU64LE(sess.quicIo.u8, 32));
    const keyRotations = Number(readU64LE(sess.quicIo.u8, 40));
    this.stats.keyRotations++;
    const notice = Buffer.from(JSON.stringify({ keyPhase, keyRotations }), 'utf8');
    await this.sendEncrypted1Rtt(peerNodeId, APP_KIND.KEY_UPDATE, notice, 0n);
    // Ratchet directional AEAD TX/RX keys after transmitting the encrypted KEY_UPDATE notice
    this._ratchetDirectionalAeadKeys(sess);
    return { keyPhase, keyRotations };
  }

  /**
   * Send an encrypted NMSH v1 RPC (`PING`, `KV_SET`, `KV_GET`, `MIGRATE`) over real UDP and await encrypted reply.
   */
  async sendEncryptedNmsh(peerNodeId, nmshPacket, timeoutMs = 5000) {
    const dv = new DataView(nmshPacket.buffer, nmshPacket.byteOffset, nmshPacket.byteLength);
    const seq = Number(dv.getUint32(12, true));
    const p = new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pendingRpc.delete(seq);
        reject(new Error(`Encrypted NMSH RPC timeout seq=${seq} to peer ${peerNodeId}`));
      }, timeoutMs);
      this.pendingRpc.set(seq, { resolve, reject, timer });
    });
    await this.sendEncrypted1Rtt(peerNodeId, APP_KIND.NMSH_REQ, nmshPacket, BigInt(seq));
    return p;
  }

  async pingPeer(peerNodeId, payloadText = 'hello-quic-wan') {
    const seq = this.nextRpcSeq++;
    const enc = this.osPeer.encodeMeshPacket({
      opcode: NMSH_OPCODES.PING,
      capMask: NMSH_CAPS.READ,
      seq,
      payload: Buffer.from(payloadText, 'utf8'),
    });
    return this.sendEncryptedNmsh(peerNodeId, enc.packet);
  }

  async remoteKvSet(peerNodeId, keyStr, valStr) {
    const seq = this.nextRpcSeq++;
    const payload = encodeKvSetPayload(keyStr, valStr);
    const enc = this.osPeer.encodeMeshPacket({
      opcode: NMSH_OPCODES.KV_SET,
      capMask: NMSH_CAPS.WRITE,
      seq,
      payload,
    });
    const resp = await this.sendEncryptedNmsh(peerNodeId, enc.packet);
    const dv = new DataView(resp.payload.buffer, resp.payload.byteOffset, resp.payload.byteLength);
    return { ...resp, kvRc: Number(dv.getBigInt64(0, true)) };
  }

  async remoteKvGet(peerNodeId, keyStr) {
    const seq = this.nextRpcSeq++;
    const payload = encodeKvGetPayload(keyStr);
    const enc = this.osPeer.encodeMeshPacket({
      opcode: NMSH_OPCODES.KV_GET,
      capMask: NMSH_CAPS.READ,
      seq,
      payload,
    });
    const resp = await this.sendEncryptedNmsh(peerNodeId, enc.packet);
    const dv = new DataView(resp.payload.buffer, resp.payload.byteOffset, resp.payload.byteLength);
    const kvRc = Number(dv.getBigInt64(0, true));
    const value =
      kvRc === 0
        ? unpackAscii16(dv.getBigUint64(8, true), dv.getBigUint64(16, true), dv.getBigUint64(24, true))
        : null;
    return { ...resp, kvRc, value, payloadText: value ?? '' };
  }

  /**
   * Live AEAD-encrypted SIP migration over real UDP:
   *  1. Source `os_sip_exec_step` transitions RUNNING -> FROZEN -> TRANSFERRED (zero split-brain!).
   *  2. Sends AEAD-encrypted `NMSH_OPCODES.MIGRATE` datagram over real UDP to target.
   *  3. Target decrypts, verifies QUIC 1-RTT + AEAD, admits SIP with preserved `world_state0` & `world_steps`.
   */
  async migrateSipToPeer(peerNodeId, slot = 1, dstSlot = 1) {
    const seq = this.nextRpcSeq++;
    const prep = this.osPeer.migrateOutSip(slot, {
      dstSlot,
      capMask: NMSH_CAPS.MIGRATE,
      seq,
    });
    if (!prep.ok) throw new Error(`migrateOutSip failed: ${prep.error}`);
    this.stats.migrationsOut++;
    const reply = await this.sendEncryptedNmsh(peerNodeId, prep.packet);
    return { prep, reply };
  }

  /**
   * Inject a raw UDP datagram (for live 1-bit wire tamper & replay negative controls!).
   */
  async sendRawDatagramTo(rawBuf, host, port) {
    await this._sendRawUdp(rawBuf, host, port);
  }

  _onUdpMessage(msg, rinfo) {
    this.stats.udpRx++;
    if (msg.length < 8 || !msg.subarray(0, 4).equals(MAGIC_NQW1)) return;
    const kind = msg[4];
    const srcNodeId = msg[5];
    const appKind = msg[7];

    if (kind === WIRE_KIND.GOSSIP_HEARTBEAT) {
      const info = JSON.parse(msg.subarray(8).toString('utf8'));
      this.upsertHeartbeat({
        nodeId: info.nodeId,
        udpPort: info.port || rinfo.port,
        isaKind: info.isaKind ?? 1,
        capMask: info.capMask ?? 0x1f,
        freeSipSlots: info.freeSipSlots ?? 4,
      });
      this._ensurePeerSession(info.nodeId, rinfo.address, info.port || rinfo.port);
      this.stats.gossipHeartbeatsRx++;
      return;
    }

    if (kind === WIRE_KIND.HANDSHAKE_INIT) {
      const info = JSON.parse(msg.subarray(8).toString('utf8'));
      const sess = this._ensurePeerSession(srcNodeId, rinfo.address, info.port || rinfo.port);
      // Verify initiator's signed `impl_cert` via compiled `os_curve25519_id_exec(VERIFY_PK_IMPL_CERT)`
      this._verifyPeerCertAndDeriveKey(info.cert);
      if (typeof info.ephemeralPubDerB64 !== 'string' || !info.ephemeralPubDerB64) return;
      const peerPubKey = crypto.createPublicKey({
        key: Buffer.from(info.ephemeralPubDerB64, 'base64'),
        format: 'der',
        type: 'spki',
      });
      const eph = crypto.generateKeyPairSync('x25519');
      sess.ephemeralKeyPair = eph;
      const ephemeralPubDerB64 = eph.publicKey.export({ type: 'spki', format: 'der' }).toString('base64');
      const sharedSecret = crypto.diffieHellman({ privateKey: eph.privateKey, publicKey: peerPubKey });
      const saltBuf = Buffer.alloc(8);
      writeU64LE(saltBuf, 0, sess.dcid);
      const localCert = this._makeLocalCert();
      this._installDirectionalAeadKeys(sess, sharedSecret, 'responder', saltBuf);

      // Responder transitions INIT (0) -> HANDSHAKE (1) -> ESTABLISHED (2) inside `os_quic_tls13_exec`
      const st = Number(readU64LE(sess.quicConn.u8, 0));
      if (st === 0) this._quicHandshakeStep(sess, 1, info.capMask ?? 0x1f);
      if (Number(readU64LE(sess.quicConn.u8, 0)) === 1) {
        this._quicHandshakeStep(sess, 2, info.capMask ?? 0x1f);
      }
      this.stats.handshakesCompleted++;

      const body = Buffer.from(
        JSON.stringify({
          nodeId: this.nodeId,
          port: this.port,
          capMask: this.capMask,
          cert: localCert,
          ephemeralPubDerB64,
        }),
        'utf8',
      );
      const hdr = Buffer.alloc(8);
      MAGIC_NQW1.copy(hdr, 0);
      hdr[4] = WIRE_KIND.HANDSHAKE_RESP;
      hdr[5] = this.nodeId;
      hdr[6] = srcNodeId;
      hdr[7] = 0;
      this._sendRawUdp(Buffer.concat([hdr, body]), sess.host, sess.port).catch(() => {});
      return;
    }

    if (kind === WIRE_KIND.HANDSHAKE_RESP) {
      const info = JSON.parse(msg.subarray(8).toString('utf8'));
      const sess = this._ensurePeerSession(srcNodeId, rinfo.address, info.port || rinfo.port);
      // Verify responder's signed `impl_cert` via compiled `os_curve25519_id_exec(VERIFY_PK_IMPL_CERT)`
      this._verifyPeerCertAndDeriveKey(info.cert);
      if (!sess.ephemeralKeyPair || typeof info.ephemeralPubDerB64 !== 'string' || !info.ephemeralPubDerB64) return;
      const peerPubKey = crypto.createPublicKey({
        key: Buffer.from(info.ephemeralPubDerB64, 'base64'),
        format: 'der',
        type: 'spki',
      });
      const sharedSecret = crypto.diffieHellman({
        privateKey: sess.ephemeralKeyPair.privateKey,
        publicKey: peerPubKey,
      });
      const saltBuf = Buffer.alloc(8);
      writeU64LE(saltBuf, 0, sess.dcid);
      this._installDirectionalAeadKeys(sess, sharedSecret, 'initiator', saltBuf);

      // Initiator transitions HANDSHAKE (1) -> ESTABLISHED (2) inside `os_quic_tls13_exec`
      if (Number(readU64LE(sess.quicConn.u8, 0)) === 1) {
        this._quicHandshakeStep(sess, 2, info.capMask ?? 0x1f);
      }
      this.stats.handshakesCompleted++;
      while (sess.handshakeResolvers.length > 0) {
        sess.handshakeResolvers.shift().resolve(sess);
      }
      return;
    }

    if (kind === WIRE_KIND.QUIC_1RTT_AEAD) {
      if (msg.length < 96) return;
      const sess = this.peers.get(srcNodeId);
      if (!sess) return;
      const quicHdr = msg.subarray(8, 32);
      const aeadMeta = msg.subarray(32, 96);
      const ct = msg.subarray(96);
      const ptLen = Number(readU64LE(aeadMeta, 24));
      if (ptLen > 512 || ct.length !== ptLen) {
        this.stats.quicBadHdrRejects++;
        return;
      }

      // Verify AAD binding against QUIC 1-RTT header before calling AEAD_DECRYPT
      const qW0 = readU64LE(quicHdr, 0);
      const qDcid = readU64LE(quicHdr, 8);
      const qPn = readU64LE(quicHdr, 16);
      const pktAad0 = readU64LE(aeadMeta, 8);
      const pktAad1 = readU64LE(aeadMeta, 16);

      // Load AEAD packet buffer (using wire AAD bound to actual QUIC header so 1-bit tamper in QUIC hdr ALSO fails AEAD!)
      sess.aeadPkt.u8.fill(0);
      sess.aeadPkt.u8.set(aeadMeta, 0);
      writeU64LE(sess.aeadPkt.u8, 8, qW0);
      writeU64LE(sess.aeadPkt.u8, 16, (qDcid ^ qPn) & U64_MASK);
      sess.aeadPkt.u8.set(ct, 64);
      // If wire AAD itself was tampered, keep wire AAD so MAC fails
      if (pktAad0 !== qW0 || pktAad1 !== ((qDcid ^ qPn) & U64_MASK)) {
        writeU64LE(sess.aeadPkt.u8, 8, pktAad0);
        writeU64LE(sess.aeadPkt.u8, 16, pktAad1);
      }

      // 1. Compiled `os_aead_chacha_exec(AEAD_DECRYPT)` — fail-closed `-38` (zero-wiped) or `-34` (replay)
      const decRc = Number(
        this.runtime.kernels.aead.fn(sess.aeadRxCtx.ptr, sess.aeadPkt.ptr, AEAD_OP.DECRYPT, BigInt(ptLen)),
      );
      if (decRc === -38) {
        this.stats.aeadAuthFailures++;
        let allZero = true;
        for (let i = 0; i < ptLen; i++) {
          if (sess.aeadPkt.u8[64 + i] !== 0) {
            allZero = false;
            break;
          }
        }
        if (allZero) this.stats.aeadAuthFailZeroWiped++;
        return;
      }
      if (decRc === -34) {
        this.stats.aeadReplayRejects++;
        return;
      }
      if (decRc !== 0) {
        this.stats.quicBadHdrRejects++;
        return;
      }

      // 2. Compiled `os_quic_tls13_exec(QUIC_OPEN_1RTT_HDR)` — verifies ESTABLISHED, flags, DCID, pn > rx_max_pn
      sess.quicIo.u8.fill(0);
      sess.quicIo.u8.set(quicHdr, 32);
      const openRc = Number(
        this.runtime.kernels.quic.fn(sess.quicConn.ptr, sess.quicIo.ptr, QUIC_OP.OPEN_1RTT_HDR, 0n),
      );
      if (openRc === -34) {
        this.stats.quicReplayRejects++;
        return;
      }
      if (openRc !== 0) {
        this.stats.quicBadHdrRejects++;
        return;
      }

      const plaintext = Buffer.from(sess.aeadPkt.u8.subarray(64, 64 + ptLen));

      if (appKind === APP_KIND.KEY_UPDATE) {
        // Peer rotated key phase -> rotate our local QUIC key phase and ratchet directional AEAD keys
        sess.quicIo.u8.fill(0);
        this.runtime.kernels.quic.fn(sess.quicConn.ptr, sess.quicIo.ptr, QUIC_OP.KEY_UPDATE, 0n);
        this._ratchetDirectionalAeadKeys(sess);
        this.stats.keyRotations++;
        return;
      }

      if (appKind === APP_KIND.GOSSIP_DELTA) {
        const d = JSON.parse(plaintext.toString('utf8'));
        this.mergeGossipDelta(d);
        this.stats.gossipDeltasRx++;
        return;
      }

      if (appKind === APP_KIND.NMSH_REQ) {
        const res = this.osPeer.handleMeshPacket(plaintext);
        if (res.ok && res.header?.opcode === NMSH_OPCODES.MIGRATE) {
          this.stats.migrationsIn++;
        }
        if (res.replyPacket) {
          this.sendEncrypted1Rtt(srcNodeId, APP_KIND.NMSH_RESP, res.replyPacket, BigInt(res.header.seq)).catch(
            () => {},
          );
        }
        return;
      }

      if (appKind === APP_KIND.NMSH_RESP) {
        if (plaintext.length < 24) return;
        const dv = new DataView(plaintext.buffer, plaintext.byteOffset, plaintext.byteLength);
        const seq = Number(dv.getUint32(12, true));
        const pending = this.pendingRpc.get(seq);
        if (pending) {
          clearTimeout(pending.timer);
          this.pendingRpc.delete(seq);
          const payLen = dv.getUint16(16, true);
          pending.resolve({
            seq,
            opcode: dv.getUint8(5),
            payload: plaintext.subarray(24, 24 + payLen),
            payloadText: plaintext.subarray(24, 24 + payLen).toString('utf8'),
            rawPacket: plaintext,
          });
        }
      }
    }
  }
}

/**
 * Convenience multi-node UDP mesh fleet controller.
 */
export class WanMeshCluster {
  constructor(runtime, nodeCount = 3, opts = {}) {
    this.runtime = runtime;
    this.nodes = [];
    const basePort = opts.basePort ?? 0; // 0 = ephemeral OS ports
    for (let i = 1; i <= nodeCount; i++) {
      this.nodes.push(
        new WanMeshNode(runtime, {
          nodeId: i,
          host: opts.host ?? '127.0.0.1',
          port: basePort ? basePort + (i - 1) : 0,
        }),
      );
    }
    // Pin every node's public key in every other node's `os_curve25519_id` trusted verifier table
    for (const a of this.nodes) {
      for (const b of this.nodes) {
        a.pinTrustedPeer(b.nodeId, b.localPk, 1n, 0x1f);
      }
    }
  }

  async startAll() {
    for (const n of this.nodes) await n.start();
    return this.nodes.map((n) => ({ nodeId: n.nodeId, host: n.host, port: n.port }));
  }

  async discoverAllViaGossip() {
    for (const a of this.nodes) {
      for (const b of this.nodes) {
        if (a.nodeId !== b.nodeId) {
          await a.sendGossipHeartbeat(b.host, b.port);
        }
      }
    }
    // Wait briefly for all real OS UDP datagrams to be delivered & processed by `os_gossip_peer_exec`
    const deadline = performance.now() + 2000;
    const expectedPeers = this.nodes.length - 1;
    while (performance.now() < deadline) {
      if (this.nodes.every((n) => n.getLivePeerCount() >= expectedPeers)) return true;
      await new Promise((r) => setTimeout(r, 10));
    }
    return this.nodes.every((n) => n.getLivePeerCount() >= expectedPeers);
  }

  async establishFullMesh() {
    for (let i = 0; i < this.nodes.length; i++) {
      for (let j = i + 1; j < this.nodes.length; j++) {
        await this.nodes[i].establishQuicSession(this.nodes[j].nodeId, this.nodes[j].host, this.nodes[j].port);
      }
    }
  }

  async stopAll() {
    for (const n of this.nodes) await n.stop();
  }
}

// CLI mode when executed directly
if (import.meta.main) {
  const args = process.argv.slice(2);
  const demo = args.includes('--demo');
  const portIdx = args.indexOf('--port');
  const port = portIdx >= 0 ? Number(args[portIdx + 1]) : DEFAULT_WAN_UDP_PORT;

  const rt = new NativeWanKernelRuntime().compileAndLoadAll();
  if (demo) {
    const cluster = new WanMeshCluster(rt, 3, { basePort: 0 });
    const addrs = await cluster.startAll();
    await cluster.discoverAllViaGossip();
    await cluster.establishFullMesh();
    const pong = await cluster.nodes[0].pingPeer(2, 'wan-demo-ping');
    console.log(
      JSON.stringify({
        status: 'ok',
        nodes: addrs,
        pingReply: pong.payloadText,
        livePeers: cluster.nodes.map((n) => n.getLivePeerCount()),
      }),
    );
    await cluster.stopAll();
    rt.close();
  } else {
    const nodeIdIdx = args.indexOf('--node-id');
    const nodeId = nodeIdIdx >= 0 ? Number(args[nodeIdIdx + 1]) : 1;
    const node = new WanMeshNode(rt, { nodeId, host: '127.0.0.1', port });
    node.pinTrustedPeer(nodeId, node.localPk, 1n, 0x1f);
    const addr = await node.start();
    console.log(`[wan-mesh-daemon] node=${addr.nodeId} listening on udp://${addr.host}:${addr.port}`);
    process.on('SIGINT', async () => {
      await node.stop();
      rt.close();
      process.exit(0);
    });
  }
}
