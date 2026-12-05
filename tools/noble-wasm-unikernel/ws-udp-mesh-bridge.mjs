#!/usr/bin/env bun
/**
 * Pure Noble OS WebSocket <-> KVM VirtIO-Net (L2/UDP 4242) & Direct UDP 4242 Mesh Bridge
 * (`tools/noble-wasm-unikernel/ws-udp-mesh-bridge.mjs`)
 *
 * Zero external dependencies. Runs natively on Bun 1.3+.
 *
 * Bridges live `NMSH v1` binary packets between:
 *   1. Browser / `wasm32` Pure Noble OS peers (`PureNobleWasmPeer` over WebSocket `/ws` or `/`),
 *   2. A live bare-metal QEMU KVM 0-C11 Pure Noble OS VM (`build-pure-noble-os --virtio`)
 *      over QEMU's `-netdev socket` TCP L2 stream (4-byte BE length-prefixed Ethernet II +
 *      IPv4 with exact RFC 1071 header checksum + UDP port 4242 + `NMSH v1` payload — ZERO
 *      root privileges and ZERO tap interfaces required!), and
 *   3. Optional direct UDP `4242` peers (`node:dgram`).
 *
 * Also serves `pure-os-mesh.html` on HTTP GET `/` (plus its static JS/`kernels/os/*.nssa`
 * dependencies and `/health` JSON telemetry) so a human can open it in any browser.
 *
 * CLI usage:
 *   bun tools/noble-wasm-unikernel/ws-udp-mesh-bridge.mjs \
 *     --ws-port 8089 --kvm-port 14242 [--udp-port 4242] [--host 127.0.0.1]
 */

import dgram from 'node:dgram';
import fs from 'node:fs';
import net from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const TEXT_ENCODER = new TextEncoder();

export const DEFAULT_MESH_UDP_PORT = 4242;
export const NMSH_MAGIC_LE = 0x48534d4e; // "NMSH"
export const NMSH_VERSION = 1;
export const NMSH_HEADER_LEN = 24;
export const NMSH_MAX_PAYLOAD = 1024;
export const NMSH_MAX_HOPS = 8;
export const NMSH_CAP_ALL = 0x1f;
export const MAX_ETH_FRAME_LEN = 2048;

export const NMSH_OPCODES = Object.freeze({
  PING: 1,
  KV_GET: 2,
  KV_SET: 3,
  FS_READ: 4,
  FS_WRITE: 5,
  DELEGATE: 6,
  MIGRATE: 7,
  REPLY_BIT: 0x80,
});

export const NMSH_CAPS = Object.freeze({
  READ: 0x01,
  WRITE: 0x02,
  EXEC: 0x08,
  DELEGATE: 0x10,
  MIGRATE: 0x0a,
  ALL: 0x1f,
});

const MIME_TYPES = Object.freeze({
  '.html': 'text/html; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.wasm': 'application/wasm',
  '.json': 'application/json; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.nssa': 'text/plain; charset=utf-8',
  '.txt': 'text/plain; charset=utf-8',
});

const ALLOWED_OS_KERNELS = new Set([
  'os_cap_arena.nssa',
  'os_linear_ring.nssa',
  'os_cafs_engine.nssa',
  'os_kv_engine.nssa',
  'os_sip_exec.nssa',
  'os_mesh_proto.nssa',
  'os_shell_parse.nssa',
  'os_pure_kernel.nssa',
  'os_net_frame.nssa',
  'os_virtio_blk_ring.nssa',
]);

/* =========================================================================
 * L2/L3/L4 Ethernet + IPv4 (RFC 1071) + UDP 4242 + NMSH v1 Wire Framing
 * ========================================================================= */

export function parseMac(mac) {
  if (mac instanceof Uint8Array) {
    if (mac.length !== 6) throw new RangeError(`Expected 6-byte MAC, got ${mac.length}`);
    return new Uint8Array(mac);
  }
  const parts = String(mac).trim().split(':');
  if (parts.length !== 6) throw new SyntaxError(`Invalid MAC address: ${mac}`);
  const out = new Uint8Array(6);
  for (let i = 0; i < 6; i++) {
    const v = Number.parseInt(parts[i], 16);
    if (!Number.isInteger(v) || v < 0 || v > 255) {
      throw new SyntaxError(`Invalid MAC octet "${parts[i]}" in ${mac}`);
    }
    out[i] = v;
  }
  return out;
}

export function formatMac(bytes) {
  return Array.from(bytes.subarray(0, 6))
    .map((b) => b.toString(16).padStart(2, '0'))
    .join(':');
}

export function parseIpv4(ip) {
  if (typeof ip === 'number') return ip >>> 0;
  const parts = String(ip).trim().split('.');
  if (parts.length !== 4) throw new SyntaxError(`Invalid IPv4 address: ${ip}`);
  let v = 0;
  for (let i = 0; i < 4; i++) {
    const octet = Number.parseInt(parts[i], 10);
    if (!Number.isInteger(octet) || octet < 0 || octet > 255) {
      throw new SyntaxError(`Invalid IPv4 octet "${parts[i]}" in ${ip}`);
    }
    v = ((v << 8) | octet) >>> 0;
  }
  return v >>> 0;
}

export function formatIpv4(u32) {
  const n = u32 >>> 0;
  return `${(n >>> 24) & 0xff}.${(n >>> 16) & 0xff}.${(n >>> 8) & 0xff}.${n & 0xff}`;
}

/**
 * Exact RFC 1071 16-bit one's complement checksum over big-endian 16-bit words.
 * Matches `crates/noble-lower/src/pure_noble_os.rs` and `rfc1071_cksum_u8`.
 */
export function rfc1071Checksum(bytes) {
  let sum = 0;
  const len = bytes.length;
  for (let i = 0; i + 1 < len; i += 2) {
    sum += (bytes[i] << 8) | bytes[i + 1];
  }
  if ((len & 1) !== 0) {
    sum += bytes[len - 1] << 8;
  }
  while ((sum >>> 16) !== 0) {
    sum = (sum & 0xffff) + (sum >>> 16);
  }
  return (~sum) & 0xffff;
}

/**
 * Validate a binary `NMSH v1` packet using the exact fail-closed authorization
 * specification of Lean-proved `kernels/os/os_mesh_proto.nssa` (`DECODE_AND_AUTH`).
 */
export function validateNmshCapabilityAuth(pktBytes) {
  const bytes = pktBytes instanceof Uint8Array ? pktBytes : new Uint8Array(pktBytes);
  if (bytes.length < NMSH_HEADER_LEN) {
    return { ok: false, rc: -31, error: 'ERR_MESH_BAD_HEADER', header: null };
  }
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const magic = dv.getUint32(0, true);
  const version = dv.getUint8(4);
  const opcode = dv.getUint8(5);
  const capMask = dv.getUint16(6, true);
  const hopCount = dv.getUint16(8, true);
  const reserved = dv.getUint16(10, true);
  const seq = dv.getUint32(12, true);
  const payloadLen = dv.getUint32(16, true);
  const srcNodeId = dv.getUint32(20, true);

  const header = {
    magic,
    version,
    opcode,
    capMask,
    hopCount,
    reserved,
    seq,
    payloadLen,
    srcNodeId,
  };

  const isReq = opcode >= 1 && opcode <= 7;
  const isRep = opcode >= 0x81 && opcode <= 0x87;
  if (
    magic !== NMSH_MAGIC_LE ||
    version !== NMSH_VERSION ||
    reserved !== 0 ||
    hopCount > NMSH_MAX_HOPS ||
    capMask > NMSH_CAP_ALL ||
    payloadLen > NMSH_MAX_PAYLOAD ||
    NMSH_HEADER_LEN + payloadLen > bytes.length ||
    (!isReq && !isRep)
  ) {
    return { ok: false, rc: -31, error: 'ERR_MESH_BAD_HEADER', header };
  }

  let requiredCap = 0;
  if (opcode === NMSH_OPCODES.KV_GET || opcode === NMSH_OPCODES.FS_READ) {
    requiredCap = NMSH_CAPS.READ;
  } else if (opcode === NMSH_OPCODES.KV_SET || opcode === NMSH_OPCODES.FS_WRITE) {
    requiredCap = NMSH_CAPS.WRITE;
  } else if (opcode === NMSH_OPCODES.DELEGATE) {
    requiredCap = NMSH_CAPS.DELEGATE;
  } else if (opcode === NMSH_OPCODES.MIGRATE) {
    requiredCap = NMSH_CAPS.MIGRATE;
  }

  if ((capMask & requiredCap) !== requiredCap) {
    return { ok: false, rc: -30, error: 'ERR_CAP_DENIED', requiredCap, header };
  }

  return {
    ok: true,
    rc: 0,
    error: null,
    header,
    payload: bytes.subarray(NMSH_HEADER_LEN, NMSH_HEADER_LEN + payloadLen),
  };
}

/**
 * Encode a canonical 24-byte LE `NMSH v1` packet + payload.
 */
export function encodeNmshPacket({
  opcode,
  capMask = 0,
  hopCount = 0,
  seq = 0,
  srcNodeId = 1,
  payload = new Uint8Array(0),
}) {
  const pay =
    typeof payload === 'string'
      ? TEXT_ENCODER.encode(payload)
      : payload instanceof Uint8Array
        ? payload
        : new Uint8Array(payload);
  const out = new Uint8Array(NMSH_HEADER_LEN + pay.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, NMSH_MAGIC_LE, true);
  dv.setUint8(4, NMSH_VERSION);
  dv.setUint8(5, opcode & 0xff);
  dv.setUint16(6, capMask & 0x1f, true);
  dv.setUint16(8, Math.min(hopCount, NMSH_MAX_HOPS), true);
  dv.setUint16(10, 0, true);
  dv.setUint32(12, seq >>> 0, true);
  dv.setUint32(16, pay.length >>> 0, true);
  dv.setUint32(20, srcNodeId >>> 0, true);
  out.set(pay, NMSH_HEADER_LEN);
  return out;
}

/**
 * Wrap a binary `NMSH v1` payload into a valid Ethernet II (14B) + IPv4 (20B, exact
 * RFC 1071 checksum) + UDP (8B, default port 4242) frame for direct injection into the
 * live bare-metal KVM VM's VirtIO-net RX queue.
 */
export function wrapNmshInEthernetFrame(
  nmshBytes,
  {
    srcMac = '52:54:00:12:34:02',
    dstMac = '52:54:00:12:34:01',
    srcIp = '10.42.0.2',
    dstIp = '10.42.0.1',
    srcPort = DEFAULT_MESH_UDP_PORT,
    dstPort = DEFAULT_MESH_UDP_PORT,
  } = {},
) {
  const nmsh = nmshBytes instanceof Uint8Array ? nmshBytes : new Uint8Array(nmshBytes);
  if (nmsh.length < NMSH_HEADER_LEN || nmsh.length > 1472) {
    throw new RangeError(`NMSH payload length ${nmsh.length} out of valid UDP Ethernet bounds [24..1472]`);
  }

  const sMac = parseMac(srcMac);
  const dMac = parseMac(dstMac);
  const sIp = parseIpv4(srcIp);
  const dIp = parseIpv4(dstIp);

  const udpLen = 8 + nmsh.length;
  const ipTotalLen = 20 + udpLen;
  const frameLen = 14 + ipTotalLen;
  const frame = new Uint8Array(frameLen);
  const dv = new DataView(frame.buffer);

  // Ethernet II header [0..14)
  frame.set(dMac, 0);
  frame.set(sMac, 6);
  dv.setUint16(12, 0x0800, false); // EtherType IPv4

  // IPv4 header [14..34)
  frame[14] = 0x45; // ver=4, ihl=5
  frame[15] = 0x00; // DSCP/ECN
  dv.setUint16(16, ipTotalLen, false);
  dv.setUint16(18, 0, false); // ID
  dv.setUint16(20, 0x4000, false); // DF
  frame[22] = 64; // TTL
  frame[23] = 17; // UDP
  dv.setUint16(24, 0, false); // checksum placeholder
  dv.setUint32(26, sIp, false);
  dv.setUint32(30, dIp, false);

  // Exact RFC 1071 IPv4 header checksum
  const ipCksum = rfc1071Checksum(frame.subarray(14, 34));
  dv.setUint16(24, ipCksum, false);

  // UDP header [34..42)
  dv.setUint16(34, srcPort & 0xffff, false);
  dv.setUint16(36, dstPort & 0xffff, false);
  dv.setUint16(38, udpLen, false);
  dv.setUint16(40, 0, false); // IPv4 UDP checksum optional (matches os_net_frame.nssa)

  // NMSH v1 payload [42..)
  frame.set(nmsh, 42);
  return frame;
}

/**
 * Parse an Ethernet II + IPv4 + UDP frame emitted by the live KVM VM and extract
 * the inner `NMSH v1` packet when destination port matches `expectedUdpPort` (4242).
 * Returns `null` for non-matching/malformed frames (fail-closed).
 */
export function extractNmshFromEthernetFrame(frameBytes, expectedUdpPort = DEFAULT_MESH_UDP_PORT) {
  const frame = frameBytes instanceof Uint8Array ? frameBytes : new Uint8Array(frameBytes);
  if (frame.length < 42 + NMSH_HEADER_LEN) return null;

  const dv = new DataView(frame.buffer, frame.byteOffset, frame.byteLength);
  const etherType = dv.getUint16(12, false);
  if (etherType !== 0x0800) return null; // IPv4 only

  if (frame[14] !== 0x45) return null; // IPv4, IHL=5
  const ipTotalLen = dv.getUint16(16, false);
  if (ipTotalLen < 28 + NMSH_HEADER_LEN || 14 + ipTotalLen > frame.length) return null;
  if (frame[23] !== 17) return null; // UDP only

  // Verify RFC 1071 IPv4 header checksum
  if (rfc1071Checksum(frame.subarray(14, 34)) !== 0) return null;

  const srcIp = dv.getUint32(26, false);
  const dstIp = dv.getUint32(30, false);
  const srcPort = dv.getUint16(34, false);
  const dstPort = dv.getUint16(36, false);
  const udpLen = dv.getUint16(38, false);
  if (dstPort !== expectedUdpPort) return null;
  if (udpLen < 8 + NMSH_HEADER_LEN || udpLen > ipTotalLen - 20) return null;

  const nmshSlice = frame.subarray(42, 42 + (udpLen - 8));
  const auth = validateNmshCapabilityAuth(nmshSlice);
  if (!auth.header || auth.header.magic !== NMSH_MAGIC_LE || auth.header.version !== NMSH_VERSION) {
    return null;
  }
  const exactLen = NMSH_HEADER_LEN + auth.header.payloadLen;
  if (exactLen > nmshSlice.length) return null;

  return {
    dstMac: frame.slice(0, 6),
    srcMac: frame.slice(6, 12),
    srcIp,
    dstIp,
    srcPort,
    dstPort,
    ipv4ChecksumValid: true,
    header: auth.header,
    nmsh: nmshSlice.slice(0, exactLen),
  };
}

/**
 * Encode an Ethernet frame into QEMU `-netdev socket` TCP framing:
 * 4-byte big-endian length prefix + raw Ethernet frame bytes.
 */
export function encodeQemuNetdevFrame(ethFrame) {
  const frame = ethFrame instanceof Uint8Array ? ethFrame : new Uint8Array(ethFrame);
  const packet = new Uint8Array(4 + frame.length);
  const dv = new DataView(packet.buffer);
  dv.setUint32(0, frame.length >>> 0, false);
  packet.set(frame, 4);
  return packet;
}

/**
 * Incremental decoder for QEMU `-netdev socket` 4-byte BE length-prefixed L2 streams.
 */
export class QemuNetdevStreamDecoder {
  constructor(onFrame) {
    this.onFrame = onFrame;
    this.buf = new Uint8Array(0);
  }

  push(chunk) {
    const incoming = chunk instanceof Uint8Array ? chunk : new Uint8Array(chunk);
    if (incoming.length === 0) return;
    if (this.buf.length === 0) {
      this.buf = incoming.slice();
    } else {
      const merged = new Uint8Array(this.buf.length + incoming.length);
      merged.set(this.buf, 0);
      merged.set(incoming, this.buf.length);
      this.buf = merged;
    }

    let offset = 0;
    while (this.buf.length - offset >= 4) {
      const dv = new DataView(this.buf.buffer, this.buf.byteOffset + offset, 4);
      const frameLen = dv.getUint32(0, false);
      if (frameLen === 0 || frameLen > MAX_ETH_FRAME_LEN) {
        // Fail-closed stream resync: drop corrupt buffer
        this.buf = new Uint8Array(0);
        return;
      }
      if (this.buf.length - offset < 4 + frameLen) {
        break;
      }
      const frame = this.buf.slice(offset + 4, offset + 4 + frameLen);
      offset += 4 + frameLen;
      this.onFrame(frame);
    }

    if (offset > 0) {
      this.buf = this.buf.slice(offset);
    }
  }
}

/* =========================================================================
 * TCP Connect Retry Helper (for QEMU -netdev socket,listen=...)
 * ========================================================================= */

function connectTcpWithRetry(host, port, timeoutMs = 8000) {
  const deadline = Date.now() + timeoutMs;
  return new Promise((resolve, reject) => {
    const attempt = () => {
      const sock = net.createConnection({ host, port });
      sock.setNoDelay(true);
      sock.once('connect', () => {
        sock.removeAllListeners('error');
        resolve(sock);
      });
      sock.once('error', (err) => {
        sock.destroy();
        if (Date.now() >= deadline) {
          reject(new Error(`Timed out connecting to QEMU netdev socket ${host}:${port}: ${err.message}`));
        } else {
          setTimeout(attempt, 20);
        }
      });
    };
    attempt();
  });
}

/* =========================================================================
 * Static HTTP Asset Serving (`pure-os-mesh.html` + dependencies)
 * ========================================================================= */

function serveBridgeHttpAsset(reqPath, statusSupplier) {
  if (reqPath === '/health' || reqPath === '/api/health') {
    const body = JSON.stringify(statusSupplier(), null, 2);
    return new Response(body, {
      status: 200,
      headers: {
        'Content-Type': 'application/json; charset=utf-8',
        'Cache-Control': 'no-store',
      },
    });
  }

  let filePath = null;
  if (reqPath === '/' || reqPath === '/pure-os-mesh.html') {
    filePath = path.join(__dirname, 'pure-os-mesh.html');
  } else if (reqPath === '/pure-os-wasm-peer.mjs') {
    filePath = path.join(__dirname, 'pure-os-wasm-peer.mjs');
  } else if (reqPath === '/noble-spec-dossier/blake3.mjs' || reqPath === '/tools/noble-spec-dossier/blake3.mjs') {
    filePath = path.resolve(__dirname, '..', 'noble-spec-dossier', 'blake3.mjs');
  } else if (reqPath.startsWith('/kernels/os/')) {
    const base = path.basename(reqPath);
    if (ALLOWED_OS_KERNELS.has(base) && reqPath === `/kernels/os/${base}`) {
      filePath = path.join(REPO_ROOT, 'kernels', 'os', base);
    }
  } else {
    // Allow static files directly inside tools/noble-wasm-unikernel/ (strict traversal guard)
    const candidate = path.resolve(__dirname, `.${reqPath}`);
    if (
      (candidate.startsWith(__dirname + path.sep) || candidate === __dirname) &&
      fs.existsSync(candidate) &&
      !fs.statSync(candidate).isDirectory()
    ) {
      filePath = candidate;
    }
  }

  if (!filePath || !fs.existsSync(filePath)) {
    return new Response('Not Found', { status: 404 });
  }

  const ext = path.extname(filePath).toLowerCase();
  const bytes = fs.readFileSync(filePath);
  return new Response(bytes, {
    status: 200,
    headers: {
      'Content-Type': MIME_TYPES[ext] || 'application/octet-stream',
      'Content-Length': String(bytes.byteLength),
      'Cache-Control': 'no-store',
    },
  });
}

/* =========================================================================
 * Main Export: startMeshBridge({ wsPort, kvmSocketPort, udpPort, ... })
 * ========================================================================= */

export async function startMeshBridge({
  host = '127.0.0.1',
  wsPort = 0,
  kvmSocketHost = '127.0.0.1',
  kvmSocketPort = null,
  kvmMode = 'connect',
  udpPort = null,
  udpHost = '127.0.0.1',
  udpPeer = null,
  bridgeMac = '52:54:00:12:34:02',
  kvmMac = '52:54:00:12:34:01',
  bridgeIp = '10.42.0.2',
  kvmIp = '10.42.0.1',
  meshUdpPort = DEFAULT_MESH_UDP_PORT,
  enforceCapAuth = true,
  connectTimeoutMs = 8000,
  onEvent = null,
} = {}) {
  const localMac = parseMac(bridgeMac);
  let learnedKvmMac = parseMac(kvmMac);
  const localIp = parseIpv4(bridgeIp);
  let learnedKvmIp = parseIpv4(kvmIp);

  const wsClients = new Set();
  const udpPeers = new Map(); // "ip:port" -> { address, port }
  if (udpPeer && udpPeer.host && udpPeer.port) {
    udpPeers.set(`${udpPeer.host}:${udpPeer.port}`, {
      address: udpPeer.host,
      port: udpPeer.port,
    });
  }

  const stats = {
    wsConnectionsTotal: 0,
    wsToKvmPackets: 0,
    wsToKvmBytes: 0,
    kvmToWsPackets: 0,
    kvmToWsBytes: 0,
    udpRxPackets: 0,
    udpTxPackets: 0,
    capDeniedPackets: 0,
    badHeaderPackets: 0,
    ethernetFramesRx: 0,
    ethernetFramesTx: 0,
  };

  let kvmSocket = null;
  let kvmServer = null;
  let udpSocket = null;
  let closed = false;

  const emitEvent = (ev) => {
    if (typeof onEvent === 'function') {
      try {
        onEvent(ev);
      } catch {}
    }
  };

  function sendNmshToKvm(nmshBytes) {
    if (!kvmSocket || kvmSocket.destroyed || !kvmSocket.writable) {
      return false;
    }
    const ethFrame = wrapNmshInEthernetFrame(nmshBytes, {
      srcMac: localMac,
      dstMac: learnedKvmMac,
      srcIp: localIp,
      dstIp: learnedKvmIp,
      srcPort: meshUdpPort,
      dstPort: meshUdpPort,
    });
    const framed = encodeQemuNetdevFrame(ethFrame);
    kvmSocket.write(framed);
    stats.ethernetFramesTx++;
    return true;
  }

  function sendNmshToUdpPeers(nmshBytes, excludeKey = null) {
    if (!udpSocket) return 0;
    let sent = 0;
    for (const [key, peer] of udpPeers.entries()) {
      if (excludeKey && key === excludeKey) continue;
      udpSocket.send(nmshBytes, peer.port, peer.address);
      stats.udpTxPackets++;
      sent++;
    }
    return sent;
  }

  function broadcastNmshToWs(nmshBytes, excludeWs = null) {
    let sent = 0;
    for (const ws of wsClients) {
      if (excludeWs && ws === excludeWs) continue;
      try {
        ws.sendBinary(nmshBytes);
        sent++;
      } catch {}
    }
    return sent;
  }

  function attachKvmSocket(sock) {
    if (kvmSocket && kvmSocket !== sock) {
      try {
        kvmSocket.destroy();
      } catch {}
    }
    kvmSocket = sock;
    sock.setNoDelay(true);
    const decoder = new QemuNetdevStreamDecoder((ethFrame) => {
      stats.ethernetFramesRx++;
      const parsed = extractNmshFromEthernetFrame(ethFrame, meshUdpPort);
      if (!parsed) return;
      learnedKvmMac = parsed.srcMac;
      learnedKvmIp = parsed.srcIp;

      const wsDelivered = broadcastNmshToWs(parsed.nmsh);
      const udpDelivered = sendNmshToUdpPeers(parsed.nmsh);
      stats.kvmToWsPackets++;
      stats.kvmToWsBytes += parsed.nmsh.length;

      emitEvent({
        dir: 'KVM_TO_PEERS',
        opcode: parsed.header.opcode,
        seq: parsed.header.seq,
        payloadLen: parsed.header.payloadLen,
        srcIp: formatIpv4(parsed.srcIp),
        srcMac: formatMac(parsed.srcMac),
        wsDelivered,
        udpDelivered,
      });
    });

    sock.on('data', (chunk) => decoder.push(chunk));
    sock.on('error', () => {});
    sock.on('close', () => {
      if (kvmSocket === sock) kvmSocket = null;
    });
  }

  // 1. Connect or listen on QEMU `-netdev socket` TCP L2 transport
  if (kvmSocketPort !== null && kvmSocketPort !== undefined) {
    if (kvmMode === 'listen') {
      kvmServer = net.createServer((sock) => attachKvmSocket(sock));
      await new Promise((resolve, reject) => {
        kvmServer.once('error', reject);
        kvmServer.listen(kvmSocketPort, kvmSocketHost, () => {
          kvmServer.removeAllListeners('error');
          resolve();
        });
      });
    } else {
      const sock = await connectTcpWithRetry(kvmSocketHost, kvmSocketPort, connectTimeoutMs);
      attachKvmSocket(sock);
    }
  }

  // 2. Optional direct UDP 4242 peer relay socket
  let boundUdpPort = null;
  if (udpPort !== null && udpPort !== undefined) {
    udpSocket = dgram.createSocket('udp4');
    await new Promise((resolve, reject) => {
      udpSocket.once('error', reject);
      udpSocket.bind(udpPort, udpHost, () => {
        udpSocket.removeAllListeners('error');
        const addr = udpSocket.address();
        boundUdpPort = typeof addr === 'object' && addr ? addr.port : udpPort;
        resolve();
      });
    });

    udpSocket.on('message', (msg, rinfo) => {
      const nmsh = new Uint8Array(msg.buffer, msg.byteOffset, msg.byteLength);
      const peerKey = `${rinfo.address}:${rinfo.port}`;
      udpPeers.set(peerKey, { address: rinfo.address, port: rinfo.port });
      stats.udpRxPackets++;

      const auth = validateNmshCapabilityAuth(nmsh);
      if (enforceCapAuth && !auth.ok) {
        if (auth.rc === -30 && auth.header) {
          stats.capDeniedPackets++;
          const denyPkt = encodeNmshPacket({
            opcode: auth.header.opcode | NMSH_OPCODES.REPLY_BIT,
            capMask: 0,
            hopCount: Math.min(auth.header.hopCount + 1, NMSH_MAX_HOPS),
            seq: auth.header.seq,
            srcNodeId: learnedKvmMac[5] || 1,
            payload: 'ERR_CAP_DENIED (-30)',
          });
          udpSocket.send(denyPkt, rinfo.port, rinfo.address);
          stats.udpTxPackets++;
        } else {
          stats.badHeaderPackets++;
        }
        return;
      }

      sendNmshToKvm(nmsh);
      broadcastNmshToWs(nmsh);
      emitEvent({
        dir: 'UDP_TO_KVM_WS',
        from: peerKey,
        opcode: auth.header?.opcode ?? null,
        seq: auth.header?.seq ?? null,
        bytes: nmsh.length,
      });
    });
  }

  // 3. Bun HTTP + WebSocket Server (`/` -> `pure-os-mesh.html`, `/ws` or `/` upgrade -> binary NMSH v1)
  const getStatus = () => ({
    schema: 'noble-ws-udp-mesh-bridge/v1',
    status: closed ? 'closed' : 'running',
    wsPort: server.port,
    wsUrl: `ws://${host}:${server.port}/ws`,
    httpUrl: `http://${host}:${server.port}/`,
    kvmConnected: Boolean(kvmSocket && !kvmSocket.destroyed),
    kvmSocketPort: kvmServer ? kvmServer.address()?.port ?? kvmSocketPort : kvmSocketPort,
    kvmLearnedMac: formatMac(learnedKvmMac),
    kvmLearnedIp: formatIpv4(learnedKvmIp),
    bridgeMac: formatMac(localMac),
    bridgeIp: formatIpv4(localIp),
    meshUdpPort,
    udpPort: boundUdpPort,
    wsClientCount: wsClients.size,
    enforceCapAuth,
    stats: { ...stats },
  });

  const server = Bun.serve({
    hostname: host,
    port: wsPort,
    fetch(req, srv) {
      const url = new URL(req.url);
      const upgradeHdr = req.headers.get('upgrade');
      if (upgradeHdr && upgradeHdr.toLowerCase() === 'websocket') {
        if (srv.upgrade(req)) {
          return undefined;
        }
        return new Response('WebSocket upgrade failed', { status: 400 });
      }
      return serveBridgeHttpAsset(decodeURIComponent(url.pathname), getStatus);
    },
    websocket: {
      open(ws) {
        wsClients.add(ws);
        stats.wsConnectionsTotal++;
      },
      message(ws, message) {
        let nmsh;
        if (message instanceof Uint8Array) {
          nmsh = message;
        } else if (message instanceof ArrayBuffer) {
          nmsh = new Uint8Array(message);
        } else if (typeof message === 'string') {
          nmsh = TEXT_ENCODER.encode(message);
        } else {
          return;
        }

        const auth = validateNmshCapabilityAuth(nmsh);
        if (enforceCapAuth && !auth.ok) {
          if (auth.rc === -30 && auth.header) {
            stats.capDeniedPackets++;
            const denyReply = encodeNmshPacket({
              opcode: auth.header.opcode | NMSH_OPCODES.REPLY_BIT,
              capMask: 0,
              hopCount: Math.min(auth.header.hopCount + 1, NMSH_MAX_HOPS),
              seq: auth.header.seq,
              srcNodeId: learnedKvmMac[5] || 1,
              payload: 'ERR_CAP_DENIED (-30)',
            });
            ws.sendBinary(denyReply);
            emitEvent({
              dir: 'WS_CAP_DENIED',
              opcode: auth.header.opcode,
              capMask: auth.header.capMask,
              requiredCap: auth.requiredCap,
              seq: auth.header.seq,
              rc: -30,
            });
          } else {
            stats.badHeaderPackets++;
            emitEvent({
              dir: 'WS_BAD_HEADER',
              rc: auth.rc,
              bytes: nmsh.length,
            });
          }
          return;
        }

        const injected = sendNmshToKvm(nmsh);
        if (injected) {
          stats.wsToKvmPackets++;
          stats.wsToKvmBytes += nmsh.length;
        }
        sendNmshToUdpPeers(nmsh);

        emitEvent({
          dir: 'WS_TO_KVM',
          opcode: auth.header?.opcode ?? null,
          capMask: auth.header?.capMask ?? null,
          seq: auth.header?.seq ?? null,
          payloadLen: auth.header?.payloadLen ?? 0,
          injectedToKvm: injected,
        });
      },
      close(ws) {
        wsClients.delete(ws);
      },
    },
  });

  async function close() {
    if (closed) return;
    closed = true;
    for (const ws of wsClients) {
      try {
        ws.close();
      } catch {}
    }
    wsClients.clear();
    try {
      server.stop(true);
    } catch {}
    if (kvmSocket) {
      try {
        kvmSocket.destroy();
      } catch {}
      kvmSocket = null;
    }
    if (kvmServer) {
      await new Promise((resolve) => {
        try {
          kvmServer.close(() => resolve());
        } catch {
          resolve();
        }
      });
      kvmServer = null;
    }
    if (udpSocket) {
      await new Promise((resolve) => {
        try {
          udpSocket.close(() => resolve());
        } catch {
          resolve();
        }
      });
      udpSocket = null;
    }
  }

  return {
    host,
    wsPort: server.port,
    wsUrl: `ws://${host}:${server.port}/ws`,
    httpUrl: `http://${host}:${server.port}/`,
    udpPort: boundUdpPort,
    kvmSocketPort: kvmServer ? kvmServer.address()?.port ?? kvmSocketPort : kvmSocketPort,
    getStatus,
    getStats: () => ({ ...stats }),
    close,
  };
}

/* =========================================================================
 * CLI Mode
 * ========================================================================= */

function parseCliArgs(argv) {
  const opts = {
    host: '127.0.0.1',
    wsPort: 8089,
    kvmSocketHost: '127.0.0.1',
    kvmSocketPort: null,
    kvmMode: 'connect',
    udpPort: null,
    enforceCapAuth: true,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--host' && argv[i + 1]) opts.host = argv[++i];
    else if (a === '--ws-port' && argv[i + 1]) opts.wsPort = Number.parseInt(argv[++i], 10);
    else if (a === '--kvm-host' && argv[i + 1]) opts.kvmSocketHost = argv[++i];
    else if (a === '--kvm-port' && argv[i + 1]) opts.kvmSocketPort = Number.parseInt(argv[++i], 10);
    else if (a === '--kvm-listen') opts.kvmMode = 'listen';
    else if (a === '--udp-port' && argv[i + 1]) opts.udpPort = Number.parseInt(argv[++i], 10);
    else if (a === '--no-cap-gate') opts.enforceCapAuth = false;
  }
  return opts;
}

if (import.meta.main) {
  const opts = parseCliArgs(process.argv.slice(2));
  const bridge = await startMeshBridge(opts);
  console.log('Pure Noble OS WebSocket <-> KVM L2/UDP 4242 Mesh Bridge listening:');
  console.log(`  Browser UI:  ${bridge.httpUrl}`);
  console.log(`  WebSocket:   ${bridge.wsUrl}`);
  console.log(`  Health API:  ${bridge.httpUrl}health`);
  console.log(`  KVM Socket:  ${bridge.kvmSocketPort ?? 'none'} (mode=${opts.kvmMode})`);
  console.log(`  Direct UDP:  ${bridge.udpPort ?? 'disabled'}`);

  const shutdown = async () => {
    await bridge.close();
    process.exit(0);
  };
  process.on('SIGINT', shutdown);
  process.on('SIGTERM', shutdown);
}
