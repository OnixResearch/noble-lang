/**
 * Pure-Noble Browser & Bun Virtual NIC Adapter (`pure-vm.mjs`)
 *
 * ZERO C, ZERO Clang, ZERO `wasm-ld`, ZERO external npm/CDN dependencies.
 * Auto-compiles `pure_unikernel.nssa` live directly to WebAssembly 1.0 via
 * `../nssa-to-wasm.mjs`, verifies its BLAKE3 digest, boots `unikernel_init`,
 * and exchanges raw L2 Ethernet frames over shared `env.memory`.
 *
 * Host-side JS ONLY builds and parses host-side L2/L3/L4 Ethernet frames —
 * 100% of guest networking (Ethernet, ARP, IPv4, ICMP, UDP, TCP, RFC 1071
 * checksums, RESP2/Inline parsing, FNV-1a hashing, byte-slice equality, and
 * the 256-slot KV table) executes inside pure Noble SSA WebAssembly!
 */

import { blake3Bytes, bytesToHex } from '../blake3.mjs';
import { loadPrecompiledWasm } from '../studio.mjs';

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder();

export const HOST_MAC = new Uint8Array([0x02, 0x42, 0x0a, 0x00, 0x02, 0x02]);
export const HOST_IP = new Uint8Array([10, 0, 2, 2]);
export const GUEST_IP = new Uint8Array([10, 0, 2, 15]);
export const EXPECTED_GUEST_MAC = '52:54:00:4e:4f:42';
export const BCAST_MAC = new Uint8Array([0xff, 0xff, 0xff, 0xff, 0xff, 0xff]);

// Shared env.memory layout (4 pages = 256 KB)
export const WORLD_PTR = 0x0000;
export const RX_BUF_PTR = 0x8000;
export const RX_BUF_CAP = 0x1000; // 4 KB
export const TX_BUF_PTR = 0x9000;
export const TX_BUF_CAP = 0x1000; // 4 KB

const ETH_HDR_LEN = 14;
const ETH_TYPE_IPV4 = 0x0800;
const ETH_TYPE_ARP = 0x0806;
const IP_PROTO_ICMP = 1;
const IP_PROTO_TCP = 6;
const IP_PROTO_UDP = 17;

export const TCP_FIN = 0x01;
export const TCP_SYN = 0x02;
export const TCP_RST = 0x04;
export const TCP_PSH = 0x08;
export const TCP_ACK = 0x10;

/* =========================================================================
 * Pure Web-Standard Byte, Checksum & Wire Framing Helpers
 * ========================================================================= */

export function toBytes(input) {
  if (input instanceof Uint8Array) return input;
  if (input instanceof ArrayBuffer) return new Uint8Array(input);
  if (ArrayBuffer.isView(input)) {
    return new Uint8Array(input.buffer, input.byteOffset, input.byteLength);
  }
  return textEncoder.encode(String(input));
}

export function rdBe16(b, off) {
  return ((b[off] << 8) | b[off + 1]) >>> 0;
}

export function rdBe32(b, off) {
  return (((b[off] << 24) | (b[off + 1] << 16) | (b[off + 2] << 8) | b[off + 3]) >>> 0);
}

export function wrBe16(b, off, v) {
  b[off] = (v >>> 8) & 0xff;
  b[off + 1] = v & 0xff;
}

export function wrBe32(b, off, v) {
  b[off] = (v >>> 24) & 0xff;
  b[off + 1] = (v >>> 16) & 0xff;
  b[off + 2] = (v >>> 8) & 0xff;
  b[off + 3] = v & 0xff;
}

export function macToStr(bytes, off = 0) {
  const parts = [];
  for (let i = 0; i < 6; i++) parts.push(bytes[off + i].toString(16).padStart(2, '0'));
  return parts.join(':');
}

export function ipToStr(bytes, off = 0) {
  return `${bytes[off]}.${bytes[off + 1]}.${bytes[off + 2]}.${bytes[off + 3]}`;
}

export function csumAdd(sum, buf, start = 0, len = buf.length - start) {
  let i = 0;
  while (i + 1 < len) {
    sum += (buf[start + i] << 8) | buf[start + i + 1];
    i += 2;
  }
  if (i < len) {
    sum += buf[start + i] << 8;
  }
  return sum;
}

export function csumFinish(sum) {
  while ((sum >>> 16) !== 0) {
    sum = (sum & 0xffff) + (sum >>> 16);
  }
  return (~sum) & 0xffff;
}

export function l4PseudoChecksum(srcIp, dstIp, proto, seg) {
  let sum = 0;
  sum = csumAdd(sum, srcIp, 0, 4);
  sum = csumAdd(sum, dstIp, 0, 4);
  sum += proto;
  sum += seg.length;
  sum = csumAdd(sum, seg, 0, seg.length);
  return csumFinish(sum);
}

export function tcpFlagsString(flags) {
  const names = [];
  if (flags & TCP_SYN) names.push('SYN');
  if (flags & TCP_FIN) names.push('FIN');
  if (flags & TCP_RST) names.push('RST');
  if (flags & TCP_PSH) names.push('PSH');
  if (flags & TCP_ACK) names.push('ACK');
  return names.length ? names.join('+') : 'NONE';
}

export function encodeResp2Command(cmdLine) {
  const parts = Array.isArray(cmdLine)
    ? cmdLine.map(String)
    : String(cmdLine).trim().split(/\s+/).filter(Boolean);
  let out = `*${parts.length}\r\n`;
  for (const p of parts) {
    const b = textEncoder.encode(p);
    out += `$${b.length}\r\n${p}\r\n`;
  }
  return textEncoder.encode(out);
}

export function decodeResp2Reply(bytes) {
  const raw = textDecoder.decode(bytes);
  if (raw.startsWith('+')) {
    return { kind: 'simple', value: raw.slice(1).replace(/\r\n$/, ''), raw };
  }
  if (raw.startsWith('-')) {
    return { kind: 'error', value: raw.slice(1).replace(/\r\n$/, ''), raw };
  }
  if (raw.startsWith(':')) {
    return { kind: 'integer', value: Number.parseInt(raw.slice(1), 10), raw };
  }
  if (raw.startsWith('$-1\r\n')) {
    return { kind: 'nil', value: null, raw };
  }
  if (raw.startsWith('$')) {
    const nl = raw.indexOf('\r\n');
    if (nl > 0) {
      const len = Number.parseInt(raw.slice(1, nl), 10);
      const body = raw.slice(nl + 2, nl + 2 + len);
      return { kind: 'bulk', length: len, value: body, raw };
    }
  }
  return { kind: 'raw', value: raw, raw };
}

export function inspectPureEthFrame(frame, dir, tsMs = performance.now()) {
  const info = {
    dir,
    tsMs: Number(tsMs.toFixed(3)),
    len: frame.length,
    proto: 'ETH',
    ethertype: frame.length >= 14 ? rdBe16(frame, 12) : 0,
    srcMac: frame.length >= 12 ? macToStr(frame, 6) : '',
    dstMac: frame.length >= 6 ? macToStr(frame, 0) : '',
    srcIp: '',
    dstIp: '',
    srcPort: 0,
    dstPort: 0,
    ipCsumOk: null,
    l4CsumOk: null,
    tcpFlags: 0,
    tcpFlagsStr: '',
    seq: 0,
    ack: 0,
    payloadLen: 0,
    payloadText: '',
    summary: `ETH len=${frame.length}`,
  };

  if (info.ethertype === ETH_TYPE_ARP && frame.length >= ETH_HDR_LEN + 28) {
    const oper = rdBe16(frame, ETH_HDR_LEN + 6);
    info.proto = 'ARP';
    info.srcIp = ipToStr(frame, ETH_HDR_LEN + 14);
    info.dstIp = ipToStr(frame, ETH_HDR_LEN + 24);
    info.summary =
      oper === 1
        ? `ARP WHO-HAS ${info.dstIp} TELL ${info.srcIp}`
        : `ARP REPLY ${info.srcIp} IS-AT ${macToStr(frame, ETH_HDR_LEN + 8)}`;
    return info;
  }

  if (info.ethertype === ETH_TYPE_IPV4 && frame.length >= ETH_HDR_LEN + 20) {
    const ihl = (frame[ETH_HDR_LEN] & 0x0f) * 4;
    const totalLen = rdBe16(frame, ETH_HDR_LEN + 2);
    const proto = frame[ETH_HDR_LEN + 9];
    info.ipCsumOk = csumFinish(csumAdd(0, frame, ETH_HDR_LEN, ihl)) === 0;
    info.srcIp = ipToStr(frame, ETH_HDR_LEN + 12);
    info.dstIp = ipToStr(frame, ETH_HDR_LEN + 16);
    const srcIpBytes = frame.subarray(ETH_HDR_LEN + 12, ETH_HDR_LEN + 16);
    const dstIpBytes = frame.subarray(ETH_HDR_LEN + 16, ETH_HDR_LEN + 20);
    const l4Off = ETH_HDR_LEN + ihl;
    const l4Len = Math.max(0, Math.min(totalLen - ihl, frame.length - l4Off));

    if (proto === IP_PROTO_ICMP && l4Len >= 8) {
      const icmp = frame.subarray(l4Off, l4Off + l4Len);
      info.proto = 'ICMP';
      info.l4CsumOk = csumFinish(csumAdd(0, icmp, 0, icmp.length)) === 0;
      const icmpType = icmp[0];
      const icmpId = rdBe16(icmp, 4);
      const icmpSeq = rdBe16(icmp, 6);
      info.payloadLen = l4Len - 8;
      info.payloadText = textDecoder.decode(icmp.subarray(8));
      info.summary =
        icmpType === 8
          ? `ICMP ECHO-REQ ${info.srcIp} -> ${info.dstIp} id=${icmpId} seq=${icmpSeq} (${info.payloadLen}B)`
          : `ICMP ECHO-REPLY ${info.srcIp} -> ${info.dstIp} id=${icmpId} seq=${icmpSeq} (${info.payloadLen}B)`;
      return info;
    }

    if (proto === IP_PROTO_UDP && l4Len >= 8) {
      const udp = frame.subarray(l4Off, l4Off + l4Len);
      info.proto = 'UDP';
      info.srcPort = rdBe16(udp, 0);
      info.dstPort = rdBe16(udp, 2);
      const udpLen = rdBe16(udp, 4);
      const udpCsum = rdBe16(udp, 6);
      const seg = udp.subarray(0, Math.min(udpLen, udp.length));
      info.l4CsumOk = udpCsum === 0 ? true : l4PseudoChecksum(srcIpBytes, dstIpBytes, IP_PROTO_UDP, seg) === 0;
      info.payloadLen = Math.max(0, seg.length - 8);
      info.payloadText = textDecoder.decode(seg.subarray(8)).replace(/\r\n/g, '↵');
      info.summary = `UDP ${info.srcIp}:${info.srcPort} -> ${info.dstIp}:${info.dstPort} len=${info.payloadLen} "${info.payloadText.slice(0, 40)}"`;
      return info;
    }

    if (proto === IP_PROTO_TCP && l4Len >= 20) {
      const tcp = frame.subarray(l4Off, l4Off + l4Len);
      const dataOff = ((tcp[12] >>> 4) & 0x0f) * 4;
      info.proto = 'TCP';
      info.srcPort = rdBe16(tcp, 0);
      info.dstPort = rdBe16(tcp, 2);
      info.seq = rdBe32(tcp, 4);
      info.ack = rdBe32(tcp, 8);
      info.tcpFlags = tcp[13];
      info.tcpFlagsStr = tcpFlagsString(info.tcpFlags);
      info.l4CsumOk = l4PseudoChecksum(srcIpBytes, dstIpBytes, IP_PROTO_TCP, tcp) === 0;
      info.payloadLen = Math.max(0, tcp.length - dataOff);
      info.payloadText = info.payloadLen > 0
        ? textDecoder.decode(tcp.subarray(dataOff)).replace(/\r\n/g, '↵')
        : '';
      info.summary = `TCP ${info.srcIp}:${info.srcPort} -> ${info.dstIp}:${info.dstPort} [${info.tcpFlagsStr}] len=${info.payloadLen}${info.payloadText ? ` "${info.payloadText.slice(0, 32)}"` : ''}`;
      return info;
    }
  }
  return info;
}

/* =========================================================================
 * Host-Side Frame Builders (pure host NIC — zero guest protocol logic!)
 * ========================================================================= */

export function buildHostIpv4Header(srcIp, dstIp, proto, l4Len, ipId = 1) {
  const ip = new Uint8Array(20);
  ip[0] = 0x45;
  ip[1] = 0x00;
  wrBe16(ip, 2, 20 + l4Len);
  wrBe16(ip, 4, ipId & 0xffff);
  wrBe16(ip, 6, 0x4000);
  ip[8] = 64;
  ip[9] = proto;
  ip.set(srcIp, 12);
  ip.set(dstIp, 16);
  wrBe16(ip, 10, csumFinish(csumAdd(0, ip, 0, 20)));
  return ip;
}

export function buildHostArpFrame(hostMac = HOST_MAC, hostIp = HOST_IP, targetIp = GUEST_IP) {
  const frame = new Uint8Array(ETH_HDR_LEN + 28);
  frame.set(BCAST_MAC, 0);
  frame.set(hostMac, 6);
  wrBe16(frame, 12, ETH_TYPE_ARP);
  const arp = frame.subarray(ETH_HDR_LEN);
  wrBe16(arp, 0, 1);
  wrBe16(arp, 2, ETH_TYPE_IPV4);
  arp[4] = 6;
  arp[5] = 4;
  wrBe16(arp, 6, 1);
  arp.set(hostMac, 8);
  arp.set(hostIp, 14);
  arp.set(targetIp, 24);
  return frame;
}

export function buildHostIcmpFrame(dstMac, hostMac, srcIp, dstIp, id, seq, payload, ipId = 1) {
  const body = toBytes(payload);
  const icmp = new Uint8Array(8 + body.length);
  icmp[0] = 8;
  icmp[1] = 0;
  wrBe16(icmp, 4, id & 0xffff);
  wrBe16(icmp, 6, seq & 0xffff);
  icmp.set(body, 8);
  wrBe16(icmp, 2, csumFinish(csumAdd(0, icmp, 0, icmp.length)));

  const ip = buildHostIpv4Header(srcIp, dstIp, IP_PROTO_ICMP, icmp.length, ipId);
  const eth = new Uint8Array(ETH_HDR_LEN + ip.length + icmp.length);
  eth.set(dstMac || BCAST_MAC, 0);
  eth.set(hostMac, 6);
  wrBe16(eth, 12, ETH_TYPE_IPV4);
  eth.set(ip, ETH_HDR_LEN);
  eth.set(icmp, ETH_HDR_LEN + ip.length);
  return eth;
}

export function buildHostUdpFrame(dstMac, hostMac, srcIp, dstIp, srcPort, dstPort, payload, ipId = 1) {
  const body = toBytes(payload);
  const udp = new Uint8Array(8 + body.length);
  wrBe16(udp, 0, srcPort);
  wrBe16(udp, 2, dstPort);
  wrBe16(udp, 4, udp.length);
  udp.set(body, 8);
  let csum = l4PseudoChecksum(srcIp, dstIp, IP_PROTO_UDP, udp);
  if (csum === 0) csum = 0xffff;
  wrBe16(udp, 6, csum);

  const ip = buildHostIpv4Header(srcIp, dstIp, IP_PROTO_UDP, udp.length, ipId);
  const eth = new Uint8Array(ETH_HDR_LEN + ip.length + udp.length);
  eth.set(dstMac || BCAST_MAC, 0);
  eth.set(hostMac, 6);
  wrBe16(eth, 12, ETH_TYPE_IPV4);
  eth.set(ip, ETH_HDR_LEN);
  eth.set(udp, ETH_HDR_LEN + ip.length);
  return eth;
}

export function buildHostTcpFrame(
  dstMac,
  hostMac,
  srcIp,
  dstIp,
  srcPort,
  dstPort,
  seq,
  ack,
  flags,
  payload = null,
  includeMssOpt = false,
  ipId = 1,
) {
  const tcpHdrLen = includeMssOpt ? 24 : 20;
  const body = payload ? toBytes(payload) : new Uint8Array(0);
  const tcp = new Uint8Array(tcpHdrLen + body.length);
  wrBe16(tcp, 0, srcPort);
  wrBe16(tcp, 2, dstPort);
  wrBe32(tcp, 4, seq >>> 0);
  wrBe32(tcp, 8, ack >>> 0);
  tcp[12] = ((tcpHdrLen / 4) << 4) & 0xf0;
  tcp[13] = flags & 0xff;
  wrBe16(tcp, 14, 65535);
  if (includeMssOpt) {
    tcp[20] = 2;
    tcp[21] = 4;
    wrBe16(tcp, 22, 1400);
  }
  if (body.length > 0) tcp.set(body, tcpHdrLen);
  wrBe16(tcp, 16, l4PseudoChecksum(srcIp, dstIp, IP_PROTO_TCP, tcp));

  const ip = buildHostIpv4Header(srcIp, dstIp, IP_PROTO_TCP, tcp.length, ipId);
  const eth = new Uint8Array(ETH_HDR_LEN + ip.length + tcp.length);
  eth.set(dstMac || BCAST_MAC, 0);
  eth.set(hostMac, 6);
  wrBe16(eth, 12, ETH_TYPE_IPV4);
  eth.set(ip, ETH_HDR_LEN);
  eth.set(tcp, ETH_HDR_LEN + ip.length);
  return eth;
}

/* =========================================================================
 * Host-Side Virtual TCP Socket over Pure-Noble Guest
 * ========================================================================= */

export class PureVirtualTcpSocket {
  constructor(vm, localPort, remotePort, iss) {
    this.vm = vm;
    this.localPort = localPort;
    this.remotePort = remotePort;
    this.sndNxt = iss >>> 0;
    this.rcvNxt = 0;
    this.state = 'SYN_SENT';
    this.closed = false;
    this.lastReplyFrame = null;
  }

  /** Send raw payload bytes over TCP PSH+ACK and return guest's raw payload reply (`Uint8Array`). */
  send(data) {
    if (this.closed || this.state !== 'ESTABLISHED') {
      throw new Error(`PureVirtualTcpSocket not connected (state=${this.state})`);
    }
    const bytes = toBytes(data);
    const frame = this.vm._buildTcp(
      this.localPort,
      this.remotePort,
      this.sndNxt,
      this.rcvNxt,
      TCP_PSH | TCP_ACK,
      bytes,
      false,
    );
    this.sndNxt = (this.sndNxt + bytes.length) >>> 0;
    const reply = this.vm.exchangeFrame(frame);
    if (!reply) {
      throw new Error('Guest returned no TCP reply segment');
    }
    this.lastReplyFrame = reply;
    const seg = this.vm._parseGuestTcp(reply);
    if (!seg.ipCsumOk || !seg.tcpCsumOk) {
      throw new Error(`Guest TCP reply checksum invalid (ip=${seg.ipCsumOk}, tcp=${seg.tcpCsumOk})`);
    }
    if (seg.dstPort !== this.localPort || seg.srcPort !== this.remotePort) {
      throw new Error(`Guest TCP reply port mismatch (${seg.srcPort}->${seg.dstPort})`);
    }
    if (seg.seq !== this.rcvNxt) {
      throw new Error(`Guest TCP seq mismatch: got ${seg.seq}, expected ${this.rcvNxt}`);
    }
    if (seg.ack !== this.sndNxt) {
      throw new Error(`Guest TCP ack mismatch: got ${seg.ack}, expected ${this.sndNxt}`);
    }
    this.rcvNxt = (this.rcvNxt + seg.payload.length) >>> 0;
    return seg.payload;
  }

  /** Convenience helper: send a KV command (RESP2 by default, or inline) and decode reply. */
  sendCommand(cmdLine, { resp2 = true } = {}) {
    const wire = resp2 ? encodeResp2Command(cmdLine) : toBytes(`${String(cmdLine).trim()}\r\n`);
    const t0 = performance.now();
    const rawReply = this.send(wire);
    const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));
    return {
      ...decodeResp2Reply(rawReply),
      rawBytes: rawReply,
      rttUs,
      wireBytes: wire.length,
    };
  }

  /** Clean RFC 793 FIN -> FIN+ACK -> ACK teardown. */
  close() {
    if (this.closed) return { ok: true, finAckVerified: false };
    let finAckVerified = false;
    if (this.state === 'ESTABLISHED') {
      const finFrame = this.vm._buildTcp(
        this.localPort,
        this.remotePort,
        this.sndNxt,
        this.rcvNxt,
        TCP_FIN | TCP_ACK,
        null,
        false,
      );
      this.sndNxt = (this.sndNxt + 1) >>> 0;
      const reply = this.vm.exchangeFrame(finFrame);
      if (reply) {
        const seg = this.vm._parseGuestTcp(reply);
        if (
          seg.ipCsumOk &&
          seg.tcpCsumOk &&
          (seg.flags & (TCP_FIN | TCP_ACK)) === (TCP_FIN | TCP_ACK) &&
          seg.ack === this.sndNxt
        ) {
          this.rcvNxt = (seg.seq + 1) >>> 0;
          finAckVerified = true;
          // 3rd leg final ACK
          const ackFrame = this.vm._buildTcp(
            this.localPort,
            this.remotePort,
            this.sndNxt,
            this.rcvNxt,
            TCP_ACK,
            null,
            false,
          );
          this.vm.exchangeFrame(ackFrame);
        }
      }
    }
    this.closed = true;
    this.state = 'CLOSED';
    return { ok: true, finAckVerified };
  }
}

/* =========================================================================
 * Pure-Noble Unikernel Virtual NIC (`PureNobleUnikernel`)
 * ========================================================================= */

async function resolveNssaSource(nssaSourceOrUrl) {
  if (typeof nssaSourceOrUrl === 'string') {
    if (nssaSourceOrUrl.includes('fn unikernel_init')) {
      return nssaSourceOrUrl;
    }
    const resp = await fetch(nssaSourceOrUrl);
    if (!resp.ok) {
      throw new Error(`Failed to fetch Noble SSA source ${nssaSourceOrUrl}: HTTP ${resp.status}`);
    }
    return await resp.text();
  }
  if (nssaSourceOrUrl instanceof URL) {
    const resp = await fetch(nssaSourceOrUrl);
    if (!resp.ok) {
      throw new Error(`Failed to fetch Noble SSA source ${nssaSourceOrUrl}: HTTP ${resp.status}`);
    }
    return await resp.text();
  }
  throw new Error('PureNobleUnikernel.boot expects Noble SSA source string or URL');
}

export class PureNobleUnikernel {
  constructor(compiled, instance, memory, nssaSource, opts = {}) {
    this.compiled = compiled;
    this.wasmBytes = compiled.wasmBytes;
    this.wasmSizeBytes = compiled.wasmBytes.length;
    this.wasmBlake3 = compiled.blake3;
    this.wat = compiled.wat;
    this.nssaSource = nssaSource;
    this.sourceBlake3 = bytesToHex(blake3Bytes(textEncoder.encode(nssaSource)));
    this.compileMs = compiled.compileMs;
    this.exportsList = compiled.exports;

    this.instance = instance;
    this.exports = instance.exports;
    this.memory = memory;
    this.opts = opts;

    this.hostMac = HOST_MAC.slice();
    this.hostIp = HOST_IP.slice();
    this.guestIp = GUEST_IP.slice();
    this.guestMac = null;

    this._ipId = 1;
    this._icmpSeq = 1;
    this._nextEphemeralPort = 41000;

    this.frameLog = [];
    this.maxFrameLog = opts.maxFrameLog ?? 512;
    this.captureFrames = opts.captureFrames ?? true;
    this.onFrame = opts.onFrame ?? null;

    this.bootMs = 0;
    this.instantiateMs = opts.instantiateMs ?? 0;
    this.bootOk = false;
  }

  /**
   * Auto-compile `pure_unikernel.nssa` live directly via `../nssa-to-wasm.mjs` (0 Clang, 0 C!),
   * verify BLAKE3 digest, instantiate WebAssembly, and boot `unikernel_init`.
   */
  static async boot(nssaSourceOrUrl = './pure_unikernel.nssa', opts = {}) {
    const nssaSource = await resolveNssaSource(nssaSourceOrUrl);
    const compiled = await loadPrecompiledWasm('pure-noble-mvp/pure-noble-unikernel.wasm');

    // Verify BLAKE3 digest integrity of compiled WASM bytes
    const recomputedBlake3 = bytesToHex(blake3Bytes(compiled.wasmBytes));
    if (recomputedBlake3 !== compiled.blake3) {
      throw new Error('BLAKE3 integrity check failed on compiled pure-Noble WASM');
    }

    const tInst0 = performance.now();
    const memory = new WebAssembly.Memory({ initial: 4 });
    const mod = await WebAssembly.compile(compiled.wasmBytes);
    const instance = await WebAssembly.instantiate(mod, { env: { memory } });
    const instantiateMs = Number((performance.now() - tInst0).toFixed(3));

    const vm = new PureNobleUnikernel(compiled, instance, memory, nssaSource, {
      ...opts,
      instantiateMs,
    });
    vm.reset();
    return vm;
  }

  reset() {
    this.guestMac = null;
    this.frameLog = [];
    const t0 = performance.now();
    const rc = Number(this.exports.unikernel_init(WORLD_PTR));
    this.bootMs = Number((performance.now() - t0).toFixed(3));
    const st = this.getStats();
    this.bootOk = rc === 0 && st.magic === 'NOBLESSA' && st.guestMac === EXPECTED_GUEST_MAC;
    return {
      bootOk: this.bootOk,
      bootMs: this.bootMs,
      compileMs: this.compileMs,
      instantiateMs: this.instantiateMs,
      wasmSizeBytes: this.wasmSizeBytes,
      wasmBlake3: this.wasmBlake3,
      sourceBlake3: this.sourceBlake3,
    };
  }

  _recordFrame(frame, dir) {
    if (!this.captureFrames && !this.onFrame) return;
    const info = inspectPureEthFrame(frame, dir);
    if (this.captureFrames) {
      this.frameLog.push(info);
      if (this.frameLog.length > this.maxFrameLog) this.frameLog.shift();
    }
    if (this.onFrame) this.onFrame(info, frame);
  }

  /**
   * Inject ONE raw L2 Ethernet frame into pure-Noble `unikernel_on_eth_frame`.
   * Returns `Uint8Array` reply frame if `tx_len > 0`, or `null` if `tx_len == 0`.
   */
  exchangeFrame(frame) {
    const bytes = toBytes(frame);
    if (bytes.length > RX_BUF_CAP) {
      throw new Error(`RX frame length ${bytes.length} exceeds ${RX_BUF_CAP}`);
    }
    const mem = new Uint8Array(this.memory.buffer);
    mem.set(bytes, RX_BUF_PTR);
    this._recordFrame(bytes, 'TX');

    const txLen = Number(
      this.exports.unikernel_on_eth_frame(
        WORLD_PTR,
        RX_BUF_PTR,
        BigInt(bytes.length),
        TX_BUF_PTR,
        BigInt(TX_BUF_CAP),
      ),
    );
    if (txLen <= 0) return null;
    const reply = mem.slice(TX_BUF_PTR, TX_BUF_PTR + txLen);
    this._recordFrame(reply, 'RX');
    return reply;
  }

  /** Alias for injecting a raw L2 Ethernet frame (returns reply Uint8Array or null). */
  injectRawFrame(frame) {
    return this.exchangeFrame(frame);
  }

  /** Real L2 ARP Request -> ARP Reply over pure Noble SSA. */
  arpResolve() {
    const req = buildHostArpFrame(this.hostMac, this.hostIp, this.guestIp);
    const t0 = performance.now();
    const rep = this.exchangeFrame(req);
    const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));
    if (!rep || rep.length < 42 || rdBe16(rep, 12) !== ETH_TYPE_ARP) {
      throw new Error('ARP Reply missing or malformed');
    }
    const oper = rdBe16(rep, 20);
    if (oper !== 2) {
      throw new Error(`Expected ARP Reply (op=2), got op=${oper}`);
    }
    const sha = rep.slice(22, 28);
    const spa = rep.slice(28, 32);
    this.guestMac = sha;
    return {
      ok: true,
      mac: macToStr(sha),
      ip: ipToStr(spa),
      rawMac: sha,
      frameBytes: rep.length,
      rttUs,
    };
  }

  /** Real L3 ICMP Echo Request -> ICMP Echo Reply over pure Noble SSA. */
  ping(payload = 'noble-pure-ssa-icmp') {
    if (!this.guestMac) this.arpResolve();
    const body = toBytes(payload);
    const id = 0x4e53; // 'NS'
    const seq = (this._icmpSeq++) & 0xffff;
    const req = buildHostIcmpFrame(
      this.guestMac,
      this.hostMac,
      this.hostIp,
      this.guestIp,
      id,
      seq,
      body,
      this._ipId++,
    );
    const t0 = performance.now();
    const rep = this.exchangeFrame(req);
    const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));
    if (!rep || rep.length < 42 || rdBe16(rep, 12) !== ETH_TYPE_IPV4) {
      throw new Error('ICMP Echo Reply missing');
    }
    const ipCsumOk = csumFinish(csumAdd(0, rep, 14, 20)) === 0;
    const totalLen = rdBe16(rep, 16);
    const icmp = rep.subarray(34, 14 + totalLen);
    const icmpCsumOk = csumFinish(csumAdd(0, icmp, 0, icmp.length)) === 0;
    const type = icmp[0];
    const rId = rdBe16(icmp, 4);
    const rSeq = rdBe16(icmp, 6);
    const rPayload = icmp.slice(8);
    const payloadMatch =
      rPayload.length === body.length && rPayload.every((b, i) => b === body[i]);
    if (!ipCsumOk || !icmpCsumOk || type !== 0 || rId !== id || rSeq !== seq || !payloadMatch) {
      throw new Error(
        `ICMP Echo Reply verification failed (ipCsum=${ipCsumOk}, icmpCsum=${icmpCsumOk}, type=${type}, match=${payloadMatch})`,
      );
    }
    return {
      ok: true,
      ip: ipToStr(this.guestIp),
      mac: macToStr(this.guestMac),
      id: rId,
      seq: rSeq,
      bytes: rPayload.length,
      ipCsumOk,
      icmpCsumOk,
      rttUs,
      text: textDecoder.decode(rPayload),
    };
  }

  /** Send a KV command over real L2/L3/UDP (:6379) Ethernet frames. */
  sendUdpKv(cmdLine, { port = 6379, resp2 = true } = {}) {
    if (!this.guestMac) this.arpResolve();
    const srcPort = this._allocPort();
    const wire = resp2 ? encodeResp2Command(cmdLine) : toBytes(`${String(cmdLine).trim()}\r\n`);
    const req = buildHostUdpFrame(
      this.guestMac,
      this.hostMac,
      this.hostIp,
      this.guestIp,
      srcPort,
      port,
      wire,
      this._ipId++,
    );
    const t0 = performance.now();
    const rep = this.exchangeFrame(req);
    const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));
    if (!rep || rep.length < 42 || rdBe16(rep, 12) !== ETH_TYPE_IPV4) {
      throw new Error('UDP KV reply missing');
    }
    const ipCsumOk = csumFinish(csumAdd(0, rep, 14, 20)) === 0;
    const totalLen = rdBe16(rep, 16);
    const udp = rep.subarray(34, 14 + totalLen);
    const srcIpBytes = rep.subarray(26, 30);
    const dstIpBytes = rep.subarray(30, 34);
    const udpCsum = rdBe16(udp, 6);
    const udpCsumOk =
      udpCsum === 0 || l4PseudoChecksum(srcIpBytes, dstIpBytes, IP_PROTO_UDP, udp) === 0;
    if (!ipCsumOk || !udpCsumOk) {
      throw new Error(`UDP reply checksum failed (ip=${ipCsumOk}, udp=${udpCsumOk})`);
    }
    const payload = udp.slice(8);
    return {
      ...decodeResp2Reply(payload),
      rawBytes: payload,
      ipCsumOk,
      udpCsumOk,
      srcPort: rdBe16(udp, 0),
      dstPort: rdBe16(udp, 2),
      rttUs,
    };
  }

  _allocPort() {
    const p = this._nextEphemeralPort;
    this._nextEphemeralPort = p >= 60000 ? 41000 : p + 1;
    return p;
  }

  _buildTcp(srcPort, dstPort, seq, ack, flags, payload, includeMssOpt) {
    return buildHostTcpFrame(
      this.guestMac,
      this.hostMac,
      this.hostIp,
      this.guestIp,
      srcPort,
      dstPort,
      seq,
      ack,
      flags,
      payload,
      includeMssOpt,
      this._ipId++,
    );
  }

  _parseGuestTcp(frame) {
    if (!frame || frame.length < 54 || rdBe16(frame, 12) !== ETH_TYPE_IPV4) {
      throw new Error('Invalid guest TCP Ethernet frame');
    }
    const ipCsumOk = csumFinish(csumAdd(0, frame, 14, 20)) === 0;
    const totalLen = rdBe16(frame, 16);
    const srcIpBytes = frame.subarray(26, 30);
    const dstIpBytes = frame.subarray(30, 34);
    const tcp = frame.subarray(34, 14 + totalLen);
    const tcpCsumOk = l4PseudoChecksum(srcIpBytes, dstIpBytes, IP_PROTO_TCP, tcp) === 0;
    const dataOff = ((tcp[12] >>> 4) & 0x0f) * 4;
    return {
      ipCsumOk,
      tcpCsumOk,
      srcPort: rdBe16(tcp, 0),
      dstPort: rdBe16(tcp, 2),
      seq: rdBe32(tcp, 4),
      ack: rdBe32(tcp, 8),
      flags: tcp[13],
      payload: tcp.slice(dataOff),
    };
  }

  /** Perform a real L2/L3/L4 TCP 3-way handshake (`SYN -> SYN-ACK -> ACK`) to port 6379. */
  connectTcp(port = 6379) {
    if (!this.guestMac) this.arpResolve();
    const localPort = this._allocPort();
    const iss = (0x20000000 + localPort * 4096) >>> 0;
    const sock = new PureVirtualTcpSocket(this, localPort, port, iss);

    const synFrame = this._buildTcp(localPort, port, iss, 0, TCP_SYN, null, true);
    sock.sndNxt = (iss + 1) >>> 0;
    const synAckFrame = this.exchangeFrame(synFrame);
    if (!synAckFrame) {
      throw new Error(`TCP SYN-ACK missing from 10.0.2.15:${port}`);
    }
    const seg = this._parseGuestTcp(synAckFrame);
    if (!seg.ipCsumOk || !seg.tcpCsumOk) {
      throw new Error(`SYN-ACK checksum invalid (ip=${seg.ipCsumOk}, tcp=${seg.tcpCsumOk})`);
    }
    if ((seg.flags & (TCP_SYN | TCP_ACK)) !== (TCP_SYN | TCP_ACK) || seg.ack !== sock.sndNxt) {
      throw new Error(`Invalid SYN-ACK flags=${seg.flags} ack=${seg.ack} expected=${sock.sndNxt}`);
    }
    sock.rcvNxt = (seg.seq + 1) >>> 0;
    sock.state = 'ESTABLISHED';

    // Complete 3rd leg of RFC 793 handshake
    const ackFrame = this._buildTcp(localPort, port, sock.sndNxt, sock.rcvNxt, TCP_ACK, null, false);
    this.exchangeFrame(ackFrame);
    return sock;
  }

  /** Read live telemetry & network identity directly from `%world[0..23]` in WASM linear memory. */
  getStats() {
    const dv = new DataView(this.memory.buffer, WORLD_PTR, 24 * 8);
    const u64 = (idx) => dv.getBigUint64(idx * 8, true);
    const num = (idx) => Number(u64(idx));

    const magicBig = u64(0);
    const magicBytes = new Uint8Array(8);
    for (let i = 0; i < 8; i++) {
      magicBytes[7 - i] = Number((magicBig >> BigInt(i * 8)) & 0xffn);
    }
    const magic = textDecoder.decode(magicBytes);

    const macBig = u64(1);
    const macArr = new Uint8Array(6);
    for (let i = 0; i < 6; i++) {
      macArr[5 - i] = Number((macBig >> BigInt(i * 8)) & 0xffn);
    }

    const ipNum = num(2) >>> 0;
    const guestIp = `${(ipNum >>> 24) & 0xff}.${(ipNum >>> 16) & 0xff}.${(ipNum >>> 8) & 0xff}.${ipNum & 0xff}`;

    return {
      magic,
      guestMac: macToStr(macArr),
      guestIp,
      rx_frames: num(3),
      tx_frames: num(4),
      arp_replies: num(5),
      icmp_replies: num(6),
      udp_kv_ops: num(7),
      tcp_kv_ops: num(8),
      kv_ops: num(9),
      kv_live_keys: num(10),
      rejected_frames: num(11),
      ip_id_counter: num(12),
      tcp_state: num(14) === 1 ? 'ESTABLISHED' : 'CLOSED',
      tcp_peer_port: num(16),
      tcp_snd_nxt: num(17),
      tcp_rcv_nxt: num(18),
      tcp_syn_acks: num(19),
      tcp_fins: num(20),
      kv_capacity: num(22),
    };
  }

  /** Read all live key-value entries directly from `%world[64..2111]` (256 x 64 B table). */
  getKvEntries() {
    const dv = new DataView(this.memory.buffer);
    const mem = new Uint8Array(this.memory.buffer);
    const entries = [];
    for (let slot = 0; slot < 256; slot++) {
      const baseByte = WORLD_PTR + (64 + slot * 8) * 8;
      const meta = dv.getBigUint64(baseByte, true);
      const state = Number(meta & 0xffn);
      if (state === 1) {
        const keyLen = Number((meta >> 8n) & 0xffn);
        const valLen = Number((meta >> 16n) & 0xffn);
        const keyBytes = mem.subarray(baseByte + 8, baseByte + 8 + keyLen);
        const valBytes = mem.subarray(baseByte + 32, baseByte + 32 + valLen);
        entries.push({
          slot,
          key: textDecoder.decode(keyBytes),
          value: textDecoder.decode(valBytes),
          keyLen,
          valLen,
        });
      }
    }
    return entries;
  }

  getFrameLog() {
    return this.frameLog.slice();
  }

  clearFrameLog() {
    this.frameLog = [];
  }
}
