/**
 * Noble Reusable Browser & Bun WASM Unikernel Runtime SDK (`noble-vm.mjs`)
 *
 * Completely protocol-agnostic (`pithings/unkernel`-style) WebAssembly unikernel
 * host runtime with ZERO external or Node-only dependencies — works identically
 * in any modern browser and in Bun!
 *
 * Provides:
 *   - `NobleUnikernel.boot(wasmBytesOrUrl, opts)` -> sub-5ms freestanding boot
 *   - `vm.arpResolve()` -> real L2 ARP Request/Reply over virtual Ethernet
 *   - `vm.ping()` -> real IPv4 ICMP Echo Request/Reply over virtual Ethernet
 *   - `vm.connect(port)` -> generic RFC 793 TCP socket (`send`, `recv`, `close`)
 *   - `vm.fetch(path, opts)` -> real HTTP/1.1 client over `vm.connect(port)`
 *   - `vm.getStats()` / `vm.reset()` / live L2/L3/L4 packet trace & COM1 serial log
 */

import { blake3Bytes, bytesToHex } from './nssa-to-wasm.mjs';

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder();

const HOST_MAC = new Uint8Array([0x02, 0x42, 0x0a, 0x00, 0x02, 0x02]);
const HOST_IP = new Uint8Array([10, 0, 2, 2]);
const DEFAULT_GUEST_IP = new Uint8Array([10, 0, 2, 15]);
const BCAST_MAC = new Uint8Array([0xff, 0xff, 0xff, 0xff, 0xff, 0xff]);

const ETH_HDR_LEN = 14;
const ETH_TYPE_IPV4 = 0x0800;
const ETH_TYPE_ARP = 0x0806;
const IP_PROTO_ICMP = 1;
const IP_PROTO_TCP = 6;

const TCP_FIN = 0x01;
const TCP_SYN = 0x02;
const TCP_RST = 0x04;
const TCP_PSH = 0x08;
const TCP_ACK = 0x10;

const CLIENT_TCP_MSS = 1400;

/* =========================================================================
 * Byte, Checksum & Frame Inspection Helpers (Pure Web Standard APIs)
 * ========================================================================= */

export function toBytes(input) {
  if (input instanceof Uint8Array) return input;
  if (input instanceof ArrayBuffer) return new Uint8Array(input);
  if (ArrayBuffer.isView(input)) {
    return new Uint8Array(input.buffer, input.byteOffset, input.byteLength);
  }
  return textEncoder.encode(String(input));
}

export function concatBytes(chunks) {
  let total = 0;
  for (const c of chunks) total += c.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    out.set(c, off);
    off += c.length;
  }
  return out;
}

function rdBe16(b, off) {
  return ((b[off] << 8) | b[off + 1]) >>> 0;
}

function rdBe32(b, off) {
  return (((b[off] << 24) | (b[off + 1] << 16) | (b[off + 2] << 8) | b[off + 3]) >>> 0);
}

function wrBe16(b, off, v) {
  b[off] = (v >>> 8) & 0xff;
  b[off + 1] = v & 0xff;
}

function wrBe32(b, off, v) {
  b[off] = (v >>> 24) & 0xff;
  b[off + 1] = (v >>> 16) & 0xff;
  b[off + 2] = (v >>> 8) & 0xff;
  b[off + 3] = v & 0xff;
}

function macToStr(bytes, off = 0) {
  const parts = [];
  for (let i = 0; i < 6; i++) {
    parts.push(bytes[off + i].toString(16).padStart(2, '0'));
  }
  return parts.join(':');
}

function ipToStr(bytes, off = 0) {
  return `${bytes[off]}.${bytes[off + 1]}.${bytes[off + 2]}.${bytes[off + 3]}`;
}

function csumAdd(sum, buf, start = 0, len = buf.length - start) {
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

function csumFinish(sum) {
  while ((sum >>> 16) !== 0) {
    sum = (sum & 0xffff) + (sum >>> 16);
  }
  return (~sum) & 0xffff;
}

function tcpIpv4Checksum(srcIp, dstIp, tcpSeg) {
  let sum = 0;
  sum = csumAdd(sum, srcIp, 0, 4);
  sum = csumAdd(sum, dstIp, 0, 4);
  sum += IP_PROTO_TCP;
  sum += tcpSeg.length;
  sum = csumAdd(sum, tcpSeg, 0, tcpSeg.length);
  return csumFinish(sum);
}

function tcpFlagsString(flags) {
  const names = [];
  if (flags & TCP_SYN) names.push('SYN');
  if (flags & TCP_FIN) names.push('FIN');
  if (flags & TCP_RST) names.push('RST');
  if (flags & TCP_PSH) names.push('PSH');
  if (flags & TCP_ACK) names.push('ACK');
  return names.length ? names.join('+') : 'NONE';
}

export function inspectEthFrame(frame, dir, tsMs = performance.now()) {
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
    tcpFlags: 0,
    tcpFlagsStr: '',
    seq: 0,
    ack: 0,
    payloadLen: 0,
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
    info.srcIp = ipToStr(frame, ETH_HDR_LEN + 12);
    info.dstIp = ipToStr(frame, ETH_HDR_LEN + 16);
    const l4Off = ETH_HDR_LEN + ihl;
    const l4Len = Math.max(0, totalLen - ihl);

    if (proto === IP_PROTO_ICMP && l4Len >= 8 && l4Off + 8 <= frame.length) {
      const icmpType = frame[l4Off];
      const icmpId = rdBe16(frame, l4Off + 4);
      const icmpSeq = rdBe16(frame, l4Off + 6);
      info.proto = 'ICMP';
      info.payloadLen = l4Len - 8;
      info.summary =
        icmpType === 8
          ? `ICMP ECHO-REQ ${info.srcIp} -> ${info.dstIp} id=${icmpId} seq=${icmpSeq} (${info.payloadLen}B)`
          : `ICMP ECHO-REPLY ${info.srcIp} -> ${info.dstIp} id=${icmpId} seq=${icmpSeq} (${info.payloadLen}B)`;
      return info;
    }

    if (proto === IP_PROTO_TCP && l4Len >= 20 && l4Off + 20 <= frame.length) {
      const dataOff = ((frame[l4Off + 12] >>> 4) & 0x0f) * 4;
      info.proto = 'TCP';
      info.srcPort = rdBe16(frame, l4Off);
      info.dstPort = rdBe16(frame, l4Off + 2);
      info.seq = rdBe32(frame, l4Off + 4);
      info.ack = rdBe32(frame, l4Off + 8);
      info.tcpFlags = frame[l4Off + 13];
      info.tcpFlagsStr = tcpFlagsString(info.tcpFlags);
      info.payloadLen = Math.max(0, l4Len - dataOff);
      info.summary = `TCP ${info.srcIp}:${info.srcPort} -> ${info.dstIp}:${info.dstPort} [${info.tcpFlagsStr}] len=${info.payloadLen}`;
      return info;
    }
  }
  return info;
}

/* =========================================================================
 * Generic Virtual RFC 793 TCP Socket (`vm.connect(port)`)
 * ========================================================================= */

export class VirtualTcpSocket {
  constructor(vm, localPort, remotePort, initialSeq) {
    this.vm = vm;
    this.localPort = localPort;
    this.remotePort = remotePort;
    this.sndNxt = initialSeq >>> 0;
    this.rcvNxt = 0;
    this.state = 'SYN_SENT';
    this.closed = false;
    this.remoteFin = false;
    this.error = null;

    this._rxQueue = [];
    this._recvWaiters = [];
    this._connectWaiter = null;
    this._closeWaiters = [];
    this._dataListeners = [];
    this._closeListeners = [];
  }

  onData(fn) {
    this._dataListeners.push(fn);
    return () => {
      const idx = this._dataListeners.indexOf(fn);
      if (idx >= 0) this._dataListeners.splice(idx, 1);
    };
  }

  onClose(fn) {
    this._closeListeners.push(fn);
    if (this.closed) fn();
  }

  /** Send raw binary or UTF-8 string bytes over real virtual Ethernet/TCP segments. */
  send(data) {
    if (this.closed || this.state !== 'ESTABLISHED') {
      throw new Error(`VirtualTcpSocket(${this.localPort}->${this.remotePort}) not connected (state=${this.state})`);
    }
    const bytes = toBytes(data);
    if (bytes.length === 0) return;

    let off = 0;
    while (off < bytes.length) {
      const chunkLen = Math.min(CLIENT_TCP_MSS, bytes.length - off);
      const isLast = off + chunkLen === bytes.length;
      const slice = bytes.subarray(off, off + chunkLen);
      const flags = isLast ? TCP_PSH | TCP_ACK : TCP_ACK;
      const frame = this.vm._buildTcpFrame(
        this.localPort,
        this.remotePort,
        this.sndNxt,
        this.rcvNxt,
        flags,
        false,
        slice,
      );
      this.sndNxt = (this.sndNxt + chunkLen) >>> 0;
      off += chunkLen;
      this.vm._injectFrame(frame);
    }
  }

  /** Receive next available payload chunk (`Uint8Array`), or `null` on clean EOF. */
  recv(timeoutMs = 5000) {
    if (this._rxQueue.length > 0) {
      return Promise.resolve(this._rxQueue.shift());
    }
    if (this.closed) {
      if (this.error) return Promise.reject(this.error);
      return Promise.resolve(null);
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        const idx = this._recvWaiters.indexOf(entry);
        if (idx >= 0) this._recvWaiters.splice(idx, 1);
        reject(new Error(`VirtualTcpSocket.recv() timed out after ${timeoutMs}ms`));
      }, timeoutMs);
      const entry = {
        resolve: (v) => {
          clearTimeout(timer);
          resolve(v);
        },
        reject: (e) => {
          clearTimeout(timer);
          reject(e);
        },
      };
      this._recvWaiters.push(entry);
    });
  }

  /** Drain all currently buffered RX chunks synchronously as one Uint8Array. */
  drainBuffered() {
    if (this._rxQueue.length === 0) return new Uint8Array(0);
    return concatBytes(this._rxQueue.splice(0));
  }

  waitClose(timeoutMs = 3000) {
    if (this.closed) return Promise.resolve();
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        reject(new Error(`VirtualTcpSocket.waitClose() timed out after ${timeoutMs}ms`));
      }, timeoutMs);
      this._closeWaiters.push(() => {
        clearTimeout(timer);
        resolve();
      });
    });
  }

  /** Clean RFC 793 FIN teardown. */
  async close() {
    if (this.closed) return;
    if (this.state === 'ESTABLISHED') {
      this.state = 'FIN_WAIT';
      const finFrame = this.vm._buildTcpFrame(
        this.localPort,
        this.remotePort,
        this.sndNxt,
        this.rcvNxt,
        TCP_FIN | TCP_ACK,
        false,
        null,
      );
      this.sndNxt = (this.sndNxt + 1) >>> 0;
      this.vm._injectFrame(finFrame);
    }
    this._markClosed(null);
  }

  _markClosed(err) {
    if (this.closed) return;
    this.closed = true;
    this.state = 'CLOSED';
    if (err) this.error = err;
    this.vm._sockets.delete(this.localPort);

    if (this._connectWaiter) {
      const w = this._connectWaiter;
      this._connectWaiter = null;
      w.reject(err || new Error('TCP connection closed during handshake'));
    }
    for (const w of this._recvWaiters.splice(0)) {
      if (err) w.reject(err);
      else w.resolve(null);
    }
    for (const fn of this._closeWaiters.splice(0)) fn();
    for (const fn of this._closeListeners.slice()) fn();
  }

  _onGuestTcpSegment(seq, ack, flags, payload) {
    if ((flags & TCP_RST) !== 0) {
      this._markClosed(new Error(`TCP RST from guest on port ${this.remotePort}`));
      return;
    }

    if (this.state === 'SYN_SENT') {
      if ((flags & (TCP_SYN | TCP_ACK)) === (TCP_SYN | TCP_ACK) && ack === this.sndNxt) {
        this.rcvNxt = (seq + 1) >>> 0;
        this.state = 'ESTABLISHED';
        // Send 3rd-way ACK to complete RFC 793 handshake
        const ackFrame = this.vm._buildTcpFrame(
          this.localPort,
          this.remotePort,
          this.sndNxt,
          this.rcvNxt,
          TCP_ACK,
          false,
          null,
        );
        this.vm._injectFrame(ackFrame);
        if (this._connectWaiter) {
          const w = this._connectWaiter;
          this._connectWaiter = null;
          w.resolve(this);
        }
      }
      return;
    }

    if (payload.length > 0) {
      const expected = this.rcvNxt;
      if (seq === expected) {
        this.rcvNxt = (this.rcvNxt + payload.length) >>> 0;
        const copy = payload.slice();
        if (this._recvWaiters.length > 0) {
          const w = this._recvWaiters.shift();
          w.resolve(copy);
        } else {
          this._rxQueue.push(copy);
        }
        for (const fn of this._dataListeners.slice()) fn(copy);
      }
    }

    if ((flags & TCP_FIN) !== 0) {
      const finSeq = (seq + payload.length) >>> 0;
      if (finSeq === this.rcvNxt) {
        this.rcvNxt = (this.rcvNxt + 1) >>> 0;
      }
      this.remoteFin = true;
      if (this.state === 'FIN_WAIT') {
        // Send final ACK for guest's passive FIN|ACK
        const finalAck = this.vm._buildTcpFrame(
          this.localPort,
          this.remotePort,
          this.sndNxt,
          this.rcvNxt,
          TCP_ACK,
          false,
          null,
        );
        this.vm._injectFrame(finalAck);
        this._markClosed(null);
      } else {
        // Guest initiated active close (e.g. QUIT or HTTP Connection: close): send FIN|ACK
        const finAck = this.vm._buildTcpFrame(
          this.localPort,
          this.remotePort,
          this.sndNxt,
          this.rcvNxt,
          TCP_FIN | TCP_ACK,
          false,
          null,
        );
        this.sndNxt = (this.sndNxt + 1) >>> 0;
        this.vm._injectFrame(finAck);
        this._markClosed(null);
      }
    }
  }
}

/* =========================================================================
 * Protocol-Agnostic `NobleUnikernel` Runtime
 * ========================================================================= */

async function resolveWasmBytes(wasmBytesOrUrl) {
  if (wasmBytesOrUrl instanceof Uint8Array) return wasmBytesOrUrl;
  if (wasmBytesOrUrl instanceof ArrayBuffer) return new Uint8Array(wasmBytesOrUrl);
  if (ArrayBuffer.isView(wasmBytesOrUrl)) {
    return new Uint8Array(
      wasmBytesOrUrl.buffer,
      wasmBytesOrUrl.byteOffset,
      wasmBytesOrUrl.byteLength,
    );
  }
  if (typeof Response !== 'undefined' && wasmBytesOrUrl instanceof Response) {
    return new Uint8Array(await wasmBytesOrUrl.arrayBuffer());
  }
  if (typeof wasmBytesOrUrl === 'string' || wasmBytesOrUrl instanceof URL) {
    const resp = await fetch(wasmBytesOrUrl);
    if (!resp.ok) {
      throw new Error(`Failed to fetch WASM image ${wasmBytesOrUrl}: HTTP ${resp.status}`);
    }
    return new Uint8Array(await resp.arrayBuffer());
  }
  throw new Error('NobleUnikernel.boot expects Uint8Array, ArrayBuffer, Response, or URL string');
}

export function readU32Leb(bytes, state) {
  let result = 0;
  let shift = 0;
  while (state.pos < bytes.length) {
    const b = bytes[state.pos++];
    if (shift === 28 && b > 0x0f) {
      throw new Error(
        `E_WASM_ULEB128_OVERFLOW: 5th ULEB128 byte 0x${b.toString(16).padStart(2, '0')} exceeds 0x0f`,
      );
    }
    result |= (b & 0x7f) << shift;
    if ((b & 0x80) === 0) return result >>> 0;
    shift += 7;
    if (shift > 28) {
      throw new Error('E_WASM_ULEB128_OVERFLOW: ULEB128 exceeds 5 bytes');
    }
  }
  throw new Error('E_WASM_ULEB128_EOF: truncated ULEB128 varint');
}

/**
 * Inspect a WebAssembly binary's Import section (id=2) to read the declared minimum
 * page count of `env.memory` (returns `null` if the module does not import memory).
 */
export function readWasmImportedMemoryMinPages(wasmBytes) {
  if (wasmBytes.length < 8) return null;
  const st = { pos: 8 };
  while (st.pos < wasmBytes.length) {
    const secId = wasmBytes[st.pos++];
    const secLen = readU32Leb(wasmBytes, st);
    const secEnd = st.pos + secLen;
    if (secId === 2) {
      const count = readU32Leb(wasmBytes, st);
      for (let i = 0; i < count && st.pos < secEnd; i++) {
        const modLen = readU32Leb(wasmBytes, st);
        const modName = textDecoder.decode(wasmBytes.subarray(st.pos, st.pos + modLen));
        st.pos += modLen;
        const fldLen = readU32Leb(wasmBytes, st);
        const fldName = textDecoder.decode(wasmBytes.subarray(st.pos, st.pos + fldLen));
        st.pos += fldLen;
        const kind = wasmBytes[st.pos++];
        if (kind === 0x00) {
          readU32Leb(wasmBytes, st); // func type idx
        } else if (kind === 0x01) {
          st.pos++; // elemtype
          const flags = wasmBytes[st.pos++];
          readU32Leb(wasmBytes, st);
          if (flags & 1) readU32Leb(wasmBytes, st);
        } else if (kind === 0x02) {
          const flags = wasmBytes[st.pos++];
          const minPages = readU32Leb(wasmBytes, st);
          if (flags & 1) readU32Leb(wasmBytes, st);
          if (modName === 'env' && fldName === 'memory') {
            return minPages;
          }
        } else if (kind === 0x03) {
          st.pos += 2; // valtype + mutability
        }
      }
      return null;
    }
    st.pos = secEnd;
  }
  return null;
}

function defaultKernelsUrlFor(wasmBytesOrUrl) {
  if (typeof wasmBytesOrUrl === 'string') {
    const slash = wasmBytesOrUrl.lastIndexOf('/');
    return slash >= 0 ? `${wasmBytesOrUrl.slice(0, slash + 1)}noble-kernels.wasm` : './noble-kernels.wasm';
  }
  if (wasmBytesOrUrl instanceof URL) {
    return new URL('./noble-kernels.wasm', wasmBytesOrUrl);
  }
  return './noble-kernels.wasm';
}

export class NobleUnikernel {
  constructor(instance, wasmSizeBytes, opts) {
    this.instance = instance;
    this.exports = instance.exports;
    this.memory = opts.sharedMemory || instance.exports.memory;
    this.wasmSizeBytes = wasmSizeBytes;
    this.opts = opts;

    this.kernelsInstance = opts.kernelsInstance || null;
    this.kernelsBytes = opts.kernelsBytes || null;
    this.kernelsBlake3 = opts.kernelsBytes ? bytesToHex(blake3Bytes(opts.kernelsBytes)) : null;
    this.directWasmToWasm = Boolean(opts.directWasmToWasm);
    this.hotswap = Boolean(opts.hotswap);

    this.guestIp = DEFAULT_GUEST_IP.slice();
    this.guestMac = null;
    this.hostIp = HOST_IP.slice();
    this.hostMac = HOST_MAC.slice();

    this._ipId = 1;
    this._nextEphemeralPort = 40000;
    this._icmpSeq = 1;
    this._sockets = new Map();
    this._arpReplyWaiter = null;
    this._icmpReplyWaiter = null;
    this._inInject = false;
    this._txToGuestQueue = [];

    this.serialLog = [];
    this._serialLineBuf = '';
    this.frameLog = [];
    this.maxFrameLog = opts.maxFrameLog ?? 512;

    this.bootRc = -1;
    this.bootOk = false;
    this.tampered = false;
    this.stubbed = false;
    this.bootMs = 0;
    this.instantiateMs = 0;
    this.readyEvent = null;
    this.tamperEvent = null;
    this.appName = this._readCString(this.exports.wasm_get_app_name_ptr());
    this.defaultPort = this.exports.wasm_get_app_default_port();
    this.manifestText = '';
  }

  static async boot(wasmBytesOrUrl, opts = {}) {
    const {
      tamper = false,
      stub = false,
      kernelsWasm = null,
      hotswap = false,
      onSerial = null,
      onFrame = null,
      captureFrames = true,
      maxFrameLog = 512,
    } = opts;

    const bytes = await resolveWasmBytes(wasmBytesOrUrl);
    const tInst0 = performance.now();

    const guestMod = await WebAssembly.compile(bytes);
    const modImports = WebAssembly.Module.imports(guestMod);
    const needsMemory = modImports.some((im) => im.module === 'env' && im.name === 'memory');
    const needsK1 = modImports.some((im) => im.module === 'env' && im.name === 'noble_k1_scan');

    let sharedMemory = null;
    if (needsMemory) {
      const minPages = readWasmImportedMemoryMinPages(bytes) ?? 64;
      sharedMemory = new WebAssembly.Memory({ initial: Math.max(64, minPages) });
    }

    let vmRef = null;
    const envImports = {
      host_serial_write(ptr, len) {
        if (vmRef) vmRef._onGuestSerial(ptr >>> 0, len >>> 0);
      },
      host_tx_eth_frame(ptr, len) {
        if (vmRef) vmRef._onGuestTxFrame(ptr >>> 0, len >>> 0);
      },
    };
    if (sharedMemory) {
      envImports.memory = sharedMemory;
    }

    // Direct WASM-to-WASM wiring: instantiate the REAL Noble-SSA-compiled `.wasm` kernel
    // module FIRST on the shared WebAssembly.Memory and bind its `resp_wire_ctrl_scan`
    // export DIRECTLY as `env.noble_k1_scan` (ZERO JS trampoline on every kernel call!).
    let kernelsInstance = null;
    let kernelsBytes = null;
    let directWasmToWasm = false;
    if (needsK1) {
      if (!sharedMemory) {
        throw new Error('Guest imports env.noble_k1_scan without shared env.memory');
      }
      const kSrc = kernelsWasm ?? defaultKernelsUrlFor(wasmBytesOrUrl);
      kernelsBytes = await resolveWasmBytes(kSrc);
      const { instance: kInst } = await WebAssembly.instantiate(kernelsBytes, {
        env: { memory: sharedMemory },
      });
      if (typeof kInst.exports.resp_wire_ctrl_scan !== 'function') {
        throw new Error('Noble-SSA kernel module missing required export `resp_wire_ctrl_scan`');
      }
      kernelsInstance = kInst;
      envImports.noble_k1_scan = kInst.exports.resp_wire_ctrl_scan;
      directWasmToWasm = true;
    }

    const instance = await WebAssembly.instantiate(guestMod, { env: envImports });
    const instantiateMs = Number((performance.now() - tInst0).toFixed(3));

    const vm = new NobleUnikernel(instance, bytes.length, {
      sharedMemory,
      kernelsInstance,
      kernelsBytes,
      directWasmToWasm,
      hotswap,
      onSerial,
      onFrame,
      captureFrames,
      maxFrameLog,
    });
    vmRef = vm;
    vm.instantiateMs = instantiateMs;

    // Stage the actual Noble-SSA-compiled `.wasm` kernel bytes into guest linear memory
    // so in-guest freestanding BLAKE3 verifies the exact loaded kernel bytecode!
    vm._stageKernelBytesForAttestation(hotswap);
    vm.manifestText = vm._readManifestText();

    vm._runBoot(tamper, stub);
    return vm;
  }

  _stageKernelBytesForAttestation(hotswap) {
    if (this.kernelsBytes && typeof this.exports.wasm_get_kernel_buf_ptr === 'function') {
      const kPtr = this.exports.wasm_get_kernel_buf_ptr() >>> 0;
      const kCap = this.exports.wasm_get_kernel_buf_cap() >>> 0;
      if (this.kernelsBytes.length > kCap) {
        throw new Error(
          `Noble-SSA kernel WASM (${this.kernelsBytes.length}B) exceeds guest buffer cap (${kCap}B)`,
        );
      }
      new Uint8Array(this.memory.buffer, kPtr, this.kernelsBytes.length).set(this.kernelsBytes);
      this.exports.wasm_set_kernel_wasm_len(this.kernelsBytes.length);
    }

    if (typeof this.exports.wasm_set_hotswap_mode === 'function') {
      if (hotswap && typeof this.exports.wasm_get_hotswap_digest_ptr === 'function') {
        const mPtr = this.exports.wasm_get_manifest_ptr() >>> 0;
        const mLen = this.exports.wasm_get_manifest_len() >>> 0;
        const manifestBytes = new Uint8Array(this.memory.buffer, mPtr, mLen).slice();
        const dom = textEncoder.encode('noble-pcc-text/v1\0');
        const combined = new Uint8Array(dom.length + manifestBytes.length);
        combined.set(dom, 0);
        combined.set(manifestBytes, dom.length);
        const digest32 = blake3Bytes(combined);
        const dPtr = this.exports.wasm_get_hotswap_digest_ptr() >>> 0;
        new Uint8Array(this.memory.buffer, dPtr, 32).set(digest32);
        this.exports.wasm_set_hotswap_mode(1);
      } else {
        this.exports.wasm_set_hotswap_mode(0);
      }
    }
  }

  _readCString(ptr) {
    const mem = new Uint8Array(this.memory.buffer);
    let end = ptr;
    while (end < mem.length && mem[end] !== 0) end++;
    return textDecoder.decode(mem.subarray(ptr, end));
  }

  _readManifestText() {
    if (typeof this.exports.wasm_get_manifest_ptr !== 'function') return '';
    const ptr = this.exports.wasm_get_manifest_ptr() >>> 0;
    const len = this.exports.wasm_get_manifest_len() >>> 0;
    const raw = new Uint8Array(this.memory.buffer, ptr, len);
    // Avoid decoding appended binary `.wasm` kernel bytes as UTF-8
    const tag = textEncoder.encode('|nssa_wasm:');
    let tagIdx = -1;
    for (let i = 0; i + tag.length <= raw.length; i++) {
      let ok = true;
      for (let j = 0; j < tag.length; j++) {
        if (raw[i + j] !== tag[j]) {
          ok = false;
          break;
        }
      }
      if (ok) {
        tagIdx = i;
        break;
      }
    }
    if (tagIdx >= 0) {
      const head = textDecoder.decode(raw.subarray(0, tagIdx));
      const wasmSlice = raw.subarray(tagIdx + tag.length);
      return `${head}\n|nssa_wasm_bytes=${wasmSlice.length}B\n|nssa_wasm_blake3=${bytesToHex(blake3Bytes(wasmSlice))}`;
    }
    return textDecoder.decode(raw);
  }

  _runBoot(tamper, stub) {
    this._sockets.clear();
    this._txToGuestQueue = [];
    this._inInject = false;
    this.guestMac = null;
    this.readyEvent = null;
    this.tamperEvent = null;
    this.serialLog = [];
    this._serialLineBuf = '';
    this.frameLog = [];

    const t0 = performance.now();
    const rc = this.exports.wasm_boot(tamper ? 1 : 0, stub ? 1 : 0);
    this.bootMs = Number((performance.now() - t0).toFixed(3));
    this.bootRc = rc;

    const st = this.getStats();
    this.bootOk = rc === 0 && st.boot_ok === 1;
    this.tampered = st.tampered === 1;
    this.stubbed = st.stubbed === 1;
    this.appName = this._readCString(this.exports.wasm_get_app_name_ptr());
    this.defaultPort = this.exports.wasm_get_app_default_port();
  }

  async reset({ tamper = false, stub = false } = {}) {
    this._runBoot(tamper, stub);
    return {
      bootOk: this.bootOk,
      tampered: this.tampered,
      stubbed: this.stubbed,
      bootMs: this.bootMs,
      appName: this.appName,
      defaultPort: this.defaultPort,
    };
  }

  _onGuestSerial(ptr, len) {
    const mem = new Uint8Array(this.memory.buffer, ptr, len);
    const chunk = textDecoder.decode(mem);
    this._serialLineBuf += chunk;
    const lines = this._serialLineBuf.split('\n');
    this._serialLineBuf = lines.pop() ?? '';
    for (const line of lines) {
      const clean = line.replace(/\r$/, '');
      this.serialLog.push(clean);
      if (clean.startsWith('NOBLE_WASM_UNIKERNEL_READY:')) {
        try {
          this.readyEvent = JSON.parse(clean.slice('NOBLE_WASM_UNIKERNEL_READY:'.length));
        } catch {}
      } else if (clean.startsWith('NOBLE_WASM_TAMPER_HALT:')) {
        try {
          this.tamperEvent = JSON.parse(clean.slice('NOBLE_WASM_TAMPER_HALT:'.length));
        } catch {}
      }
      if (this.opts.onSerial) this.opts.onSerial(clean);
    }
  }

  _recordFrame(frame, dir) {
    if (!this.opts.captureFrames && !this.opts.onFrame) return;
    const info = inspectEthFrame(frame, dir);
    if (this.opts.captureFrames) {
      this.frameLog.push(info);
      if (this.frameLog.length > this.maxFrameLog) {
        this.frameLog.shift();
      }
    }
    if (this.opts.onFrame) this.opts.onFrame(info, frame);
  }

  /** Inject a raw L2 Ethernet frame into the WASM unikernel's virtual NIC. */
  injectRawFrame(frame) {
    const rxPtr = this.exports.wasm_get_rx_buf_ptr() >>> 0;
    const rxCap = this.exports.wasm_get_rx_buf_cap() >>> 0;
    if (frame.length > rxCap) {
      throw new Error(`Ethernet frame length ${frame.length} exceeds guest RX cap ${rxCap}`);
    }
    const mem = new Uint8Array(this.memory.buffer, rxPtr, frame.length);
    mem.set(frame);
    this._recordFrame(frame, 'TX'); // Host -> Guest
    return this.exports.wasm_rx_eth_frame(rxPtr, frame.length);
  }

  _injectOne(frame) {
    const rc = this.injectRawFrame(frame);
    if (rc < 0) {
      throw new Error(`Guest rejected Ethernet frame (rc=${rc}, bootOk=${this.bootOk}, tampered=${this.tampered})`);
    }
    return rc;
  }

  _injectFrame(frame) {
    if (this._inInject) {
      this._txToGuestQueue.push(frame);
      return 0;
    }
    this._inInject = true;
    let lastRc = 0;
    try {
      lastRc = this._injectOne(frame);
      while (this._txToGuestQueue.length > 0) {
        const next = this._txToGuestQueue.shift();
        lastRc = this._injectOne(next);
      }
    } finally {
      this._inInject = false;
    }
    return lastRc;
  }

  _onGuestTxFrame(ptr, len) {
    const frame = new Uint8Array(this.memory.buffer, ptr, len).slice();
    this._recordFrame(frame, 'RX'); // Guest -> Host

    if (frame.length < ETH_HDR_LEN) return;
    const ethertype = rdBe16(frame, 12);

    // 1. Handle ARP Reply
    if (ethertype === ETH_TYPE_ARP && frame.length >= ETH_HDR_LEN + 28) {
      const oper = rdBe16(frame, ETH_HDR_LEN + 6);
      if (oper === 2) {
        const sha = frame.slice(ETH_HDR_LEN + 8, ETH_HDR_LEN + 14);
        const spa = frame.slice(ETH_HDR_LEN + 14, ETH_HDR_LEN + 18);
        this.guestMac = sha;
        if (this._arpReplyWaiter) {
          const w = this._arpReplyWaiter;
          this._arpReplyWaiter = null;
          w({ mac: macToStr(sha), ip: ipToStr(spa), rawMac: sha });
        }
      }
      return;
    }

    if (ethertype !== ETH_TYPE_IPV4 || frame.length < ETH_HDR_LEN + 20) return;
    const ihl = (frame[ETH_HDR_LEN] & 0x0f) * 4;
    const totalLen = rdBe16(frame, ETH_HDR_LEN + 2);
    const proto = frame[ETH_HDR_LEN + 9];
    const l4Off = ETH_HDR_LEN + ihl;
    const l4Len = totalLen - ihl;
    if (l4Off + l4Len > frame.length || l4Len < 8) return;

    // 2. Handle ICMP Echo Reply
    if (proto === IP_PROTO_ICMP) {
      const icmp = frame.subarray(l4Off, l4Off + l4Len);
      const csumOk = csumFinish(csumAdd(0, icmp, 0, icmp.length)) === 0;
      const type = icmp[0];
      const id = rdBe16(icmp, 4);
      const seq = rdBe16(icmp, 6);
      const payload = icmp.slice(8);
      if (type === 0 && this._icmpReplyWaiter) {
        const w = this._icmpReplyWaiter;
        this._icmpReplyWaiter = null;
        w({ ok: csumOk, id, seq, payload, bytes: payload.length });
      }
      return;
    }

    // 3. Handle TCP Segment
    if (proto === IP_PROTO_TCP && l4Len >= 20) {
      const tcp = frame.subarray(l4Off, l4Off + l4Len);
      const dstPort = rdBe16(tcp, 2);
      const seq = rdBe32(tcp, 4);
      const ack = rdBe32(tcp, 8);
      const dataOff = ((tcp[12] >>> 4) & 0x0f) * 4;
      const flags = tcp[13];
      const payload = tcp.subarray(dataOff);
      const sock = this._sockets.get(dstPort);
      if (sock) {
        sock._onGuestTcpSegment(seq, ack, flags, payload);
      }
    }
  }

  _buildIpv4Header(dstIp, proto, l4Len) {
    const ip = new Uint8Array(20);
    ip[0] = 0x45;
    ip[1] = 0x00;
    wrBe16(ip, 2, 20 + l4Len);
    wrBe16(ip, 4, (this._ipId++) & 0xffff);
    wrBe16(ip, 6, 0x4000);
    ip[8] = 64;
    ip[9] = proto;
    ip.set(this.hostIp, 12);
    ip.set(dstIp, 16);
    wrBe16(ip, 10, csumFinish(csumAdd(0, ip, 0, 20)));
    return ip;
  }

  _buildTcpFrame(srcPort, dstPort, seq, ack, flags, includeMssOpt, payload) {
    const tcpHdrLen = includeMssOpt ? 24 : 20;
    const payloadLen = payload ? payload.length : 0;
    const tcp = new Uint8Array(tcpHdrLen + payloadLen);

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
      wrBe16(tcp, 22, CLIENT_TCP_MSS);
    }
    if (payloadLen > 0) {
      tcp.set(payload, tcpHdrLen);
    }
    wrBe16(tcp, 16, tcpIpv4Checksum(this.hostIp, this.guestIp, tcp));

    const ip = this._buildIpv4Header(this.guestIp, IP_PROTO_TCP, tcp.length);
    const eth = new Uint8Array(ETH_HDR_LEN + ip.length + tcp.length);
    eth.set(this.guestMac || BCAST_MAC, 0);
    eth.set(this.hostMac, 6);
    wrBe16(eth, 12, ETH_TYPE_IPV4);
    eth.set(ip, ETH_HDR_LEN);
    eth.set(tcp, ETH_HDR_LEN + ip.length);
    return eth;
  }

  /** Real L2 ARP Request/Reply against guest virtual NIC. */
  async arpResolve() {
    if (!this.bootOk) {
      throw new Error('Cannot ARP resolve: unikernel is not booted (tampered or halted)');
    }
    const frame = new Uint8Array(ETH_HDR_LEN + 28);
    frame.set(BCAST_MAC, 0);
    frame.set(this.hostMac, 6);
    wrBe16(frame, 12, ETH_TYPE_ARP);

    const arp = frame.subarray(ETH_HDR_LEN);
    wrBe16(arp, 0, 1); // Ethernet
    wrBe16(arp, 2, ETH_TYPE_IPV4);
    arp[4] = 6;
    arp[5] = 4;
    wrBe16(arp, 6, 1); // ARP Request
    arp.set(this.hostMac, 8);
    arp.set(this.hostIp, 14);
    arp.set(this.guestIp, 24);

    let reply = null;
    this._arpReplyWaiter = (r) => {
      reply = r;
    };
    const t0 = performance.now();
    this._injectFrame(frame);
    const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));
    this._arpReplyWaiter = null;

    if (!reply) {
      throw new Error(`ARP resolution failed for ${ipToStr(this.guestIp)}`);
    }
    return { ...reply, rttUs };
  }

  /** Real IPv4 ICMP Echo Request / Echo Reply over virtual Ethernet (`vm.ping()`). */
  async ping(payload = 'noble-icmp-echo') {
    if (!this.bootOk) {
      throw new Error('Cannot ICMP ping: unikernel is not booted');
    }
    if (!this.guestMac) {
      await this.arpResolve();
    }
    const body = toBytes(payload);
    const seq = (this._icmpSeq++) & 0xffff;
    const id = 0x4e42; // 'NB'
    const icmp = new Uint8Array(8 + body.length);
    icmp[0] = 8; // Echo Request
    icmp[1] = 0;
    wrBe16(icmp, 4, id);
    wrBe16(icmp, 6, seq);
    icmp.set(body, 8);
    wrBe16(icmp, 2, csumFinish(csumAdd(0, icmp, 0, icmp.length)));

    const ip = this._buildIpv4Header(this.guestIp, IP_PROTO_ICMP, icmp.length);
    const eth = new Uint8Array(ETH_HDR_LEN + ip.length + icmp.length);
    eth.set(this.guestMac, 0);
    eth.set(this.hostMac, 6);
    wrBe16(eth, 12, ETH_TYPE_IPV4);
    eth.set(ip, ETH_HDR_LEN);
    eth.set(icmp, ETH_HDR_LEN + ip.length);

    let reply = null;
    this._icmpReplyWaiter = (r) => {
      reply = r;
    };
    const t0 = performance.now();
    this._injectFrame(eth);
    const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));
    this._icmpReplyWaiter = null;

    if (!reply || !reply.ok || reply.id !== id || reply.seq !== seq) {
      throw new Error('ICMP Echo Reply missing or checksum mismatch');
    }
    const payloadMatch =
      reply.payload.length === body.length &&
      reply.payload.every((b, idx) => b === body[idx]);
    if (!payloadMatch) {
      throw new Error('ICMP Echo Reply payload mismatch');
    }
    return {
      ok: true,
      ip: ipToStr(this.guestIp),
      mac: macToStr(this.guestMac),
      id,
      seq,
      bytes: body.length,
      rttUs,
      text: textDecoder.decode(reply.payload),
    };
  }

  /** Open a real RFC 793 TCP connection to `port` inside the WASM unikernel (`vm.connect()`). */
  async connect(port = this.defaultPort) {
    if (!this.bootOk) {
      throw new Error('Cannot connect TCP: unikernel is not booted (tampered or halted)');
    }
    if (!this.guestMac) {
      await this.arpResolve();
    }

    const localPort = this._nextEphemeralPort;
    this._nextEphemeralPort =
      this._nextEphemeralPort >= 60000 ? 40000 : this._nextEphemeralPort + 1;
    const iss = (0x20000000 + localPort * 4096) >>> 0;

    const sock = new VirtualTcpSocket(this, localPort, port, iss);
    this._sockets.set(localPort, sock);

    const handshakePromise = new Promise((resolve, reject) => {
      sock._connectWaiter = { resolve, reject };
    });

    const synFrame = this._buildTcpFrame(localPort, port, iss, 0, TCP_SYN, true, null);
    sock.sndNxt = (iss + 1) >>> 0;
    this._injectFrame(synFrame);

    if (sock.state !== 'ESTABLISHED') {
      sock._markClosed(new Error(`TCP handshake to 10.0.2.15:${port} did not reach ESTABLISHED`));
    }
    return await handshakePromise;
  }

  /**
   * Real HTTP/1.1 client over `vm.connect(port)` (`unkernel`-style `vm.fetch()`).
   */
  async fetch(path = '/', opts = {}) {
    const {
      port = this.defaultPort,
      method = 'GET',
      headers = {},
      body = null,
      timeoutMs = 5000,
    } = opts;

    const bodyBytes = body !== null && body !== undefined ? toBytes(body) : new Uint8Array(0);
    const t0 = performance.now();
    const sock = await this.connect(port);

    try {
      const hdrLines = [
        `${method.toUpperCase()} ${path} HTTP/1.1`,
        `Host: 10.0.2.15:${port}`,
        `Connection: close`,
      ];
      if (bodyBytes.length > 0 || method.toUpperCase() === 'POST' || method.toUpperCase() === 'PUT') {
        hdrLines.push(`Content-Length: ${bodyBytes.length}`);
      }
      for (const [k, v] of Object.entries(headers)) {
        hdrLines.push(`${k}: ${v}`);
      }
      const reqHead = textEncoder.encode(`${hdrLines.join('\r\n')}\r\n\r\n`);
      const reqWire = bodyBytes.length > 0 ? concatBytes([reqHead, bodyBytes]) : reqHead;
      sock.send(reqWire);

      const chunks = [];
      while (true) {
        const chunk = await sock.recv(timeoutMs);
        if (chunk === null) break;
        chunks.push(chunk);
        if (sock.closed) {
          const rest = sock.drainBuffered();
          if (rest.length > 0) chunks.push(rest);
          break;
        }
      }

      const raw = concatBytes(chunks);
      const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));

      // Locate \r\n\r\n header boundary
      let sep = -1;
      for (let i = 0; i + 3 < raw.length; i++) {
        if (raw[i] === 13 && raw[i + 1] === 10 && raw[i + 2] === 13 && raw[i + 3] === 10) {
          sep = i;
          break;
        }
      }
      if (sep < 0) {
        throw new Error(`Malformed HTTP/1.1 response (${raw.length} bytes, missing CRLFCRLF)`);
      }

      const headerBlock = textDecoder.decode(raw.subarray(0, sep));
      const lines = headerBlock.split('\r\n');
      const statusMatch = /^HTTP\/\d+\.\d+\s+(\d+)\s*(.*)$/.exec(lines[0] || '');
      if (!statusMatch) {
        throw new Error(`Invalid HTTP status line: ${lines[0]}`);
      }
      const status = Number.parseInt(statusMatch[1], 10);
      const statusText = statusMatch[2] || '';
      const respHeaders = {};
      for (let i = 1; i < lines.length; i++) {
        const colon = lines[i].indexOf(':');
        if (colon > 0) {
          respHeaders[lines[i].slice(0, colon).trim().toLowerCase()] = lines[i]
            .slice(colon + 1)
            .trim();
        }
      }
      const respBody = raw.slice(sep + 4);
      return {
        ok: status >= 200 && status < 300,
        status,
        statusText,
        headers: respHeaders,
        body: respBody,
        rawBytes: raw.length,
        rttUs,
        text() {
          return textDecoder.decode(respBody);
        },
        json() {
          return JSON.parse(textDecoder.decode(respBody));
        },
      };
    } finally {
      await sock.close();
    }
  }

  /** Read live packed telemetry counters directly from WASM linear memory. */
  getStats() {
    const ptr = this.exports.wasm_get_stats_ptr() >>> 0;
    const dv = new DataView(this.memory.buffer, ptr, 104);
    const rx_frames = Number(dv.getBigUint64(0, true));
    const tx_frames = Number(dv.getBigUint64(8, true));
    const tcp_rx_bytes = Number(dv.getBigUint64(16, true));
    const tcp_tx_bytes = Number(dv.getBigUint64(24, true));
    const kernel_calls = Number(dv.getBigUint64(32, true));
    const kernel_bytes = Number(dv.getBigUint64(40, true));
    const ops_served = Number(dv.getBigUint64(48, true));
    const state_items = Number(dv.getBigUint64(56, true));
    const boot_ok = dv.getUint32(64, true);
    const tampered = dv.getUint32(68, true);
    const stubbed = dv.getUint32(72, true);
    const rx_bad_frames = dv.getUint32(76, true);
    const fast_skips = Number(dv.getBigUint64(80, true));
    const precond_rejects = Number(dv.getBigUint64(88, true));
    const default_port = dv.getUint32(96, true);
    const shutdown_requested = dv.getUint32(100, true);

    return {
      // Universal platform metrics
      rx_frames,
      tx_frames,
      tcp_rx_bytes,
      tcp_tx_bytes,
      kernel_calls,
      kernel_bytes,
      ops_served,
      state_items,
      boot_ok,
      tampered,
      stubbed,
      rx_bad_frames,
      fast_skips,
      precond_rejects,
      default_port,
      shutdown_requested,
      // RESP2 convenience aliases
      k1_calls: kernel_calls,
      k1_ctrl_bytes: kernel_bytes,
      cmds_served: ops_served,
      live_keys: state_items,
      k1_fast_skips: fast_skips,
      k1_precond_rejects: precond_rejects,
    };
  }

  getSerialLog() {
    return this.serialLog.slice();
  }

  getFrameLog() {
    return this.frameLog.slice();
  }

  clearFrameLog() {
    this.frameLog = [];
  }
}
