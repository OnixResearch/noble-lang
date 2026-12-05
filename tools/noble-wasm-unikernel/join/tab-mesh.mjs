/**
 * Noble Browser-Tab Mesh Peer (`tools/noble-wasm-unikernel/join/tab-mesh.mjs`)
 *
 * Zero-install, offline-first browser-tab mesh peer:
 *   1. Compiles `os_cont_suspend.nssa` and `/kernels/*.nssa` directly to native
 *      WebAssembly 1.0 (`wasm32`) inside the browser (zero C, zero Linux emulator,
 *      zero external CDNs).
 *   2. Verifies every fetched `/store/<blake3>` kernel client-side with BLAKE3
 *      BEFORE instantiating WebAssembly (fails closed on any 1-bit tamper).
 *   3. Joins a live local multi-tab mesh over `BroadcastChannel('noble-tab-mesh-v1')`
 *      plus optional WebSocket relay (`ws://` / `wss://`) for KVM bridge peers,
 *      identified by a BLAKE3 peer `EndpointId`.
 *   4. Executes live 64-byte POD Linear Continuation Token suspend, teleport,
 *      single-use resume, and double-resume rejection (`-64`) across tabs or
 *      devices via copy-pasteable 128-hex tokens.
 */

import { compileNssaToWasm } from '../nssa-to-wasm.mjs';
import {
  blake3Bytes,
  blake3Hex,
  bytesToHex,
  compileStoreWorldBundleToWasm,
} from '../pure-os-wasm-peer.mjs';
import { computeAlphaNormalizedBlake3 } from '../studio.mjs';

export { blake3Bytes, blake3Hex, bytesToHex, computeAlphaNormalizedBlake3 };

export const TAB_MESH_CHANNEL = 'noble-tab-mesh-v1';
export const CONT_TBL_OFFSET = 0;
export const CONT_TBL_BYTES = 2048;
export const CONT_IO_OFFSET = 2048;
export const CONT_IO_BYTES = 64;
export const CONT_SLOT_COUNT = 16;
export const CONT_SLOT_BYTES = 64;

export const CONT_OPS = Object.freeze({
  SUSPEND: 1n,
  RESUME: 2n,
  CANCEL: 3n,
  SERIALIZE_CHECK: 4n,
});

export const CONT_TAGS = Object.freeze({
  AFTER_IPC: 1n,
  AFTER_NVME: 2n,
  AFTER_TIMER: 3n,
  AFTER_MIGRATE: 4n,
});

export const CONT_TAG_NAMES = Object.freeze({
  1: 'AFTER_IPC',
  2: 'AFTER_NVME',
  3: 'AFTER_TIMER',
  4: 'AFTER_MIGRATE',
});

export const CONT_ERRORS = Object.freeze({
  INVALID_OP: -2n,
  CAP_DENIED: -30n,
  ALREADY_CONSUMED: -64n,
  TABLE_FULL: -65n,
});

export function hexToBytes(hex) {
  const clean = String(hex || '').trim().toLowerCase();
  if (!/^[0-9a-f]+$/.test(clean) || clean.length % 2 !== 0) {
    throw new Error('Invalid hex string');
  }
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function generatePeerEndpointId(seedBytes = null) {
  let raw;
  if (seedBytes instanceof Uint8Array && seedBytes.length > 0) {
    raw = seedBytes;
  } else {
    raw = new Uint8Array(32);
    if (typeof globalThis.crypto !== 'undefined' && typeof globalThis.crypto.getRandomValues === 'function') {
      globalThis.crypto.getRandomValues(raw);
    } else {
      for (let i = 0; i < raw.length; i++) {
        raw[i] = (Date.now() + i * 31) & 0xff;
      }
    }
  }
  const pubKeyHex = bytesToHex(raw);
  const endpointId = blake3Hex(raw);
  return {
    endpointId,
    shortId: endpointId.slice(0, 12),
    pubKeyHex,
  };
}

/**
 * Client-side BLAKE3 content verification for `/store/<blake3>` entries.
 * Fails closed BEFORE any WebAssembly compilation or instantiation.
 */
export function verifyKernelStoreEntry(entry, expectedBlake3) {
  if (!entry || typeof entry.source !== 'string') {
    return { ok: false, error: 'E_STORE_INVALID_ENTRY: missing kernel source' };
  }
  const expected = String(expectedBlake3 || '').trim().toLowerCase();
  if (!/^[0-9a-f]{64}$/.test(expected)) {
    return { ok: false, error: 'E_STORE_BAD_HASH: expected 64-char lowercase BLAKE3 hex' };
  }
  const computedCanonical = computeAlphaNormalizedBlake3(entry.source).canonicalBlake3;
  if (computedCanonical !== expected) {
    return {
      ok: false,
      error: `E_STORE_TAMPER_DETECTED: canonical BLAKE3 mismatch (expected ${expected.slice(0, 16)}..., got ${computedCanonical.slice(0, 16)}...)`,
      expected,
      computed: computedCanonical,
    };
  }
  const computedRaw = blake3Hex(entry.source);
  if (entry.rawBlake3 && entry.rawBlake3 !== computedRaw) {
    return {
      ok: false,
      error: `E_STORE_RAW_TAMPER_DETECTED: raw BLAKE3 mismatch (expected ${entry.rawBlake3.slice(0, 16)}..., got ${computedRaw.slice(0, 16)}...)`,
      expected: entry.rawBlake3,
      computed: computedRaw,
    };
  }
  return {
    ok: true,
    canonicalBlake3: computedCanonical,
    rawBlake3: computedRaw,
  };
}

/**
 * Fetches `/store/<blake3>`, verifies BLAKE3 client-side (failing closed on tamper),
 * and only then compiles and instantiates the verified `.nssa` source to `wasm32`.
 */
export async function fetchAndCompileVerifiedStoreKernel(baseUrl, expectedBlake3, fetchImpl = globalThis.fetch) {
  const cleanBase = String(baseUrl || '').replace(/\/+$/, '');
  const url = `${cleanBase}/store/${expectedBlake3}`;
  const res = await fetchImpl(url);
  if (!res.ok) {
    throw new Error(`E_STORE_FETCH_FAILED: HTTP ${res.status} for ${url}`);
  }
  const entry = await res.json();
  const check = verifyKernelStoreEntry(entry, expectedBlake3);
  if (!check.ok) {
    throw new Error(check.error);
  }
  const compiled = compileNssaToWasm(entry.source);
  if (!WebAssembly.validate(compiled.wasmBytes)) {
    throw new Error('E_WASM_VALIDATE_FAILED: compiled kernel failed WebAssembly.validate');
  }
  const memory = new WebAssembly.Memory({ initial: 1 });
  const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
    env: { memory },
  });
  return {
    entry,
    verified: true,
    canonicalBlake3: check.canonicalBlake3,
    rawBlake3: check.rawBlake3,
    fnName: compiled.fnName,
    wasmBytes: compiled.wasmBytes,
    wasmBlake3: compiled.wasmBlake3,
    instance,
    memory,
  };
}

/**
 * Live `wasm32` Continuation Token Engine compiled directly from `os_cont_suspend.nssa`.
 */
export class ContinuationWasmEngine {
  constructor({ instance, memory, wasmBytes, wasmBlake3, sourceBlake3, compileMs }) {
    this.instance = instance;
    this.memory = memory;
    this.wasmBytes = wasmBytes;
    this.wasmBlake3 = wasmBlake3;
    this.sourceBlake3 = sourceBlake3;
    this.compileMs = compileMs;
    this.exec = instance.exports.os_cont_suspend_exec;
    if (typeof this.exec !== 'function') {
      throw new Error('Missing export `os_cont_suspend_exec` in compiled wasm32 module');
    }
  }

  static async fromSource(nssaSource) {
    const sourceBlake3 = blake3Hex(nssaSource);
    const compiled = compileStoreWorldBundleToWasm([nssaSource]);
    if (!WebAssembly.validate(compiled.wasmBytes)) {
      throw new Error('Compiled os_cont_suspend.nssa failed WebAssembly.validate');
    }
    const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {});
    const memory = instance.exports.memory;
    if (!(memory instanceof WebAssembly.Memory)) {
      throw new Error('Compiled os_cont_suspend.nssa missing exported `memory`');
    }
    return new ContinuationWasmEngine({
      instance,
      memory,
      wasmBytes: compiled.wasmBytes,
      wasmBlake3: compiled.wasmBlake3,
      sourceBlake3,
      compileMs: compiled.compileMs,
    });
  }

  _writeIo(words) {
    const dv = new DataView(this.memory.buffer, CONT_IO_OFFSET, CONT_IO_BYTES);
    for (let i = 0; i < 8; i++) {
      dv.setBigUint64(i * 8, BigInt.asUintN(64, words[i] ?? 0n), true);
    }
  }

  _readIoWord(idx) {
    const dv = new DataView(this.memory.buffer, CONT_IO_OFFSET, CONT_IO_BYTES);
    return dv.getBigUint64(idx * 8, true);
  }

  resetTable() {
    new Uint8Array(this.memory.buffer, CONT_TBL_OFFSET, CONT_TBL_BYTES).fill(0);
  }

  readSlotBytes(tokenId) {
    const id = Number(tokenId);
    if (!Number.isInteger(id) || id < 0 || id >= CONT_SLOT_COUNT) {
      throw new Error(`Invalid tokenId ${tokenId}`);
    }
    const start = CONT_TBL_OFFSET + 64 + id * CONT_SLOT_BYTES;
    return new Uint8Array(this.memory.buffer.slice(start, start + CONT_SLOT_BYTES));
  }

  readSlot(tokenId) {
    const bytes = this.readSlotBytes(tokenId);
    const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    return {
      status: dv.getBigUint64(0, true),
      ownerSip: dv.getBigUint64(8, true),
      nextStepTag: dv.getBigUint64(16, true),
      capTicket: dv.getBigUint64(24, true),
      state0: dv.getBigUint64(32, true),
      state1: dv.getBigUint64(40, true),
      resumeResult: dv.getBigUint64(48, true),
      generation: dv.getBigUint64(56, true),
    };
  }

  importTokenBytes(tokenBytesOrHex, targetSlot = 0) {
    const bytes = typeof tokenBytesOrHex === 'string' ? hexToBytes(tokenBytesOrHex) : tokenBytesOrHex;
    if (!(bytes instanceof Uint8Array) || bytes.length !== CONT_SLOT_BYTES) {
      throw new Error(`Expected exact ${CONT_SLOT_BYTES}-byte POD continuation token (128 hex chars)`);
    }
    const id = Number(targetSlot);
    if (!Number.isInteger(id) || id < 0 || id >= CONT_SLOT_COUNT) {
      throw new Error(`Invalid targetSlot ${targetSlot}`);
    }
    const dst = new Uint8Array(this.memory.buffer, CONT_TBL_OFFSET + 64 + id * CONT_SLOT_BYTES, CONT_SLOT_BYTES);
    dst.set(bytes);
    return id;
  }

  suspend({ ownerSip = 7n, tag = CONT_TAGS.AFTER_MIGRATE, capTicket = 0x90b1ec00n, state0 = 42n, state1 = 100n } = {}) {
    this._writeIo([
      BigInt(ownerSip),
      BigInt(tag),
      BigInt(capTicket),
      BigInt(state0),
      BigInt(state1),
      0n,
      0n,
      0n,
    ]);
    const tokenId = BigInt(this.exec(BigInt(CONT_TBL_OFFSET), BigInt(CONT_IO_OFFSET), CONT_OPS.SUSPEND, 0n));
    if (tokenId < 0n) {
      return { ok: false, errorCode: tokenId };
    }
    const generation = this._readIoWord(5);
    const tokenBytes = this.readSlotBytes(Number(tokenId));
    const tokenHex = bytesToHex(tokenBytes);
    const checksum = this.serializeCheck(tokenId);
    return {
      ok: true,
      tokenId: Number(tokenId),
      generation,
      checksum,
      tokenBytes,
      tokenHex,
    };
  }

  serializeCheck(tokenId) {
    this._writeIo([BigInt(tokenId), 0n, 0n, 0n, 0n, 0n, 0n, 0n]);
    return BigInt(this.exec(BigInt(CONT_TBL_OFFSET), BigInt(CONT_IO_OFFSET), CONT_OPS.SERIALIZE_CHECK, 0n));
  }

  resume({ tokenId, capTicket, replyVal = 0n }) {
    this._writeIo([BigInt(tokenId), BigInt(capTicket), BigInt(replyVal), 0n, 0n, 0n, 0n, 0n]);
    const result = BigInt(this.exec(BigInt(CONT_TBL_OFFSET), BigInt(CONT_IO_OFFSET), CONT_OPS.RESUME, 0n));
    return {
      result,
      alreadyConsumed: result === CONT_ERRORS.ALREADY_CONSUMED,
      capDenied: result === CONT_ERRORS.CAP_DENIED,
      invalidOp: result === CONT_ERRORS.INVALID_OP,
      ok: result !== CONT_ERRORS.ALREADY_CONSUMED && result !== CONT_ERRORS.CAP_DENIED && result !== CONT_ERRORS.INVALID_OP,
    };
  }

  cancel({ tokenId, callerSip }) {
    this._writeIo([BigInt(tokenId), BigInt(callerSip), 0n, 0n, 0n, 0n, 0n, 0n]);
    return BigInt(this.exec(BigInt(CONT_TBL_OFFSET), BigInt(CONT_IO_OFFSET), CONT_OPS.CANCEL, 0n));
  }
}

/**
 * Multi-tab BroadcastChannel + optional WebSocket relay mesh peer.
 */
export class TabMeshPeer {
  constructor({ engine = null, channelName = TAB_MESH_CHANNEL, onEvent = null } = {}) {
    this.identity = generatePeerEndpointId();
    this.engine = engine;
    this.channelName = channelName;
    this.onEvent = typeof onEvent === 'function' ? onEvent : () => {};
    this.peers = new Map();
    this.channel = null;
    this.ws = null;
    this.wsUrl = null;
    this._heartbeatTimer = null;
  }

  start() {
    if (typeof globalThis.BroadcastChannel === 'function') {
      this.channel = new globalThis.BroadcastChannel(this.channelName);
      this.channel.onmessage = (ev) => this._handleEnvelope(ev.data, 'tab');
      this._broadcast({ type: 'HELLO' });
      this._heartbeatTimer = setInterval(() => {
        this._prunePeers();
        this._broadcast({ type: 'HEARTBEAT' });
      }, 4000);
    }
    this.onEvent({ type: 'STARTED', identity: this.identity });
  }

  stop() {
    if (this._heartbeatTimer) {
      clearInterval(this._heartbeatTimer);
      this._heartbeatTimer = null;
    }
    this._broadcast({ type: 'BYE' });
    if (this.channel) {
      this.channel.close();
      this.channel = null;
    }
    this.disconnectRelay();
  }

  connectRelay(wsUrl) {
    const clean = String(wsUrl || '').trim();
    if (!/^wss?:\/\//i.test(clean)) {
      throw new Error('Relay URL must start with ws:// or wss://');
    }
    this.disconnectRelay();
    if (typeof globalThis.WebSocket !== 'function') {
      throw new Error('WebSocket is not available in this runtime');
    }
    const ws = new globalThis.WebSocket(clean);
    this.ws = ws;
    this.wsUrl = clean;
    ws.onopen = () => {
      this.onEvent({ type: 'RELAY_CONNECTED', wsUrl: clean });
      this._sendRelay({ type: 'HELLO' });
    };
    ws.onmessage = (ev) => {
      try {
        const msg = JSON.parse(String(ev.data));
        this._handleEnvelope(msg, 'ws');
      } catch {
        this.onEvent({ type: 'RELAY_RAW', data: ev.data });
      }
    };
    ws.onerror = () => {
      this.onEvent({ type: 'RELAY_ERROR', wsUrl: clean });
    };
    ws.onclose = () => {
      this.onEvent({ type: 'RELAY_DISCONNECTED', wsUrl: clean });
    };
  }

  disconnectRelay() {
    if (this.ws) {
      try {
        this.ws.close();
      } catch {
        // ignore close errors
      }
      this.ws = null;
      this.wsUrl = null;
    }
  }

  teleportToken({ tokenHex, capTicketHex, replyVal = '0', targetEndpointId = null, meta = null }) {
    const payload = {
      type: 'TELEPORT_TOKEN',
      tokenHex,
      capTicketHex: String(capTicketHex),
      replyVal: String(replyVal),
      targetEndpointId,
      sentWallMs: Date.now(),
      meta,
    };
    this._broadcast(payload);
    this._sendRelay(payload);
    this.onEvent({ type: 'TELEPORT_SENT', payload });
  }

  requestTeleport(targetEndpointId = null) {
    const payload = {
      type: 'TELEPORT_REQUEST',
      targetEndpointId,
    };
    this._broadcast(payload);
    this._sendRelay(payload);
  }

  setAutoBounce(enabled) {
    const payload = {
      type: 'AUTO_BOUNCE',
      enabled: Boolean(enabled),
    };
    this._broadcast(payload);
    this._sendRelay(payload);
  }

  sendTeleportAck({ toEndpointId, result, checksum }) {
    const payload = {
      type: 'TELEPORT_ACK',
      targetEndpointId: toEndpointId,
      result: String(result),
      checksum: String(checksum),
    };
    this._broadcast(payload);
    this._sendRelay(payload);
  }

  _broadcast(body) {
    if (!this.channel) return;
    this.channel.postMessage({
      ...body,
      from: this.identity.endpointId,
      shortId: this.identity.shortId,
      ts: Date.now(),
    });
  }

  _sendRelay(body) {
    if (!this.ws || this.ws.readyState !== 1) return;
    this.ws.send(JSON.stringify({
      ...body,
      from: this.identity.endpointId,
      shortId: this.identity.shortId,
      ts: Date.now(),
    }));
  }

  _prunePeers() {
    const cutoff = Date.now() - 12000;
    let changed = false;
    for (const [id, info] of this.peers.entries()) {
      if (info.lastSeen < cutoff) {
        this.peers.delete(id);
        changed = true;
      }
    }
    if (changed) {
      this.onEvent({ type: 'PEERS_UPDATED', peers: Array.from(this.peers.values()) });
    }
  }

  _handleEnvelope(msg, transport) {
    if (!msg || typeof msg !== 'object') return;
    if (msg.from === this.identity.endpointId) return;

    if (msg.from) {
      if (msg.type === 'BYE') {
        this.peers.delete(msg.from);
      } else {
        this.peers.set(msg.from, {
          endpointId: msg.from,
          shortId: msg.shortId || String(msg.from).slice(0, 12),
          transport,
          lastSeen: Date.now(),
        });
      }
      this.onEvent({ type: 'PEERS_UPDATED', peers: Array.from(this.peers.values()) });
    }

    if (msg.type === 'HELLO') {
      this._broadcast({ type: 'HEARTBEAT' });
    } else if (msg.type === 'TELEPORT_TOKEN') {
      if (msg.targetEndpointId && msg.targetEndpointId !== this.identity.endpointId) return;
      this.onEvent({ type: 'TELEPORT_RECEIVED', msg, transport });
    } else if (msg.type === 'TELEPORT_ACK') {
      this.onEvent({ type: 'TELEPORT_ACK', msg, transport });
    } else if (msg.type === 'TELEPORT_REQUEST') {
      if (msg.targetEndpointId && msg.targetEndpointId !== this.identity.endpointId) return;
      this.onEvent({ type: 'TELEPORT_REQUESTED', msg, transport });
    } else if (msg.type === 'AUTO_BOUNCE') {
      this.onEvent({ type: 'AUTO_BOUNCE_CHANGED', enabled: Boolean(msg.enabled), msg, transport });
    }
  }
}
