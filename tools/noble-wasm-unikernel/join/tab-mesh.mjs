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
import { runSandboxedWasmJob } from './wasm-job-worker.mjs';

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
    fnName: compiled.exports?.[0] ?? entry.exportName ?? null,
    wasmBytes: compiled.wasmBytes,
    wasmBlake3: compiled.blake3,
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

// =============================================================================
// Real Multi-Device WASM Compute Cluster (WebSocket Room Relay + BroadcastChannel)
// =============================================================================

export const NODE_PALETTE = Object.freeze([
  { index: 0, label: 'Node 1', color: '#0047ab', tint: '#eef3fb' },
  { index: 1, label: 'Node 2', color: '#047857', tint: '#ecfdf5' },
  { index: 2, label: 'Node 3', color: '#b45309', tint: '#fffbeb' },
  { index: 3, label: 'Node 4', color: '#6d28d9', tint: '#f5f3ff' },
]);

export const MAX_DEVICE_LABEL_LEN = 48;
export const MAX_CUSTOM_NSSA_BYTES = 16384;

export function sanitizeDeviceLabel(raw, fallback = 'Remote Device') {
  const cleaned = String(raw ?? '')
    .replace(/[\u0000-\u001f\u007f]/g, '')
    .trim()
    .slice(0, MAX_DEVICE_LABEL_LEN);
  return cleaned || fallback;
}

export function detectPlatformLabel() {
  if (typeof navigator === 'undefined' || !navigator.userAgent) {
    return typeof Bun !== 'undefined' ? 'Bun Runtime' : 'Node Runtime';
  }
  const ua = navigator.userAgent;
  let os = 'Desktop';
  if (/iPhone/i.test(ua)) os = 'iOS';
  else if (/iPad/i.test(ua)) os = 'iPadOS';
  else if (/Android/i.test(ua)) os = 'Android';
  else if (/Mac OS X|Macintosh/i.test(ua)) os = 'macOS';
  else if (/Windows/i.test(ua)) os = 'Windows';
  else if (/Linux/i.test(ua)) os = 'Linux';

  let browser = 'Browser';
  if (/Edg\//i.test(ua)) browser = 'Edge';
  else if (/Firefox\//i.test(ua)) browser = 'Firefox';
  else if (/CriOS|Chrome\//i.test(ua)) browser = 'Chrome';
  else if (/Safari\//i.test(ua)) browser = 'Safari';
  return `${os} ${browser}`;
}

export function generateRoomId(length = 6) {
  const alphabet = 'abcdefghjkmnpqrstuvwxyz23456789';
  const bytes = new Uint8Array(length);
  if (typeof globalThis.crypto !== 'undefined' && typeof globalThis.crypto.getRandomValues === 'function') {
    globalThis.crypto.getRandomValues(bytes);
  } else {
    for (let i = 0; i < length; i++) bytes[i] = (Date.now() + i * 73) & 0xff;
  }
  let out = '';
  for (let i = 0; i < length; i++) {
    out += alphabet[bytes[i] % alphabet.length];
  }
  return out;
}

export function bytesToBase64(bytes) {
  if (typeof Buffer !== 'undefined') {
    return Buffer.from(bytes).toString('base64');
  }
  let bin = '';
  for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
  return btoa(bin);
}

export function base64ToBytes(b64) {
  if (typeof Buffer !== 'undefined') {
    return new Uint8Array(Buffer.from(b64, 'base64'));
  }
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export const TILE_RENDER_LIMITS = Object.freeze({
  maxTileW: 512,
  maxTileH: 512,
  maxTilePixels: 32704, // (2 * 65536 - 256) / 4: exact fit in 2-page linear memory at offset 256
  maxIter: 4096,
  maxCacheEntries: 8,
  deadlineMs: 1000,
});

export function validateTileRequestParams({
  x0Q16,
  y0Q16,
  dxQ16,
  dyQ16,
  tileW = 64,
  tileH = 64,
  maxIter = 80,
  nodeColorId = 0,
}) {
  if (
    !Number.isInteger(tileW) ||
    !Number.isInteger(tileH) ||
    tileW < 1 ||
    tileW > TILE_RENDER_LIMITS.maxTileW ||
    tileH < 1 ||
    tileH > TILE_RENDER_LIMITS.maxTileH
  ) {
    throw new Error(
      `E_TILE_BOUNDS_EXCEEDED: tile dimensions ${tileW}x${tileH} outside [1..${TILE_RENDER_LIMITS.maxTileW}]x[1..${TILE_RENDER_LIMITS.maxTileH}]`,
    );
  }
  if (tileW * tileH > TILE_RENDER_LIMITS.maxTilePixels) {
    throw new Error(
      `E_TILE_BOUNDS_EXCEEDED: tile area ${tileW * tileH} exceeds ${TILE_RENDER_LIMITS.maxTilePixels} pixels`,
    );
  }
  if (!Number.isInteger(maxIter) || maxIter < 1 || maxIter > TILE_RENDER_LIMITS.maxIter) {
    throw new Error(
      `E_TILE_BOUNDS_EXCEEDED: maxIter ${maxIter} outside [1..${TILE_RENDER_LIMITS.maxIter}]`,
    );
  }
  if (
    !Number.isSafeInteger(x0Q16) ||
    !Number.isSafeInteger(y0Q16) ||
    !Number.isSafeInteger(dxQ16) ||
    !Number.isSafeInteger(dyQ16) ||
    !Number.isSafeInteger(nodeColorId)
  ) {
    throw new Error('E_TILE_BOUNDS_EXCEEDED: tile coordinates and nodeColorId must be safe integers');
  }
  return { x0Q16, y0Q16, dxQ16, dyQ16, tileW, tileH, maxIter, nodeColorId };
}

/**
 * Pure-WASM Mandelbrot tile renderer compiled from `mandelbrot.nssa`
 * after client-side canonical BLAKE3 verification.
 */
export class MandelbrotWasmWorker {
  constructor({ instance, memory, wasmBytes, canonicalBlake3 }) {
    this.instance = instance;
    this.memory = memory;
    this.wasmBytes = wasmBytes;
    this.canonicalBlake3 = canonicalBlake3;
    this.fn = instance.exports.mandelbrot_tile;
    if (typeof this.fn !== 'function') {
      throw new Error('Missing export `mandelbrot_tile` in compiled wasm32 module');
    }
  }

  static async fromVerifiedSource(source, expectedBlake3 = null) {
    const expected = expectedBlake3 || computeAlphaNormalizedBlake3(source).canonicalBlake3;
    const check = verifyKernelStoreEntry({ source }, expected);
    if (!check.ok) {
      throw new Error(check.error);
    }
    const compiled = compileNssaToWasm(source, { memoryMinPages: 2 });
    if (!WebAssembly.validate(compiled.wasmBytes)) {
      throw new Error('E_WASM_VALIDATE_FAILED: mandelbrot.nssa failed WebAssembly.validate');
    }
    const memory = new WebAssembly.Memory({ initial: 2 });
    const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
      env: { memory },
    });
    return new MandelbrotWasmWorker({
      instance,
      memory,
      wasmBytes: compiled.wasmBytes,
      canonicalBlake3: check.canonicalBlake3,
    });
  }

  renderTile({ x0Q16, y0Q16, dxQ16, dyQ16, tileW = 64, tileH = 64, maxIter = 80, nodeColorId = 0 }) {
    const valid = validateTileRequestParams({
      x0Q16,
      y0Q16,
      dxQ16,
      dyQ16,
      tileW,
      tileH,
      maxIter,
      nodeColorId,
    });
    const outOff = 256;
    const byteLen = valid.tileW * valid.tileH * 4;
    if (outOff + byteLen > this.memory.buffer.byteLength) {
      throw new Error(
        `E_TILE_BOUNDS_EXCEEDED: output buffer ${byteLen} B at offset ${outOff} exceeds ${this.memory.buffer.byteLength} B linear memory`,
      );
    }
    const params = new BigInt64Array(this.memory.buffer, 0, 16);
    params[0] = BigInt(valid.x0Q16);
    params[1] = BigInt(valid.y0Q16);
    params[2] = BigInt(valid.dxQ16);
    params[3] = BigInt(valid.dyQ16);
    params[4] = BigInt(valid.tileW);
    params[5] = BigInt(valid.tileH);
    params[6] = BigInt(valid.maxIter);
    params[7] = BigInt(valid.nodeColorId);
    const t0 = performance.now();
    const totalIters = BigInt(this.fn(0, outOff));
    const elapsedMs = performance.now() - t0;
    const rgba = new Uint8Array(this.memory.buffer.slice(outOff, outOff + byteLen));
    return { rgba, totalIters, elapsedMs };
  }

  benchmarkMpixelsPerSec() {
    const res = this.renderTile({
      x0Q16: Math.round(-2.0 * 65536),
      y0Q16: Math.round(-1.2 * 65536),
      dxQ16: Math.round((3.0 / 512) * 65536),
      dyQ16: Math.round((2.4 / 320) * 65536),
      tileW: 64,
      tileH: 64,
      maxIter: 80,
      nodeColorId: 0,
    });
    const sec = Math.max(res.elapsedMs / 1000, 0.00005);
    return (64 * 64) / sec / 1e6;
  }
}

export const DEFAULT_JOB_GRANT_LIMITS = Object.freeze({
  maxSourceBytes: 16384,
  maxInputBytes: 4096,
  maxOutputBytes: 4096,
  deadlineMs: 250,
  maxConcurrentPerPeer: 2,
  maxUses: 64,
  ttlMs: 300000,
});

/**
 * Executes a verified custom `.nssa` job inside a dedicated, externally
 * terminable ES module Web Worker (`./wasm-job-worker.mjs`) guarded by a hard
 * `worker.terminate()` deadline timer.
 */
export function runInTerminableWorker({
  source,
  inputText = 'noble-mesh',
  maxInputBytes = DEFAULT_JOB_GRANT_LIMITS.maxInputBytes,
  maxOutputBytes = DEFAULT_JOB_GRANT_LIMITS.maxOutputBytes,
  deadlineMs = DEFAULT_JOB_GRANT_LIMITS.deadlineMs,
}) {
  return new Promise((resolve) => {
    let settled = false;
    let worker;
    try {
      worker = new globalThis.Worker(new URL('./wasm-job-worker.mjs', import.meta.url), {
        type: 'module',
      });
      if (typeof worker.unref === 'function') worker.unref();
    } catch (err) {
      resolve({
        ok: false,
        error: `E_REMOTE_JOB_WORKER_INIT_FAILED: ${String(err?.message || err)}`,
        fnName: null,
        result: null,
        wasmBytes: 0,
        elapsedMs: 0,
        elapsedNs: 0,
      });
      return;
    }

    const finish = (payload) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      try {
        worker.terminate();
      } catch {
        /* ignore */
      }
      resolve(payload);
    };

    const timer = setTimeout(() => {
      finish({
        ok: false,
        error: `E_REMOTE_JOB_DEADLINE_EXCEEDED: worker terminated after ${deadlineMs} ms`,
        fnName: null,
        result: null,
        wasmBytes: 0,
        elapsedMs: deadlineMs,
        elapsedNs: Math.max(1, Math.round(deadlineMs * 1e6)),
      });
    }, Math.max(1, Number(deadlineMs) || DEFAULT_JOB_GRANT_LIMITS.deadlineMs));

    worker.onmessage = (ev) => {
      finish(ev?.data || {
        ok: false,
        error: 'E_REMOTE_JOB_EMPTY_RESPONSE: worker returned empty payload',
        fnName: null,
        result: null,
        wasmBytes: 0,
        elapsedMs: 0,
        elapsedNs: 0,
      });
    };

    worker.onerror = (err) => {
      finish({
        ok: false,
        error: `E_REMOTE_JOB_WORKER_ERROR: ${String(err?.message || err)}`,
        fnName: null,
        result: null,
        wasmBytes: 0,
        elapsedMs: 0,
        elapsedNs: 0,
      });
    };

    worker.postMessage({
      source,
      inputText,
      maxInputBytes,
      maxOutputBytes,
    });
  });
}

export function runMandelbrotTileInTerminableWorker({
  source,
  tileParams,
  deadlineMs = TILE_RENDER_LIMITS.deadlineMs,
}) {
  return new Promise((resolve) => {
    let settled = false;
    let worker;
    try {
      worker = new globalThis.Worker(new URL('./wasm-job-worker.mjs', import.meta.url), {
        type: 'module',
      });
      if (typeof worker.unref === 'function') worker.unref();
    } catch (err) {
      resolve({
        ok: false,
        error: `E_TILE_WORKER_INIT_FAILED: ${String(err?.message || err)}`,
      });
      return;
    }

    const finish = (payload) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      try {
        worker.terminate();
      } catch {
        /* ignore */
      }
      resolve(payload);
    };

    const timer = setTimeout(() => {
      finish({
        ok: false,
        error: `E_TILE_DEADLINE_EXCEEDED: tile worker terminated after ${deadlineMs} ms`,
      });
    }, Math.max(1, Number(deadlineMs) || TILE_RENDER_LIMITS.deadlineMs));

    worker.onmessage = (ev) => {
      const data = ev?.data;
      if (!data || !data.ok) {
        finish({
          ok: false,
          error: data?.error || 'E_TILE_WORKER_FAILED: empty tile response',
        });
        return;
      }
      finish({
        ok: true,
        rgba: data.rgba instanceof Uint8Array ? data.rgba : new Uint8Array(data.rgba),
        totalIters: BigInt(data.totalIters || '0'),
        elapsedMs: Number(data.elapsedMs || 0),
      });
    };

    worker.onerror = (err) => {
      finish({
        ok: false,
        error: `E_TILE_WORKER_ERROR: ${String(err?.message || err)}`,
      });
    };

    worker.postMessage({
      mode: 'mandelbrot_tile',
      source,
      ...tileParams,
    });
  });
}

/**
 * Verifies canonical BLAKE3 of arbitrary `.nssa` source BEFORE compiling to `wasm32`
 * and executing in a bounded zero-import sandbox (terminable Web Worker in browsers).
 * Fails closed on any 1-bit tamper or source/input/output bound violation.
 */
export async function executeVerifiedCustomNssa({
  source,
  expectedBlake3,
  inputText = 'noble-mesh',
  maxSourceBytes = MAX_CUSTOM_NSSA_BYTES,
  maxInputBytes = DEFAULT_JOB_GRANT_LIMITS.maxInputBytes,
  maxOutputBytes = DEFAULT_JOB_GRANT_LIMITS.maxOutputBytes,
  deadlineMs = DEFAULT_JOB_GRANT_LIMITS.deadlineMs,
  useWorker = true,
}) {
  const srcBytes = new TextEncoder().encode(String(source ?? '')).byteLength;
  if (srcBytes > maxSourceBytes) {
    return {
      ok: false,
      verified: false,
      error: `E_REMOTE_JOB_SOURCE_TOO_LARGE: source ${srcBytes} B exceeds ${maxSourceBytes} B limit`,
      result: null,
      elapsedNs: 0,
      wasmBytes: 0,
      canonicalBlake3: null,
    };
  }
  const encodedInput = new TextEncoder().encode(String(inputText ?? ''));
  if (encodedInput.byteLength > maxInputBytes) {
    return {
      ok: false,
      verified: false,
      error: `E_REMOTE_JOB_INPUT_TOO_LARGE: input ${encodedInput.byteLength} B exceeds ${maxInputBytes} B limit`,
      result: null,
      elapsedNs: 0,
      wasmBytes: 0,
      canonicalBlake3: null,
    };
  }
  const check = verifyKernelStoreEntry({ source }, expectedBlake3);
  if (!check.ok) {
    return {
      ok: false,
      verified: false,
      error: check.error,
      result: null,
      elapsedNs: 0,
      wasmBytes: 0,
      canonicalBlake3: check.canonicalBlake3 || check.computed || null,
    };
  }

  if (useWorker && typeof globalThis.Worker !== 'function') {
    return {
      ok: false,
      verified: true,
      error:
        'E_REMOTE_JOB_WORKER_REQUIRED: terminable Web Worker capability is unavailable; refusing unbounded direct execution',
      result: null,
      elapsedNs: 0,
      wasmBytes: 0,
      canonicalBlake3: check.canonicalBlake3,
    };
  }

  const runOut = useWorker
    ? await runInTerminableWorker({
        source,
        inputText,
        maxInputBytes,
        maxOutputBytes,
        deadlineMs,
      })
    : await runSandboxedWasmJob({
        source,
        inputText,
        maxInputBytes,
        maxOutputBytes,
      });

  if (!runOut.ok) {
    return {
      ok: false,
      verified: true,
      error: runOut.error || 'E_REMOTE_JOB_EXEC_FAILED',
      result: null,
      elapsedNs: Number(runOut.elapsedNs || 0),
      wasmBytes: Number(runOut.wasmBytes || 0),
      canonicalBlake3: check.canonicalBlake3,
    };
  }

  return {
    ok: true,
    verified: true,
    fnName: runOut.fnName,
    result: runOut.result,
    elapsedNs: Number(runOut.elapsedNs || 1),
    wasmBytes: Number(runOut.wasmBytes || 0),
    canonicalBlake3: check.canonicalBlake3,
  };
}

/**
 * Real Multi-Device Room Cluster Peer.
 * Connects over BOTH a WebSocket room relay (`/ws/room/<roomId>`) and local
 * `BroadcastChannel('noble-mesh-room-' + roomId)` with zero simulated/fake peers.
 */
export class RoomClusterPeer {
  constructor({
    roomId,
    wsUrl = null,
    mandelbrotSource = null,
    mandelbrotBlake3 = null,
    platform = detectPlatformLabel(),
    allowRemoteCustomCode = false,
    onEvent = null,
    useBroadcastChannel = true,
  }) {
    this.roomId = roomId;
    this.wsUrl = wsUrl;
    this.platform = sanitizeDeviceLabel(platform, 'Local Device');
    this.allowRemoteCustomCode = Boolean(allowRemoteCustomCode);
    this.onEvent = typeof onEvent === 'function' ? onEvent : () => {};
    this.useBroadcastChannel = useBroadcastChannel;
    this.identity = generatePeerEndpointId();
    this.mandelbrotSource = mandelbrotSource;
    this.mandelbrotBlake3 = mandelbrotBlake3 || (mandelbrotSource ? computeAlphaNormalizedBlake3(mandelbrotSource).canonicalBlake3 : null);
    this._mandelbrotCache = new Map();
    this.localMpixelsPerSec = 0;
    this.localTilesExecuted = 0;

    this.peers = new Map();
    this._nextColorSlot = 1;
    this.channel = null;
    this.ws = null;
    this.relayConnected = false;
    this._pingTimer = null;
    this._pendingTiles = new Map();
    this._pendingExecs = new Map();
    this._jobSeq = 0;
    this._localJobGrants = new Map();
    this._grantSeq = 0;
    this._activeRemoteJobs = new Map();
    this._tileWorker = null;
    this._tileWorkerPending = new Map();
    this._tileWorkerSeq = 0;
  }

  _setMandelbrotCache(hash, worker) {
    if (this._mandelbrotCache.has(hash)) {
      this._mandelbrotCache.delete(hash);
    } else if (this._mandelbrotCache.size >= TILE_RENDER_LIMITS.maxCacheEntries) {
      const oldestKey = this._mandelbrotCache.keys().next().value;
      if (oldestKey !== undefined) {
        this._mandelbrotCache.delete(oldestKey);
      }
    }
    this._mandelbrotCache.set(hash, worker);
  }

  _resetTileWorker(reason) {
    const w = this._tileWorker;
    this._tileWorker = null;
    if (w) {
      try {
        w.terminate();
      } catch {
        /* ignore */
      }
    }
    for (const [id, entry] of this._tileWorkerPending.entries()) {
      clearTimeout(entry.timer);
      this._tileWorkerPending.delete(id);
      entry.reject(new Error(reason));
    }
  }

  _renderPinnedTileInWorker(source, tileParams, deadlineMs = TILE_RENDER_LIMITS.deadlineMs) {
    return new Promise((resolve, reject) => {
      if (!this._tileWorker) {
        try {
          const w = new globalThis.Worker(new URL('./wasm-job-worker.mjs', import.meta.url), {
            type: 'module',
          });
          if (typeof w.unref === 'function') w.unref();
          w.onmessage = (ev) => {
            const data = ev?.data;
            const jobId = data?.jobId;
            const pending = this._tileWorkerPending.get(jobId);
            if (!pending) return;
            clearTimeout(pending.timer);
            this._tileWorkerPending.delete(jobId);
            if (!data.ok) {
              pending.reject(new Error(data.error || 'E_TILE_WORKER_FAILED'));
              return;
            }
            pending.resolve({
              rgba: data.rgba instanceof Uint8Array ? data.rgba : new Uint8Array(data.rgba),
              totalIters: BigInt(data.totalIters || '0'),
              elapsedMs: Number(data.elapsedMs || 0),
            });
          };
          w.onerror = (err) => {
            this._resetTileWorker(`E_TILE_WORKER_ERROR: ${String(err?.message || err)}`);
          };
          this._tileWorker = w;
        } catch (err) {
          reject(new Error(`E_TILE_WORKER_INIT_FAILED: ${String(err?.message || err)}`));
          return;
        }
      }
      const jobId = `tile-${++this._tileWorkerSeq}`;
      const timer = setTimeout(() => {
        if (!this._tileWorkerPending.has(jobId)) return;
        this._resetTileWorker(`E_TILE_DEADLINE_EXCEEDED: tile worker terminated after ${deadlineMs} ms`);
      }, Math.max(1, Number(deadlineMs) || TILE_RENDER_LIMITS.deadlineMs));
      this._tileWorkerPending.set(jobId, { resolve, reject, timer });
      this._tileWorker.postMessage({
        mode: 'mandelbrot_tile',
        jobId,
        source,
        ...tileParams,
      });
    });
  }

  /**
   * Issues a locally owned, bounded JobGrant authorizing a specific remote peer
   * (or explicit wildcard '*' for UI room toggle) to execute ONE exact canonical
   * BLAKE3 `.nssa` program within strict source/input/output/deadline/concurrency
   * and remaining-use budgets. A peer-supplied BLAKE3 hash establishes identity,
   * NEVER authority.
   */
  issueLocalJobGrant({
    peerId = null,
    codeBlake3,
    maxSourceBytes = DEFAULT_JOB_GRANT_LIMITS.maxSourceBytes,
    maxInputBytes = DEFAULT_JOB_GRANT_LIMITS.maxInputBytes,
    maxOutputBytes = DEFAULT_JOB_GRANT_LIMITS.maxOutputBytes,
    deadlineMs = DEFAULT_JOB_GRANT_LIMITS.deadlineMs,
    maxConcurrentPerPeer = DEFAULT_JOB_GRANT_LIMITS.maxConcurrentPerPeer,
    maxUses = DEFAULT_JOB_GRANT_LIMITS.maxUses,
    ttlMs = DEFAULT_JOB_GRANT_LIMITS.ttlMs,
  }) {
    const cleanHash = String(codeBlake3 || '').trim().toLowerCase();
    if (!/^[0-9a-f]{64}$/.test(cleanHash)) {
      throw new Error('E_INVALID_JOB_GRANT: codeBlake3 must be a 64-hex BLAKE3 digest');
    }
    const grantId = `grant-${++this._grantSeq}-${Date.now()}`;
    const grant = {
      grantId,
      peerId: peerId ? String(peerId) : null,
      codeBlake3: cleanHash,
      maxSourceBytes: Math.max(1, Number(maxSourceBytes) || DEFAULT_JOB_GRANT_LIMITS.maxSourceBytes),
      maxInputBytes: Math.min(65536, Math.max(1, Number(maxInputBytes) || DEFAULT_JOB_GRANT_LIMITS.maxInputBytes)),
      maxOutputBytes: Math.max(1, Number(maxOutputBytes) || DEFAULT_JOB_GRANT_LIMITS.maxOutputBytes),
      deadlineMs: Math.max(1, Number(deadlineMs) || DEFAULT_JOB_GRANT_LIMITS.deadlineMs),
      maxConcurrentPerPeer: Math.max(1, Number(maxConcurrentPerPeer) || DEFAULT_JOB_GRANT_LIMITS.maxConcurrentPerPeer),
      maxUses: Math.max(1, Number(maxUses) || DEFAULT_JOB_GRANT_LIMITS.maxUses),
      remainingUses: Math.max(1, Number(maxUses) || DEFAULT_JOB_GRANT_LIMITS.maxUses),
      issuedAt: Date.now(),
      expiresAt: Date.now() + Math.max(1, Number(ttlMs) || DEFAULT_JOB_GRANT_LIMITS.ttlMs),
      revoked: false,
    };
    this._localJobGrants.set(grantId, grant);
    return grant;
  }

  revokeLocalJobGrant(grantId) {
    const grant = this._localJobGrants.get(grantId);
    if (!grant) return false;
    grant.revoked = true;
    this._localJobGrants.delete(grantId);
    return true;
  }

  listLocalJobGrants() {
    const now = Date.now();
    const out = [];
    for (const grant of this._localJobGrants.values()) {
      if (!grant.revoked && grant.remainingUses > 0 && now <= grant.expiresAt) {
        out.push({ ...grant });
      }
    }
    return out;
  }

  _findMatchingLocalJobGrant(fromPeerId, computedBlake3) {
    const now = Date.now();
    for (const grant of this._localJobGrants.values()) {
      if (grant.revoked || grant.remainingUses <= 0 || now > grant.expiresAt) {
        continue;
      }
      if (grant.codeBlake3 !== computedBlake3) {
        continue;
      }
      if (grant.peerId !== null && grant.peerId !== '*' && grant.peerId !== fromPeerId) {
        continue;
      }
      return grant;
    }
    return null;
  }

  /**
   * Executes a remote custom `.nssa` job strictly under local opt-in + locally
   * issued JobGrant + source/input/output/concurrency bounds.
   */
  async executeGrantedCustomJob({
    fromPeerId,
    source,
    expectedBlake3,
    inputText = 'noble-mesh',
  }) {
    if (!this.allowRemoteCustomCode) {
      return {
        ok: false,
        verified: false,
        error: 'E_REMOTE_CODE_NOT_OPTED_IN: remote custom .nssa execution is disabled on this peer',
        result: null,
        elapsedNs: 0,
        wasmBytes: 0,
        canonicalBlake3: null,
      };
    }

    // Enforce hard pre-hash source-size cap BEFORE canonicalization or BLAKE3 hashing
    // so oversized remote payloads cannot burn CPU prior to grant/size rejection.
    const preHashSrcBytes = new TextEncoder().encode(String(source ?? '')).byteLength;
    if (preHashSrcBytes > DEFAULT_JOB_GRANT_LIMITS.maxSourceBytes) {
      return {
        ok: false,
        verified: false,
        error: `E_REMOTE_JOB_SOURCE_TOO_LARGE: source ${preHashSrcBytes} B exceeds hard pre-hash limit ${DEFAULT_JOB_GRANT_LIMITS.maxSourceBytes} B`,
        result: null,
        elapsedNs: 0,
        wasmBytes: 0,
        canonicalBlake3: null,
      };
    }

    // Recompute canonical BLAKE3 locally BEFORE checking grants or compiling.
    const check = verifyKernelStoreEntry({ source }, expectedBlake3);
    if (!check.ok) {
      return {
        ok: false,
        verified: false,
        error: check.error,
        result: null,
        elapsedNs: 0,
        wasmBytes: 0,
        canonicalBlake3: check.canonicalBlake3 || check.computed || null,
      };
    }

    const computedBlake3 = check.canonicalBlake3;
    const grant = this._findMatchingLocalJobGrant(fromPeerId, computedBlake3);
    if (!grant) {
      return {
        ok: false,
        verified: false,
        error: `E_REMOTE_JOB_NO_GRANT: no active local JobGrant for peer ${String(fromPeerId || '').slice(0, 12)} and code ${computedBlake3.slice(0, 16)}`,
        result: null,
        elapsedNs: 0,
        wasmBytes: 0,
        canonicalBlake3: computedBlake3,
      };
    }

    const srcBytes = new TextEncoder().encode(String(source ?? '')).byteLength;
    if (srcBytes > grant.maxSourceBytes) {
      return {
        ok: false,
        verified: false,
        error: `E_REMOTE_JOB_SOURCE_TOO_LARGE: source ${srcBytes} B exceeds grant limit ${grant.maxSourceBytes} B`,
        result: null,
        elapsedNs: 0,
        wasmBytes: 0,
        canonicalBlake3: computedBlake3,
      };
    }

    const encodedInput = new TextEncoder().encode(String(inputText ?? ''));
    if (encodedInput.byteLength > grant.maxInputBytes) {
      return {
        ok: false,
        verified: false,
        error: `E_REMOTE_JOB_INPUT_TOO_LARGE: input ${encodedInput.byteLength} B exceeds grant limit ${grant.maxInputBytes} B`,
        result: null,
        elapsedNs: 0,
        wasmBytes: 0,
        canonicalBlake3: computedBlake3,
      };
    }

    const peerKey = String(fromPeerId || 'unknown');
    const active = this._activeRemoteJobs.get(peerKey) || 0;
    if (active >= grant.maxConcurrentPerPeer) {
      return {
        ok: false,
        verified: false,
        error: `E_REMOTE_JOB_CONCURRENCY_LIMIT: peer ${peerKey.slice(0, 12)} has ${active} active jobs (limit ${grant.maxConcurrentPerPeer})`,
        result: null,
        elapsedNs: 0,
        wasmBytes: 0,
        canonicalBlake3: computedBlake3,
      };
    }

    grant.remainingUses -= 1;
    this._activeRemoteJobs.set(peerKey, active + 1);
    try {
      return await executeVerifiedCustomNssa({
        source,
        expectedBlake3: computedBlake3,
        inputText,
        maxSourceBytes: grant.maxSourceBytes,
        maxInputBytes: grant.maxInputBytes,
        maxOutputBytes: grant.maxOutputBytes,
        deadlineMs: grant.deadlineMs,
      });
    } finally {
      const cur = this._activeRemoteJobs.get(peerKey) || 1;
      if (cur <= 1) {
        this._activeRemoteJobs.delete(peerKey);
      } else {
        this._activeRemoteJobs.set(peerKey, cur - 1);
      }
    }
  }

  async initLocalMandelbrot(source = this.mandelbrotSource, expectedBlake3 = this.mandelbrotBlake3) {
    if (!source) return null;
    const hash = expectedBlake3 || computeAlphaNormalizedBlake3(source).canonicalBlake3;
    this.mandelbrotSource = source;
    this.mandelbrotBlake3 = hash;
    let worker = this._mandelbrotCache.get(hash);
    if (!worker) {
      worker = await MandelbrotWasmWorker.fromVerifiedSource(source, hash);
      this._setMandelbrotCache(hash, worker);
    }
    this.localMpixelsPerSec = worker.benchmarkMpixelsPerSec();
    return worker;
  }

  start() {
    if (this.useBroadcastChannel && typeof globalThis.BroadcastChannel === 'function') {
      this.channel = new globalThis.BroadcastChannel(`noble-mesh-room-${this.roomId}`);
      this.channel.onmessage = (ev) => this._handleEnvelope(ev.data, 'tab');
    }
    if (this.wsUrl && typeof globalThis.WebSocket === 'function') {
      this._connectWs(this.wsUrl);
    }
    this._sendAll({
      type: 'HELLO',
      platform: this.platform,
      mpixels: this.localMpixelsPerSec,
    });
    this._pingTimer = setInterval(() => {
      this._prunePeers();
      this._sendAll({ type: 'PING', sentAt: Date.now() });
    }, 3000);
    this._emitRoster();
  }

  stop() {
    if (this._pingTimer) {
      clearInterval(this._pingTimer);
      this._pingTimer = null;
    }
    this._sendAll({ type: 'BYE' });
    if (this.channel) {
      try { this.channel.close(); } catch { /* ignore */ }
      this.channel = null;
    }
    if (this.ws) {
      try { this.ws.close(); } catch { /* ignore */ }
      this.ws = null;
    }
    this._resetTileWorker('E_TILE_PEER_STOPPED: peer stopped');
    this.relayConnected = false;
  }

  _connectWs(url) {
    try {
      const ws = new globalThis.WebSocket(url);
      this.ws = ws;
      ws.onopen = () => {
        this.relayConnected = true;
        this.onEvent({ type: 'RELAY_STATUS', connected: true, wsUrl: url });
        this._sendWs({
          type: 'HELLO',
          platform: this.platform,
          mpixels: this.localMpixelsPerSec,
        });
      };
      ws.onmessage = (ev) => {
        try {
          const msg = JSON.parse(String(ev.data));
          this._handleEnvelope(msg, 'ws');
        } catch {
          // ignore malformed frames
        }
      };
      ws.onerror = () => {
        if (this.relayConnected) {
          this.relayConnected = false;
          this.onEvent({ type: 'RELAY_STATUS', connected: false, wsUrl: url });
        }
      };
      ws.onclose = () => {
        this.relayConnected = false;
        this.onEvent({ type: 'RELAY_STATUS', connected: false, wsUrl: url });
      };
    } catch {
      this.relayConnected = false;
      this.onEvent({ type: 'RELAY_STATUS', connected: false, wsUrl: url });
    }
  }

  _wrap(body) {
    return {
      ...body,
      roomId: this.roomId,
      from: this.identity.endpointId,
      shortId: this.identity.shortId,
      ts: Date.now(),
    };
  }

  _sendTab(body) {
    if (!this.channel) return;
    try {
      this.channel.postMessage(this._wrap(body));
    } catch {
      // ignore closed channel
    }
  }

  _sendWs(body) {
    if (!this.ws || this.ws.readyState !== 1) return;
    try {
      this.ws.send(JSON.stringify(this._wrap(body)));
    } catch {
      // ignore closed socket
    }
  }

  _sendAll(body) {
    this._sendTab(body);
    this._sendWs(body);
  }

  getRoster() {
    const selfEntry = {
      endpointId: this.identity.endpointId,
      shortId: this.identity.shortId,
      isSelf: true,
      platform: this.platform,
      transport: 'local',
      rttMs: 0,
      mpixels: this.localMpixelsPerSec,
      tilesExecuted: this.localTilesExecuted,
      palette: NODE_PALETTE[0],
    };
    const remotes = Array.from(this.peers.values());
    return [selfEntry, ...remotes];
  }

  _emitRoster() {
    this.onEvent({ type: 'ROSTER_UPDATED', roster: this.getRoster() });
  }

  _prunePeers() {
    const cutoff = Date.now() - 12000;
    let changed = false;
    for (const [id, info] of this.peers.entries()) {
      if (info.lastSeen < cutoff) {
        this.peers.delete(id);
        this._failoverPeerTiles(id);
        changed = true;
      }
    }
    if (changed) this._emitRoster();
  }

  setAllowRemoteCustomCode(enabled) {
    this.allowRemoteCustomCode = Boolean(enabled);
  }

  _upsertPeer(msg, transport) {
    if (!msg.from || msg.from === this.identity.endpointId) return null;
    const existing = this.peers.get(msg.from);
    if (existing) {
      existing.lastSeen = Date.now();
      if (msg.platform) existing.platform = sanitizeDeviceLabel(msg.platform, existing.platform);
      if (typeof msg.mpixels === 'number' && msg.mpixels > 0) existing.mpixels = msg.mpixels;
      if (transport === 'ws' || existing.transport !== 'ws') existing.transport = transport;
      return existing;
    }
    const slot = this._nextColorSlot++;
    const palette = NODE_PALETTE[slot % NODE_PALETTE.length];
    const peer = {
      endpointId: msg.from,
      shortId: msg.shortId || String(msg.from).slice(0, 12),
      isSelf: false,
      platform: sanitizeDeviceLabel(msg.platform, 'Remote Device'),
      transport,
      rttMs: null,
      mpixels: typeof msg.mpixels === 'number' ? msg.mpixels : 0,
      tilesExecuted: 0,
      palette: { ...palette, label: `Node ${slot + 1}` },
      lastSeen: Date.now(),
    };
    this.peers.set(msg.from, peer);
    this._emitRoster();
    return peer;
  }

  async _handleEnvelope(msg, transport) {
    if (!msg || typeof msg !== 'object') return;
    if (msg.from === this.identity.endpointId) return;
    if (msg.roomId && msg.roomId !== this.roomId) return;

    if (msg.type === 'BYE') {
      if (this.peers.delete(msg.from)) {
        this._failoverPeerTiles(msg.from);
        this._emitRoster();
      }
      return;
    }

    const peer = this._upsertPeer(msg, transport);

    if (msg.type === 'HELLO') {
      this._sendAll({
        type: 'HELLO_ACK',
        to: msg.from,
        platform: this.platform,
        mpixels: this.localMpixelsPerSec,
      });
      this._sendAll({ type: 'PING', to: msg.from, sentAt: Date.now() });
    } else if (msg.type === 'HELLO_ACK') {
      if (!msg.to || msg.to === this.identity.endpointId) {
        this._sendAll({ type: 'PING', to: msg.from, sentAt: Date.now() });
      }
    } else if (msg.type === 'PING') {
      if (!msg.to || msg.to === this.identity.endpointId) {
        this._sendAll({ type: 'PONG', to: msg.from, sentAt: msg.sentAt });
      }
    } else if (msg.type === 'PONG') {
      if (msg.to === this.identity.endpointId && peer && typeof msg.sentAt === 'number') {
        peer.rttMs = Math.max(0, Date.now() - msg.sentAt);
        this._emitRoster();
      }
    } else if (msg.type === 'TILE_REQ') {
      if (msg.to !== this.identity.endpointId) return;
      try {
        const tileParams = validateTileRequestParams({
          x0Q16: msg.x0Q16,
          y0Q16: msg.y0Q16,
          dxQ16: msg.dxQ16,
          dyQ16: msg.dyQ16,
          tileW: msg.tileW,
          tileH: msg.tileH,
          maxIter: msg.maxIter,
          nodeColorId: msg.nodeColorId || 0,
        });

        const reqHash = String(msg.mandelbrotBlake3 || '').trim().toLowerCase();
        const matchesPinned = Boolean(
          this.mandelbrotSource && this.mandelbrotBlake3 && reqHash === this.mandelbrotBlake3,
        );

        let rendered;
        if (matchesPinned) {
          // NEVER compile remote msg.mandelbrotSource: always run ONLY our local pinned this.mandelbrotSource.
          if (typeof globalThis.Worker === 'function') {
            rendered = await this._renderPinnedTileInWorker(
              this.mandelbrotSource,
              tileParams,
              TILE_RENDER_LIMITS.deadlineMs,
            );
          } else {
            let worker = this._mandelbrotCache.get(this.mandelbrotBlake3);
            if (!worker) {
              worker = await MandelbrotWasmWorker.fromVerifiedSource(
                this.mandelbrotSource,
                this.mandelbrotBlake3,
              );
              this._setMandelbrotCache(this.mandelbrotBlake3, worker);
            }
            rendered = worker.renderTile(tileParams);
          }
        } else {
          // Non-pinned remote tile kernel requires explicit opt-in + active local JobGrant + terminable Worker.
          if (!this.allowRemoteCustomCode) {
            throw new Error(
              'E_TILE_UNTRUSTED_KERNEL: TILE_REQ hash does not match local pinned mandelbrotBlake3',
            );
          }
          const preHashSrcBytes = new TextEncoder().encode(String(msg.mandelbrotSource ?? '')).byteLength;
          if (preHashSrcBytes > DEFAULT_JOB_GRANT_LIMITS.maxSourceBytes) {
            throw new Error(
              `E_REMOTE_JOB_SOURCE_TOO_LARGE: source ${preHashSrcBytes} B exceeds hard pre-hash limit ${DEFAULT_JOB_GRANT_LIMITS.maxSourceBytes} B`,
            );
          }
          const check = verifyKernelStoreEntry({ source: msg.mandelbrotSource }, reqHash);
          if (!check.ok) {
            throw new Error(check.error);
          }
          const grant = this._findMatchingLocalJobGrant(msg.from, check.canonicalBlake3);
          if (!grant) {
            throw new Error(
              `E_TILE_UNTRUSTED_KERNEL: no active local JobGrant for peer ${String(msg.from || '').slice(0, 12)} and tile kernel ${check.canonicalBlake3.slice(0, 16)}`,
            );
          }
          if (preHashSrcBytes > grant.maxSourceBytes) {
            throw new Error(
              `E_REMOTE_JOB_SOURCE_TOO_LARGE: source ${preHashSrcBytes} B exceeds grant limit ${grant.maxSourceBytes} B`,
            );
          }
          if (typeof globalThis.Worker !== 'function') {
            throw new Error(
              'E_REMOTE_JOB_WORKER_REQUIRED: terminable Web Worker capability is unavailable for granted remote tile',
            );
          }
          const peerKey = String(msg.from || 'unknown');
          const active = this._activeRemoteJobs.get(peerKey) || 0;
          if (active >= grant.maxConcurrentPerPeer) {
            throw new Error(
              `E_REMOTE_JOB_CONCURRENCY_LIMIT: peer ${peerKey.slice(0, 12)} has ${active} active jobs (limit ${grant.maxConcurrentPerPeer})`,
            );
          }
          grant.remainingUses -= 1;
          this._activeRemoteJobs.set(peerKey, active + 1);
          try {
            const workerOut = await runMandelbrotTileInTerminableWorker({
              source: msg.mandelbrotSource,
              tileParams,
              deadlineMs: grant.deadlineMs,
            });
            if (!workerOut.ok) {
              throw new Error(workerOut.error || 'E_TILE_WORKER_FAILED');
            }
            rendered = workerOut;
          } finally {
            const cur = this._activeRemoteJobs.get(peerKey) || 1;
            if (cur <= 1) {
              this._activeRemoteJobs.delete(peerKey);
            } else {
              this._activeRemoteJobs.set(peerKey, cur - 1);
            }
          }
        }

        this.localTilesExecuted += 1;
        this._sendAll({
          type: 'TILE_RES',
          to: msg.from,
          jobId: msg.jobId,
          tileIdx: msg.tileIdx,
          rgbaB64: bytesToBase64(rendered.rgba),
          totalIters: String(rendered.totalIters),
          elapsedMs: rendered.elapsedMs,
        });
        this._emitRoster();
      } catch (err) {
        this._sendAll({
          type: 'TILE_RES',
          to: msg.from,
          jobId: msg.jobId,
          tileIdx: msg.tileIdx,
          error: String(err?.message || err),
        });
      }
    } else if (msg.type === 'TILE_RES') {
      if (msg.to !== this.identity.endpointId) return;
      const key = `${msg.jobId}:${msg.tileIdx}`;
      const pending = this._pendingTiles.get(key);
      if (!pending) return;
      clearTimeout(pending.timer);
      this._pendingTiles.delete(key);
      if (msg.error) {
        pending.reject(new Error(msg.error));
      } else {
        if (peer) {
          peer.tilesExecuted += 1;
          this._emitRoster();
        }
        pending.resolve({
          rgba: base64ToBytes(msg.rgbaB64),
          totalIters: BigInt(msg.totalIters || '0'),
          elapsedMs: Number(msg.elapsedMs || 0),
          workerId: msg.from,
        });
      }
    } else if (msg.type === 'EXEC_NSSA_REQ') {
      const execRes = await this.executeGrantedCustomJob({
        fromPeerId: msg.from,
        source: msg.source,
        expectedBlake3: msg.expectedBlake3,
        inputText: msg.inputText,
      });
      this._sendAll({
        type: 'EXEC_NSSA_RES',
        to: msg.from,
        execId: msg.execId,
        platform: this.platform,
        ...execRes,
      });
    } else if (msg.type === 'EXEC_NSSA_RES') {
      if (msg.to !== this.identity.endpointId) return;
      const collector = this._pendingExecs.get(msg.execId);
      if (collector) {
        collector.onResponse({
          endpointId: msg.from,
          shortId: msg.shortId || String(msg.from).slice(0, 12),
          platform: sanitizeDeviceLabel(msg.platform || (peer ? peer.platform : ''), 'Remote Device'),
          palette: peer ? peer.palette : NODE_PALETTE[1],
          ok: Boolean(msg.ok),
          verified: Boolean(msg.verified),
          result: msg.result,
          error: msg.error || null,
          elapsedNs: Number(msg.elapsedNs || 0),
          wasmBytes: Number(msg.wasmBytes || 0),
        });
      }
    }
  }

  _failoverPeerTiles(peerId) {
    for (const [key, pending] of this._pendingTiles.entries()) {
      if (pending.assignedPeerId === peerId) {
        clearTimeout(pending.timer);
        this._pendingTiles.delete(key);
        pending.reject(new Error(`Peer ${peerId.slice(0, 12)} disconnected mid-render`));
      }
    }
  }

  /**
   * Splits a Mandelbrot frame (default 512x320 = 40 tiles of 64x64) across ALL
   * real connected devices with automatic 1.5s timeout + disconnect failover.
   */
  async renderMandelbrotFrame({
    cx = -0.5,
    cy = 0.0,
    scale = 3.0,
    width = 512,
    height = 320,
    tileW = 64,
    tileH = 64,
    maxIter = 80,
    tileTimeoutMs = 1500,
    onTile = null,
  } = {}) {
    const localWorker = await this.initLocalMandelbrot();
    if (!localWorker) {
      throw new Error('Mandelbrot worker not initialized');
    }
    const jobId = `job-${++this._jobSeq}-${Date.now()}`;
    const cols = Math.floor(width / tileW);
    const rows = Math.floor(height / tileH);
    const totalTiles = cols * rows;
    const aspect = height / width;
    const spanX = scale;
    const spanY = scale * aspect;
    const minX = cx - spanX / 2;
    const minY = cy - spanY / 2;
    const dx = spanX / width;
    const dy = spanY / height;
    const dxQ16 = Math.round(dx * 65536);
    const dyQ16 = Math.round(dy * 65536);

    const roster = this.getRoster();
    const t0 = performance.now();
    let localTiles = 0;
    let remoteTiles = 0;
    let failoverCount = 0;
    const perNodeCounts = new Map();
    for (const node of roster) perNodeCounts.set(node.endpointId, 0);

    const executeLocalTile = (tile) => {
      const rendered = localWorker.renderTile({
        x0Q16: tile.x0Q16,
        y0Q16: tile.y0Q16,
        dxQ16,
        dyQ16,
        tileW,
        tileH,
        maxIter,
        nodeColorId: 0,
      });
      this.localTilesExecuted += 1;
      localTiles += 1;
      perNodeCounts.set(this.identity.endpointId, (perNodeCounts.get(this.identity.endpointId) || 0) + 1);
      const out = {
        ...tile,
        rgba: rendered.rgba,
        totalIters: rendered.totalIters,
        elapsedMs: rendered.elapsedMs,
        workerId: this.identity.endpointId,
        palette: NODE_PALETTE[0],
        isRemote: false,
      };
      if (typeof onTile === 'function') onTile(out);
      return out;
    };

    const dispatchRemoteTile = (tile, targetPeer) => {
      return new Promise((resolve, reject) => {
        const key = `${jobId}:${tile.tileIdx}`;
        const timer = setTimeout(() => {
          this._pendingTiles.delete(key);
          reject(new Error(`Tile ${tile.tileIdx} timed out on ${targetPeer.shortId}`));
        }, tileTimeoutMs);
        this._pendingTiles.set(key, {
          assignedPeerId: targetPeer.endpointId,
          timer,
          resolve,
          reject,
        });
        this._sendAll({
          type: 'TILE_REQ',
          to: targetPeer.endpointId,
          jobId,
          tileIdx: tile.tileIdx,
          col: tile.col,
          row: tile.row,
          x0Q16: tile.x0Q16,
          y0Q16: tile.y0Q16,
          dxQ16,
          dyQ16,
          tileW,
          tileH,
          maxIter,
          nodeColorId: targetPeer.palette.index,
          mandelbrotSource: this.mandelbrotSource,
          mandelbrotBlake3: this.mandelbrotBlake3,
        });
      });
    };

    const tiles = [];
    for (let row = 0; row < rows; row++) {
      for (let col = 0; col < cols; col++) {
        const tileIdx = row * cols + col;
        const x0 = minX + col * tileW * dx;
        const y0 = minY + row * tileH * dy;
        tiles.push({
          tileIdx,
          col,
          row,
          px: col * tileW,
          py: row * tileH,
          tileW,
          tileH,
          x0Q16: Math.round(x0 * 65536),
          y0Q16: Math.round(y0 * 65536),
        });
      }
    }

    const tasks = tiles.map(async (tile, idx) => {
      const target = roster[idx % roster.length];
      if (target.isSelf) {
        return executeLocalTile(tile);
      }
      try {
        const res = await dispatchRemoteTile(tile, target);
        remoteTiles += 1;
        perNodeCounts.set(target.endpointId, (perNodeCounts.get(target.endpointId) || 0) + 1);
        const out = {
          ...tile,
          rgba: res.rgba,
          totalIters: res.totalIters,
          elapsedMs: res.elapsedMs,
          workerId: target.endpointId,
          palette: target.palette,
          isRemote: true,
        };
        if (typeof onTile === 'function') onTile(out);
        return out;
      } catch {
        // Automatic failover to local surviving node: zero blank tiles.
        failoverCount += 1;
        return executeLocalTile(tile);
      }
    });

    const completed = await Promise.all(tasks);
    const elapsedMs = performance.now() - t0;
    this._emitRoster();
    return {
      jobId,
      totalTiles,
      completedTiles: completed.length,
      localTiles,
      remoteTiles,
      failoverCount,
      elapsedMs,
      perNodeCounts,
    };
  }

  /**
   * Broadcasts user-edited `.nssa` source + canonical BLAKE3 hash to all connected
   * real devices. Every peer verifies BLAKE3 BEFORE compiling to wasm32.
   */
  async runCustomNssaAcrossCluster({
    source,
    expectedBlake3 = null,
    inputText = 'noble-mesh',
    tamper = false,
    timeoutMs = 2500,
  }) {
    const canonical = expectedBlake3 || computeAlphaNormalizedBlake3(source).canonicalBlake3;
    let wireSource = source;
    if (tamper) {
      wireSource = source.includes('i64.add')
        ? source.replace('i64.add', 'i64.sub')
        : source.includes('i64.mul')
          ? source.replace('i64.mul', 'i64.xor')
          : `${source}\n// tamper-bit\nret 999\n`;
    }

    const localRes = await executeVerifiedCustomNssa({
      source: wireSource,
      expectedBlake3: canonical,
      inputText,
    });
    const results = [
      {
        endpointId: this.identity.endpointId,
        shortId: this.identity.shortId,
        platform: `${this.platform} (This device)`,
        palette: NODE_PALETTE[0],
        ...localRes,
      },
    ];

    const remoteIds = Array.from(this.peers.keys());
    if (remoteIds.length === 0) {
      return { canonicalBlake3: canonical, tampered: tamper, results };
    }

    const execId = `exec-${++this._jobSeq}-${Date.now()}`;
    await new Promise((resolve) => {
      const received = new Set();
      const timer = setTimeout(() => {
        this._pendingExecs.delete(execId);
        resolve();
      }, timeoutMs);
      this._pendingExecs.set(execId, {
        onResponse: (row) => {
          if (received.has(row.endpointId)) return;
          received.add(row.endpointId);
          results.push(row);
          if (received.size >= remoteIds.length) {
            clearTimeout(timer);
            this._pendingExecs.delete(execId);
            resolve();
          }
        },
      });
      this._sendAll({
        type: 'EXEC_NSSA_REQ',
        execId,
        source: wireSource,
        expectedBlake3: canonical,
        inputText,
      });
    });

    return { canonicalBlake3: canonical, tampered: tamper, results };
  }
}
