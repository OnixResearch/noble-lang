/**
 * Noble Mesh Room Relay (Cloudflare Worker + Durable Object WebSocket Hibernation)
 *
 * Pure zero-compute message forwarder for `/ws/room/<roomId>`.
 * Every browser/phone peer verifies BLAKE3 hashes and compiles/executes `.nssa`
 * locally in WebAssembly; this relay only forwards JSON envelopes between peers
 * in the same room.
 */

const MAX_MESSAGE_BYTES = 65536; // 64 KiB UTF-8 wire-byte cap per frame
const MAX_ROOM_SOCKETS = 16;
const RATE_LIMIT_WINDOW_MS = 1000;
const RATE_LIMIT_MAX_MSGS = 60;
const ROOM_ID_RE = /^[a-zA-Z0-9_-]{2,32}$/;
const UTF8_ENCODER = new TextEncoder();

export const DEFAULT_ALLOWED_ORIGINS = Object.freeze([
  'https://noble-lang.org',
  'https://www.noble-lang.org',
]);

export function isAllowedOrigin(origin, env = null) {
  if (typeof origin !== 'string' || origin.trim().length === 0) {
    return false;
  }
  const normalized = origin.trim();
  if (normalized === 'null' || normalized === '*') {
    return false;
  }
  const allowed = new Set(DEFAULT_ALLOWED_ORIGINS);
  if (env && typeof env.ALLOWED_ORIGINS === 'string') {
    for (const rawEntry of env.ALLOWED_ORIGINS.split(',')) {
      const entry = rawEntry.trim();
      if (entry && entry !== '*' && entry !== 'null') {
        allowed.add(entry);
      }
    }
  }
  return allowed.has(normalized);
}

export class MeshRoom {
  constructor(ctx, env) {
    this.ctx = ctx;
    this.env = env;
    this._rateWindows = new WeakMap();
  }

  async fetch(request) {
    if (!isAllowedOrigin(request.headers.get('Origin'), this.env)) {
      return new Response('Forbidden origin', { status: 403 });
    }
    if (request.headers.get('Upgrade')?.toLowerCase() !== 'websocket') {
      return new Response('Expected WebSocket upgrade', { status: 426 });
    }
    if (this.ctx.getWebSockets().length >= MAX_ROOM_SOCKETS) {
      return new Response('Room capacity exceeded', { status: 429 });
    }
    const pair = new WebSocketPair();
    const [client, server] = Object.values(pair);
    this.ctx.acceptWebSocket(server);
    return new Response(null, { status: 101, webSocket: client });
  }

  _allowRate(ws) {
    const now = Date.now();
    let timestamps = this._rateWindows.get(ws);
    if (!timestamps) {
      timestamps = [];
      this._rateWindows.set(ws, timestamps);
    }
    const cutoff = now - RATE_LIMIT_WINDOW_MS;
    while (timestamps.length > 0 && timestamps[0] <= cutoff) {
      timestamps.shift();
    }
    if (timestamps.length >= RATE_LIMIT_MAX_MSGS) {
      return false;
    }
    timestamps.push(now);
    return true;
  }

  webSocketMessage(ws, message) {
    if (!this._allowRate(ws)) return;
    let raw;
    let wireBytes;
    if (typeof message === 'string') {
      raw = message;
      wireBytes = UTF8_ENCODER.encode(raw).byteLength;
    } else {
      wireBytes = message?.byteLength ?? 0;
      if (wireBytes > MAX_MESSAGE_BYTES) return;
      raw = new TextDecoder().decode(message);
    }
    if (wireBytes > MAX_MESSAGE_BYTES) return;
    for (const peer of this.ctx.getWebSockets()) {
      if (peer === ws) continue;
      try {
        peer.send(raw);
      } catch {
        // Ignore dead sockets; Cloudflare cleans them up on close/error.
      }
    }
  }

  webSocketClose(ws) {
    try {
      ws.close(1000, 'closed');
    } catch {
      // ignore
    }
  }

  webSocketError(ws) {
    try {
      ws.close(1011, 'error');
    } catch {
      // ignore
    }
  }
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname === '/ws/health') {
      return new Response(JSON.stringify({ ok: true, service: 'noble-mesh-relay' }), {
        status: 200,
        headers: {
          'content-type': 'application/json; charset=utf-8',
          'cache-control': 'no-store',
        },
      });
    }

    const match = url.pathname.match(/^\/ws\/room\/([a-zA-Z0-9_-]{2,32})$/);
    if (!match || !ROOM_ID_RE.test(match[1])) {
      return new Response('Not Found', { status: 404 });
    }

    if (!isAllowedOrigin(request.headers.get('Origin'), env)) {
      return new Response('Forbidden origin', { status: 403 });
    }

    const roomId = match[1];
    const id = env.MESH_ROOM.idFromName(roomId);
    const stub = env.MESH_ROOM.get(id);
    return stub.fetch(request);
  },
};
