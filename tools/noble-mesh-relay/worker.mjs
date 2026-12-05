/**
 * Noble Mesh Room Relay (Cloudflare Worker + Durable Object WebSocket Hibernation)
 *
 * Pure zero-compute message forwarder for `/ws/room/<roomId>`.
 * Every browser/phone peer verifies BLAKE3 hashes and compiles/executes `.nssa`
 * locally in WebAssembly; this relay only forwards JSON envelopes between peers
 * in the same room.
 */

const MAX_MESSAGE_BYTES = 262144; // 256 KiB cap per frame
const ROOM_ID_RE = /^[a-zA-Z0-9_-]{2,32}$/;

export class MeshRoom {
  constructor(ctx, env) {
    this.ctx = ctx;
    this.env = env;
  }

  async fetch(request) {
    if (request.headers.get('Upgrade')?.toLowerCase() !== 'websocket') {
      return new Response('Expected WebSocket upgrade', { status: 426 });
    }
    const pair = new WebSocketPair();
    const [client, server] = Object.values(pair);
    this.ctx.acceptWebSocket(server);
    return new Response(null, { status: 101, webSocket: client });
  }

  webSocketMessage(ws, message) {
    const raw = typeof message === 'string' ? message : new TextDecoder().decode(message);
    if (raw.length > MAX_MESSAGE_BYTES) return;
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

    const roomId = match[1];
    const id = env.MESH_ROOM.idFromName(roomId);
    const stub = env.MESH_ROOM.get(id);
    return stub.fetch(request);
  },
};
