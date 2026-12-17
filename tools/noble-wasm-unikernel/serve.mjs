#!/usr/bin/env bun
/**
 * Zero-Dependency Bun HTTP Dev Server for Pure Noble SSA Studio & WASM Unikernel Platform
 *
 * Usage:
 *   bun tools/noble-wasm-unikernel/serve.mjs [--port 8088] [--host 127.0.0.1] [--check]
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { PROGRAMS, computeAlphaNormalizedBlake3 } from './studio.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const MIME_TYPES = {
  '.html': 'text/html; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.wasm': 'application/wasm',
  '.json': 'application/json; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.txt': 'text/plain; charset=utf-8',
  '.nssa': 'text/plain; charset=utf-8',
  '.wat': 'text/plain; charset=utf-8',
};

export const DEV_CSP = [
  "default-src 'self'",
  "script-src 'self' 'unsafe-inline' 'wasm-unsafe-eval'",
  "style-src 'self' 'unsafe-inline'",
  "img-src 'self' data: blob:",
  "worker-src 'self' blob:",
  "connect-src 'self' ws: wss:",
  "object-src 'none'",
  "base-uri 'self'",
  "frame-ancestors 'none'",
  "form-action 'self'",
].join('; ');

const COMMON_HEADERS = {
  'Cache-Control': 'no-store',
  'Cross-Origin-Opener-Policy': 'same-origin',
  'Cross-Origin-Embedder-Policy': 'require-corp',
  'X-Content-Type-Options': 'nosniff',
  'X-Frame-Options': 'DENY',
  'Referrer-Policy': 'no-referrer',
  'Content-Security-Policy': DEV_CSP,
};

/**
 * Build content-addressed BLAKE3 store index over `kernels/*.nssa`.
 * Keys every kernel by BOTH its canonical alpha-normalized BLAKE3 and raw source BLAKE3.
 */
export function buildContentStore(rootDir = __dirname) {
  const byHash = new Map();
  const items = [];
  const kernelsDir = path.join(path.resolve(rootDir), 'kernels');

  for (const prog of PROGRAMS) {
    const filePath = path.join(kernelsDir, prog.kernelFile);
    if (!fs.existsSync(filePath)) continue;
    const source = fs.readFileSync(filePath, 'utf8');
    const id = computeAlphaNormalizedBlake3(source);
    const entry = {
      programId: prog.id,
      kernelFile: prog.kernelFile,
      exportName: prog.exportName,
      canonicalBlake3: id.canonicalBlake3,
      rawSourceBlake3: id.rawSourceBlake3,
      source,
    };
    byHash.set(id.canonicalBlake3, { ...entry, matchKind: 'canonical' });
    if (!byHash.has(id.rawSourceBlake3)) {
      byHash.set(id.rawSourceBlake3, { ...entry, matchKind: 'raw' });
    }
    items.push({
      programId: entry.programId,
      kernelFile: entry.kernelFile,
      exportName: entry.exportName,
      canonicalBlake3: entry.canonicalBlake3,
      rawSourceBlake3: entry.rawSourceBlake3,
    });
  }

  return { byHash, items };
}

function jsonResponse(obj, status = 200, extraHeaders = {}) {
  const body = JSON.stringify(obj, null, 2);
  const bytes = new TextEncoder().encode(body);
  return new Response(bytes, {
    status,
    headers: {
      'Content-Type': 'application/json; charset=utf-8',
      'Content-Length': String(bytes.byteLength),
      ...COMMON_HEADERS,
      ...extraHeaders,
    },
  });
}

export function startDevServer({ host = '127.0.0.1', port = 8088, rootDir = __dirname } = {}) {
  const resolvedRoot = fs.realpathSync(path.resolve(rootDir));
  const store = buildContentStore(resolvedRoot);

  const server = Bun.serve({
    hostname: host,
    port,
    fetch(req) {
      const url = new URL(req.url);
      let reqPath;
      try {
        reqPath = decodeURIComponent(url.pathname);
      } catch {
        return new Response('Bad Request', { status: 400, headers: COMMON_HEADERS });
      }
      if (reqPath.includes('\0') || reqPath.includes('\\')) {
        return new Response('Bad Request', { status: 400, headers: COMMON_HEADERS });
      }

      // Content-addressed BLAKE3 store routes: `/store` and `/store/<blake3>`
      if (reqPath === '/store' || reqPath === '/store/') {
        return jsonResponse({
          schema: 'noble-content-store/v1',
          count: store.items.length,
          items: store.items,
        });
      }
      if (reqPath.startsWith('/store/')) {
        const hash = reqPath.slice('/store/'.length).trim().toLowerCase();
        if (!/^[0-9a-f]{64}$/.test(hash)) {
          return jsonResponse(
            { error: 'Invalid BLAKE3 hash format (expected 64 lowercase hex chars)' },
            400,
          );
        }
        const entry = store.byHash.get(hash);
        if (!entry) {
          return jsonResponse({ error: `Hash not found in store: ${hash}` }, 404);
        }
        return jsonResponse(
          {
            schema: 'noble-content-store-entry/v1',
            requestedHash: hash,
            ...entry,
          },
          200,
          {
            'X-Noble-Canonical-Blake3': entry.canonicalBlake3,
            'X-Noble-Raw-Blake3': entry.rawSourceBlake3,
          },
        );
      }

      if (reqPath.endsWith('/')) reqPath += 'index.html';

      // Strict path traversal & symlink subtree containment guard (`fs.realpathSync`)
      const candidate = path.resolve(resolvedRoot, `.${reqPath}`);
      if (!candidate.startsWith(resolvedRoot + path.sep) && candidate !== resolvedRoot) {
        return new Response('Forbidden', { status: 403, headers: COMMON_HEADERS });
      }
      if (!fs.existsSync(candidate)) {
        return new Response('Not Found', { status: 404, headers: COMMON_HEADERS });
      }
      let candidateReal;
      try {
        candidateReal = fs.realpathSync(candidate);
      } catch {
        return new Response('Not Found', { status: 404, headers: COMMON_HEADERS });
      }
      if (candidateReal !== resolvedRoot && !candidateReal.startsWith(resolvedRoot + path.sep)) {
        return new Response('Forbidden', { status: 403, headers: COMMON_HEADERS });
      }
      if (fs.statSync(candidateReal).isDirectory()) {
        return new Response('Not Found', { status: 404, headers: COMMON_HEADERS });
      }

      const ext = path.extname(candidateReal).toLowerCase();
      const contentType = MIME_TYPES[ext] || 'application/octet-stream';
      const bytes = fs.readFileSync(candidateReal);

      return new Response(bytes, {
        status: 200,
        headers: {
          'Content-Type': contentType,
          'Content-Length': String(bytes.byteLength),
          ...COMMON_HEADERS,
        },
      });
    },
  });

  return server;
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  const portIdx = args.indexOf('--port');
  const hostIdx = args.indexOf('--host');
  const checkMode = args.includes('--check');

  const host = hostIdx >= 0 && args[hostIdx + 1] ? args[hostIdx + 1] : '127.0.0.1';
  const port = checkMode
    ? 0
    : portIdx >= 0 && args[portIdx + 1]
      ? Number.parseInt(args[portIdx + 1], 10)
      : 8088;

  const server = startDevServer({ host, port });
  const baseUrl = `http://${server.hostname}:${server.port}`;

  if (checkMode) {
    try {
      const store = buildContentStore(__dirname);
      const firstHash = store.items[0]?.canonicalBlake3;
      const endpoints = [
        ['/', 'text/html'],
        ['/studio.mjs', 'text/javascript'],
        ['/unikernel.html', 'text/html'],
        ['/noble-vm.mjs', 'text/javascript'],
        ['/nssa-to-wasm.mjs', 'text/javascript'],
        ['/blake3.mjs', 'text/javascript'],
        ['/protocols/resp.mjs', 'text/javascript'],
        ['/noble-kernels.wasm', 'application/wasm'],
        ['/noble-resp.wasm', 'application/wasm'],
        ['/noble-http.wasm', 'application/wasm'],
        ['/store', 'application/json'],
        ...(firstHash ? [[`/store/${firstHash}`, 'application/json']] : []),
        ['/kernels/k1_resp_ctrl_scan.nssa', 'text/plain'],
        ['/kernels/resp_index_lf.nssa', 'text/plain'],
        ['/kernels/fnv1a_hash_u8.nssa', 'text/plain'],
        ['/kernels/rfc1071_cksum_u8.nssa', 'text/plain'],
        ['/kernels/bytes_eq.nssa', 'text/plain'],
      ];
      for (const [ep, expectedMime] of endpoints) {
        const res = await fetch(`${baseUrl}${ep}`);
        const ct = res.headers.get('content-type') || '';
        const buf = await res.arrayBuffer();
        if (res.status !== 200 || !ct.includes(expectedMime) || buf.byteLength === 0) {
          throw new Error(`Check failed for ${ep}: status=${res.status}, ct=${ct}, bytes=${buf.byteLength}`);
        }
        console.log(`[CHECK OK] GET ${ep} -> 200 (${ct}, ${buf.byteLength} bytes)`);
      }
    } finally {
      server.stop(true);
    }
  } else {
    console.log(`Pure Noble SSA Studio & WASM Unikernel Server running on ${baseUrl}`);
    console.log(`  Pure Noble Studio: ${baseUrl}/`);
    console.log(`  Content Store:     ${baseUrl}/store  (or ${baseUrl}/?hash=<blake3>)`);
    console.log(`  Unikernel Demo:    ${baseUrl}/unikernel.html`);
    console.log(`  Studio Module:     ${baseUrl}/studio.mjs`);
    console.log(`  NSSA Compiler:     ${baseUrl}/nssa-to-wasm.mjs`);
    console.log(`  Noble Kernels:     ${baseUrl}/noble-kernels.wasm (5 direct Noble-SSA kernels)`);
    console.log(`  SDK:               ${baseUrl}/noble-vm.mjs`);
    console.log(`  RESP2 Plugin:      ${baseUrl}/protocols/resp.mjs`);
    console.log(`  RESP Guest:        ${baseUrl}/noble-resp.wasm`);
    console.log(`  HTTP Guest:        ${baseUrl}/noble-http.wasm`);
  }
}
