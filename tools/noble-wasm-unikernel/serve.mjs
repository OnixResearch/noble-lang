#!/usr/bin/env bun
/**
 * Zero-Dependency Bun HTTP Dev Server for Noble Browser WASM Unikernel Platform
 *
 * Usage:
 *   bun tools/noble-wasm-unikernel/serve.mjs [--port 8088] [--host 127.0.0.1] [--check]
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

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

export function startDevServer({ host = '127.0.0.1', port = 8088, rootDir = __dirname } = {}) {
  const resolvedRoot = path.resolve(rootDir);

  const server = Bun.serve({
    hostname: host,
    port,
    fetch(req) {
      const url = new URL(req.url);
      let reqPath = decodeURIComponent(url.pathname);
      if (reqPath === '/') reqPath = '/index.html';

      // Strict path traversal guard
      const candidate = path.resolve(resolvedRoot, `.${reqPath}`);
      if (!candidate.startsWith(resolvedRoot + path.sep) && candidate !== resolvedRoot) {
        return new Response('Forbidden', { status: 403 });
      }
      if (!fs.existsSync(candidate) || fs.statSync(candidate).isDirectory()) {
        return new Response('Not Found', { status: 404 });
      }

      const ext = path.extname(candidate).toLowerCase();
      const contentType = MIME_TYPES[ext] || 'application/octet-stream';
      const bytes = fs.readFileSync(candidate);

      return new Response(bytes, {
        status: 200,
        headers: {
          'Content-Type': contentType,
          'Content-Length': String(bytes.byteLength),
          'Cache-Control': 'no-store',
          'Cross-Origin-Opener-Policy': 'same-origin',
          'Cross-Origin-Embedder-Policy': 'require-corp',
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
      const endpoints = [
        ['/', 'text/html'],
        ['/noble-vm.mjs', 'text/javascript'],
        ['/nssa-to-wasm.mjs', 'text/javascript'],
        ['/protocols/resp.mjs', 'text/javascript'],
        ['/noble-kernels.wasm', 'application/wasm'],
        ['/noble-resp.wasm', 'application/wasm'],
        ['/noble-http.wasm', 'application/wasm'],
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
    console.log(`Noble Browser WASM Unikernel Console serving on ${baseUrl}`);
    console.log(`  Console:        ${baseUrl}/`);
    console.log(`  SDK:            ${baseUrl}/noble-vm.mjs`);
    console.log(`  NSSA Compiler:  ${baseUrl}/nssa-to-wasm.mjs`);
    console.log(`  Noble Kernels:  ${baseUrl}/noble-kernels.wasm (5 direct Noble-SSA kernels)`);
    console.log(`  RESP2 Plugin:   ${baseUrl}/protocols/resp.mjs`);
    console.log(`  RESP Guest:     ${baseUrl}/noble-resp.wasm`);
    console.log(`  HTTP Guest:     ${baseUrl}/noble-http.wasm`);
  }
}
