import { describe, expect, test } from 'bun:test';
import { existsSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  ORIGIN,
  SHARED_RUNTIME_ASSETS,
  STATIC_CSP,
  STUDIO_STATIC_FILES,
  assertSafeOutDir,
  buildSite,
  repositoryFile,
} from './site.mjs';
import relayWorker, { MeshRoom, isAllowedOrigin } from './noble-mesh-relay/worker.mjs';
import { readU32Leb as vmReadU32Leb, readWasmImportedMemoryMinPages } from './noble-wasm-unikernel/noble-vm.mjs';
import {
  SECURITY_DEMO_IMAGES,
  createSecurityDemoState,
  decodeWasmSections,
  demoAdmitAndSeal,
  demoAtomicRollback,
  demoChaosControlReplayAndShrink,
  demoLiveWxHotSwap,
  demoLiveWxHotSwapAndRollback,
  demoTamperFlipBit,
  parseNssaModule,
  readU32Leb as studioReadU32Leb,
  verifyStoreEntry,
} from './noble-wasm-unikernel/studio.mjs';
import { blake3Bytes, blake3Domain, blake3Hex, bytesToHex } from './noble-wasm-unikernel/blake3.mjs';
import { startDevServer } from './noble-wasm-unikernel/serve.mjs';
import {
  MandelbrotWasmWorker,
  RoomClusterPeer,
  TILE_RENDER_LIMITS,
  computeAlphaNormalizedBlake3,
  generatePeerEndpointId,
  signPeerEnvelope,
  validateTileRequestParams,
} from './noble-wasm-unikernel/join/tab-mesh.mjs';

const ROOT = fileURLToPath(new URL('../', import.meta.url));

function extractStaticModuleSpecifiers(source) {
  const specs = [];
  const re = /\b(?:import|export)\s+(?:[^'"]*?\s+from\s+)?['"]([^'"]+)['"]/g;
  let m;
  while ((m = re.exec(source)) !== null) {
    specs.push(m[1]);
  }
  return specs;
}

describe('noble-lang.org WASM Studio static site build', () => {
  test('repositoryFile and assertSafeOutDir enforce strict subtree and output guards', () => {
    const studioDir = path.join(ROOT, 'tools', 'noble-wasm-unikernel');
    expect(() => repositoryFile(studioDir, '../site.mjs')).toThrow();
    expect(() => repositoryFile(studioDir, 'kernels/../../site.mjs')).toThrow();
    expect(() => repositoryFile(studioDir, '/etc/passwd')).toThrow();
    expect(() => repositoryFile(studioDir, 'tools\\site.mjs')).toThrow();
    expect(() => assertSafeOutDir(ROOT, '/')).toThrow();
    expect(() => assertSafeOutDir(ROOT, ROOT)).toThrow();
    expect(() => assertSafeOutDir(ROOT, path.dirname(ROOT))).toThrow();
    // Symlink intermediate directory pointing at protected repository root must also fail closed
    const symTmp = mkdtempSync(path.join(os.tmpdir(), 'noble-site-sym-'));
    try {
      const linkToRoot = path.join(symTmp, 'alias-root');
      symlinkSync(ROOT, linkToRoot);
      expect(() => assertSafeOutDir(ROOT, linkToRoot)).toThrow();
      const linkToParent = path.join(symTmp, 'alias-parent');
      symlinkSync(path.dirname(ROOT), linkToParent);
      expect(() => assertSafeOutDir(ROOT, linkToParent)).toThrow();
    } finally {
      rmSync(symTmp, { recursive: true, force: true });
    }
  });

  test('buildSite emits complete static WASM Studio tree with resolved ES module graph over HTTP', async () => {
    const tmpDir = mkdtempSync(path.join(os.tmpdir(), 'noble-site-test-'));
    let server = null;
    try {
      const outDir = path.join(tmpDir, 'site-dist');
      const manifest = buildSite({ root: ROOT, outDir, revision: 'test-rev' });

      expect(manifest.schema).toBe('noble-wasm-studio-site/v1');
      expect(manifest.origin).toBe(ORIGIN);
      expect(manifest.revision).toBe('test-rev');

      for (const rel of STUDIO_STATIC_FILES) {
        expect(existsSync(path.join(outDir, rel))).toBe(true);
      }
      for (const asset of SHARED_RUNTIME_ASSETS) {
        expect(existsSync(path.join(outDir, asset.outRel))).toBe(true);
      }

      // Every static ES import across every emitted .mjs and .html file MUST resolve inside site-dist
      const emittedCodeFiles = manifest.files
        .map((f) => f.path)
        .filter((p) => p.endsWith('.mjs') || p.endsWith('.html'));
      let checkedImports = 0;
      // Zero emitted JS/HTML files or shared runtime assets may depend on tools/noble-spec-dossier
      for (const asset of SHARED_RUNTIME_ASSETS) {
        expect(asset.subtreeRel).not.toContain('noble-spec-dossier');
      }
      for (const rel of emittedCodeFiles) {
        const text = readFileSync(path.join(outDir, rel), 'utf8');
        const baseUrl = `${ORIGIN}/${rel}`;
        for (const spec of extractStaticModuleSpecifiers(text)) {
          expect(spec).not.toContain('noble-spec-dossier');
          if (!spec.startsWith('.') && !spec.startsWith('/')) continue;
          const resolvedUrl = new URL(spec, baseUrl);
          expect(resolvedUrl.origin).toBe(ORIGIN);
          const targetRel = resolvedUrl.pathname.replace(/^\/+/, '');
          const targetFull = path.join(outDir, targetRel);
          expect(existsSync(targetFull)).toBe(true);
          checkedImports += 1;
        }
      }
      expect(checkedImports).toBeGreaterThanOrEqual(15);

      // Verify Cloudflare Pages _headers carries COOP/COEP + CSP + WASM/module/store MIME rules
      const headers = readFileSync(path.join(outDir, '_headers'), 'utf8');
      expect(headers).toContain('Cross-Origin-Opener-Policy: same-origin');
      expect(headers).toContain('Cross-Origin-Embedder-Policy: require-corp');
      expect(headers).toContain(`Content-Security-Policy: ${STATIC_CSP}`);
      expect(headers).toContain('X-Frame-Options: DENY');
      expect(headers).toContain('Content-Type: application/wasm');
      expect(headers).toContain('/store/*');

      // Static content-addressed BLAKE3 store index exists and resolves every entry
      const storeIdx = JSON.parse(readFileSync(path.join(outDir, 'store/index.json'), 'utf8'));
      expect(storeIdx.schema).toBe('noble-content-store/v1');
      expect(storeIdx.count).toBeGreaterThanOrEqual(5);
      for (const item of storeIdx.items) {
        expect(existsSync(path.join(outDir, 'store', item.canonicalBlake3))).toBe(true);
      }

      // Serve ONLY site-dist over static HTTP (zero dev server routes) and verify runtime endpoints
      server = Bun.serve({
        hostname: '127.0.0.1',
        port: 0,
        fetch(req) {
          let pathname = new URL(req.url).pathname;
          if (pathname.endsWith('/')) pathname += 'index.html';
          const filePath = path.join(outDir, pathname.replace(/^\/+/, ''));
          if (!existsSync(filePath)) return new Response('Not Found', { status: 404 });
          return new Response(readFileSync(filePath), { status: 200 });
        },
      });
      const base = `http://127.0.0.1:${server.port}`;
      for (const ep of [
        '/',
        '/studio.html',
        '/explorer/',
        '/explorer/index.html',
        '/arena/',
        '/arena/index.html',
        '/studio.mjs',
        '/blake3.mjs',
        '/noble-kernels.wasm',
        '/kernels/mandelbrot.wasm',
        '/demos/game/noble_snake.wasm',
        '/demos/rwkv/rwkv_tiny.wasm',
        '/protocols/resp.mjs',
        '/unikernel.html',
        '/pure-noble-mvp/index.html',
        '/demos/index.html',
        '/demos/dashboard/index.html',
        '/demos/rwkv/index.html',
        '/demos/game/index.html',
        '/join/index.html',
        '/join/tab-mesh.mjs',
        '/join/mandelbrot.nssa',
        '/os_cont_suspend.nssa',
        '/store/index.json',
      ]) {
        const res = await fetch(`${base}${ep}`);
        expect(res.status).toBe(200);
        const body = await res.arrayBuffer();
        expect(body.byteLength).toBeGreaterThan(0);
      }

      // Actually execute the emitted module graph from site-dist/blake3.mjs & protocols/resp.mjs
      const blake3Mod = await import(path.join(outDir, 'blake3.mjs'));
      expect(typeof blake3Mod.blake3Bytes).toBe('function');
      const respMod = await import(path.join(outDir, 'protocols', 'resp.mjs'));
      expect(typeof respMod.RespProtocolClient).toBe('function');

      const diskManifest = JSON.parse(readFileSync(path.join(outDir, 'site-manifest.json'), 'utf8'));
      expect(diskManifest.file_count).toBe(manifest.file_count);
    } finally {
      if (server) server.stop(true);
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  test('[R2-P0-10] noble-mesh-relay enforces strict WebSocket Origin allowlisting (403 on missing/untrusted)', async () => {
    expect(isAllowedOrigin('https://noble-lang.org')).toBe(true);
    expect(isAllowedOrigin('https://www.noble-lang.org')).toBe(true);
    expect(isAllowedOrigin(null)).toBe(false);
    expect(isAllowedOrigin('')).toBe(false);
    expect(isAllowedOrigin('null')).toBe(false);
    expect(isAllowedOrigin('*')).toBe(false);
    expect(isAllowedOrigin('http://noble-lang.org')).toBe(false);
    expect(isAllowedOrigin('https://evil.example')).toBe(false);
    expect(isAllowedOrigin('https://noble-lang.org.evil.com')).toBe(false);
    expect(isAllowedOrigin('https://preview.noble-lang.org', { ALLOWED_ORIGINS: 'https://preview.noble-lang.org' })).toBe(true);

    let doCalled = false;
    const fakeEnv = {
      MESH_ROOM: {
        idFromName: () => 'id',
        get: () => ({
          fetch: async () => {
            doCalled = true;
            return new Response('ok', { status: 200 });
          },
        }),
      },
    };

    for (const badOrigin of [null, 'null', 'https://evil.example', 'https://noble-lang.org.evil.com', 'http://noble-lang.org']) {
      const hdrs = { Upgrade: 'websocket' };
      if (badOrigin !== null) hdrs.Origin = badOrigin;
      const req = new Request('https://noble-lang.org/ws/room/testroom', { headers: hdrs });
      const res = await relayWorker.fetch(req, fakeEnv);
      expect(res.status).toBe(403);
      expect(doCalled).toBe(false);

      const room = new MeshRoom({ getWebSockets: () => [] }, {});
      const doRes = await room.fetch(req);
      expect(doRes.status).toBe(403);
    }

    // Trusted Origin passes top-level relay Origin gate and reaches the Durable Object
    const okReq = new Request('https://noble-lang.org/ws/room/testroom', {
      headers: { Upgrade: 'websocket', Origin: 'https://noble-lang.org' },
    });
    const okRes = await relayWorker.fetch(okReq, fakeEnv);
    expect(okRes.status).toBe(200);
    expect(doCalled).toBe(true);
  });

  test('[R2-P0-10] tab-mesh TILE_REQ rejects forged remote source/hash, oversized tile/iter, and caps cache at 8', async () => {
    const mandelbrotSrc = readFileSync(
      path.join(ROOT, 'tools', 'noble-wasm-unikernel', 'join', 'mandelbrot.nssa'),
      'utf8',
    );
    const pinnedHash = computeAlphaNormalizedBlake3(mandelbrotSrc).canonicalBlake3;
    const attackerSrc = `fn mandelbrot_tile(buf %params, buf.u8 %out) -> i64 {\n  buf.store.u8 %out, 0, 99\n  ret 999999\n}\n`;
    const attackerHash = computeAlphaNormalizedBlake3(attackerSrc).canonicalBlake3;
    expect(attackerHash).not.toBe(pinnedHash);

    // Parameter bounds checks
    expect(() =>
      validateTileRequestParams({ x0Q16: 0, y0Q16: 0, dxQ16: 1, dyQ16: 1, tileW: 513, tileH: 64, maxIter: 80 }),
    ).toThrow(/E_TILE_BOUNDS_EXCEEDED/);
    expect(() =>
      validateTileRequestParams({ x0Q16: 0, y0Q16: 0, dxQ16: 1, dyQ16: 1, tileW: 64, tileH: 513, maxIter: 80 }),
    ).toThrow(/E_TILE_BOUNDS_EXCEEDED/);
    expect(() =>
      validateTileRequestParams({ x0Q16: 0, y0Q16: 0, dxQ16: 1, dyQ16: 1, tileW: 512, tileH: 512, maxIter: 80 }),
    ).toThrow(/E_TILE_BOUNDS_EXCEEDED/);
    expect(() =>
      validateTileRequestParams({ x0Q16: 0, y0Q16: 0, dxQ16: 1, dyQ16: 1, tileW: 64, tileH: 64, maxIter: 4097 }),
    ).toThrow(/E_TILE_BOUNDS_EXCEEDED/);

    const peer = new RoomClusterPeer({
      roomId: 'sec-test',
      mandelbrotSource: mandelbrotSrc,
      mandelbrotBlake3: pinnedHash,
      useBroadcastChannel: false,
    });
    const sent = [];
    peer._sendAll = (body) => sent.push(body);
    const senderIdentity = generatePeerEndpointId(new Uint8Array([7, 6, 5, 4]));
    const signed = (body) => signPeerEnvelope(senderIdentity, { roomId: 'sec-test', ts: 1, ...body });

    // 0. Unsigned / spoofed envelopes MUST be rejected before any dispatch.
    await peer._handleEnvelope(
      {
        type: 'TILE_REQ',
        roomId: 'sec-test',
        from: 'a'.repeat(64),
        to: peer.identity.endpointId,
        jobId: 'unsigned-1',
        tileIdx: 0,
        x0Q16: 0, y0Q16: 0, dxQ16: 1, dyQ16: 1,
        tileW: 8, tileH: 8, maxIter: 10,
        mandelbrotSource: mandelbrotSrc,
        mandelbrotBlake3: pinnedHash,
      },
      'ws',
    );
    expect(sent.length).toBe(0);

    // 1. Self-consistent forged attacker source + attacker BLAKE3 MUST be rejected fail-closed
    await peer._handleEnvelope(
      signed({
        type: 'TILE_REQ',
        to: peer.identity.endpointId,
        jobId: 'forged-1',
        tileIdx: 0,
        x0Q16: -131072,
        y0Q16: -78643,
        dxQ16: 384,
        dyQ16: 491,
        tileW: 16,
        tileH: 16,
        maxIter: 40,
        mandelbrotSource: attackerSrc,
        mandelbrotBlake3: attackerHash,
      }),
      'ws',
    );
    expect(sent.length).toBe(1);
    expect(sent[0].type).toBe('TILE_RES');
    expect(String(sent[0].error)).toContain('E_TILE_UNTRUSTED_KERNEL');

    // 2. Oversized tileW / maxIter MUST be rejected fail-closed
    await peer._handleEnvelope(
      signed({
        type: 'TILE_REQ',
        to: peer.identity.endpointId,
        jobId: 'oversize-1',
        tileIdx: 1,
        x0Q16: 0,
        y0Q16: 0,
        dxQ16: 1,
        dyQ16: 1,
        tileW: 600,
        tileH: 64,
        maxIter: 80,
        mandelbrotSource: mandelbrotSrc,
        mandelbrotBlake3: pinnedHash,
      }),
      'ws',
    );
    expect(String(sent[1].error)).toContain('E_TILE_BOUNDS_EXCEEDED');

    // 3. Matching pinned hash with poisoned msg.mandelbrotSource MUST ignore remote source & run local pinned kernel
    await peer._handleEnvelope(
      signed({
        type: 'TILE_REQ',
        to: peer.identity.endpointId,
        jobId: 'pinned-1',
        tileIdx: 2,
        x0Q16: -131072,
        y0Q16: -78643,
        dxQ16: 384,
        dyQ16: 491,
        tileW: 8,
        tileH: 8,
        maxIter: 20,
        mandelbrotSource: attackerSrc,
        mandelbrotBlake3: pinnedHash,
      }),
      'ws',
    );
    expect(sent[2].error).toBeUndefined();
    expect(sent[2].totalIters).not.toBe('999999');

    // 4. _mandelbrotCache MUST stay capped at <= 8 entries
    const localWorker = await MandelbrotWasmWorker.fromVerifiedSource(mandelbrotSrc, pinnedHash);
    for (let i = 0; i < 15; i++) {
      peer._setMandelbrotCache(`hash-${i}`, localWorker);
    }
    expect(peer._mandelbrotCache.size).toBeLessThanOrEqual(TILE_RENDER_LIMITS.maxCacheEntries);
    expect(peer._mandelbrotCache.size).toBe(8);
    peer.stop();
  });

  test('[R2-P1-24] Rust-compiled precompiled .wasm artifacts validate, retire nssa-to-wasm.mjs, and trap 64->32 wrap attempts', async () => {
    const studioDir = path.join(ROOT, 'tools', 'noble-wasm-unikernel');
    // Verify legacy JS compiler nssa-to-wasm.mjs is completely retired and deleted!
    expect(existsSync(path.join(studioDir, 'nssa-to-wasm.mjs'))).toBe(false);

    // Every Rust-emitted precompiled .wasm binary passes WebAssembly.validate
    for (const rel of [
      'noble-kernels.wasm',
      'kernels/bytes_eq.wasm',
      'kernels/fnv1a_hash_u8.wasm',
      'kernels/k1_resp_ctrl_scan.wasm',
      'kernels/resp_index_lf.wasm',
      'kernels/rfc1071_cksum_u8.wasm',
      'kernels/mandelbrot.wasm',
      'demos/game/noble_snake.wasm',
      'demos/rwkv/rwkv_tiny.wasm',
      'pure-noble-mvp/pure-noble-unikernel.wasm',
    ]) {
      const wasmBytes = readFileSync(path.join(studioDir, rel));
      expect(WebAssembly.validate(wasmBytes)).toBe(true);
    }

    // Live 64->32 wrap trap check on Rust-compiled `noble-kernels.wasm` (`resp_index_lf` / `fnv1a_hash_u8`)
    const kernelsWasm = readFileSync(path.join(studioDir, 'noble-kernels.wasm'));
    const mem = new WebAssembly.Memory({ initial: 1 });
    new Uint8Array(mem.buffer).set(new TextEncoder().encode('hello\nworld\n'), 0);
    const { instance } = await WebAssembly.instantiate(kernelsWasm, { env: { memory: mem } });
    expect(instance.exports.resp_index_lf(0, 256, 12n, 8n)).toBe(2n);
    // Out-of-bounds / 2^32 wrap length MUST trap fail-closed instead of wrapping to index 0!
    expect(() => instance.exports.fnv1a_hash_u8(0, 0x100000000n)).toThrow();
  });

  test('[R2-P2-23] rejects multi-accumulator iterate and enforces 5th-byte ULEB128 + EOF guards', () => {
    const multiAccSrc = `
fn bad_multi(%n: i64) -> i64 {
  %r = iterate %n (%i, %a = 0, %b = 1) {
    %next = i64.add %a, %b
    yield %next
  }
  ret %r
}
`;
    expect(() => parseNssaModule(multiAccSrc)).toThrow(/E_UNSUPPORTED_MULTI_ACCUMULATOR/);

    // 20 80 80 80 80 10 0b -> opcode 0x20 followed by 5-byte ULEB128 with 5th byte 0x10 (> 0x0f)
    const badUlebSeq = new Uint8Array([0x20, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0b]);
    expect(() => vmReadU32Leb(badUlebSeq, { pos: 1 })).toThrow(/E_WASM_ULEB128_OVERFLOW/);
    expect(() => studioReadU32Leb(badUlebSeq, 1)).toThrow(/E_WASM_ULEB128_OVERFLOW/);

    // Truncated ULEB128 varint MUST fail closed with E_WASM_ULEB128_EOF
    const truncUleb = new Uint8Array([0x80, 0x80]);
    expect(() => vmReadU32Leb(truncUleb, { pos: 0 })).toThrow(/E_WASM_ULEB128_EOF/);
    expect(() => studioReadU32Leb(truncUleb, 0)).toThrow(/E_WASM_ULEB128_EOF/);

    // Malformed WASM binary with overlong 5th-byte ULEB128 section length fails BOTH WebAssembly.validate and decoders
    const badWasm = new Uint8Array([
      0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
      0x02, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0b,
    ]);
    expect(WebAssembly.validate(badWasm)).toBe(false);
    expect(() => readWasmImportedMemoryMinPages(badWasm)).toThrow(/E_WASM_ULEB128_OVERFLOW/);
    expect(() => decodeWasmSections(badWasm)).toThrow(/E_WASM_ULEB128_OVERFLOW/);
  });

  test('[R2-P2-24/R2-P3-4/R2-P3-5] dev server CSP + decodeURIComponent + realpathSync containment, query param alignment, and HTML escaping', async () => {
    const tmpDir = mkdtempSync(path.join(os.tmpdir(), 'noble-serve-sec-'));
    const rootSub = path.join(tmpDir, 'root');
    const outsideFile = path.join(tmpDir, 'secret.txt');
    let devServer = null;
    try {
      const studioDir = path.join(ROOT, 'tools', 'noble-wasm-unikernel');
      writeFileSync(outsideFile, 'TOP_SECRET_OUTSIDE_ROOT');
      const { mkdirSync } = await import('node:fs');
      mkdirSync(rootSub, { recursive: true });
      writeFileSync(path.join(rootSub, 'ok.txt'), 'hello-safe');
      symlinkSync(outsideFile, path.join(rootSub, 'escape.txt'));

      devServer = startDevServer({ host: '127.0.0.1', port: 0, rootDir: rootSub });
      const base = `http://127.0.0.1:${devServer.port}`;

      const okRes = await fetch(`${base}/ok.txt`);
      expect(okRes.status).toBe(200);
      expect(okRes.headers.get('content-security-policy')).toContain("default-src 'self'");
      expect(okRes.headers.get('x-content-type-options')).toBe('nosniff');

      // Malformed percent-encoding returns 400 (no uncaught URIError crash)
      const badPct = await fetch(`${base}/%ZZ`);
      expect(badPct.status).toBe(400);

      // Symlink pointing outside rootDir MUST fail closed with 403
      const symEscape = await fetch(`${base}/escape.txt`);
      expect(symEscape.status).toBe(403);

      // R2-P3-4: index.html links use ?kernel= and studio.html accepts both ?kernel= and ?program=
      const indexHtml = readFileSync(path.join(studioDir, 'index.html'), 'utf8');
      const studioHtml = readFileSync(path.join(studioDir, 'studio.html'), 'utf8');
      expect(indexHtml).toContain('./studio.html?kernel=');
      expect(indexHtml).not.toContain('./studio.html?program=');
      expect(studioHtml).toContain("params.get('kernel') || params.get('program')");

      // R2-P3-5: pure-os-mesh.html never interpolates ${item.note} into innerHTML
      const meshHtml = readFileSync(path.join(studioDir, 'pure-os-mesh.html'), 'utf8');
      expect(meshHtml).not.toContain('${item.note}');
    } finally {
      if (devServer) devServer.stop(true);
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  test('CA Store Explorer (/explorer/index.html) passes live HTTP, store integrity, import closure, and zero-XSS gates', async () => {
    const tmpDir = mkdtempSync(path.join(os.tmpdir(), 'noble-explorer-test-'));
    let server = null;
    try {
      const outDir = path.join(tmpDir, 'site-dist');
      buildSite({ root: ROOT, outDir, revision: 'explorer-test' });

      // 1. sitemap.txt and index.html link cleanly to /explorer/
      const sitemap = readFileSync(path.join(outDir, 'sitemap.txt'), 'utf8');
      expect(sitemap).toContain(`${ORIGIN}/explorer/`);
      const indexHtml = readFileSync(path.join(outDir, 'index.html'), 'utf8');
      expect(indexHtml).toContain('./explorer/index.html');

      // 2. explorer/index.html has zero XSS sinks, zero forbidden leaks, and valid static module imports
      const explorerHtml = readFileSync(path.join(outDir, 'explorer/index.html'), 'utf8');
      expect(explorerHtml).not.toContain('innerHTML');
      expect(explorerHtml).not.toContain('outerHTML');
      expect(explorerHtml).not.toContain('insertAdjacentHTML');
      const nixStorePrefix = ['/nix', '/store/'].join('');
      expect(explorerHtml).not.toContain(nixStorePrefix);
      const forbiddenLeakNeedles = [
        ['britton', 'r'].join(''),
        ['aspen', '3'].join(''),
        ['aspen', '1'].join(''),
        ['spark', '-'].join(''),
        ['britton', '-desktop'].join(''),
        ['172.16', '.2.'].join(''),
      ];
      for (const forbidden of forbiddenLeakNeedles) {
        expect(explorerHtml).not.toContain(forbidden);
      }

      // Extract inline <script type="module"> and verify valid JS syntax + strict import closure
      const scriptMatch = explorerHtml.match(/<script\s+type="module">([\s\S]*?)<\/script>/);
      expect(scriptMatch).not.toBeNull();
      const transpiler = new Bun.Transpiler({ loader: 'js' });
      const scan = transpiler.scan(scriptMatch[1]);
      const importedPaths = scan.imports.map((i) => i.path).sort();
      expect(importedPaths).toEqual(['../blake3.mjs', '../studio.mjs']);

      const specs = extractStaticModuleSpecifiers(explorerHtml);
      expect(specs).toContain('../blake3.mjs');
      expect(specs).toContain('../studio.mjs');
      for (const spec of specs) {
        expect(spec.startsWith('./') || spec.startsWith('../')).toBe(true);
        const resolved = new URL(spec, `${ORIGIN}/explorer/index.html`);
        expect(resolved.origin).toBe(ORIGIN);
        const targetFull = path.join(outDir, resolved.pathname.replace(/^\/+/, ''));
        expect(existsSync(targetFull)).toBe(true);
      }

      // Honest verification labels & container inspector markers
      expect(explorerHtml).toContain('VERIFIED IN BROWSER (BLAKE3 MATCH)');
      expect(explorerHtml).toContain('HASH MISMATCH');
      expect(explorerHtml).toContain('INVALID CONTAINER');
      expect(explorerHtml).toContain('admitted: false');
      expect(explorerHtml).toContain('NoStdLeanKernel');
      expect(explorerHtml).toContain('noble-npkg-v3-ext-hdr/v1');

      // 3. Live static HTTP verification of /explorer/index.html, /store/index.json, and /store/<hash>
      server = Bun.serve({
        hostname: '127.0.0.1',
        port: 0,
        fetch(req) {
          let pathname = new URL(req.url).pathname;
          if (pathname.endsWith('/')) pathname += 'index.html';
          const filePath = path.join(outDir, pathname.replace(/^\/+/, ''));
          if (!existsSync(filePath)) return new Response('Not Found', { status: 404 });
          const isJson = pathname.endsWith('.json') || pathname.startsWith('/store/');
          return new Response(readFileSync(filePath), {
            status: 200,
            headers: isJson ? { 'Content-Type': 'application/json; charset=utf-8' } : {},
          });
        },
      });
      const base = `http://127.0.0.1:${server.port}`;

      const explorerRes = await fetch(`${base}/explorer/index.html`);
      expect(explorerRes.status).toBe(200);
      expect(await explorerRes.text()).toContain('Noble CA Store Explorer');

      const indexRes = await fetch(`${base}/store/index.json`);
      expect(indexRes.status).toBe(200);
      const storeIdx = await indexRes.json();
      expect(storeIdx.schema).toBe('noble-content-store/v1');
      expect(storeIdx.count).toBeGreaterThanOrEqual(5);
      expect(storeIdx.items.length).toBe(storeIdx.count);

      for (const item of storeIdx.items) {
        expect(item.canonicalBlake3).toMatch(/^[0-9a-f]{64}$/);
        expect(item.rawSourceBlake3).toMatch(/^[0-9a-f]{64}$/);
        expect(item.artifact_blake3).toMatch(/^[0-9a-f]{64}$/);
        expect(item.verification_tier).toBe('T2_PORTABLE_BYTECODE');

        // Verify /store/<canonicalBlake3> HTTP 200 JSON & client-side BLAKE3 recomputation
        const entryRes = await fetch(`${base}/store/${item.canonicalBlake3}`);
        expect(entryRes.status).toBe(200);
        const entry = await entryRes.json();
        expect(entry.schema).toBe('noble-content-store-entry/v1');
        expect(entry.matchKind).toBe('canonical');
        const verified = verifyStoreEntry(item.canonicalBlake3, entry);
        expect(verified.verified).toBe(true);
        expect(verified.identity.canonicalBlake3).toBe(item.canonicalBlake3);
        expect(verified.identity.rawSourceBlake3).toBe(item.rawSourceBlake3);

        // Verify /store/<artifact_blake3> HTTP 200 JSON & companion .wasm artifact bytes match BLAKE3
        const artRes = await fetch(`${base}/store/${item.artifact_blake3}`);
        expect(artRes.status).toBe(200);
        const artEntry = await artRes.json();
        expect(artEntry.artifact_blake3).toBe(item.artifact_blake3);

        const wasmRes = await fetch(`${base}/${item.wasmFile}`);
        expect(wasmRes.status).toBe(200);
        const wasmBytes = new Uint8Array(await wasmRes.arrayBuffer());
        expect(wasmBytes.byteLength).toBe(item.artifact_len);
        expect(blake3Hex(wasmBytes)).toBe(item.artifact_blake3);
      }

      // 4. Verify in-browser .npkg v3 / .unpkg / invalid container binary inspector directly
      const inspectorStart = scriptMatch[1].indexOf('const NPKG_V1_MAGIC');
      const inspectorEnd = scriptMatch[1].indexOf('const elDropZone');
      expect(inspectorStart).toBeGreaterThan(0);
      expect(inspectorEnd).toBeGreaterThan(inspectorStart);
      const inspectContainerBytes = new Function(
        'blake3Domain',
        'blake3Hex',
        'bytesToHex',
        'formatBytes',
        `${scriptMatch[1].slice(inspectorStart, inspectorEnd)}\nreturn inspectContainerBytes;`,
      )(blake3Domain, blake3Hex, bytesToHex, (n) => `${n} B`);

      // 4a. Valid .npkg v3 header (576 B) + NPTB proof-table section (32 B)
      const ptOff = 576;
      const ptLen = 32;
      const validV3 = new Uint8Array(ptOff + ptLen);
      const dv = new DataView(validV3.buffer);
      validV3.set([0x4e, 0x50, 0x4b, 0x47, 3, 0, 0, 0], 0); // NPKG\x03\x00\x00\x00
      dv.setUint32(8, 3, true); // version = 3
      dv.setUint32(12, (1 << 0) | (1 << 4) | (1 << 6), true); // HAS_EXEC_TEXT | ELF_DYN | HAS_PROOF_TABLE
      dv.setUint32(152, 1, true); // symtab_count = 1
      dv.setUint32(156, 128, true); // symtab_entry_size = 128
      dv.setUint32(240, validV3.length, true); // total_file_len lo
      // v3 extension header [512..576)
      dv.setUint32(512, ptOff, true); // proof_table_off
      dv.setUint32(520, ptLen, true); // proof_table_len
      dv.setUint32(528, 1, true); // proof_table_count
      dv.setUint32(532, 256, true); // proof_table_entry_size
      dv.setUint32(536, 3, true); // verification_depth = SPEC_VERIFIED (3)
      // NPTB section at [576..608)
      validV3.set([0x4e, 0x50, 0x54, 0x42, 1, 0, 0, 0], ptOff); // NPTB\x01\x00\x00\x00
      dv.setUint32(ptOff + 8, 1, true); // nptb entry_count = 1
      validV3.set(blake3Bytes(validV3.subarray(ptOff, ptOff + ptLen)), 544);
      const extHdrHex = blake3Domain('noble-npkg-v3-ext-hdr/v1', validV3.subarray(512, 576));
      for (let i = 0; i < 32; i++) validV3[448 + i] = parseInt(extHdrHex.slice(i * 2, i * 2 + 2), 16);
      validV3.set(blake3Bytes(validV3.subarray(0, 480)), 480);

      const v3Report = inspectContainerBytes('demo.npkg', validV3);
      expect(v3Report.kind).toBe('npkg_v3');
      expect(v3Report.verdictClass).toBe('ok');
      expect(v3Report.fileBlake3).toBe(blake3Hex(validV3));

      // 4b. 1-bit tamper inside .npkg v3 MUST fail closed
      const tamperedV3 = new Uint8Array(validV3);
      tamperedV3[ptOff + 16] ^= 0x01;
      const tamperedReport = inspectContainerBytes('tampered.npkg', tamperedV3);
      expect(tamperedReport.kind).toBe('npkg_v3');
      expect(tamperedReport.verdictClass).toBe('err');

      // 4c. .unpkg (`UNPK\x01\x00\x00\x00`) MUST surface amber unverified warning (`admitted: false`)
      const unpkgBytes = new Uint8Array([0x55, 0x4e, 0x50, 0x4b, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]);
      const unpkgReport = inspectContainerBytes('dev.unpkg', unpkgBytes);
      expect(unpkgReport.kind).toBe('unpkg');
      expect(unpkgReport.verdictClass).toBe('warn');
      expect(unpkgReport.badge).toContain('admitted: false');

      // 4d. Unrecognized magic and truncated bytes MUST fail closed as INVALID CONTAINER
      const badMagicReport = inspectContainerBytes('random.bin', new Uint8Array([0xde, 0xad, 0xbe, 0xef, 0, 1, 2, 3, 4]));
      expect(badMagicReport.kind).toBe('invalid');
      expect(badMagicReport.verdictClass).toBe('err');
      expect(badMagicReport.badge).toBe('INVALID CONTAINER');

      const truncReport = inspectContainerBytes('short.npkg', new Uint8Array([0x4e, 0x50, 0x4b]));
      expect(truncReport.kind).toBe('invalid');
      expect(truncReport.verdictClass).toBe('err');
    } finally {
      if (server) server.stop(true);
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  test('Noble Arena (/arena/index.html) passes static HTTP, zero-XSS, CSP, ?api= guard, verbatim Lean bytes, and live BLAKE3 verification gates', async () => {
    const tmpDir = mkdtempSync(path.join(os.tmpdir(), 'noble-arena-test-'));
    let server = null;
    try {
      const outDir = path.join(tmpDir, 'site-dist');
      buildSite({ root: ROOT, outDir, revision: 'arena-test' });

      // 1. sitemap.txt and index.html link cleanly to /arena/
      const sitemap = readFileSync(path.join(outDir, 'sitemap.txt'), 'utf8');
      expect(sitemap).toContain(`${ORIGIN}/arena/`);
      const indexHtml = readFileSync(path.join(outDir, 'index.html'), 'utf8');
      expect(indexHtml).toContain('./arena/index.html');

      // 2. Zero unsafe XSS sinks, zero forbidden leaks, zero external CSP-violating asset URLs
      const arenaHtml = readFileSync(path.join(outDir, 'arena/index.html'), 'utf8');
      for (const sink of [
        'innerHTML',
        'outerHTML',
        'insertAdjacentHTML',
        'document.write',
        'eval(',
        'new Function',
        'javascript:',
      ]) {
        expect(arenaHtml).not.toContain(sink);
      }

      const nixStorePrefix = ['/nix', '/store/'].join('');
      expect(arenaHtml).not.toContain(nixStorePrefix);
      const forbiddenLeakNeedles = [
        ['britton', 'r'].join(''),
        ['aspen', '3'].join(''),
        ['aspen', '1'].join(''),
        ['spark', '-'].join(''),
        ['britton', '-desktop'].join(''),
        ['172.16', '.2.'].join(''),
      ];
      for (const forbidden of forbiddenLeakNeedles) {
        expect(arenaHtml).not.toContain(forbidden);
      }

      // CSP compliance: zero external fonts/CDNs/scripts/stylesheets/images
      expect(arenaHtml).not.toMatch(/<(?:script|link|img|iframe)[^>]+(?:src|href)\s*=\s*["']https?:\/\//i);
      expect(arenaHtml).not.toMatch(/@import\s+url\s*\(/i);

      // 3. Valid inline module syntax & strict import closure (ONLY ../blake3.mjs)
      const scriptMatch = arenaHtml.match(/<script\s+type="module">([\s\S]*?)<\/script>/);
      expect(scriptMatch).not.toBeNull();
      const transpiler = new Bun.Transpiler({ loader: 'js' });
      const scan = transpiler.scan(scriptMatch[1]);
      const importedPaths = scan.imports.map((i) => i.path).sort();
      expect(importedPaths).toEqual(['../blake3.mjs']);

      const specs = extractStaticModuleSpecifiers(arenaHtml);
      expect(specs).toEqual(['../blake3.mjs']);
      const resolvedBlake3 = new URL('../blake3.mjs', `${ORIGIN}/arena/index.html`);
      expect(resolvedBlake3.origin).toBe(ORIGIN);
      expect(existsSync(path.join(outDir, resolvedBlake3.pathname.replace(/^\/+/, '')))).toBe(true);

      // Honest mode labels & API contract markers
      expect(arenaHtml).toContain('LIVE ZEN 5 RING-0');
      expect(arenaHtml).toContain('BROWSER INTERACTIVE VERIFIER');
      expect(arenaHtml).toContain('ADMITTED: FALSE');
      expect(arenaHtml).toContain('INSTRUCTIONS EXECUTED:');
      expect(arenaHtml).toContain('noble-arena-state/v1');
      expect(arenaHtml).toContain('/api/state');
      expect(arenaHtml).toContain('/api/events');
      expect(arenaHtml).toContain('/api/sql');
      expect(arenaHtml).toContain('/api/db/download');
      expect(arenaHtml).toContain('/api/attack/preset');
      expect(arenaHtml).toContain('/api/attack/flip-byte');
      expect(arenaHtml).toContain('/api/hotswap');
      expect(arenaHtml).toContain('/api/teleport');
      expect(arenaHtml).toContain('/api/autopilot');
      // Regression guards for P1/P2 audit fixes (#249)
      expect(arenaHtml).toContain('reportLiveApiError(');
      expect(arenaHtml).toContain('hasLiveSqlResult');
      expect(arenaHtml).toContain('lastSeenLiveAttackId');
      expect(arenaHtml).toContain('liveBlockedAttacks');
      expect(arenaHtml).toContain('chartScaleUnit');
      expect(arenaHtml).toContain('WHERE val BETWEEN 100 AND 1000');
      expect(arenaHtml).not.toContain('WHERE id >= 10');

      // 4. Bit-exact verbatim x86-64 bytes vs NobleSqliteBehavioralRefineProof.lean (86 / 150 / 163 B) + live BLAKE3
      const leanSource = readFileSync(
        path.join(ROOT, 'verification', 'gpu-lower', 'proofs', 'NobleSqliteBehavioralRefineProof.lean'),
        'utf8',
      );
      const extractLeanBytes = (prefix, segCount) => {
        const out = [];
        for (let i = 0; i < segCount; i++) {
          const re = new RegExp(`def ${prefix}_seg${i} : List UInt8 := \\[([\\s\\S]*?)\\]`);
          const m = leanSource.match(re);
          expect(m).not.toBeNull();
          for (const h of m[1].match(/0x[0-9A-Fa-f]{2}/g) || []) {
            out.push(parseInt(h, 16));
          }
        }
        return new Uint8Array(out);
      };

      const expectedLeanKernels = new Map([
        ['sql_btree_bsearch_x86', { len: 86, bytes: extractLeanBytes('sqlBtreeBsearchX86Bytes', 2) }],
        ['sql_wal_checksum_x86', { len: 150, bytes: extractLeanBytes('sqlWalChecksumX86Bytes', 3) }],
        ['sql_varint_batch_x86', { len: 163, bytes: extractLeanBytes('sqlVarintBatchX86Bytes', 3) }],
      ]);

      const kernelsStart = scriptMatch[1].indexOf('const VERBATIM_KERNELS = [');
      const kernelsEnd = scriptMatch[1].indexOf('const PINNED_SPEC_ID =');
      expect(kernelsStart).toBeGreaterThan(0);
      expect(kernelsEnd).toBeGreaterThan(kernelsStart);
      const embeddedKernels = new Function(
        'blake3Hex',
        `${scriptMatch[1].slice(kernelsStart, kernelsEnd)}\nreturn VERBATIM_KERNELS;`,
      )(blake3Hex);

      expect(embeddedKernels.length).toBe(3);
      for (const ek of embeddedKernels) {
        const expected = expectedLeanKernels.get(ek.id);
        expect(expected).toBeDefined();
        expect(ek.bytes.length).toBe(expected.len);
        expect(Array.from(ek.bytes)).toEqual(Array.from(expected.bytes));
        expect(ek.pinnedBlake3).toBe(blake3Hex(expected.bytes));

        // 1-byte mutation MUST diverge under BLAKE3
        const mutated = new Uint8Array(ek.bytes);
        mutated[ek.defaultMutOffset] = ek.defaultMutByte;
        expect(mutated[ek.defaultMutOffset]).not.toBe(ek.bytes[ek.defaultMutOffset]);
        expect(blake3Hex(mutated)).not.toBe(ek.pinnedBlake3);
      }

      // 5. Strict ?api= URL validation guard (reject SSRF / untrusted origins / bad schemes)
      const guardStart = scriptMatch[1].indexOf('function resolveValidatedApiBase(');
      const guardEnd = scriptMatch[1].indexOf('// 3. SAFE DOM HELPERS');
      expect(guardStart).toBeGreaterThan(0);
      expect(guardEnd).toBeGreaterThan(guardStart);
      const resolveValidatedApiBase = new Function(
        `${scriptMatch[1].slice(guardStart, guardEnd)}\nreturn resolveValidatedApiBase;`,
      )();

      expect(resolveValidatedApiBase('', ORIGIN).ok).toBe(true);
      expect(resolveValidatedApiBase('', ORIGIN).base).toBe('');
      expect(resolveValidatedApiBase('?api=http://127.0.0.1:8787', ORIGIN)).toMatchObject({
        ok: true,
        base: 'http://127.0.0.1:8787',
      });
      expect(resolveValidatedApiBase('?api=http://localhost:8787', ORIGIN)).toMatchObject({
        ok: true,
        base: 'http://localhost:8787',
      });
      expect(resolveValidatedApiBase(`?api=${ORIGIN}`, ORIGIN)).toMatchObject({
        ok: true,
        base: ORIGIN,
      });
      for (const badApi of [
        '?api=https://evil.example',
        '?api=http://127.0.0.1.evil.com:8787',
        '?api=http://127.0.0.1',
        '?api=https://127.0.0.1:8787',
        '?api=http://user:pass@127.0.0.1:8787',
        '?api=file:///etc/passwd',
        '?api=ftp://127.0.0.1:21',
      ]) {
        const res = resolveValidatedApiBase(badApi, ORIGIN);
        expect(res.ok).toBe(false);
        expect(res.base).toBe('');
      }

      // 6. Live static HTTP verification of /arena/ and /arena/index.html
      server = Bun.serve({
        hostname: '127.0.0.1',
        port: 0,
        fetch(req) {
          let pathname = new URL(req.url).pathname;
          if (pathname.endsWith('/')) pathname += 'index.html';
          const filePath = path.join(outDir, pathname.replace(/^\/+/, ''));
          if (!existsSync(filePath)) return new Response('Not Found', { status: 404 });
          return new Response(readFileSync(filePath), { status: 200 });
        },
      });
      const base = `http://127.0.0.1:${server.port}`;

      for (const ep of ['/arena/', '/arena/index.html']) {
        const res = await fetch(`${base}${ep}`);
        expect(res.status).toBe(200);
        const html = await res.text();
        expect(html).toContain('NOBLE ARENA');
        expect(html).toContain('../blake3.mjs');
      }
    } finally {
      if (server) server.stop(true);
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  test('Overview interactive tamper-rejection, W^X hot-swap & ChaosControl DST demo passes zero-innerHTML and deterministic invariant gates', () => {
    const indexHtml = readFileSync(
      path.join(ROOT, 'tools', 'noble-wasm-unikernel', 'index.html'),
      'utf8',
    );
    const studioJs = readFileSync(
      path.join(ROOT, 'tools', 'noble-wasm-unikernel', 'studio.mjs'),
      'utf8',
    );

    // 1. Zero unsafe XSS sinks, zero external http(s) URLs, zero retired container references
    for (const sink of [
      'innerHTML',
      'outerHTML',
      'insertAdjacentHTML',
      'document.write',
      'eval(',
      'new Function',
      'javascript:',
    ]) {
      expect(indexHtml).not.toContain(sink);
      expect(studioJs).not.toContain(sink);
    }
    expect(indexHtml).not.toMatch(/https?:\/\//i);

    // 2. Interactive demo section markup, 4 actions, and honest TCB disclosure present
    expect(indexHtml).toContain('id="security-demo"');
    expect(indexHtml).toContain('id="demoBtnAdmit"');
    expect(indexHtml).toContain('id="demoBtnTamper"');
    expect(indexHtml).toContain('id="demoBtnHotSwap"');
    expect(indexHtml).toContain('id="demoBtnDst"');
    expect(indexHtml).toContain('Browser Simulation Outside Lean / Verus TCB');
    expect(indexHtml).toContain('admitted_real_os: false');
    expect(indexHtml).toContain('DeltaCodeBinding');
    expect(indexHtml).toContain('SealPermit');
    expect(indexHtml).toContain('IcacheFlushWitness');

    // 3. Inline <script type="module"> parses cleanly and imports ONLY ./studio.mjs
    const scriptMatch = indexHtml.match(/<script\s+type="module">([\s\S]*?)<\/script>/);
    expect(scriptMatch).not.toBeNull();
    const transpiler = new Bun.Transpiler({ loader: 'js' });
    const scan = transpiler.scan(scriptMatch[1]);
    expect(scan.imports.map((i) => i.path)).toEqual(['./studio.mjs']);

    // 4. Action 1: Admit & Seal .npkg v3 (RwNx -> RxClean, gen 1) with live BLAKE3
    const initState = createSecurityDemoState();
    expect(initState.leanTcb).toBe(false);
    expect(initState.admittedRealOs).toBe(false);

    const admitted = demoAdmitAndSeal(initState);
    expect(admitted.result.ok).toBe(true);
    expect(admitted.result.transition).toBe('RwNx -> RxClean');
    expect(admitted.result.generation).toBe(1);
    expect(admitted.result.wxOverlap).toBe(false);
    expect(admitted.result.mprotectCalled).toBe(true);
    expect(admitted.result.leanTcb).toBe(false);
    expect(admitted.result.codeBlake3).toBe(blake3Hex(SECURITY_DEMO_IMAGES.v1.codeBytes));
    expect(admitted.result.deltaCodeBinding).toMatch(/^[0-9a-f]{64}$/);
    expect(admitted.result.sealPermitId).toMatch(/^[0-9a-f]{64}$/);
    expect(admitted.result.icacheFlushWitness).toMatch(/^[0-9a-f]{64}$/);
    expect(admitted.state.activeSlot.state).toBe('RxClean');
    expect(admitted.state.activeSlot.generation).toBe(1);

    // 5. Action 2: Flip 1 bit (code & proof) -> E_NPKG_V3_CODE_BINDING_MISMATCH before mprotect(RX), active slot untouched
    for (const target of ['code', 'proof']) {
      const tampered = demoTamperFlipBit(admitted.state, target, 17);
      expect(tampered.result.ok).toBe(false);
      expect(tampered.result.errorCode).toBe('E_NPKG_V3_CODE_BINDING_MISMATCH');
      expect(tampered.result.mprotectCalled).toBe(false);
      expect(tampered.result.sealPermitMinted).toBe(false);
      expect(tampered.result.icacheFlushWitnessed).toBe(false);
      expect(tampered.result.wxOverlap).toBe(false);
      expect(tampered.result.activeSlotUntouched).toBe(true);
      expect(tampered.result.observedBinding).not.toBe(tampered.result.expectedBinding);
      expect(tampered.state.activeSlot.generation).toBe(1);
      expect(tampered.state.activeSlot.state).toBe('RxClean');
      expect(tampered.state.mprotectRxCalls).toBe(admitted.state.mprotectRxCalls);
    }

    // 6. Action 3: Live W^X Hot-Swap v1 -> v2 & Atomic Rollback (gen 1 -> 2 -> 3 monotonic, old slot revoked, W+X = 0)
    const swapped = demoLiveWxHotSwap(admitted.state);
    expect(swapped.result.ok).toBe(true);
    expect(swapped.result.fromGeneration).toBe(1);
    expect(swapped.result.toGeneration).toBe(2);
    expect(swapped.result.wxOverlap).toBe(false);
    expect(swapped.state.standbySlot.state).toBe('Revoked');

    const rolledBack = demoAtomicRollback(swapped.state);
    expect(rolledBack.result.ok).toBe(true);
    expect(rolledBack.result.fromGeneration).toBe(2);
    expect(rolledBack.result.toGeneration).toBe(3);
    expect(rolledBack.result.monotonicGeneration).toBe(true);
    expect(rolledBack.result.wxOverlap).toBe(false);
    expect(rolledBack.state.standbySlot.state).toBe('Revoked');

    const combined = demoLiveWxHotSwapAndRollback(admitted.state);
    expect(combined.result.ok).toBe(true);
    expect(combined.result.generationSequence).toEqual([1, 2, 3]);
    expect(combined.result.monotonic).toBe(true);
    expect(combined.result.wxOverlap).toBe(false);

    // 7. Action 4: ChaosControl deterministic seed replay & shrink (12 -> 2 steps; 1000/1000 clean seeds; deterministic replay)
    const dstRunA = demoChaosControlReplayAndShrink(1337, 1000);
    const dstRunB = demoChaosControlReplayAndShrink(1337, 1000);
    expect(dstRunA.ok).toBe(true);
    expect(dstRunA.leanTcb).toBe(false);
    expect(dstRunA.simulationOnly).toBe(true);
    expect(dstRunA.plantedBug.caught).toBe(true);
    expect(dstRunA.plantedBug.errorCode).toBe('E_DST_CAFS_TORN_SUPERBLOCK');
    expect(dstRunA.plantedBug.initialStepCount).toBe(12);
    expect(dstRunA.plantedBug.shrunkStepCount).toBe(2);
    expect(dstRunA.plantedBug.shrunkTrace.map((s) => s.op)).toEqual([
      'stage_inplace_superblock',
      'crash_torn_write',
    ]);
    expect(dstRunA.verifiedModel.seedsRun).toBe(1000);
    expect(dstRunA.verifiedModel.seedsPassed).toBe(1000);
    expect(dstRunA.verifiedModel.invariantViolations).toBe(0);
    expect(dstRunA.verifiedModel.totalTornWritesRecovered).toBeGreaterThan(0);
    expect(dstRunA.verifiedModel.totalMidHotswapCrashesRecovered).toBeGreaterThan(0);
    // Bit-exact same-seed replay determinism
    expect(dstRunA.plantedBug.shrunkTraceBlake3).toBe(dstRunB.plantedBug.shrunkTraceBlake3);
    expect(dstRunA.verifiedModel.campaignBlake3).toBe(dstRunB.verifiedModel.campaignBlake3);
  });
});
