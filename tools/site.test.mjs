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
import { compileNssaToWasm } from './noble-wasm-unikernel/nssa-to-wasm.mjs';
import { readU32Leb as vmReadU32Leb, readWasmImportedMemoryMinPages } from './noble-wasm-unikernel/noble-vm.mjs';
import { decodeWasmSections, readU32Leb as studioReadU32Leb } from './noble-wasm-unikernel/studio.mjs';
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
        '/studio.mjs',
        '/blake3.mjs',
        '/nssa-to-wasm.mjs',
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

  test('[R2-P1-24] nssa-to-wasm blocks 64->32 i32.wrap_i64 index wrap bypass at idx=0x20000000n', async () => {
    // 1. slice.load with idx = 0x20000000n MUST fail closed (0n) instead of wrapping to index 0
    const sliceLoadSrc = `
fn test_slice_wrap(buf %b, %len: i64, %idx: i64) -> i64 {
  %s = slice.view %b, 0, %len
  %v = slice.load %s, %idx
  ret %v
}
`;
    const c1 = compileNssaToWasm(sliceLoadSrc);
    expect(WebAssembly.validate(c1.wasmBytes)).toBe(true);
    const mem1 = new WebAssembly.Memory({ initial: 1 });
    new BigInt64Array(mem1.buffer, 0, 4)[0] = 0x1122334455667788n;
    const { instance: i1 } = await WebAssembly.instantiate(c1.wasmBytes, { env: { memory: mem1 } });
    expect(i1.exports.test_slice_wrap(0, 0x30000000n, 0n)).toBe(0x1122334455667788n);
    expect(i1.exports.test_slice_wrap(0, 0x30000000n, 0x20000000n)).toBe(0n);

    // 2. slice.store with idx = 0x20000000n MUST NOT wrap and overwrite mem[0]
    const sliceStoreSrc = `
fn test_slice_store_wrap(buf %b, %len: i64, %idx: i64, %val: i64) -> i64 {
  %s = slice.view %b, 0, %len
  slice.store %s, %idx, %val
  %v = buf.load %b, 0
  ret %v
}
`;
    const c2 = compileNssaToWasm(sliceStoreSrc);
    expect(WebAssembly.validate(c2.wasmBytes)).toBe(true);
    const mem2 = new WebAssembly.Memory({ initial: 1 });
    new BigInt64Array(mem2.buffer, 0, 4)[0] = 0x123456789abcdef0n;
    const { instance: i2 } = await WebAssembly.instantiate(c2.wasmBytes, { env: { memory: mem2 } });
    expect(i2.exports.test_slice_store_wrap(0, 0x30000000n, 0x20000000n, 0xdeadbeefn)).toBe(0x123456789abcdef0n);

    // 3. slice.view with off = 0x20000000n MUST trap instead of wrapping base offset to 0
    const sliceViewSrc = `
fn test_view_wrap(buf %b, %off: i64) -> i64 {
  %s = slice.view %b, %off, 1
  %v = slice.load %s, 0
  ret %v
}
`;
    const c3 = compileNssaToWasm(sliceViewSrc);
    expect(WebAssembly.validate(c3.wasmBytes)).toBe(true);
    const mem3 = new WebAssembly.Memory({ initial: 1 });
    new BigInt64Array(mem3.buffer, 0, 4)[0] = 0x55aa55aan;
    const { instance: i3 } = await WebAssembly.instantiate(c3.wasmBytes, { env: { memory: mem3 } });
    expect(() => i3.exports.test_view_wrap(0, 0x20000000n)).toThrow();

    // 4. buf.load with idx = 0x20000000n MUST trap instead of wrapping to index 0
    const bufLoadSrc = `
fn test_buf_wrap(buf %b, %idx: i64) -> i64 {
  %v = buf.load %b, %idx
  ret %v
}
`;
    const c4 = compileNssaToWasm(bufLoadSrc);
    expect(WebAssembly.validate(c4.wasmBytes)).toBe(true);
    const mem4 = new WebAssembly.Memory({ initial: 1 });
    new BigInt64Array(mem4.buffer, 0, 4)[0] = 0x7777n;
    const { instance: i4 } = await WebAssembly.instantiate(c4.wasmBytes, { env: { memory: mem4 } });
    expect(i4.exports.test_buf_wrap(0, 0n)).toBe(0x7777n);
    expect(() => i4.exports.test_buf_wrap(0, 0x20000000n)).toThrow();

    // 5. Negative slice.view offset/length clamps to safe empty {off=0,len=0} (no trap,
    //    non-negative len, all load/store no-ops) rather than returning -1 or trapping.
    const negSliceSrc = `
fn test_slice_neg(buf.u8 %b, %off: i64, %len: i64) -> i64 {
  %s = slice.view.u8 %b, %off, %len
  %n = slice.len.u8 %s
  %v = slice.load.u8 %s, 0
  slice.store.u8 %s, 0, 7
  %m = buf.load.u8 %b, 0
  %r = i64.add %n, %v
  %q = i64.add %r, %m
  ret %q
}
`;
    const c5 = compileNssaToWasm(negSliceSrc);
    expect(WebAssembly.validate(c5.wasmBytes)).toBe(true);
    const mem5 = new WebAssembly.Memory({ initial: 1 });
    new Uint8Array(mem5.buffer)[0] = 9;
    const { instance: i5 } = await WebAssembly.instantiate(c5.wasmBytes, { env: { memory: mem5 } });
    expect(i5.exports.test_slice_neg(0, 0n, -1n)).toBe(9n);
    expect(i5.exports.test_slice_neg(0, -1n, 4n)).toBe(9n);
    expect(i5.exports.test_slice_neg(0, -1n, -4n)).toBe(9n);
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
    expect(() => compileNssaToWasm(multiAccSrc)).toThrow(/E_UNSUPPORTED_MULTI_ACCUMULATOR/);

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
});
