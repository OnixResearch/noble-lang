import { describe, expect, test } from 'bun:test';
import { existsSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  ORIGIN,
  SHARED_RUNTIME_ASSETS,
  STUDIO_STATIC_FILES,
  assertSafeOutDir,
  buildSite,
  repositoryFile,
} from './site.mjs';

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

      // Verify Cloudflare Pages _headers carries COOP/COEP + WASM/module/store MIME rules
      const headers = readFileSync(path.join(outDir, '_headers'), 'utf8');
      expect(headers).toContain('Cross-Origin-Opener-Policy: same-origin');
      expect(headers).toContain('Cross-Origin-Embedder-Policy: require-corp');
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
});
