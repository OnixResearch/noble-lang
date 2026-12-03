import { describe, expect, test } from 'bun:test';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { ORIGIN, STUDIO_STATIC_FILES, buildSite, repositoryFile } from './site.mjs';

const ROOT = fileURLToPath(new URL('../', import.meta.url));

describe('noble-lang.org WASM Studio static site build', () => {
  test('repositoryFile rejects path traversal and absolute paths', () => {
    expect(() => repositoryFile(ROOT, '../etc/passwd')).toThrow();
    expect(() => repositoryFile(ROOT, '/etc/passwd')).toThrow();
    expect(() => repositoryFile(ROOT, 'tools\\site.mjs')).toThrow();
  });

  test('buildSite emits complete static WASM Studio tree with COOP/COEP headers and store index', () => {
    const tmpDir = mkdtempSync(path.join(os.tmpdir(), 'noble-site-test-'));
    try {
      const outDir = path.join(tmpDir, 'site-dist');
      const manifest = buildSite({ root: ROOT, outDir, revision: 'test-rev' });

      expect(manifest.schema).toBe('noble-wasm-studio-site/v1');
      expect(manifest.origin).toBe(ORIGIN);
      expect(manifest.revision).toBe('test-rev');

      for (const rel of STUDIO_STATIC_FILES) {
        const full = path.join(outDir, rel);
        expect(existsSync(full)).toBe(true);
      }

      // Root HTML is the Pure Noble SSA WASM Studio
      const rootHtml = readFileSync(path.join(outDir, 'index.html'), 'utf8');
      expect(rootHtml).toContain('Noble');
      expect(rootHtml).toContain('./pure-noble-mvp/index.html');
      expect(rootHtml).toContain('./demos/dashboard/index.html');
      expect(rootHtml).toContain('./demos/rwkv/index.html');
      expect(rootHtml).toContain('./demos/game/index.html');
      expect(rootHtml).toContain('./unikernel.html');

      // Cloudflare Pages _headers carries COOP/COEP + WASM MIME
      const headers = readFileSync(path.join(outDir, '_headers'), 'utf8');
      expect(headers).toContain('Cross-Origin-Opener-Policy: same-origin');
      expect(headers).toContain('Cross-Origin-Embedder-Policy: require-corp');
      expect(headers).toContain('Content-Type: application/wasm');

      // Static content-addressed BLAKE3 store index exists and resolves every entry
      const storeIdx = JSON.parse(readFileSync(path.join(outDir, 'store/index.json'), 'utf8'));
      expect(storeIdx.schema).toBe('noble-content-store/v1');
      expect(storeIdx.count).toBeGreaterThanOrEqual(5);
      for (const item of storeIdx.items) {
        expect(existsSync(path.join(outDir, 'store', item.canonicalBlake3))).toBe(true);
      }

      // Deterministic manifest written cleanly
      const diskManifest = JSON.parse(readFileSync(path.join(outDir, 'site-manifest.json'), 'utf8'));
      expect(diskManifest.file_count).toBe(manifest.file_count);
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });
});
