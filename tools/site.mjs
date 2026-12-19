#!/usr/bin/env bun
// Static site builder for https://noble-lang.org — packages the Pure Noble SSA WASM Studio,
// Pure-Noble Browser WASM Unikernel MVP, and interactive demos (Dashboard, RWKV, Snake, Unikernel)
// as a deterministic static tree for Cloudflare Pages (`site-dist`).
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, realpathSync, rmSync, statSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { blake3Hex } from './noble-wasm-unikernel/blake3.mjs';
import { PROGRAMS, computeAlphaNormalizedBlake3 } from './noble-wasm-unikernel/studio.mjs';

export const BUN_VERSION = '1.3.10'; // Same Bun as the reviewed nixpkgs input and Pages workflow.
const ROOT = fileURLToPath(new URL('../', import.meta.url));
const STUDIO_REL_ROOT = 'tools/noble-wasm-unikernel';
export const ORIGIN = 'https://noble-lang.org';

const digest = bytes => createHash('sha256').update(bytes).digest('hex');

/**
 * Explicit allowlist of static runtime assets published from `tools/noble-wasm-unikernel/`
 * to the root of `https://noble-lang.org`. Excludes dev servers, verifier scripts, C sources,
 * and build tools.
 */
export const STUDIO_STATIC_FILES = [
  'index.html',
  'studio.html',
  'explorer/index.html',
  'arena/index.html',
  'unikernel.html',
  'studio.mjs',
  'blake3.mjs',
  'pure-os-wasm-peer.mjs',
  'noble-vm.mjs',
  'join/index.html',
  'join/tab-mesh.mjs',
  'join/wasm-job-worker.mjs',
  'join/qr.mjs',
  'join/mandelbrot.nssa',
  'kernels/mandelbrot.wasm',
  'protocols/resp.mjs',
  'noble-http.wasm',
  'noble-resp.wasm',
  'noble-kernels.wasm',
  'receipt.json',
  'kernels/bytes_eq.nssa',
  'kernels/bytes_eq.wasm',
  'kernels/fnv1a_hash_u8.nssa',
  'kernels/fnv1a_hash_u8.wasm',
  'kernels/k1_resp_ctrl_scan.nssa',
  'kernels/k1_resp_ctrl_scan.wasm',
  'kernels/resp_index_lf.nssa',
  'kernels/resp_index_lf.wasm',
  'kernels/rfc1071_cksum_u8.nssa',
  'kernels/rfc1071_cksum_u8.wasm',
  'pure-noble-mvp/index.html',
  'pure-noble-mvp/pure-noble-unikernel.wasm',
  'pure-noble-mvp/pure_unikernel.nssa',
  'pure-noble-mvp/pure-vm.mjs',
  'pure-noble-mvp/receipt.json',
  'demos/index.html',
  'demos/dashboard/index.html',
  'demos/dashboard/dashboard.mjs',
  'demos/dashboard/receipt.json',
  'demos/game/index.html',
  'demos/game/game-demo.mjs',
  'demos/game/noble_snake.nssa',
  'demos/game/noble_snake.wasm',
  'demos/game/receipt.json',
  'demos/rwkv/index.html',
  'demos/rwkv/rwkv-demo.mjs',
  'demos/rwkv/rwkv_tiny.nssa',
  'demos/rwkv/rwkv_tiny.wasm',
  'demos/rwkv/rwkv-weights.json',
  'demos/rwkv/receipt.json',
];

/**
 * Shared non-JS runtime assets outside `tools/noble-wasm-unikernel/` published into
 * the static site tree (website JS runtime is strictly self-contained under
 * `tools/noble-wasm-unikernel/` with zero imports from `tools/noble-spec-dossier/`).
 */
export const SHARED_RUNTIME_ASSETS = [
  {
    subtreeRel: 'kernels/os',
    fileRel: 'os_cont_suspend.nssa',
    outRel: 'os_cont_suspend.nssa',
  },
];

export function repositoryFile(subtreeDir, file) {
  if (
    path.posix.isAbsolute(file) ||
    file === '..' ||
    file.startsWith('../') ||
    file.includes('/../') ||
    file.endsWith('/..') ||
    file.includes('\\') ||
    /[\x00-\x1f\x7f]/.test(file)
  ) {
    throw new Error(`path outside allowed subtree: ${file}`);
  }
  const subtreeReal = realpathSync(subtreeDir);
  const absolute = realpathSync(path.join(subtreeReal, file));
  if (absolute !== subtreeReal && !absolute.startsWith(subtreeReal + path.sep)) {
    throw new Error(`symlink outside allowed subtree: ${file}`);
  }
  return absolute;
}

function resolveRealWithExistingAncestor(targetPath) {
  let cursor = path.resolve(targetPath);
  const missingTail = [];
  while (!existsSync(cursor)) {
    const parent = path.dirname(cursor);
    if (parent === cursor) break;
    missingTail.unshift(path.basename(cursor));
    cursor = parent;
  }
  const realBase = existsSync(cursor) ? realpathSync(cursor) : cursor;
  return missingTail.length > 0 ? path.join(realBase, ...missingTail) : realBase;
}

export function assertSafeOutDir(resolvedRoot, resolvedOut) {
  const rootReal = realpathSync(resolvedRoot);
  const realOut = resolveRealWithExistingAncestor(resolvedOut);
  const parsed = path.parse(realOut);
  if (realOut === parsed.root) {
    throw new Error(`refusing to remove filesystem root as outDir: ${realOut}`);
  }
  const homeDir = os.homedir();
  if (homeDir) {
    const homeReal = existsSync(homeDir) ? realpathSync(homeDir) : path.resolve(homeDir);
    if (realOut === homeReal) {
      throw new Error(`refusing to remove home directory as outDir: ${realOut}`);
    }
  }
  if (realOut === rootReal || rootReal.startsWith(realOut + path.sep)) {
    throw new Error(`refusing to remove repository root or ancestor as outDir: ${realOut}`);
  }
}

export const STATIC_CSP = [
  "default-src 'self'",
  "script-src 'self' 'unsafe-inline' 'wasm-unsafe-eval'",
  "style-src 'self' 'unsafe-inline'",
  "img-src 'self' data: blob:",
  "worker-src 'self' blob:",
  "connect-src 'self' wss://noble-lang.org",
  "object-src 'none'",
  "base-uri 'self'",
  "frame-ancestors 'none'",
  "form-action 'self'",
].join('; ');

function buildStaticHeaders() {
  return [
    '/*',
    '  Cross-Origin-Opener-Policy: same-origin',
    '  Cross-Origin-Embedder-Policy: require-corp',
    '  X-Content-Type-Options: nosniff',
    '  X-Frame-Options: DENY',
    '  Referrer-Policy: no-referrer',
    `  Content-Security-Policy: ${STATIC_CSP}`,
    '',
    '/*.wasm',
    '  Content-Type: application/wasm',
    '',
    '/*.mjs',
    '  Content-Type: text/javascript; charset=utf-8',
    '',
    '/*.nssa',
    '  Content-Type: text/plain; charset=utf-8',
    '',
    '/store/*',
    '  Content-Type: application/json; charset=utf-8',
    '',
  ].join('\n');
}

function buildStaticStoreEntries(checkedFiles) {
  const byHash = new Map();
  const items = [];

  for (const prog of PROGRAMS) {
    const key = `kernels/${prog.kernelFile}`;
    const rawBytes = checkedFiles.get(key);
    if (!rawBytes) {
      throw new Error(`missing allowlisted kernel source required by PROGRAMS: ${key}`);
    }
    const wasmFile = `kernels/${prog.kernelFile.replace(/\.nssa$/, '.wasm')}`;
    const wasmBytes = checkedFiles.get(wasmFile);
    if (!wasmBytes) {
      throw new Error(`missing allowlisted precompiled wasm required by PROGRAMS: ${wasmFile}`);
    }
    const source = rawBytes.toString('utf8');
    const id = computeAlphaNormalizedBlake3(source);
    const artifactBlake3 = blake3Hex(wasmBytes);
    const x86 = prog.x86Counterpart
      ? {
          fnName: prog.x86Counterpart.fnName,
          isa: prog.x86Counterpart.isa,
          sizeBytes: prog.x86Counterpart.sizeBytes,
          textBlake3: prog.x86Counterpart.textBlake3 || null,
          theorem: prog.x86Counterpart.theorem,
          proofFile: prog.x86Counterpart.proofFile,
          sorryAx: prog.x86Counterpart.sorryAx,
          nativeAxioms: prog.x86Counterpart.nativeAxioms,
          verification_tier: 'T1_NATIVE_BYTES',
        }
      : null;
    const entry = {
      programId: prog.id,
      kernelFile: prog.kernelFile,
      exportName: prog.exportName,
      shortTitle: prog.shortTitle,
      signature: prog.signature,
      wasmFile,
      verification_tier: 'T2_PORTABLE_BYTECODE',
      canonicalBlake3: id.canonicalBlake3,
      rawSourceBlake3: id.rawSourceBlake3,
      artifact_blake3: artifactBlake3,
      artifact_len: wasmBytes.byteLength,
      x86Counterpart: x86,
      source,
    };
    byHash.set(id.canonicalBlake3, { ...entry, matchKind: 'canonical' });
    if (!byHash.has(id.rawSourceBlake3)) {
      byHash.set(id.rawSourceBlake3, { ...entry, matchKind: 'raw' });
    }
    if (!byHash.has(artifactBlake3)) {
      byHash.set(artifactBlake3, { ...entry, matchKind: 'artifact' });
    }
    items.push({
      programId: entry.programId,
      kernelFile: entry.kernelFile,
      exportName: entry.exportName,
      shortTitle: entry.shortTitle,
      wasmFile: entry.wasmFile,
      verification_tier: entry.verification_tier,
      canonicalBlake3: entry.canonicalBlake3,
      rawSourceBlake3: entry.rawSourceBlake3,
      artifact_blake3: entry.artifact_blake3,
      artifact_len: entry.artifact_len,
    });
  }

  return { byHash, items };
}

export function buildSite({ root = ROOT, outDir, revision = 'main' } = {}) {
  if (!outDir) throw new Error('buildSite requires outDir');
  const resolvedRoot = path.resolve(root);
  const studioDir = repositoryFile(resolvedRoot, STUDIO_REL_ROOT);
  const resolvedOut = path.resolve(outDir);
  assertSafeOutDir(resolvedRoot, resolvedOut);

  if (existsSync(resolvedOut)) {
    rmSync(resolvedOut, { recursive: true, force: true });
  }
  mkdirSync(resolvedOut, { recursive: true });

  const manifestFiles = [];
  const writeOutput = (relPath, data) => {
    const buf = typeof data === 'string' ? Buffer.from(data, 'utf8') : Buffer.from(data);
    const dest = path.join(resolvedOut, relPath);
    mkdirSync(path.dirname(dest), { recursive: true });
    writeFileSync(dest, buf);
    manifestFiles.push({
      path: relPath,
      bytes: buf.byteLength,
      sha256: digest(buf),
    });
  };

  const checkedFiles = new Map();
  for (const relPath of STUDIO_STATIC_FILES) {
    const src = repositoryFile(studioDir, relPath);
    const st = statSync(src);
    if (!st.isFile()) {
      throw new Error(`expected file for static asset: ${relPath}`);
    }
    const rawBytes = readFileSync(src);
    checkedFiles.set(relPath, rawBytes);
    writeOutput(relPath, rawBytes);
  }

  for (const asset of SHARED_RUNTIME_ASSETS) {
    const subtreeDir = repositoryFile(resolvedRoot, asset.subtreeRel);
    const src = repositoryFile(subtreeDir, asset.fileRel);
    const st = statSync(src);
    if (!st.isFile()) {
      throw new Error(`expected file for shared runtime asset: ${asset.subtreeRel}/${asset.fileRel}`);
    }
    writeOutput(asset.outRel, readFileSync(src));
  }

  // Pre-build static content-addressed BLAKE3 store JSON endpoints strictly from already-checked bytes
  const store = buildStaticStoreEntries(checkedFiles);
  writeOutput(
    'store/index.json',
    JSON.stringify(
      {
        schema: 'noble-content-store/v1',
        count: store.items.length,
        items: store.items,
      },
      null,
      2,
    ) + '\n',
  );
  for (const [hash, entry] of store.byHash.entries()) {
    writeOutput(
      `store/${hash}`,
      JSON.stringify(
        {
          schema: 'noble-content-store-entry/v1',
          hash,
          matchKind: entry.matchKind,
          programId: entry.programId,
          kernelFile: entry.kernelFile,
          exportName: entry.exportName,
          shortTitle: entry.shortTitle,
          signature: entry.signature,
          wasmFile: entry.wasmFile,
          verification_tier: entry.verification_tier,
          canonicalBlake3: entry.canonicalBlake3,
          rawSourceBlake3: entry.rawSourceBlake3,
          artifact_blake3: entry.artifact_blake3,
          artifact_len: entry.artifact_len,
          x86Counterpart: entry.x86Counterpart,
          source: entry.source,
        },
        null,
        2,
      ) + '\n',
    );
  }

  // Cloudflare Pages headers (COOP/COEP + MIME types) & robots.txt
  writeOutput('_headers', buildStaticHeaders());
  writeOutput('robots.txt', `User-agent: *\nAllow: /\nSitemap: ${ORIGIN}/sitemap.txt\n`);
  writeOutput(
    'sitemap.txt',
    [
      `${ORIGIN}/`,
      `${ORIGIN}/studio.html`,
      `${ORIGIN}/explorer/`,
      `${ORIGIN}/arena/`,
      `${ORIGIN}/pure-noble-mvp/index.html`,
      `${ORIGIN}/demos/index.html`,
      `${ORIGIN}/demos/dashboard/index.html`,
      `${ORIGIN}/demos/rwkv/index.html`,
      `${ORIGIN}/demos/game/index.html`,
      `${ORIGIN}/unikernel.html`,
    ].join('\n') + '\n',
  );

  manifestFiles.sort((a, b) => a.path.localeCompare(b.path));
  const manifest = {
    schema: 'noble-wasm-studio-site/v1',
    origin: ORIGIN,
    revision,
    bun_version: BUN_VERSION,
    file_count: manifestFiles.length,
    files: manifestFiles,
  };
  writeFileSync(path.join(resolvedOut, 'site-manifest.json'), JSON.stringify(manifest, null, 2) + '\n');
  return manifest;
}

function parseArgs(argv) {
  const cmd = argv[0];
  if (cmd !== 'build') {
    throw new Error('Usage: bun tools/site.mjs build --out <DIR> [--revision <REV>]');
  }
  let outDir = '';
  let revision = 'main';
  for (let i = 1; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--out' && argv[i + 1]) {
      outDir = argv[++i];
    } else if (a === '--revision' && argv[i + 1]) {
      revision = argv[++i];
    } else {
      throw new Error(`Unknown argument: ${a}`);
    }
  }
  if (!outDir) throw new Error('Missing --out <DIR>');
  return { outDir, revision };
}

if (import.meta.main) {
  const { outDir, revision } = parseArgs(process.argv.slice(2));
  const manifest = buildSite({ outDir, revision });
  console.log(
    JSON.stringify({
      status: 'ok',
      origin: manifest.origin,
      revision: manifest.revision,
      file_count: manifest.file_count,
      out_dir: path.resolve(outDir),
    }),
  );
}
