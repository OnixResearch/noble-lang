#!/usr/bin/env bun
/**
 * Noble Reusable Browser WASM Unikernel Builder (`GPU-HW-55D`)
 *
 * Extracts the REAL freestanding bare-metal C11 RFC 793 Ethernet/ARP/IPv4/ICMP/TCP
 * stack (`unikernel_net.rs`) and RESP2 KV engine (`unikernel_resp.rs`) read-only,
 * links them with the protocol-agnostic `wasm_platform.c` and any pluggable guest app
 * implementing `wasm_app.h`, and emits standalone `< 64 KB` freestanding `.wasm` images!
 *
 * Usage:
 *   bun tools/noble-wasm-unikernel/build-wasm-unikernel.mjs
 *       (default: builds BOTH `noble-resp.wasm` AND `noble-http.wasm`)
 *   bun tools/noble-wasm-unikernel/build-wasm-unikernel.mjs --app resp --out noble-resp.wasm
 *   bun tools/noble-wasm-unikernel/build-wasm-unikernel.mjs --app http --out noble-http.wasm
 *   bun tools/noble-wasm-unikernel/build-wasm-unikernel.mjs --app /path/to/custom.c --out custom.wasm
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

export const CLANG_BIN =
  process.env.NOBLE_WASM_CLANG ||
  '/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang';
export const WASM_LD_BIN =
  process.env.NOBLE_WASM_LD ||
  '/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/wasm-ld';

const UNIKERNEL_NET_RS = path.join(REPO_ROOT, 'tools', 'noble-gpu-lower', 'src', 'unikernel_net.rs');
const UNIKERNEL_RESP_RS = path.join(REPO_ROOT, 'tools', 'noble-gpu-lower', 'src', 'unikernel_resp.rs');

/* =========================================================================
 * Pure-JS Standard BLAKE3 (zero deps, exact match with in-guest C BLAKE3)
 * ========================================================================= */

const B3_IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);
const B3_MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_START = 1;
const B3_CHUNK_END = 2;
const B3_PARENT = 4;
const B3_ROOT = 8;

function rotr32(x, n) {
  return ((x >>> n) | (x << (32 - n))) >>> 0;
}

function b3G(s, a, b, c, d, mx, my) {
  s[a] = (s[a] + s[b] + mx) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b] + my) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 7);
}

function b3Compress(cv, blockWords, counter, blockLen, flags) {
  const s = new Uint32Array(16);
  for (let i = 0; i < 8; i++) s[i] = cv[i];
  s[8] = B3_IV[0];
  s[9] = B3_IV[1];
  s[10] = B3_IV[2];
  s[11] = B3_IV[3];
  s[12] = counter >>> 0;
  s[13] = Math.floor(counter / 0x100000000) >>> 0;
  s[14] = blockLen >>> 0;
  s[15] = flags >>> 0;

  let m = new Uint32Array(blockWords);
  for (let r = 0; r < 7; r++) {
    b3G(s, 0, 4, 8, 12, m[0], m[1]);
    b3G(s, 1, 5, 9, 13, m[2], m[3]);
    b3G(s, 2, 6, 10, 14, m[4], m[5]);
    b3G(s, 3, 7, 11, 15, m[6], m[7]);
    b3G(s, 0, 5, 10, 15, m[8], m[9]);
    b3G(s, 1, 6, 11, 12, m[10], m[11]);
    b3G(s, 2, 7, 8, 13, m[12], m[13]);
    b3G(s, 3, 4, 9, 14, m[14], m[15]);
    if (r < 6) {
      const next = new Uint32Array(16);
      for (let i = 0; i < 16; i++) next[i] = m[B3_MSG_PERM[i]];
      m = next;
    }
  }
  const out = new Uint32Array(16);
  for (let i = 0; i < 8; i++) {
    out[i] = (s[i] ^ s[i + 8]) >>> 0;
    out[i + 8] = (s[i + 8] ^ cv[i]) >>> 0;
  }
  return out;
}

function b3ChunkCv(chunk, chunkCounter, isRoot) {
  let cv = new Uint32Array(B3_IV);
  if (chunk.length === 0) {
    const words = new Uint32Array(16);
    const flags = B3_CHUNK_START | B3_CHUNK_END | (isRoot ? B3_ROOT : 0);
    return b3Compress(cv, words, chunkCounter, 0, flags).subarray(0, 8);
  }
  let off = 0;
  while (off < chunk.length) {
    const blen = Math.min(64, chunk.length - off);
    const blk = new Uint8Array(64);
    blk.set(chunk.subarray(off, off + blen), 0);
    const dv = new DataView(blk.buffer);
    const words = new Uint32Array(16);
    for (let i = 0; i < 16; i++) words[i] = dv.getUint32(i * 4, true);
    let flags = 0;
    if (off === 0) flags |= B3_CHUNK_START;
    if (off + blen === chunk.length) {
      flags |= B3_CHUNK_END;
      if (isRoot) flags |= B3_ROOT;
    }
    cv = new Uint32Array(b3Compress(cv, words, chunkCounter, blen, flags).subarray(0, 8));
    off += blen;
  }
  return cv;
}

export function blake3Bytes(data) {
  const bytes = data instanceof Uint8Array ? data : new Uint8Array(data);
  const out = new Uint8Array(32);
  const outDv = new DataView(out.buffer);
  if (bytes.length <= 1024) {
    const cv = b3ChunkCv(bytes, 0, true);
    for (let i = 0; i < 8; i++) outDv.setUint32(i * 4, cv[i], true);
    return out;
  }
  const stack = [];
  let pos = 0;
  let chunkIdx = 0;
  while (pos < bytes.length) {
    const clen = Math.min(1024, bytes.length - pos);
    let cv = b3ChunkCv(bytes.subarray(pos, pos + clen), chunkIdx, false);
    pos += clen;
    chunkIdx++;
    let total = chunkIdx;
    if (pos < bytes.length) {
      while ((total & 1) === 0) {
        const left = stack.pop();
        const pw = new Uint32Array(16);
        pw.set(left, 0);
        pw.set(cv, 8);
        cv = new Uint32Array(b3Compress(B3_IV, pw, 0, 64, B3_PARENT).subarray(0, 8));
        total >>>= 1;
      }
      stack.push(cv);
    } else {
      while (stack.length > 1) {
        const left = stack.pop();
        const pw = new Uint32Array(16);
        pw.set(left, 0);
        pw.set(cv, 8);
        cv = new Uint32Array(b3Compress(B3_IV, pw, 0, 64, B3_PARENT).subarray(0, 8));
      }
      const rootW = new Uint32Array(16);
      rootW.set(stack[0], 0);
      rootW.set(cv, 8);
      const out16 = b3Compress(B3_IV, rootW, 0, 64, B3_PARENT | B3_ROOT);
      for (let i = 0; i < 8; i++) outDv.setUint32(i * 4, out16[i], true);
      return out;
    }
  }
  return out;
}

export function bytesToHex(bytes) {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('');
}

/* =========================================================================
 * Rust Raw String Extractor (Read-Only Extraction from unikernel_{net,resp}.rs)
 * ========================================================================= */

function extractRustRawConst(rsText, constName) {
  const needle = `pub const ${constName}: &str = r`;
  const idx = rsText.indexOf(needle);
  if (idx < 0) {
    throw new Error(`Could not locate \`${needle}\` in Rust source`);
  }
  let p = idx + needle.length;
  let hashes = 0;
  while (rsText[p] === '#') {
    hashes++;
    p++;
  }
  if (rsText[p] !== '"') {
    throw new Error(`Expected '"' opening raw string for ${constName}`);
  }
  const start = p + 1;
  const closing = `"${'#'.repeat(hashes)};`;
  const end = rsText.indexOf(closing, start);
  if (end < 0) {
    throw new Error(`Could not locate closing delimiter \`${closing}\` for ${constName}`);
  }
  return rsText.slice(start, end);
}

function runTool(bin, args, label) {
  const res = spawnSync(bin, args, { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  if (res.status !== 0) {
    throw new Error(
      `${label} failed (exit=${res.status}):\nCMD: ${bin} ${args.join(' ')}\nSTDERR:\n${res.stderr}\nSTDOUT:\n${res.stdout}`,
    );
  }
  return res;
}

function writeManifestHashHeader(headerPath, digest32) {
  const bytes = Array.from(digest32, (b) => `0x${b.toString(16).padStart(2, '0')}u`).join(', ');
  const content =
    `#ifndef NOBLE_WASM_MANIFEST_HASH_H\n` +
    `#define NOBLE_WASM_MANIFEST_HASH_H\n` +
    `#include <stdint.h>\n` +
    `static const uint8_t NOBLE_EXPECTED_MANIFEST_BLAKE3[32] = { ${bytes} };\n` +
    `#endif\n`;
  fs.writeFileSync(headerPath, content, 'utf8');
}

function resolveAppSpec(appArg) {
  if (appArg === 'resp') {
    return {
      id: 'resp',
      appC: path.join(__dirname, 'apps', 'resp_app.c'),
      linkRespEngine: true,
      defaultOut: path.join(__dirname, 'noble-resp.wasm'),
      maxBytes: 65536,
    };
  }
  if (appArg === 'http') {
    return {
      id: 'http',
      appC: path.join(__dirname, 'apps', 'http_echo_app.c'),
      linkRespEngine: false,
      defaultOut: path.join(__dirname, 'noble-http.wasm'),
      maxBytes: 32768,
    };
  }
  const resolved = path.resolve(appArg);
  if (!fs.existsSync(resolved)) {
    throw new Error(`Custom app source not found: ${resolved}`);
  }
  const stem = path.basename(resolved, path.extname(resolved)).replace(/[^a-zA-Z0-9_-]/g, '_');
  return {
    id: stem,
    appC: resolved,
    linkRespEngine: false,
    defaultOut: path.join(__dirname, `noble-${stem}.wasm`),
    maxBytes: 65536,
  };
}

export async function buildWasmUnikernel({ app = 'resp', outPath = null } = {}) {
  const spec = resolveAppSpec(app);
  const finalOut = outPath ? path.resolve(outPath) : spec.defaultOut;

  assert.ok(fs.existsSync(CLANG_BIN), `Missing unwrapped Clang 21.1.8 at ${CLANG_BIN}`);
  assert.ok(fs.existsSync(WASM_LD_BIN), `Missing wasm-ld 21.1.8 at ${WASM_LD_BIN}`);
  assert.ok(fs.existsSync(UNIKERNEL_NET_RS), `Missing ${UNIKERNEL_NET_RS}`);
  assert.ok(fs.existsSync(UNIKERNEL_RESP_RS), `Missing ${UNIKERNEL_RESP_RS}`);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `noble_wasm_build_${spec.id}_`));
  try {
    // 1. Read-only extraction of real freestanding C11 sources from Rust modules
    const netRs = fs.readFileSync(UNIKERNEL_NET_RS, 'utf8');
    const netH = extractRustRawConst(netRs, 'UNIKERNEL_NET_H');
    const netC = extractRustRawConst(netRs, 'UNIKERNEL_NET_C');
    fs.writeFileSync(path.join(tmpDir, 'unikernel_net.h'), netH, 'utf8');
    fs.writeFileSync(path.join(tmpDir, 'unikernel_net.c'), netC, 'utf8');

    if (spec.linkRespEngine) {
      const respRs = fs.readFileSync(UNIKERNEL_RESP_RS, 'utf8');
      const respH = extractRustRawConst(respRs, 'UNIKERNEL_RESP_H');
      const respC = extractRustRawConst(respRs, 'UNIKERNEL_RESP_C');
      fs.writeFileSync(path.join(tmpDir, 'unikernel_resp.h'), respH, 'utf8');
      fs.writeFileSync(path.join(tmpDir, 'unikernel_resp.c'), respC, 'utf8');
    }

    const commonCFlags = [
      '--target=wasm32',
      '-O3',
      '-msimd128',
      '-mbulk-memory',
      '-ffreestanding',
      '-nostdlib',
      '-fno-builtin',
      '-ffunction-sections',
      '-fdata-sections',
      '-Wall',
      '-Wextra',
      '-Wno-unused-parameter',
      '-I',
      tmpDir,
      '-I',
      __dirname,
    ];

    // Compile unikernel_net.c, optional unikernel_resp.c, and the pluggable guest app
    const objFiles = [];
    const netObj = path.join(tmpDir, 'unikernel_net.o');
    runTool(
      CLANG_BIN,
      [...commonCFlags, '-c', path.join(tmpDir, 'unikernel_net.c'), '-o', netObj],
      'clang unikernel_net.c',
    );
    objFiles.push(netObj);

    if (spec.linkRespEngine) {
      const respObj = path.join(tmpDir, 'unikernel_resp.o');
      runTool(
        CLANG_BIN,
        [...commonCFlags, '-c', path.join(tmpDir, 'unikernel_resp.c'), '-o', respObj],
        'clang unikernel_resp.c',
      );
      objFiles.push(respObj);
    }

    const appObj = path.join(tmpDir, 'guest_app.o');
    runTool(CLANG_BIN, [...commonCFlags, '-c', spec.appC, '-o', appObj], `clang ${spec.appC}`);
    objFiles.push(appObj);

    const platSrc = path.join(__dirname, 'wasm_platform.c');
    const platObj = path.join(tmpDir, 'wasm_platform.o');
    const hashHeader = path.join(tmpDir, 'wasm_manifest_hash.h');
    const pass1Wasm = path.join(tmpDir, 'pass1.wasm');

    const ldFlagsBase = [
      '--no-entry',
      '--gc-sections',
      '--stack-first',
      '-z',
      'stack-size=65536',
      '--allow-undefined',
      '--strip-all',
    ];

    // Pass 1: placeholder manifest hash -> extract exact compiled manifest bytes from linear memory
    writeManifestHashHeader(hashHeader, new Uint8Array(32));
    runTool(CLANG_BIN, [...commonCFlags, '-c', platSrc, '-o', platObj], 'clang wasm_platform.c (pass 1)');
    runTool(WASM_LD_BIN, [...ldFlagsBase, platObj, ...objFiles, '-o', pass1Wasm], 'wasm-ld (pass 1)');

    const pass1Bytes = fs.readFileSync(pass1Wasm);
    const pass1Mod = await WebAssembly.compile(pass1Bytes);
    const pass1Inst = await WebAssembly.instantiate(pass1Mod, {
      env: {
        host_serial_write() {},
        host_tx_eth_frame() {},
      },
    });
    const mPtr = pass1Inst.exports.wasm_get_manifest_ptr();
    const mLen = pass1Inst.exports.wasm_get_manifest_len();
    const manifestBytes = new Uint8Array(pass1Inst.exports.memory.buffer, mPtr, mLen).slice();

    // Compute domain-separated BLAKE3("noble-pcc-text/v1\0" || manifestBytes)
    const dom = new TextEncoder().encode('noble-pcc-text/v1\0');
    const combined = new Uint8Array(dom.length + manifestBytes.length);
    combined.set(dom, 0);
    combined.set(manifestBytes, dom.length);
    const expectedDigest = blake3Bytes(combined);
    const expectedDigestHex = bytesToHex(expectedDigest);

    // Pass 2: bake real expected BLAKE3 digest into .rodata and link final .wasm
    writeManifestHashHeader(hashHeader, expectedDigest);
    runTool(CLANG_BIN, [...commonCFlags, '-c', platSrc, '-o', platObj], 'clang wasm_platform.c (pass 2)');
    fs.mkdirSync(path.dirname(finalOut), { recursive: true });
    runTool(WASM_LD_BIN, [...ldFlagsBase, platObj, ...objFiles, '-o', finalOut], 'wasm-ld (final)');

    const finalBytes = fs.readFileSync(finalOut);
    assert.ok(
      finalBytes.length < spec.maxBytes,
      `WASM binary ${finalOut} size ${finalBytes.length} bytes >= strict limit ${spec.maxBytes} bytes`,
    );

    // Audit final WebAssembly module imports & exports (ZERO libc imports allowed!)
    const finalMod = await WebAssembly.compile(finalBytes);
    const imports = WebAssembly.Module.imports(finalMod).map((im) => `${im.module}.${im.name}`);
    const expectedImports = ['env.host_serial_write', 'env.host_tx_eth_frame'].sort();
    assert.deepEqual(
      [...imports].sort(),
      expectedImports,
      `Unexpected WASM imports in ${finalOut}: got [${imports.join(', ')}], expected [${expectedImports.join(', ')}]`,
    );

    const exportNames = new Set(WebAssembly.Module.exports(finalMod).map((ex) => ex.name));
    for (const req of [
      'memory',
      'wasm_boot',
      'wasm_rx_eth_frame',
      'wasm_get_rx_buf_ptr',
      'wasm_get_rx_buf_cap',
      'wasm_get_stats_ptr',
      'wasm_get_app_name_ptr',
      'wasm_get_app_default_port',
      'wasm_reset',
    ]) {
      assert.ok(exportNames.has(req), `Missing required WASM export \`${req}\` in ${finalOut}`);
    }

    const sha256 = crypto.createHash('sha256').update(finalBytes).digest('hex');
    const wasmBlake3 = bytesToHex(blake3Bytes(finalBytes));

    return {
      app: spec.id,
      outPath: finalOut,
      sizeBytes: finalBytes.length,
      sizeKiB: Number((finalBytes.length / 1024).toFixed(2)),
      maxBytes: spec.maxBytes,
      sha256,
      blake3: wasmBlake3,
      manifestBlake3: expectedDigestHex,
      manifestBytes: manifestBytes.length,
      imports: [...imports].sort(),
      exports: [...exportNames].sort(),
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export async function buildAllDefaultGuests() {
  const resp = await buildWasmUnikernel({ app: 'resp' });
  const http = await buildWasmUnikernel({ app: 'http' });
  return { resp, http };
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  const appIdx = args.indexOf('--app');
  const outIdx = args.indexOf('--out');

  if (appIdx >= 0) {
    const app = args[appIdx + 1];
    assert.ok(app, '--app requires an argument (<resp|http|/path/to/app.c>)');
    const outPath = outIdx >= 0 ? args[outIdx + 1] : null;
    const res = await buildWasmUnikernel({ app, outPath });
    console.log(
      `[BUILD OK] ${path.basename(res.outPath)} | ${res.sizeBytes} bytes (${res.sizeKiB} KiB < ${res.maxBytes / 1024} KiB) | sha256=${res.sha256.slice(0, 16)}... | blake3=${res.blake3.slice(0, 16)}... | imports=[${res.imports.join(', ')}]`,
    );
  } else {
    const { resp, http } = await buildAllDefaultGuests();
    for (const res of [resp, http]) {
      console.log(
        `[BUILD OK] ${path.basename(res.outPath)} | ${res.sizeBytes} bytes (${res.sizeKiB} KiB < ${res.maxBytes / 1024} KiB) | sha256=${res.sha256.slice(0, 16)}... | blake3=${res.blake3.slice(0, 16)}... | imports=[${res.imports.join(', ')}]`,
      );
    }
  }
}
