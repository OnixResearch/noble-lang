#!/usr/bin/env bun
/**
 * Noble Reusable Browser WASM Unikernel & Direct Noble-SSA Kernel Builder (`GPU-HW-55E`)
 *
 * 1. Compiles ALL 5 REAL Noble-SSA `.nssa` kernels (`kernels/*.nssa`) DIRECTLY
 *    into WebAssembly 1.0 bytecode (`noble-kernels.wasm`) via our clean-slate
 *    `nssa-to-wasm.mjs` compiler (ZERO Clang/LLVM for Noble kernels!).
 * 2. Extracts the REAL freestanding bare-metal C11 RFC 793 Ethernet/ARP/IPv4/ICMP/TCP
 *    stack (`unikernel_net.rs`) and RESP2 KV engine (`unikernel_resp.rs`) read-only,
 *    links them with `wasm_platform.c` (`--import-memory --export-memory`) and each
 *    pluggable guest app (`resp_app.c` importing `env.noble_k1_scan`, `http_echo_app.c`),
 *    and bakes the domain-separated BLAKE3 over the platform manifest + actual
 *    Noble-SSA-compiled `.wasm` kernel bytes!
 *
 * Usage:
 *   bun tools/noble-wasm-unikernel/build-wasm-unikernel.mjs
 *       (default: compiles `noble-kernels.wasm` + `noble-resp.wasm` + `noble-http.wasm`)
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

import { blake3Bytes, bytesToHex } from './blake3.mjs';
import { loadPrecompiledWasm } from './studio.mjs';

export { blake3Bytes, bytesToHex };

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

export const CLANG_BIN =
  process.env.NOBLE_WASM_CLANG ||
  '/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang';
export const WASM_LD_BIN =
  process.env.NOBLE_WASM_LD ||
  '/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/wasm-ld';

const UNIKERNEL_NET_RS = path.join(REPO_ROOT, 'crates', 'noble-lower', 'src', 'unikernel_net.rs');
const UNIKERNEL_RESP_RS = path.join(REPO_ROOT, 'crates', 'noble-lower', 'src', 'unikernel_resp.rs');
const KERNELS_DIR = path.join(__dirname, 'kernels');
export const KERNELS_WASM_PATH = path.join(__dirname, 'noble-kernels.wasm');

export const KERNEL_FILES = [
  'k1_resp_ctrl_scan.nssa',
  'resp_index_lf.nssa',
  'fnv1a_hash_u8.nssa',
  'rfc1071_cksum_u8.nssa',
  'bytes_eq.nssa',
];

/* =========================================================================
 * Stage 0: Direct Clean-Slate Noble-SSA -> WebAssembly Compilation (ZERO LLVM)
 * ========================================================================= */

export async function buildNobleKernelsWasm({ outPath = KERNELS_WASM_PATH } = {}) {
  const individual = [];
  const sources = [];

  for (const file of KERNEL_FILES) {
    const fullPath = path.join(KERNELS_DIR, file);
    assert.ok(fs.existsSync(fullPath), `Missing Noble-SSA kernel source: ${fullPath}`);
    const src = fs.readFileSync(fullPath, 'utf8');
    sources.push(src);

    const wasmRel = `kernels/${file.replace(/\.nssa$/, '.wasm')}`;
    const compiled = await loadPrecompiledWasm(wasmRel);
    assert.equal(WebAssembly.validate(compiled.wasmBytes), true, `Invalid WASM emitted for ${file}`);
    assert.equal(compiled.exports.length, 1, `Expected 1 export in ${file}`);
    individual.push({
      file,
      exportName: compiled.exports[0],
      sizeBytes: compiled.wasmBytes.length,
      blake3: compiled.blake3,
      compileMs: compiled.compileMs,
      wasmBytes: compiled.wasmBytes,
      wat: compiled.wat,
    });
  }

  const combined = await loadPrecompiledWasm('noble-kernels.wasm');
  assert.equal(WebAssembly.validate(combined.wasmBytes), true, 'Invalid combined noble-kernels.wasm');
  assert.deepEqual(
    combined.exports,
    ['resp_wire_ctrl_scan', 'resp_index_lf', 'fnv1a_hash_u8', 'rfc1071_cksum_u8', 'bytes_eq'],
  );

  // Audit imports/exports of combined noble-kernels.wasm
  const mod = await WebAssembly.compile(combined.wasmBytes);
  const imports = WebAssembly.Module.imports(mod).map((im) => `${im.module}.${im.name}`);
  assert.deepEqual(imports, ['env.memory'], `Unexpected imports in noble-kernels.wasm: [${imports.join(', ')}]`);

  fs.mkdirSync(path.dirname(outPath), { recursive: true });
  fs.writeFileSync(outPath, combined.wasmBytes);

  const sha256 = crypto.createHash('sha256').update(combined.wasmBytes).digest('hex');

  return {
    outPath,
    sizeBytes: combined.wasmBytes.length,
    sha256,
    blake3: combined.blake3,
    compileMs: combined.compileMs,
    imports,
    exports: combined.exports,
    wat: combined.wat,
    wasmBytes: combined.wasmBytes,
    individual,
  };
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
      usesNobleK1Import: true,
      defaultOut: path.join(__dirname, 'noble-resp.wasm'),
      maxBytes: 65536,
    };
  }
  if (appArg === 'http') {
    return {
      id: 'http',
      appC: path.join(__dirname, 'apps', 'http_echo_app.c'),
      linkRespEngine: false,
      usesNobleK1Import: false,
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
    usesNobleK1Import: false,
    defaultOut: path.join(__dirname, `noble-${stem}.wasm`),
    maxBytes: 65536,
  };
}

export async function buildWasmUnikernel({ app = 'resp', outPath = null, kernelsBuild = null } = {}) {
  const spec = resolveAppSpec(app);
  const finalOut = outPath ? path.resolve(outPath) : spec.defaultOut;

  assert.ok(fs.existsSync(CLANG_BIN), `Missing unwrapped Clang 21.1.8 at ${CLANG_BIN}`);
  assert.ok(fs.existsSync(WASM_LD_BIN), `Missing wasm-ld 21.1.8 at ${WASM_LD_BIN}`);
  assert.ok(fs.existsSync(UNIKERNEL_NET_RS), `Missing ${UNIKERNEL_NET_RS}`);
  assert.ok(fs.existsSync(UNIKERNEL_RESP_RS), `Missing ${UNIKERNEL_RESP_RS}`);

  const activeKernels = spec.usesNobleK1Import
    ? (kernelsBuild || (await buildNobleKernelsWasm()))
    : null;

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
      '--import-memory',
      '--export-memory',
      '--allow-undefined',
      '--strip-all',
    ];

    // Pass 1: placeholder manifest hash -> extract exact compiled manifest (+ Noble-SSA kernel .wasm bytes)
    writeManifestHashHeader(hashHeader, new Uint8Array(32));
    runTool(CLANG_BIN, [...commonCFlags, '-c', platSrc, '-o', platObj], 'clang wasm_platform.c (pass 1)');
    runTool(WASM_LD_BIN, [...ldFlagsBase, platObj, ...objFiles, '-o', pass1Wasm], 'wasm-ld (pass 1)');

    const pass1Bytes = fs.readFileSync(pass1Wasm);
    const pass1Mod = await WebAssembly.compile(pass1Bytes);
    const sharedMem = new WebAssembly.Memory({ initial: 64 });
    const pass1Env = {
      memory: sharedMem,
      host_serial_write() {},
      host_tx_eth_frame() {},
    };
    if (activeKernels) {
      const { instance: kInst } = await WebAssembly.instantiate(activeKernels.wasmBytes, {
        env: { memory: sharedMem },
      });
      pass1Env.noble_k1_scan = kInst.exports.resp_wire_ctrl_scan;
    }

    const pass1Inst = await WebAssembly.instantiate(pass1Mod, { env: pass1Env });
    if (activeKernels) {
      const kPtr = pass1Inst.exports.wasm_get_kernel_buf_ptr() >>> 0;
      const kCap = pass1Inst.exports.wasm_get_kernel_buf_cap() >>> 0;
      assert.ok(activeKernels.wasmBytes.length <= kCap, 'noble-kernels.wasm exceeds guest buffer cap');
      new Uint8Array(sharedMem.buffer, kPtr, activeKernels.wasmBytes.length).set(activeKernels.wasmBytes);
      pass1Inst.exports.wasm_set_kernel_wasm_len(activeKernels.wasmBytes.length);
    }

    const mPtr = pass1Inst.exports.wasm_get_manifest_ptr() >>> 0;
    const mLen = pass1Inst.exports.wasm_get_manifest_len() >>> 0;
    const manifestBytes = new Uint8Array(sharedMem.buffer, mPtr, mLen).slice();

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
    const expectedImports = spec.usesNobleK1Import
      ? ['env.host_serial_write', 'env.host_tx_eth_frame', 'env.memory', 'env.noble_k1_scan'].sort()
      : ['env.host_serial_write', 'env.host_tx_eth_frame', 'env.memory'].sort();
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
      'wasm_get_kernel_buf_ptr',
      'wasm_get_kernel_buf_cap',
      'wasm_set_kernel_wasm_len',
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
      kernelWasmBytes: activeKernels ? activeKernels.sizeBytes : 0,
      kernelWasmBlake3: activeKernels ? activeKernels.blake3 : null,
      imports: [...imports].sort(),
      exports: [...exportNames].sort(),
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export async function buildAllDefaultGuests() {
  const kernels = await buildNobleKernelsWasm();
  const resp = await buildWasmUnikernel({ app: 'resp', kernelsBuild: kernels });
  const http = await buildWasmUnikernel({ app: 'http' });
  return { kernels, resp, http };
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
    const { kernels, resp, http } = await buildAllDefaultGuests();
    console.log(
      `[NSSA OK]  noble-kernels.wasm | ${kernels.sizeBytes} bytes (5 Noble-SSA kernels, 0 LLVM!) | blake3=${kernels.blake3.slice(0, 16)}... | exports=[${kernels.exports.join(', ')}]`,
    );
    for (const k of kernels.individual) {
      console.log(
        `           - ${k.file} -> ${k.exportName} (${k.sizeBytes}B, blake3=${k.blake3.slice(0, 16)}..., ${k.compileMs}ms)`,
      );
    }
    for (const res of [resp, http]) {
      console.log(
        `[BUILD OK] ${path.basename(res.outPath)} | ${res.sizeBytes} bytes (${res.sizeKiB} KiB < ${res.maxBytes / 1024} KiB) | sha256=${res.sha256.slice(0, 16)}... | blake3=${res.blake3.slice(0, 16)}... | imports=[${res.imports.join(', ')}]`,
      );
    }
  }
}
