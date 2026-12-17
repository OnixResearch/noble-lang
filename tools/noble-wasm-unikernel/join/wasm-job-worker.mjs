/**
 * Terminable Web Worker Sandbox for Granted Peer `.nssa` Compute
 * (`tools/noble-wasm-unikernel/join/wasm-job-worker.mjs`)
 *
 * Compiles verified `.nssa` source to `wasm32` via `nssa-to-wasm.mjs`,
 * instantiates with pure linear memory only (zero host function imports),
 * enforces strict input/output byte bounds BEFORE copying into linear memory,
 * and posts `{ ok, fnName, result, wasmBytes, elapsedMs, elapsedNs }`.
 */

import { loadPrecompiledWasm, resolvePrecompiledWasmRelPath } from '../studio.mjs';

export const DEFAULT_MAX_INPUT_BYTES = 4096;
export const DEFAULT_MAX_OUTPUT_BYTES = 4096;
export const WORKER_TILE_LIMITS = Object.freeze({
  maxTileW: 512,
  maxTileH: 512,
  maxTilePixels: 32704,
  maxIter: 4096,
  maxCacheEntries: 8,
});

const _tileWorkerCache = new Map();

function _cacheTileInstance(source, entry) {
  if (_tileWorkerCache.has(source)) {
    _tileWorkerCache.delete(source);
  } else if (_tileWorkerCache.size >= WORKER_TILE_LIMITS.maxCacheEntries) {
    const oldestKey = _tileWorkerCache.keys().next().value;
    if (oldestKey !== undefined) _tileWorkerCache.delete(oldestKey);
  }
  _tileWorkerCache.set(source, entry);
}

export async function runSandboxedMandelbrotTile({
  source,
  x0Q16,
  y0Q16,
  dxQ16,
  dyQ16,
  tileW = 64,
  tileH = 64,
  maxIter = 80,
  nodeColorId = 0,
}) {
  if (typeof source !== 'string' || source.length === 0) {
    return { ok: false, error: 'E_TILE_INVALID_SOURCE: missing mandelbrot source' };
  }
  if (
    !Number.isInteger(tileW) ||
    !Number.isInteger(tileH) ||
    !Number.isInteger(maxIter) ||
    tileW < 1 ||
    tileW > WORKER_TILE_LIMITS.maxTileW ||
    tileH < 1 ||
    tileH > WORKER_TILE_LIMITS.maxTileH ||
    tileW * tileH > WORKER_TILE_LIMITS.maxTilePixels ||
    maxIter < 1 ||
    maxIter > WORKER_TILE_LIMITS.maxIter
  ) {
    return {
      ok: false,
      error: `E_TILE_BOUNDS_EXCEEDED: invalid tile dimensions/iter (${tileW}x${tileH}, maxIter=${maxIter})`,
    };
  }
  if (
    !Number.isSafeInteger(x0Q16) ||
    !Number.isSafeInteger(y0Q16) ||
    !Number.isSafeInteger(dxQ16) ||
    !Number.isSafeInteger(dyQ16) ||
    !Number.isSafeInteger(nodeColorId)
  ) {
    return { ok: false, error: 'E_TILE_BOUNDS_EXCEEDED: non-integer tile coordinate parameter' };
  }

  try {
    let cached = _tileWorkerCache.get(source);
    if (!cached) {
      const { relPath } = resolvePrecompiledWasmRelPath(source);
      const compiled = await loadPrecompiledWasm(relPath);
      if (!WebAssembly.validate(compiled.wasmBytes)) {
        return { ok: false, error: 'E_WASM_VALIDATE_FAILED: mandelbrot.nssa failed WebAssembly.validate' };
      }
      const memory = new WebAssembly.Memory({ initial: 2 });
      const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
        env: { memory },
      });
      const fn = instance.exports.mandelbrot_tile;
      if (typeof fn !== 'function') {
        return { ok: false, error: 'E_WASM_NO_EXPORT: missing mandelbrot_tile export' };
      }
      cached = { fn, memory };
      _cacheTileInstance(source, cached);
    }

    const outOff = 256;
    const byteLen = tileW * tileH * 4;
    if (outOff + byteLen > cached.memory.buffer.byteLength) {
      return { ok: false, error: 'E_TILE_BOUNDS_EXCEEDED: output exceeds linear memory bounds' };
    }
    const params = new BigInt64Array(cached.memory.buffer, 0, 16);
    params[0] = BigInt(x0Q16);
    params[1] = BigInt(y0Q16);
    params[2] = BigInt(dxQ16);
    params[3] = BigInt(dyQ16);
    params[4] = BigInt(tileW);
    params[5] = BigInt(tileH);
    params[6] = BigInt(maxIter);
    params[7] = BigInt(nodeColorId);

    const t0 = performance.now();
    const totalIters = BigInt(cached.fn(0, outOff));
    const elapsedMs = performance.now() - t0;
    const rgba = new Uint8Array(cached.memory.buffer.slice(outOff, outOff + byteLen));
    return {
      ok: true,
      rgba,
      totalIters: String(totalIters),
      elapsedMs,
    };
  } catch (err) {
    return {
      ok: false,
      error: String(err?.message || err),
    };
  }
}

export async function runSandboxedWasmJob({
  source,
  inputText = 'noble-mesh',
  maxInputBytes = DEFAULT_MAX_INPUT_BYTES,
  maxOutputBytes = DEFAULT_MAX_OUTPUT_BYTES,
}) {
  const inputLimit = Math.min(Number(maxInputBytes) || DEFAULT_MAX_INPUT_BYTES, 65536);
  const outputLimit = Math.max(1, Number(maxOutputBytes) || DEFAULT_MAX_OUTPUT_BYTES);
  const encoded = new TextEncoder().encode(String(inputText ?? ''));
  if (encoded.byteLength > inputLimit) {
    return {
      ok: false,
      error: `E_REMOTE_JOB_INPUT_TOO_LARGE: input ${encoded.byteLength} B exceeds ${inputLimit} B limit`,
      fnName: null,
      result: null,
      wasmBytes: 0,
      elapsedMs: 0,
      elapsedNs: 0,
    };
  }

  try {
    const { relPath } = resolvePrecompiledWasmRelPath(source);
    const compiled = await loadPrecompiledWasm(relPath);
    if (!WebAssembly.validate(compiled.wasmBytes)) {
      return {
        ok: false,
        error: 'E_WASM_VALIDATE_FAILED: compiled module failed WebAssembly.validate',
        fnName: null,
        result: null,
        wasmBytes: compiled.wasmBytes.length,
        elapsedMs: 0,
        elapsedNs: 0,
      };
    }

    // Pure linear memory only: zero host function imports.
    const memory = new WebAssembly.Memory({ initial: 1 });
    const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
      env: { memory },
    });

    const primaryExport = compiled.exports?.[0] ?? null;
    const fnName =
      (primaryExport && typeof instance.exports[primaryExport] === 'function' ? primaryExport : null) ||
      Object.keys(instance.exports).find((k) => typeof instance.exports[k] === 'function');
    const fn = fnName ? instance.exports[fnName] : null;
    if (typeof fn !== 'function') {
      return {
        ok: false,
        error: 'E_WASM_NO_EXPORT: no exported function found in compiled wasm32 module',
        fnName: null,
        result: null,
        wasmBytes: compiled.wasmBytes.length,
        elapsedMs: 0,
        elapsedNs: 0,
      };
    }

    const memView = new Uint8Array(memory.buffer);
    memView.set(encoded, 0);

    const t0 = performance.now();
    let res;
    if (fn.length === 2) {
      const firstIsBuf = /\(\s*buf(?:\.u8)?\s+/.test(source);
      if (firstIsBuf) {
        res = fn(0, BigInt(encoded.byteLength));
      } else {
        const parsed = BigInt(parseInt(String(inputText), 10) || encoded.byteLength);
        res = fn(parsed, BigInt(encoded.byteLength));
      }
    } else if (fn.length === 1) {
      const parsed = /^-?\d+$/.test(String(inputText).trim())
        ? BigInt(String(inputText).trim())
        : BigInt(encoded.byteLength);
      res = fn(parsed);
    } else {
      res = fn();
    }
    const elapsedMs = performance.now() - t0;
    const elapsedNs = Math.max(1, Math.round(elapsedMs * 1e6));
    const resultStr = String(res);
    const outBytes = new TextEncoder().encode(resultStr).byteLength;
    if (outBytes > outputLimit) {
      return {
        ok: false,
        error: `E_REMOTE_JOB_OUTPUT_TOO_LARGE: output ${outBytes} B exceeds ${outputLimit} B limit`,
        fnName,
        result: null,
        wasmBytes: compiled.wasmBytes.length,
        elapsedMs,
        elapsedNs,
      };
    }

    return {
      ok: true,
      fnName,
      result: resultStr,
      wasmBytes: compiled.wasmBytes.length,
      elapsedMs,
      elapsedNs,
    };
  } catch (err) {
    return {
      ok: false,
      error: String(err?.message || err),
      fnName: null,
      result: null,
      wasmBytes: 0,
      elapsedMs: 0,
      elapsedNs: 0,
    };
  }
}

if (typeof self !== 'undefined' && typeof self.addEventListener === 'function' && typeof self.postMessage === 'function') {
  self.addEventListener('message', async (ev) => {
    const req = ev?.data || {};
    if (req.mode === 'mandelbrot_tile') {
      const out = await runSandboxedMandelbrotTile({
        source: req.source,
        x0Q16: req.x0Q16,
        y0Q16: req.y0Q16,
        dxQ16: req.dxQ16,
        dyQ16: req.dyQ16,
        tileW: req.tileW,
        tileH: req.tileH,
        maxIter: req.maxIter,
        nodeColorId: req.nodeColorId,
      });
      self.postMessage({
        jobId: req.jobId ?? null,
        ...out,
      });
      return;
    }
    const out = await runSandboxedWasmJob({
      source: req.source,
      inputText: req.inputText,
      maxInputBytes: req.maxInputBytes,
      maxOutputBytes: req.maxOutputBytes,
    });
    self.postMessage({
      jobId: req.jobId ?? null,
      ...out,
    });
  });
}
