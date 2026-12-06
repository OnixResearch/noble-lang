/**
 * Terminable Web Worker Sandbox for Granted Peer `.nssa` Compute
 * (`tools/noble-wasm-unikernel/join/wasm-job-worker.mjs`)
 *
 * Compiles verified `.nssa` source to `wasm32` via `nssa-to-wasm.mjs`,
 * instantiates with pure linear memory only (zero host function imports),
 * enforces strict input/output byte bounds BEFORE copying into linear memory,
 * and posts `{ ok, fnName, result, wasmBytes, elapsedMs, elapsedNs }`.
 */

import { compileNssaToWasm } from '../nssa-to-wasm.mjs';

export const DEFAULT_MAX_INPUT_BYTES = 4096;
export const DEFAULT_MAX_OUTPUT_BYTES = 4096;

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
    const compiled = compileNssaToWasm(source);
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

    const fnName =
      (compiled.fnName && typeof instance.exports[compiled.fnName] === 'function' ? compiled.fnName : null) ||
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
