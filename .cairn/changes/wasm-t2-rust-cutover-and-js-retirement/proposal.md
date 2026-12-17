## Why

Wave 2 landed the Rust `#![forbid(unsafe_code)]` core emitter `crates/noble-lower/src/wasm_emit.rs` (`5/5` Bun `WebAssembly.validate` + execution parity), and Wave 1 landed module-level `NobleCoreWasmModuleSem.lean`. However, `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` is still present in the repository as a separate JS compiler, full `.wasm` module/WASI lowering is not yet cut over to Rust, and `T2_PORTABLE_BYTECODE` PCC admission in `noble-pcc` does not yet consume `NobleCoreWasmModuleSem` end-to-end.

## What Changes

- Extend `crates/noble-lower/src/wasm_emit.rs` to cover 100% of kernels compiled by `tools/noble-wasm-unikernel/` (multi-function module exports, linear memory bounds checks, 64-to-32 wrap guards, and explicit WASI/host import policy). r[WASMCT-RUST-01]
- Wire consumer-owned `T2_PORTABLE_BYTECODE` certification against `NobleCoreWasmModuleSem.lean` into `crates/noble-pcc` / `crates/noble-witness-check` (binding `artifact_blake3`, `spec_id`, import allowlist, and mandatory `ResidualAssumption::WasmHostJit`). r[WASMCT-PCC-01]
- Retire and delete `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` completely, ratcheting Gate 12 (`docs/website-js-closure.json` tracked `.mjs` count) strictly downward (`29 -> <= 28`). r[WASMCT-RETIRE-01]

## Impact

Eliminates the dual-compiler JS/Rust split for WebAssembly, brings `T2_PORTABLE_BYTECODE` into the single consumer-owned PCC pipeline, and strictly shrinks Noble's JavaScript footprint.
