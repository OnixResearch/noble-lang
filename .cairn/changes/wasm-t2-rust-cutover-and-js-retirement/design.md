## Architecture & Trust Boundaries

1. **Single Rust WASM Compiler:** All `.nssa -> .wasm` compilation runs exclusively through `crates/noble-lower/src/wasm_emit.rs` (invoked via CLI `noble-lower compile-wasm`), deleting the ad-hoc JS compiler in `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`.
2. **Honest `T2_PORTABLE_BYTECODE` Receipts:** Consumer-owned `noble-pcc` reconstructs the `NobleCoreWasmModuleSem` theorem from `.nssa` source + raw `.wasm` binary bytes, verifies import policy + linear-memory bounds + 64-to-32 wrap safety, and emits a `T2_PORTABLE_BYTECODE` receipt that unconditionally declares `ResidualAssumption::WasmHostJit` (never claiming `T1_NATIVE_BYTES`).
3. **Downward JS Ratchet:** Removing `nssa-to-wasm.mjs` removes it from `docs/website-js-closure.json` and ratchets Gate 12's `.mjs` file ceiling downward in `xtask/src/hygiene.rs`.
