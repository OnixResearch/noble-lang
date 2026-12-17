## Phase 1: Complete Rust WASM Module Lowering

- [ ] [serial] Extend `crates/noble-lower/src/wasm_emit.rs` to compile 100% of `tools/noble-wasm-unikernel/` kernels with multi-function exports, import allowlists, and 64-to-32 wrap checks; add Bun 1.3.10 parity + negative control tests. r[WASMCT-RUST-01]

## Phase 2: `T2_PORTABLE_BYTECODE` Consumer PCC Admission

- [ ] [serial] Wire `NobleCoreWasmModuleSem.lean` consumer statement generation and `T2_PORTABLE_BYTECODE` receipt admission (mandating `ResidualAssumption::WasmHostJit`) into `crates/noble-pcc` and `crates/noble-witness-check` with rogue-import negative controls. r[WASMCT-PCC-01]

## Phase 3: Retire JS Compiler & Ratchet Gate 12

- [ ] [serial] Delete `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`, update `docs/website-js-closure.json` and `xtask/src/hygiene.rs` Gate 12 downward ratchet, and verify `check-tcb-hygiene` (`14/14`) and `check-tcb-rule-ledger` (`0` errors). r[WASMCT-RETIRE-01]
