# Full Rust `T2` WebAssembly cutover, `NobleCoreWasmModuleSem` PCC admission, and JS compiler retirement

## ADDED Requirements

### Requirement: WASMCT-RUST-01
r[WASMCT-RUST-01]

`crates/noble-lower/src/wasm_emit.rs` MUST emit validated `.wasm` modules for 100% of `tools/noble-wasm-unikernel/` kernels with explicit import allowlists, linear-memory bounds checks, and 64-to-32 index-wrap guards, passing `WebAssembly.validate` and execution parity.

#### Scenario: WASMCT-CASE-01 Rust wasm_emit replaces nssa-to-wasm.mjs on all browser unikernel kernels

- GIVEN all `.nssa` kernels in the WASM unikernel suite
- WHEN compiled via `noble-lower compile-wasm` and validated + executed under Bun 1.3.10
- THEN 100% pass `WebAssembly.validate` and match `.nssa` reference outputs with zero JS compilation code

### Requirement: WASMCT-PCC-01
r[WASMCT-PCC-01]

Consumer-owned `noble-pcc` / `noble-witness-check` MUST certify `.wasm` binaries against `NobleCoreWasmModuleSem.lean` under tier `T2_PORTABLE_BYTECODE`, mandating `ResidualAssumption::WasmHostJit` and rejecting unallowlisted imports or tampered `.wasm` sections fail-closed.

#### Scenario: WASMCT-CASE-02 rogue WASM host import rejected fail-closed

- GIVEN a `.wasm` binary with an injected unallowlisted host import or omitted `WasmHostJit` residual assumption
- WHEN submitted to `noble-pcc` / `noble-witness-check` T2 certification
- THEN admission fails closed before receipt issuance

### Requirement: WASMCT-RETIRE-01
r[WASMCT-RETIRE-01]

`tools/noble-wasm-unikernel/nssa-to-wasm.mjs` MUST be deleted from the repository and `xtask/src/hygiene.rs` Gate 12 MUST ratchet the tracked `.mjs` ceiling strictly downward.

#### Scenario: WASMCT-CASE-03 Gate 12 ratchets JS closure count downward after JS compiler deletion

- GIVEN the repository after removing `nssa-to-wasm.mjs` and updating `docs/website-js-closure.json`
- WHEN `cargo xtask check-tcb-hygiene` executes
- THEN Gate 12 passes with strictly fewer tracked `.mjs` files and fails closed if any new `.mjs` compiler is re-added
