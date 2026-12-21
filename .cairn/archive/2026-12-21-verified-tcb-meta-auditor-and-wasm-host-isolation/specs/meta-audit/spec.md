# Verus-verified TCB meta-auditor core and zero-JIT `#![no_std]` WebAssembly interpreter core

## ADDED Requirements

### Requirement: METAAUD-VERUS-01
r[METAAUD-VERUS-01]

`crates/noble-pcc-elf-core/src/meta_audit_core.rs` MUST be Verus-verified (`0` errors, `0` `assume`/`admit`/`external_body`) proving completeness of Lean/Rust forbidden-token scanning and `#[cfg(...)]` Verus-bypass evaluation across nested comments, raw strings, and boolean predicates, and MUST be wired into `xtask` and `noble-ci-gates`.

#### Scenario: METAAUD-CASE-01 adversarial nested-comment and boolean-cfg evasions caught by proved scanner

- GIVEN adversarial Rust and Lean files attempting to smuggle `sorry`, `bv_decide`, `assume`, `#[allow]`, or `#[cfg(any(not(verus_keep_ghost), ...))]` inside nested comments or complex boolean predicates
- WHEN scanned by `meta_audit_core` via `xtask check-tcb-hygiene` and `verify-verus`
- THEN 100% of smuggling attempts are rejected fail-closed with zero false negatives proved in Verus

### Requirement: METAAUD-WASM-01
r[METAAUD-WASM-01]

`crates/noble-pcc-elf-core/src/wasm_interp_core.rs` MUST provide a Verus-verified `#![no_std]` fuel-bounded WebAssembly interpreter for Noble's `wasm_emit.rs` subset proving linear-memory bounds safety, stack-depth bounds, and deterministic semantics matching `NobleCoreWasmModuleSem.lean` with zero host JIT.

#### Scenario: METAAUD-CASE-02 Verus WASM interpreter matches Bun 1.3.10 bit-for-bit on all wasm_emit kernels

- GIVEN all `.wasm` modules emitted by `crates/noble-lower/src/wasm_emit.rs`
- WHEN executed on both `wasm_interp_core` (zero JIT) and Bun 1.3.10 across randomized inputs plus OOB/fuel-exhaustion negative controls
- THEN 100% of valid outputs match bit-for-bit and all OOB/fuel-exhaustion cases trap fail-closed without panics

### Requirement: METAAUD-GATE-01
r[METAAUD-GATE-01]

All new `meta_audit_core` and `wasm_interp_core` obligations MUST be pinned in `cargo xtask verify-verus` + `verus-reviewed-properties.json`, passing `check-zero-posix` (`7/7`), `check-tcb-hygiene` (`14/14`), and `check-tcb-rule-ledger` (`0` errors).

#### Scenario: METAAUD-CASE-03 full pinned Verus and hygiene gates pass with new meta-auditor and WASM cores

- GIVEN the workspace after wiring `meta_audit_core` and `wasm_interp_core`
- WHEN `cargo xtask verify-verus`, `check-zero-posix`, and `check-tcb-hygiene` run
- THEN all gates pass with ratcheted Verus obligation count and zero errors
