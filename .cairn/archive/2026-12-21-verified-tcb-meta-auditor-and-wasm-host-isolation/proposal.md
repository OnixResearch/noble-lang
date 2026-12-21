## Why

Two remaining meta-level check gaps sit outside Noble's mechanized proofs:
1. **Static TCB meta-auditors (`xtask` & `noble-ci-gates`):** `check-tcb-hygiene` (scanning for `sorry`/`bv_decide`/`#[allow]`/`unsafe`/`Deserialize`), `verus-ast-audit --strict-pin-tokens`, `lean-core-uniqueness`, and `lap-constructor-audit` are currently hand-written Rust scanners checked only by unit tests — a lexer/comment/cfg-predicate bug in an auditor could theoretically miss a bypass token.
2. **WASM `T2` Host Execution (`WasmHostJit`):** Even after `NobleCoreWasmModuleSem.lean` proves `.wasm` module correctness, executing that `.wasm` inside V8/JavaScriptCore/Wasmtime relies on an unverified host JIT compiler (`ResidualAssumption::WasmHostJit`).

## What Changes

- Author and Verus-verify a `#![no_std]` meta-auditor core (`crates/noble-pcc-elf-core/src/meta_audit_core.rs`) proving completeness and soundness of: (1) Lean comment/string-aware forbidden-token scanning (`sorry`/`admit`/`native_decide`/`bv_decide`), (2) Rust `#[cfg(...)]` boolean Verus-bypass evaluation (`cfg_predicate_bypasses_verus`), (3) Verus forbidden-token / `#[allow]` / `unsafe` scanning, and (4) `verus-reviewed-properties.json` canonical signature pin equality — wiring it directly into `xtask` and `noble-ci-gates`. r[METAAUD-VERUS-01]
- Build a Verus-verified `#![no_std]` deterministic WebAssembly interpreter core (`crates/noble-pcc-elf-core/src/wasm_interp_core.rs`) covering Noble's emitted WASM subset (`NobleCoreWasmModuleSem`, bounded linear memory, fuel-bounded execution, zero host JIT) so high-assurance `T2` hosts can execute verified `.wasm` artifacts without trusting a browser/V8 JIT! r[METAAUD-WASM-01]
- Pin all new obligations in `cargo xtask verify-verus` + `verus-reviewed-properties.json`, proving zero syntax-evasion regressions on adversarial comment/raw-string/nested-cfg fixtures and bit-exact parity between `wasm_interp_core` and Bun 1.3.10 across all `wasm_emit.rs` kernels. r[METAAUD-GATE-01]

## Impact

Eliminates scanner-evasion risk in Noble's anti-cheat meta-auditors via Verus proofs and gives `T2_PORTABLE_BYTECODE` an optional zero-JIT Verus-verified execution engine alongside browser/WASI hosts.
