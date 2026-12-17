## Phase 1: Verus-Verified TCB Meta-Auditor Core (`meta_audit_core.rs`)

- [ ] [parallel] Author and Verus-verify `crates/noble-pcc-elf-core/src/meta_audit_core.rs` proving completeness of Lean/Rust forbidden-token scanning, nested-comment/raw-string stripping, and boolean `#[cfg(...)]` bypass evaluation. r[METAAUD-VERUS-01]
- [ ] [serial] Wire `meta_audit_core` into `xtask/src/{hygiene,verify_verus,verus_pins}.rs` and `crates/noble-ci-gates/`, adding adversarial syntax-evasion negative tests. r[METAAUD-VERUS-01]

## Phase 2: Zero-JIT Verus WebAssembly Interpreter Core (`wasm_interp_core.rs`)

- [ ] [parallel] Author and Verus-verify `crates/noble-pcc-elf-core/src/wasm_interp_core.rs` (`#![no_std]`, fuel-bounded, linear-memory bounds proved) matching `NobleCoreWasmModuleSem.lean` for Noble's `wasm_emit.rs` subset. r[METAAUD-WASM-01]
- [ ] [serial] Add bit-exact differential parity tests comparing `wasm_interp_core` against Bun 1.3.10 on 100% of `wasm_emit.rs` kernels plus OOB/fuel-exhaustion trap tests. r[METAAUD-WASM-01]

## Phase 3: Pins & Full Gates

- [ ] [serial] Mirror both cores into `crates/noble-pcc-core/src/lib.rs`, pin all obligations in `cargo xtask verify-verus` + `verus-reviewed-properties.json`, and verify `check-zero-posix` (`7/7`), `check-tcb-hygiene` (`14/14`), and `check-tcb-rule-ledger` (`0` errors). r[METAAUD-GATE-01]
