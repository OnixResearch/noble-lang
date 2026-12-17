## Phase 1: Formal RTL Equivalence & Open RISC-V Softcore Bridge

- [ ] [parallel] Author `verification/gpu-lower/proofs/NobleRtlNetlistExtract.lean` proving `evalRtlNetlist_eq_clocked_spec` against `FpgaRtlPipelineSem` and `NobleRtlRecurrenceEquivSem` under triple-kernel Lean 4.35 (`0` native axioms). r[HWCORR-RTL-01]
- [ ] [serial] Author Lattice DAG `workflows/noble-rtl-equiv.ncl` running formal Yosys `equiv_make`/`equiv_induct` (and/or `SymbiYosys`) equivalence between Lean-extracted golden netlists, `tools/noble-rtl/` emitted Verilog, and post-synthesis `synth_ecp5` gate netlists for all 4 ECP5 kernels, failing closed on any unproved miter cell. r[HWCORR-RTL-01]
- [ ] [parallel] Establish a formal instruction-retirement RTL equivalence prototype connecting an open-source in-order RISC-V softcore subset to `Riscv64InOrderSem.lean`. r[HWCORR-RTL-01]

## Phase 2: Rust WASM Pipeline & Module-Level `NobleCoreWasmT2Sem`

- [ ] [parallel] Port `.nssa -> .wasm` lowering from `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` into `crates/noble-lower/src/wasm_emit.rs` (`#![forbid(unsafe_code)]`, `0` raw sites) and extend `NobleCoreWasmT2Sem.lean` to full `.wasm` module binary encoding, import policy, linear-memory bounds, and 64-to-32 index-wrap prevention (`NobleCoreWasmModuleSem.lean`). r[HWCORR-WASM-01]

## Phase 3: Symbolic LAP Proof Closure & Typed Residual TCB Accounting

- [ ] [parallel] Upgrade `X86_64EncodingDiff.lean` and `Aarch64EncodingDiff.lean` to universal symbolic encode/decode roundtrip theorems across 100% of active `X86Inst` and `A64Inst` constructors and add a 1-to-1 Rust-vs-Lean constructor inventory check in `noble-ci-gates` (keeping `llvm-mc 21.1.8` parity as an external ISA check). r[HWCORR-LAP-01]
- [ ] [serial] Add mechanized Lean RFC/math spec theorem bindings to `crates/noble-spec-dossier/` and enforce a closed, mandatory `BTreeSet<ResidualAssumption>` enum across `ClaimRegistry` and `ReleaseReceipt` in `crates/noble-pcc` and `crates/noble-verify-core`. r[HWCORR-RESID-01]
- [ ] [serial] Wire all new Lean modules and equivalence gates into `flake.nix`, `cargo xtask check-tcb-hygiene`, and `noble-ci-gates lean-core-uniqueness`, verifying `nix flake check --offline -L` passes cleanly. r[HWCORR-RTL-01] r[HWCORR-WASM-01] r[HWCORR-LAP-01] r[HWCORR-RESID-01]
