## Phase 1: `NoStdLeanKernel` Weakening & Fuel Monotonicity

- [ ] [parallel] Author `verification/gpu-lower/proofs/LeanExportCicMonotone.lean` proving `hasType_weakening`, `defEq_weakening` across chained `NLD1` overlays, and `whnf_fuel_monotone` / `isDefEq_fuel_monotone` / `verifyExport_fuel_monotone` under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`). r[MONOKERN-FUEL-01]
- [ ] [serial] Add Verus fuel-monotonicity and cache-transparency postconditions to `crates/noble-pcc-elf-core/src/lean_kernel_*_core.rs` verifying that `KExprArena` memoization never caches fuel-exhaustion failures as `false` or flips verdicts across fuel increases. r[MONOKERN-FUEL-01]

## Phase 2: Lattice-Monotone Dataflow & CT Taint Cores

- [ ] [parallel] Author Verus-verified `#![no_std]` `dataflow_lattice_core.rs` and Lean `verification/gpu-lower/proofs/NobleDataflowMonotone.lean` proving semilattice laws, transfer-function monotonicity (`s1 ⊑ s2 ==> F(s1) ⊑ F(s2)`), and finite-height Kleene convergence bounds for `os_roles` and `rewrite_opt` CT taint analysis. r[MONOKERN-LATTICE-01]
- [ ] [serial] Wire `dataflow_lattice_core` into `crates/noble-ssa-ast/src/roles.rs` and `crates/noble-isa-lap/src/rewrite_opt.rs`, pin all new obligations in `cargo xtask verify-verus`, and pass `check-zero-posix` (`7/7`) and `lean-core-uniqueness` (`0` violations). r[MONOKERN-LATTICE-01]
