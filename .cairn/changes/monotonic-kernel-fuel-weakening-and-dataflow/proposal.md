## Why

Three core soundness-adjacent monotonicity properties inside Noble's `#![no_std]` Lean proof kernel and static-analysis frontends remain unproved:

1. **Fuel monotonicity of `NoStdLeanKernel` (`crates/noble-verify-core/src/lean_kernel_nostd.rs`):** We have not formally proved `verify(dag, fuel_1) = Ok ∧ fuel_1 <= fuel_2 ==> verify(dag, fuel_2) = Ok` (nor that `whnf` / `is_def_eq` memoization in `KExprArena` cannot produce fuel-dependent verdict inversions). Without fuel monotonicity, raising a fuel budget or changing cache eviction order could silently alter kernel verdicts.
2. **Environment weakening across chained `NLD1` delta overlays (`LeanExportCicSpec.lean` & `delta_verify.rs`):** While `LeanExportCicSpec.lean` proves `delta_overlay_preserves_wf`, we have not proved full typing and definitional-equality weakening (`HasType E Γ e T ∧ Extends E E' ==> HasType E' Γ e T` and `DefEq E Γ e1 e2 ∧ Extends E E' ==> DefEq E' Γ e1 e2`) across arbitrary chains of `BaseEnvCheckpoint` + `NLD1` deltas.
3. **Lattice monotonicity of static-analysis transfer functions (`os_roles.rs`, `crates/noble-isa-lap/src/rewrite_opt.rs`, `nssa_call_ir`):** `NobleOsRolesLoopSoundSem.lean` proves soundness of a *converged* post-fixed-point and `rewrite_opt.rs` fails closed on `E_CT_ANALYSIS_NON_CONVERGENT`, but neither proves that the Rust transfer functions themselves are **lattice-monotone** (`x ⊑ y ==> F(x) ⊑ F(y)`) over finite-height lattices—the mathematical property guaranteeing unique least fixed points and deterministic termination without false divergence.

## What Changes

- Prove **environment weakening** (`hasType_weakening`, `defEq_weakening`) across arbitrary valid `NLD1` delta extensions and **fuel monotonicity** (`whnf_fuel_monotone`, `isDefEq_fuel_monotone`, `checkDecl_fuel_monotone`) in pure Lean 4.35 (`LeanExportCicSpec.lean` / `LeanExportCicMonotone.lean`, triple-kernel verified) and corresponding Verus postconditions in `crates/noble-pcc-elf-core/src/lean_kernel_*_core.rs`. r[MONOKERN-FUEL-01]
- Prove **lattice monotonicity** (`x ⊑ y ==> F(x) ⊑ F(y)`) and finite ascending-chain termination bounds for Noble's static-analysis transfer functions (`os_roles` role/provenance loop analysis, `rewrite_opt` CT secret-taint analysis, and `nssa_call_ir` liveness) in Verus (`dataflow_lattice_core.rs`) and Lean (`NobleDataflowMonotone.lean`), wiring the verified lattice join/transfer cores into `crates/noble-ssa-ast/src/roles.rs` and `crates/noble-isa-lap/src/rewrite_opt.rs`. r[MONOKERN-LATTICE-01]

## Impact

Guarantees deterministic, cache-transparent, budget-monotone `#![no_std]` proof replay across chained `NLD1` deltas and proves unique fixed-point convergence for Noble's role, provenance, and constant-time dataflow analyzers.
