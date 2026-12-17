# Design: Kernel Fuel/Weakening Monotonicity & Lattice-Monotone Dataflow Transfer Functions

## 1. Grounded Baseline (`f25efe39`, 2026-12-17)

- `verification/gpu-lower/proofs/LeanExportCicSpec.lean`: formalizes `HasType`, `DefEq`, `delta_overlay_preserves_wf`, and `fuel_bounded_checker_sound` (34 pub theorems, triple-kernel verified), without full weakening or fuel-monotonicity theorems.
- `crates/noble-verify-core/src/lean_kernel_nostd.rs` + `delta_verify.rs`: uses explicit fuel + `KExprArena` closed-term memoization, not yet proved fuel-monotone.
- `verification/gpu-lower/proofs/NobleOsRolesLoopSoundSem.lean` + `crates/noble-ssa-ast/src/roles.rs` + `crates/noble-isa-lap/src/rewrite_opt.rs`: sound on converged fixed points, fails closed on `E_CT_ANALYSIS_NON_CONVERGENT`, but transfer functions lack formal `x ⊑ y ==> F(x) ⊑ F(y)` proofs.

## 2. Formal Theorems & Verus Cores

### 2.1 `LeanExportCicMonotone.lean` (Triple-Kernel Lean 4.35)
1. **Environment Extension Weakening (`Extends E E'`):**
   - `Extends E E'` requires `E'` to preserve every declaration in `E` with identical digest and add only well-formed, acyclic, non-shadowing declarations (`validate_delta_non_shadowing` + `validate_delta_dag_acyclic_with_ranks`).
   - Prove `whnf_extends_preserves`, `defEq_weakening`, and `hasType_weakening`: every well-typed theorem in `E` remains well-typed with identical type and axioms in `E'`, and by induction across any sequence `E_0 ⊆ E_1 ⊆ ... ⊆ E_k` of `NLD1` deltas.
2. **Fuel Monotonicity (`fuel_1 <= fuel_2`):**
   - Prove `whnf_fuel_monotone : whnf E fuel1 e = some v → fuel1 ≤ fuel2 → whnf E fuel2 e = some v` (exact same normal form, never changing result!).
   - Prove `isDefEq_fuel_monotone : isDefEq E fuel1 a b = some true → fuel1 ≤ fuel2 → isDefEq E fuel2 a b = some true` (and same for `some false`, separating deterministic `false` from `none` = out-of-fuel!).
   - Prove `verifyExport_fuel_monotone : verifyExport dag fuel1 root = ok cert → fuel1 ≤ fuel2 → verifyExport dag fuel2 root = ok cert`.

### 2.2 `dataflow_lattice_core.rs` (Verus `#![no_std]`) + `NobleDataflowMonotone.lean`
1. **Finite-Height Bounded Semilattices:**
   - Formalize `RoleJoinLattice` (`SlotProv`, `PermitLifecycle`, `DefInitBitset`), `CtTaintLattice` (`Public ⊑ Secret` per GPR/XMM/stack slot/flag), and `LivenessLattice` (slot bitsets) with proved reflexivity, antisymmetry, transitivity, join commutativity/associativity/idempotence, and explicit finite height `H`.
2. **Transfer Function Monotonicity & Exact Termination Bound:**
   - Prove `∀ s1 s2, s1 ⊑ s2 ==> transfer(op, s1) ⊑ transfer(op, s2)` for every instruction/statement class in `os_roles` and `rewrite_opt` CT taint.
   - Prove Kleene fixed-point convergence in at most `H` iterations (`lemma_monotone_transfer_converges_within_height`), eliminating arbitrary heuristic iteration caps and proving that `E_CT_ANALYSIS_NON_CONVERGENT` is unreachable on valid bounded CFGs.
   - Wire directly into `crates/noble-ssa-ast/src/roles.rs` and `crates/noble-isa-lap/src/rewrite_opt.rs`.
