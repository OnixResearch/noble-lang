# Design: Mechanized Soundness of `#![no_std]` `NoStdLeanKernel` & `NLD1` Delta Replay

## 1. Grounded Baseline (`2f4e2dbd`, 2026-12-16)

- **Current implementation:** `crates/noble-verify-core/src/lean_kernel_nostd.rs` (`8,625` LOC) + `crates/noble-verify-core/src/lean_kernel_nostd/delta_verify.rs` (`1,235` LOC) + `crates/noble-verify-core/src/option_b_dag.rs` (`4,960` LOC) + `crates/noble-verify-core/src/binary_delta_export.rs` (`2,473` LOC).
- **Currently Verus-proved pieces:** Only `crates/noble-pcc-elf-core/src/dag_scc_core.rs` (`validate_ind_block_membership`, `validate_quot_eq_single_ctor`, `is_valid_delta_str_segment`, `is_valid_struct_proj_target`) and `nld1_nfat_core.rs` (wire framing geometry).
- **Unverified pieces:** Universe level normalization/equality, substitution/instantiation, `KExprArena` hash-consing & closed-term cache, `whnf` (β/ζ/δ/ι/K/η/Quot/Proj/Nat), `is_def_eq`, `infer_type`, inductive strict-positivity and recursor rule checking, and `BaseEnvCheckpoint` delta overlay soundness.

## 2. Two-Layer Mechanized Proof Strategy

To avoid both unproved Rust execution bugs and an unproved abstract type theory, soundness is split cleanly across two machine-checked layers:

```text
  Layer A (Pure Lean 4.35 — triple-kernel verified):
    LeanExportCicSpec.lean
      • Inductive typing judgment `HasType Γ e T` and conversion `DefEq Γ e₁ e₂`
        for Lean 4.35's CIC fragment (universes, Π/λ/let, inductives/recursors,
        Prop proof irrelevance, K-like, structure η, Quot, Nat/String literals)
      • Soundness of the bidirectional checker algorithm + fuel/budget termination
      • Soundness of Merkle-pinned `BaseEnvCheckpoint` + `NLD1` delta extension

  Layer B (Verus `#![no_std]` — verified directly on Rust production code):
    crates/noble-pcc-elf-core/src/lean_kernel_core/ (or dedicated Verus crate)
      • `level_core.rs`: universe level normalization & `level_eq` sound wrt `spec_eval_level`
      • `expr_arena_core.rs`: `KExprArena` hash-consing, de Bruijn shift/subst, closed-term cache
      • `whnf_defeq_core.rs`: `whnf` & `is_def_eq` preserve `spec_def_eq`, panic-free under explicit fuel
      • `infer_ind_core.rs`: `infer_type`, inductive strict positivity, recursor typing, `Quot`,
        permitted-axiom subset `⊆ [propext, Classical.choice, Quot.sound]`, `Nat`/`String` pins
      • `delta_overlay_core.rs`: `NLD1` binary delta overlay preserves environment well-formedness
        and `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle binding
```

### 2.1 Critical Soundness Invariants Proved (Not Just Tested)

1. **Universe Level Soundness:** `level_eq(l1, l2) == true ==> ∀ ρ, eval_level(ρ, l1) == eval_level(ρ, l2)` and `level_leq(l1, l2) == true ==> ∀ ρ, eval_level(ρ, l1) <= eval_level(ρ, l2)`, including `IMax(a, 0) = 0` and `IMax(a, Succ b) = Max(a, Succ b)`.
2. **Hash-Consing & Cache Transparency:** `KExprArena` interning and closed-term memoization never alias distinct syntactic expressions and never return a cached type/WHNF from a different environment or mismatched universe substitution.
3. **Inductive Positivity & Nested-Inductive Closure:** Every `Ind` block's mutual SCC is constructed strictly from `Ind.all`, strict positivity holds for all constructor argument types across the entire mutual block, `num_nested != 0` is admitted solely for exact Merkle-pinned `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS`, and `Rec` rules match exact constructor telescope/motive/minor-premise signatures.
4. **Quotient & Proof-Irrelevance Guard:** `Quot.lift` / `Quot.ind` rules require the exact pinned single-constructor `Eq` inductive; `Prop` proof irrelevance applies strictly when both expressions have inferred type `T : Sort 0` (never conflating `Sort u` with `Prop` under parametric universe `Param`).
5. **Literal Pinning & `NLD1` Delta Overlay:** `Nat` and `String` literals require `PINNED_LEAN435_NAT_DIGEST` / `PINNED_LEAN435_STRING_DIGEST` in the checked environment; `NLD1` delta additions cannot shadow, mutate, or cycle with any declaration in `BaseEnvCheckpoint`.
6. **Explicit Fuel & Zero Stack Overflow:** Every loop/worklist uses explicit bounded fuel/depth counters (`KernelCheckLimits`); running out of fuel always returns `Err(E_KERNEL_FUEL_EXHAUSTED)`, never `Ok`.

## 3. Defense-in-Depth & Differential Regression

- Hosted Option B release replay (`noble-pcc`) continues running `nanoda_bin` (8 MiB stack) + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh` alongside the Verus-proved `#![no_std]` kernel.
- All historical CIC exploit fixtures (`p0_1_negative_occurrence_non_mutual_ind_block_exploit_rejected`, empty `Eq.ctors`, forged axiom digest, unpinned `Nat`/`String`, universe-param `Prop` spoofing, cyclic `def`, forged `num_nested`) remain permanent regression controls.
- Benchmark gate: preserve `< 5 ms` release replay on `binary_delta_bench` (`NLD1`) and `NobleMemFillComplete` (`4,062` decls) inside pure `#![no_std]`.
