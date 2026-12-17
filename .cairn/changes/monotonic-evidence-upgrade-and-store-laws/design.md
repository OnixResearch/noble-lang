# Design: Proving Monotonicity of Evidence Repackaging, Upgrade/RSI Chains & Content-Addressed Stores

## 1. Grounded Baseline (`f25efe39`, 2026-12-17)

- **Unverified Rust checks today:**
  - `crates/noble-verify-core/src/evidence.rs:1350` (`verify_repackage_monotone`): field-by-field check over `EstablishedProperties`, unverified by Verus.
  - `crates/noble-verify-core/src/npkg_recipe.rs:1862` (`evaluate_npkg_upgrade_gate`) & `crates/noble-workflow-tools/src/rsi_foundry.rs:429` (`require_hotswap_compatible_npkg_upgrade`): single-step checks with unit tests, no inductive chain proof.
  - `crates/noble-store-core/src/{proof_commit_store,mantle_adapter,mantle_compat}.rs`: `pin_retention_interest` & `ProofCommitStore` tested, not proved monotone under append/GC.

## 2. Formal Monotonicity Laws

### 2.1 `repackage_monotone_core.rs` (Verus `#![no_std]`)
Define a partial order `(<=_auth)` on `EstablishedProperties` and `(⊆_res)` on `ResidualAssumptionBitset`:
- **Theorem (`lemma_repackage_antitone_authority`):** `repackage_admit(src, dst) == Ok(()) ==> dst <=_auth src`.
- **Theorem (`lemma_compose_monotone_assumptions`):** `compose_evidence(a, b) == Ok(c) ==> (a.assumptions ∪ b.assumptions) ⊆ c.assumptions`.
- **Theorem (`lemma_repackage_chain_transitive`):** For any sequence of repackage/transport adapters `e_0 -> e_1 -> ... -> e_n`, `e_n <=_auth e_0` and `e_0.assumptions ⊆ e_n.assumptions`.

### 2.2 `upgrade_chain_core.rs` (Verus) + `NobleUpgradeChainMonotone.lean` (Triple-Kernel Lean 4.35)
Model an upgrade state `U = (spec_id, gen, cap_mask, stack_bound, step_bound_a, step_bound_b, depth, retired_gens)`:
- **Step invariant (`valid_upgrade_step(u, u')`):** `u'.spec_id == u.spec_id`, `u'.gen > u.gen`, `u'.gen ∉ u.retired_gens`, `u'.cap_mask ⊆ u.cap_mask`, `u'.stack_bound <= u.stack_bound`, `∀ S, step_bound(u', S) <= step_bound(u, S)`, `u'.depth >= u.depth`, and `u'.retired_gens == u.retired_gens ∪ {u.gen}`.
- **Inductive chain theorem (`lemma_upgrade_chain_monotone`):** Across any finite chain `u_0 ->* u_k`:
  1. `u_k.spec_id == u_0.spec_id`,
  2. `u_k.cap_mask ⊆ u_0.cap_mask`,
  3. `u_k.stack_bound <= u_0.stack_bound` and universal affine dominance `∀ S, bound(u_k, S) <= bound(u_0, S)`,
  4. `u_k.depth >= u_0.depth`,
  5. Every previously retired generation `g ∈ u_k.retired_gens` satisfies `g < u_k.gen` and is permanently rejected on rollback attempt.

### 2.3 `store_retention_core.rs` (Verus `#![no_std]`)
- **Append-only store theorem (`lemma_store_append_preserves_admitted`):** For `CalleeRegistry` and `ProofCommitStore`, inserting a non-conflicting key `(k, v)` preserves exact lookup and admission verdicts for every pre-existing key `k' != k` (`lookup(insert(S, k, v), k') == lookup(S, k')`) and refuses any mutation of an existing `k` with distinct semantic digest.
- **Retention-vs-GC theorem (`lemma_gc_preserves_all_pinned_reachable`):** For any retention root set `R` and content-addressed DAG `G`, `sweep(G, R)` retains every blob reachable from any active pin in `R`, and adding a new pin `R' ⊇ R` monotonically increases (never shrinks) the retained blob set (`retained(G, R) ⊆ retained(G, R')`).
