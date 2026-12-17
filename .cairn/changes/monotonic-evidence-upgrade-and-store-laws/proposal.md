## Why

While Noble formally proves single-step capability attenuation (`cap_arena::lemma_attenuate_rights_monotone`), single-step W^X hot-swap generation increments (`wx_hotswap_core::lemma_wx_hotswap_monotone_generation`), and single-step leakage-policy order (`admission_core::lemma_required_props_monotone`), four foundational monotonicity properties across evidence transport, multi-step upgrades, proof stores, and artifact retention are still checked only by unverified Rust code and unit tests:

1. **Evidence repackaging / adapter non-amplification (`crates/noble-verify-core/src/evidence.rs::verify_repackage_monotone`):** Enforced in unverified Rust rather than Verus. Every wrapping, packaging, or ledger-composition step (`noble-pack`, `multisym_so`, `package_so`, `BoundaryAuditLedger`) must be proved **antitone on proof authority** (`authority(wrap(e)) <= authority(e)`) and **monotone on residual assumptions** (`assumptions(compose(a, b)) >= assumptions(a) ∪ assumptions(b)`).
2. **Multi-step upgrade & RSI chain monotonicity (`crates/noble-verify-core/src/npkg_recipe.rs::evaluate_npkg_upgrade_gate`, `crates/noble-workflow-tools/src/rsi_foundry.rs::require_hotswap_compatible_npkg_upgrade`):** Single-step `c_new ⊑ c_old` checks do not inductively prove that an arbitrary chain of hot-swaps or autonomous RSI promotions `v_1 -> v_2 -> ... -> v_k` preserves non-increasing resource bounds, non-escalating capabilities, non-decreasing verification depth, invariant `spec_id`, and strict anti-rollback against previously retired `v_i`.
3. **Append-only proof/callee store monotonicity (`CalleeRegistry`, `ProofCommitStore`):** Single-step non-shadowing does not prove that extending a store with new entries can never invalidate, overwrite, or weaken previously admitted certificates or change prior admission verdicts.
4. **Mantle / `castore` retention-vs-GC monotonicity (`crates/noble-store-core/src/mantle_{adapter,compat}.rs`):** `pin_retention_interest` is validated by tests rather than proved monotone against concurrent eviction/compaction.

## What Changes

- Extract and Verus-verify `#![no_std]` `repackage_monotone_core` in `crates/noble-pcc-elf-core/src/` proving field-by-field antitone authority (`verify_repackage_monotone`) and monotone residual-assumption union across all packaging/wrapping/ledger transitions, wired directly into `crates/noble-verify-core/src/evidence.rs` and `crates/noble-pcc/src/release/boundary_ledger.rs`. r[MONOEVID-REPACK-01]
- Prove inductive multi-step upgrade & RSI chain monotonicity (`v_1 -> ... -> v_k`) in Verus (`upgrade_chain_core`) and pure Lean 4.35 (`NobleUpgradeChainMonotone.lean`), proving transitive bound non-increase, capability non-escalation, verification-depth non-decrease, `spec_id` invariance, and anti-rollback over arbitrary chain lengths, wired into `npkg_recipe.rs` and `rsi_foundry.rs`. r[MONOEVID-CHAIN-01]
- Prove append-only store monotonicity for `CalleeRegistry` / `ProofCommitStore` and retention-interest reachability monotonicity against GC/eviction in Verus (`store_retention_core`), wired into `crates/noble-store-core/src/{proof_commit_store,mantle_adapter,mantle_compat}.rs`. r[MONOEVID-STORE-01]

## Impact

Converts Noble's anti-laundering, upgrade-chain, and store-persistence monotonicity laws from unverified Rust checks into machine-checked Verus and Lean 4.35 theorems.
