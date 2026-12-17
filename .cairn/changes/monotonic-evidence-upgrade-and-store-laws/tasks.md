## Phase 1: Verus Evidence & Repackage Non-Amplification Core

- [ ] [parallel] Author Verus-verified `#![no_std]` `repackage_monotone_core.rs` proving antitone authority (`dst <=_auth src`), monotone residual-assumption union, and chain transitivity; wire into `crates/noble-verify-core/src/evidence.rs` and `crates/noble-pcc/src/release/boundary_ledger.rs`. r[MONOEVID-REPACK-01]

## Phase 2: Inductive Multi-Step Upgrade & RSI Chain Monotonicity

- [ ] [parallel] Author Verus `upgrade_chain_core.rs` and pure Lean 4.35 `verification/gpu-lower/proofs/NobleUpgradeChainMonotone.lean` (triple-kernel verified) proving inductive bound/cap/depth/spec-id monotonicity and strict anti-rollback across arbitrary upgrade chains `v_1 -> ... -> v_k`. r[MONOEVID-CHAIN-01]
- [ ] [serial] Wire `upgrade_chain_core` into `crates/noble-verify-core/src/npkg_recipe.rs` and `crates/noble-workflow-tools/src/rsi_foundry.rs` with multi-hop rollback and privilege-escalation negative controls. r[MONOEVID-CHAIN-01]

## Phase 3: Append-Only Store & Retention-vs-GC Monotonicity

- [ ] [parallel] Author Verus-verified `#![no_std]` `store_retention_core.rs` proving append-only store non-invalidation (`CalleeRegistry` / `ProofCommitStore`) and monotone retention reachability under GC/eviction; wire into `crates/noble-store-core/src/{proof_commit_store,mantle_adapter,mantle_compat}.rs`. r[MONOEVID-STORE-01]
- [ ] [serial] Pin all new obligations in `cargo xtask verify-verus` + `verus-ast-audit --strict-pin-tokens`, pass triple-kernel Lean 4.35 replay on `NobleUpgradeChainMonotone.lean`, and verify `check-zero-posix` (`7/7`) and `check-tcb-hygiene` (`14/14`). r[MONOEVID-REPACK-01] r[MONOEVID-CHAIN-01] r[MONOEVID-STORE-01]
