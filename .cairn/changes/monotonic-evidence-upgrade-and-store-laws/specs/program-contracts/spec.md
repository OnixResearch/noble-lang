# Inductive multi-step upgrade and RSI chain monotonicity

## ADDED Requirements

### Requirement: MONOEVID-CHAIN-01
r[MONOEVID-CHAIN-01]

Multi-step `.npkg`/`.nsto` upgrade and autonomous RSI promotion chains (`v_1 -> v_2 -> ... -> v_k`) MUST be backed by machine-checked inductive monotonicity proofs (Verus `upgrade_chain_core` + triple-kernel Lean 4.35 `NobleUpgradeChainMonotone.lean`) guaranteeing `spec_id` invariance, non-increasing resource bounds, non-escalating capabilities, non-decreasing verification depth, and permanent rejection of rollback to any retired generation.

#### Scenario: MONOEVID-CASE-02 multi-hop RSI rollback and subtle bound drift rejected

- GIVEN an admitted upgrade chain `v_1 -> v_2 -> v_3` followed by a candidate attempting rollback to `v_1` or increasing affine slope while lowering constant term
- WHEN checked by `upgrade_chain_core` in `npkg_recipe.rs` and `rsi_foundry.rs`
- THEN both candidates fail closed while a strictly dominating `v_4` is admitted
