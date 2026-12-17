# Append-only store and retention-vs-GC monotonicity

## ADDED Requirements

### Requirement: MONOEVID-STORE-01
r[MONOEVID-STORE-01]

Store admission (`CalleeRegistry`, `ProofCommitStore`) and Mantle `castore` retention/GC (`pin_retention_interest`) MUST execute Verus-verified cores proving append-only non-invalidation of previously admitted keys and monotone preservation of all reachable blobs under retention-set expansion and GC sweeps.

#### Scenario: MONOEVID-CASE-03 concurrent GC sweep preserves all pinned transitive blobs

- GIVEN a content-addressed proof/artifact DAG with active retention roots `R ⊆ R'`
- WHEN a GC sweep runs via `store_retention_core`
- THEN every blob reachable from `R` remains present and `retained(G, R) ⊆ retained(G, R')` holds by Verus postcondition
