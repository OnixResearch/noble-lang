# Callee-tightening composition monotonicity for inclusive resource bounds

## ADDED Requirements

### Requirement: MONOOPT-CALLEE-01
r[MONOOPT-CALLEE-01]

Inclusive resource bounds (`LinearInsnBound`, `fragmentBound`, `CalleeRegionContract`) MUST be proved monotone in input measure (`S1 <= S2 ==> bound S1 <= bound S2`) and monotone under callee tightening (`peakStackFn_new <= peakStackFn_old ∧ stepBoundFn_new <= stepBoundFn_old`), establishing that zero-rebuild `.nsto` hot-swap to a tighter verified callee preserves every verified caller's soundness and non-increasing inclusive resource bound without re-verifying the caller.

#### Scenario: MONOOPT-CASE-02 tighter verified callee preserves caller bound without reproof

- GIVEN a verified caller linked via `StoreLinkedBaseSem` `ArtifactBaseTable` to callee `K_old` and an upgraded verified callee `K_new` with strictly smaller `peakStackFn` and `stepBoundFn`
- WHEN `caller_admitted_under_tighter_callee` is instantiated in `NobleCalleeBoundMonotone.lean`
- THEN the caller remains sound with `inclusiveSteps(C, K_new) <= inclusiveSteps(C, K_old)` and `inclusivePeakStack(C, K_new) <= inclusivePeakStack(C, K_old)` with zero caller bytes modified
