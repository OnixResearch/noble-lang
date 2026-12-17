# Resource monotonicity contracts across optimization and linking

## ADDED Requirements

### Requirement: MONOOPT-CONTRACT-01
r[MONOOPT-CONTRACT-01]

Any `impl_cert` claiming optimization over a baseline artifact MUST bind both semantic refinement and a proved monotone resource/CT witness confirming non-increasing `(encoded_bytes, peak_stack_bytes, inclusive_steps)` and non-degrading CT leakage class relative to the baseline contract.

#### Scenario: MONOOPT-CASE-03 optimizing pass exceeding 4 KiB page budget rejected

- GIVEN a baseline verified kernel fitting in `<= 4,096 B` and an optimizer trace whose encoded byte length increases
- WHEN checked against `MONOOPT-CONTRACT-01`
- THEN admission rejects the optimized artifact fail-closed before W^X page mapping
