# `v1.0` production-readiness audit and unified release certification gate

## ADDED Requirements

### Requirement: V1GATE-AUDIT-01
r[V1GATE-AUDIT-01]

Before graduating Noble from `v1.0-alpha` to `v1.0`, an independent 5-track read-only adversarial audit armed with the 18 Never-Regress TCB invariants MUST complete with `0` open P0 and `0` open P1 findings, with every remediated defect closed via machine-checked Verus/Lean proofs or compile-time Rust types plus fail-closed regression tests.

#### Scenario: V1GATE-CASE-01 open P1 finding blocks v1.0 graduation

- GIVEN an audit ledger containing any open P0 or P1 finding on the release commit
- WHEN `workflows/noble-v1-release-gate.ncl` evaluates release readiness
- THEN release graduation fails closed until the defect is closed and independently re-verified

### Requirement: V1GATE-CI-01
r[V1GATE-CI-01]

A single clean-tree commit MUST pass every Noble verification gate together in one unified `workflows/noble-v1-release-gate.ncl` run (`nix flake check --offline`, `verify-verus`, `verify-vermilion-core`, `14/14` `check-tcb-hygiene`, `7/7` `check-zero-posix`, `check-tcb-rule-ledger`, `lean-core-uniqueness`, `lap-constructor-audit`, `vein`, `diff-fuzz-5-verifiers`, and clean-room consumer `spec_verified` replay) with zero skipped checks and zero development-cache substitutions.

#### Scenario: V1GATE-CASE-02 unified clean-tree gate rejects stale or split-commit evidence

- GIVEN a release receipt assembled from mismatched git commits or skipped hygiene/Verus checks
- WHEN evaluated by `workflows/noble-v1-release-gate.ncl`
- THEN the gate fails closed

### Requirement: V1GATE-SCOPE-01
r[V1GATE-SCOPE-01]

`docs/SCOPE_CARD.md`, `README.md`, and the `v1.0` Mneme Vault receipt MUST match the verified `v1.0` commit-bound artifacts exactly and MUST retain explicit typed `ResidualAssumption` disclosures for physical CPU silicon, microarchitectural side channels, host Linux kernel/sandbox, pinned external verifier binaries, and browser WASM JITs.

#### Scenario: V1GATE-CASE-03 scope card matches machine-counted commit artifacts

- GIVEN the `v1.0` release commit passing `V1GATE-CI-01`
- WHEN `docs/SCOPE_CARD.md` and `ClaimRegistry` are audited against the live commit receipts
- THEN every claimed verified metric, symbol count, and residual assumption matches the commit-bound receipts with zero overclaims
