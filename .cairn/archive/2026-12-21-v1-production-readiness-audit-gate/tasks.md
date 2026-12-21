## Phase 1: Independent Pass-3 Adversarial Red-Team Audit

- [x] [parallel] Run a 5-track independent read-only adversarial audit across all Waves 1–3 Verus cores, `NoStdLeanKernel`, Lean 4.35 proofs, monotonicity laws, C-ABI loaders, daemons, and release bundles armed with the 18 Never-Regress TCB invariants. r[V1GATE-AUDIT-01]
- [x] [serial] Close 100% of Pass-3 P0 and P1 findings at the type/proof level with regression negative exploit tests and verify `0` open P0 / `0` open P1 on independent re-audit. r[V1GATE-AUDIT-01]

## Phase 2: Unified Clean-Tree `v1.0` Release Certification DAG

- [x] [serial] Author and run `workflows/noble-v1-release-gate.ncl` on one clean release commit passing `nix flake check --offline -L`, `verify-verus`, `verify-vermilion-core`, `check-tcb-hygiene` (`14/14`), `check-zero-posix` (`7/7`), `check-tcb-rule-ledger` (`0` errors), `lean-core-uniqueness`, `lap-constructor-audit`, `vein` (`0` drift), `diff-fuzz-5-verifiers`, and clean-room `spec_verified` consumer bundle replay. r[V1GATE-CI-01]
- [x] [serial] Refresh `docs/SCOPE_CARD.md`, `README.md`, and the `v1.0` Mneme Vault receipt strictly from the verified commit-bound evidence, preserving mandatory `ResidualAssumption` disclosures, and run `cairn doctor --root .` (`0` validation issues). r[V1GATE-SCOPE-01]
