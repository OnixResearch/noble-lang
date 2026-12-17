## Why

`docs/SCOPE_CARD.md` and `README.md` currently carry the explicit `v1.0-alpha` warning: *"Benchmark, break, and embed in dev — do not guard production funds yet."* Removing that warning—or graduating any Noble subsystem to `v1.0` production release—requires one binding, non-bypassable capstone gate integrating all 11 preceding proof-closure and monotonicity Cairns:

1. **Zero unverified drift across every CI & proof gate:** All `33+` pure-sandbox `nix flake check --offline` derivations (every triple-kernel Lean 4.35 module + live formal `yosys 0.62` RTL equivalence), `cargo xtask verify-verus` (`0` errors, `100%` pinned obligations + `verus-ast-audit --strict-pin-tokens`), `cargo xtask verify-vermilion-core` (100% of userland Verus TCB modules), `cargo xtask check-zero-posix` (`7/7`), `cargo xtask check-tcb-hygiene` (`14/14` incl. `noble-pcc <= 16,463`), `check-tcb-rule-ledger` (`0` errors), `lean-core-uniqueness` (`0` violations), `lap-constructor-audit` (`0` violations), and `vein --find-semantic-drift` (`0` high-confidence findings) must pass in ONE unified clean-tree run on the release commit.
2. **Independent Pass-3 Adversarial Red-Team Audit (`0` P0, `0` P1):** Every new Verus module, Lean 4.35 theorem, C-ABI loader shim, and release bundle added across Waves 1–3 must survive an independent read-only adversarial audit armed with the 18 Never-Regress TCB invariants (Vault #02 §7) and full exploit-reproduction tests.
3. **Honest `v1.0` Scope Card & Residual-Assumption Disclosure:** `docs/SCOPE_CARD.md`, `README.md`, and the release Mneme Vault receipt must be generated directly from verified commit-bound artifacts with zero overstated claims and mandatory typed `ResidualAssumption` disclosures for external binaries and physical silicon.

## What Changes

- Execute an independent multi-track Pass-3 adversarial red-team audit across all Waves 1–3 Rust TCB, Verus cores, Lean 4.35 proofs, `NoStdLeanKernel`, `libnoble_verify_abi`, and release bundles, closing every P0 and P1 finding with compile-time/proof-level fixes and regression negative controls. r[V1GATE-AUDIT-01]
- Run ONE unified clean-tree release certification DAG (`workflows/noble-v1-release-gate.ncl`) verifying 100% pass across pure-sandbox `nix flake check --offline`, pinned `verify-verus`, per-module `verify-vermilion-core`, `check-zero-posix`, `14/14` `check-tcb-hygiene`, `check-tcb-rule-ledger`, `lean-core-uniqueness`, `lap-constructor-audit`, `vein` (`0` drift), `diff-fuzz-5-verifiers`, and clean-room zero-Lean consumer bundle `spec_verified` replay. r[V1GATE-CI-01]
- Update `docs/SCOPE_CARD.md`, `README.md`, and the final `v1.0` Mneme Vault receipt strictly from the verified commit-bound artifacts, preserving explicit non-dischargeable `ResidualAssumption` disclosures (physical CPU silicon, microarchitectural side channels, Linux kernel, pinned external verifier binaries, browser JITs). r[V1GATE-SCOPE-01]

## Impact

Provides the single, honest, machine-verifiable exit gate for graduating Noble from `v1.0-alpha` to `v1.0` production readiness across all 12 Cairns.
