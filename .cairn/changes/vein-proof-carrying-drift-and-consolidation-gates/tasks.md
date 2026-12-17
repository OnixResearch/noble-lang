## Phase 1: Pin `vein` & Author `.vein.toml` + `workflows/noble-vein-audit.ncl`

- [ ] [serial] Pin `OnixResearch/vein` in Noble's `flake.nix` devShell and author repo-root `.vein.toml` configuring TCB crate scopes, allowlists, and ratchet thresholds. r[VEING-FLAKE-01] _(done: `.vein.toml` authored and verified against live `vein --config .vein.toml`; remaining: `flake.nix` pin to `vein 9841e63+` by coordinator)_
- [x] [serial] Author typed Lattice DAG `workflows/noble-vein-audit.ncl` chaining `--find-semantic-drift`, `--check-schema-drift` (Verus↔Lean + Rust/Py/TS SDKs), `--check-rust-nickel-drift --emit-lean-certs`, and `--diff-base --respect-kiln-claims --emit-mneme`; validate with `lattice import`. r[VEING-DAG-01] _(verified: `workflows/shared.ncl` + `workflows/noble-vein-audit.ncl` pass `nickel typecheck`, `lattice import`, and live `lattice run --allow-local-effects` 9/9 nodes, 0 failures; `vein 9841e63+` flags auto-activate when pinned)_

## Phase 2: Proof-Carrying TCB Consolidation & Shared Nickel Extraction

- [ ] [serial] Run `vein --consolidate-algo-equiv --into-shared-crate noble-pcc-elf-core` across TCB crates and `tools/` and `vein --extract-nickel workflows/shared.ncl` across `workflows/*.ncl`, verifying pure-kernel Lean equivalence certs and `0` regressions. r[VEING-CONSOL-01] r[VEING-DAG-01] _(done: `workflows/shared.ncl` authored & imported by Vein DAGs; remaining: `--consolidate-algo-equiv` awaits `vein 9841e63+` pin & shared-crate consolidation window)_

## Phase 3: End-to-End Regression & Hygiene Verification

- [ ] [serial] Add synthetic weaker-validator and schema-drift negative control tests for `noble-vein-audit.ncl` and verify `cargo xtask verify-verus`, `check-tcb-hygiene` (`14/14`), `check-zero-posix` (`7/7`), and `check-tcb-rule-ledger` (`0` errors). r[VEING-DAG-01] r[VEING-CONSOL-01] _(done: `crates/noble-ci-gates/tests/vein_audit_controls.rs` 5/5 PASS + `check-tcb-hygiene` 14/14 PASS; remaining: post-merge `verify-verus` + `check-tcb-rule-ledger`)_
