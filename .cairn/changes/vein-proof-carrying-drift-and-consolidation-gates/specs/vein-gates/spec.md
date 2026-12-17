# Vein proof-carrying semantic/schema/Rust-Nickel drift gates and `#![no_std]` TCB consolidation

## ADDED Requirements

### Requirement: VEING-DAG-01
r[VEING-DAG-01]

`workflows/noble-vein-audit.ncl` and `.vein.toml` MUST orchestrate Vein semantic-drift, Verus↔Lean & Rust/Py/TS schema-drift, Rust↔Nickel Lean-cert drift, and `--diff-base --respect-kiln-claims --emit-mneme` stages as a valid typed Lattice DAG (`lattice import --check` PASS).

#### Scenario: VEING-CASE-01 weaker validator or schema drift fails closed in noble-vein-audit.ncl

- GIVEN a PR introducing a `strictly-weaker` duplicate validator in `noble-witness-check` or a drifted `LeanExportCicSpec` struct field
- WHEN `workflows/noble-vein-audit.ncl` runs via `lattice run`
- THEN the semantic-drift or schema-drift gate exits non-zero with SARIF diagnostics and blocks merge before unverified drift lands

### Requirement: VEING-CONSOL-01
r[VEING-CONSOL-01]

`vein --consolidate-algo-equiv --into-shared-crate noble-pcc-elf-core` MUST identify and consolidate duplicated pure TCB validators across `noble-pcc`, `noble-verify-core`, `noble-witness-check`, and `tools/` backed by `0`-sorry Lean 4 equivalence certificates, passing `check-zero-posix` (`7/7`) and `verify-verus` (`0` errors).

#### Scenario: VEING-CASE-02 duplicated pure TCB helper consolidated with Lean equivalence proof

- GIVEN two algorithmically equivalent pure helper functions duplicated across TCB crates
- WHEN `vein --consolidate-algo-equiv --into-shared-crate noble-pcc-elf-core --apply --verify-auto` runs
- THEN both sites delegate to the single `#![no_std]` canonical function with a kernel-checked Lean equivalence proof and all workspace tests pass

### Requirement: VEING-FLAKE-01
r[VEING-FLAKE-01]

Noble's `flake.nix` MUST expose a pinned `vein` package in `devShells.default` and verify `.vein.toml` + `workflows/noble-vein-audit.ncl` offline cleanly.

#### Scenario: VEING-CASE-03 noble devShell provides pinned vein binary and validates workflow DAG

- GIVEN a clean checkout using Noble's `flake.nix`
- WHEN `vein --version` and `lattice import --check workflows/noble-vein-audit.ncl` execute
- THEN both succeed deterministically with zero unpinned host PATH dependencies
