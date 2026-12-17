## Why

Latest `OnixResearch/vein` (`9841e63+`) ships Lean-4-backed semantic drift detection (`--find-semantic-drift`, `--fix-semantic-drift`), proof-carrying algorithmic consolidation into `#![no_std]` shared crates (`--consolidate-algo-equiv --into-shared-crate`), cross-language schema drift (`--check-schema-drift` across Rust/Verus/Lean/Python/TypeScript), Rust ↔ Lattice Nickel contract proofs (`--check-rust-nickel-drift --emit-lean-certs`), and Kiln-aware PR/Mneme gating (`--diff-base`, `--respect-kiln-claims`, `--emit-mneme`). None of these are wired into Noble's Lattice workflows or CI gates yet, leaving weaker-validator drift (such as the `noble-witness-check` vs `noble-verify-core` pin divergence), Verus ↔ Lean spec drift, and Rust ↔ Nickel workflow drift to be caught manually.

## What Changes

- Author typed Lattice DAG `workflows/noble-vein-audit.ncl` (and `.vein.toml` policy config) chaining: (1) `--find-semantic-drift --fail-on-weaker-drift --sarif` across `crates/noble-{pcc,verify-core,witness-check,ssa-ast}` and `tools/`, (2) `--check-schema-drift --fail-on-schema-drift` across Verus `lean_kernel_*_core.rs` ↔ `LeanExportCicSpec.lean` and Rust/Python/Bun `.npkg`/`.nsto` SDK schemas (`--lang rust,py,ts`), (3) `--check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift --emit-lean-certs` + `--extract-nickel workflows/shared.ncl`, and (4) `--diff-base <REV> --respect-kiln-claims --emit-mneme` with v2 tombstones & v3 provenance. r[VEING-DAG-01]
- Run `--consolidate-algo-equiv --into-shared-crate noble-pcc-elf-core --compiler-lab-audit` across Noble's TCB crates and 5 standalone tools to prove algorithmic equivalence of duplicated pure validators/parsers in Lean 4 and consolidate them into `#![no_std]` `noble-pcc-elf-core` with zero regressions. r[VEING-CONSOL-01]
- Pin `vein` inside Noble's `flake.nix` devShell / offline check inputs and wire `noble-vein-audit.ncl` into `lattice import --check` + PR gating (`--diff-base`). r[VEING-FLAKE-01]

## Impact

Automates catching weaker TCB validators, Verus ↔ Lean schema drift, multi-SDK parser drift, and Rust ↔ Nickel workflow drift using proof-carrying Lean 4 certificates instead of manual audits.
