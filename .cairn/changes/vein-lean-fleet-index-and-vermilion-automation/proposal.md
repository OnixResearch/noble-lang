## Why

Noble now carries `221+` verified Lean 4.35 modules and `1,500` Verus-verified items (`503` obligations), with major upcoming Lean/Verus proof waves across monotonicity, AArch64, RISC-V, Sail/ASL correspondence, and daemon shells. Latest `OnixResearch/vein` already provides a Lean 4 elaborated-`Expr` fleet theorem index (`--emit-lean-dumper`, `--lean-elab-json`, `--build-fleet-index`), `vein mcp` sound proof-template retrieval (`vein_find_similar`, `language=lean, unit_filter=statement`), `--extract-lean` lemma hoisting, `extract/vermilion_proof.rs` Verus+Vermilion harness synthesis, `--audit-architecture` FCIS pure-core carving, and Lattice workflows `prove-lean-goals.ncl` + `verify-vermilion-core.ncl` — none of which are wired into Noble yet.

## What Changes

- Author typed Lattice DAG `workflows/noble-vein-proof-index.ncl` building and refreshing Noble's verified Lean 4.35 + Verus fleet index (`--lang rust,lean --build-fleet-index` + elaborated `Lean.Expr` JSON from `--emit-lean-dumper`) across `verification/gpu-lower/proofs/` and `crates/noble-pcc-{elf-,}core/`, exposing sound `proof_template` + `proof_guidance` retrieval via `vein mcp` for all swarm proof workers. r[VEINP-INDEX-01]
- Wire `vein --extract-lean` (with triple-kernel + `lean-core-uniqueness` verification) to automatically detect and hoist duplicated Lean helper lemmas and tactic blocks across Noble's proof corpus without introducing duplicate core types. r[VEINP-HOIST-01]
- Wire `vein`'s `--audit-architecture` (FCIS pure-core carving), `extract/vermilion_proof.rs`, and `verify-vermilion-core.ncl` onto `crates/noble-pcc-{elf-,}core/` and the 5 standalone tools (`tools/noble-{execd,agent-firewall,human-signer,iroh-store,pack}`), automating Verus/Vermilion equivalence harness generation for newly extracted pure cores. r[VEINP-VERM-01]

## Impact

Accelerates every future Lean 4.35 and Verus proof wave by retrieving proven templates from Noble's own `221+`-module corpus, eliminating copy-pasted Lean lemma boilerplate, and automating Verus/Vermilion harness synthesis during FCIS pure-core extraction.
