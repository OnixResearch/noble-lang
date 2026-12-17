## Phase 1: Noble Verified Lean + Verus Fleet Index (`workflows/noble-vein-proof-index.ncl`)

- [ ] [serial] Author typed Lattice DAG `workflows/noble-vein-proof-index.ncl` running `--emit-lean-dumper`, isolated `Lean.Expr` JSON export (0 stray `.olean`s in `verification/gpu-lower/proofs/`), and `--lang rust,lean --build-fleet-index`; validate with `lattice import --check`. r[VEINP-INDEX-01]
- [ ] [parallel] Verify `vein mcp` (`vein_find_similar`, `language=lean`) retrieves sound `proof_template` + `proof_guidance` hits for monotonicity / AArch64 / RV64 goals. r[VEINP-INDEX-01]

## Phase 2: `--extract-lean` Duplicated Lemma Hoisting

- [ ] [serial] Run `vein --lang lean --blocks` + `--extract-lean` on duplicated helper lemmas across `verification/gpu-lower/proofs/`, verifying triple-kernel Lean 4.35 (`0` native axioms) and `noble-ci-gates lean-core-uniqueness` (`0` violations). r[VEINP-HOIST-01]

## Phase 3: FCIS Carving & Vermilion Harness Automation

- [ ] [serial] Wire `vein --audit-architecture`, `extract/vermilion_proof.rs`, and `verify-vermilion-core.ncl` onto `crates/noble-pcc-{elf-,}core/` and the 5 standalone tools, verifying `verify-verus` (`0` errors), `check-tcb-hygiene` (`14/14`), and `check-zero-posix` (`7/7`). r[VEINP-VERM-01]
