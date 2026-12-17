## Phase 1: Noble Verified Lean + Verus Fleet Index (`workflows/noble-vein-proof-index.ncl`)

- [x] [serial] Author typed Lattice DAG `workflows/noble-vein-proof-index.ncl` running `--emit-lean-dumper`, isolated `Lean.Expr` JSON export (0 stray `.olean`s in `verification/gpu-lower/proofs/`), and `--lang rust,lean --build-fleet-index`; validate with `lattice import`. r[VEINP-INDEX-01] _(verified: `nickel typecheck`, `lattice import`, and live `lattice run --allow-local-effects` 8/8 nodes, 0 failures; `verus-fleet-index.json` indexed 2 crates / 431 fns / 230 types, 228 Lean modules catalogued, 0 stray `.olean`s; `--emit-lean-dumper` & `--lang rust,lean` auto-activate once `flake.nix` pins `vein 9841e63+`)_
- [ ] [parallel] Verify `vein mcp` (`vein_find_similar`, `language=lean`) retrieves sound `proof_template` + `proof_guidance` hits for monotonicity / AArch64 / RV64 goals. r[VEINP-INDEX-01] _(pending `flake.nix` pin of `vein 9841e63+` with `vein mcp` + `--lang lean`)_

## Phase 2: `--extract-lean` Duplicated Lemma Hoisting

- [ ] [serial] Run `vein --lang lean --blocks` + `--extract-lean` on duplicated helper lemmas across `verification/gpu-lower/proofs/`, verifying triple-kernel Lean 4.35 (`0` native axioms) and `noble-ci-gates lean-core-uniqueness` (`0` violations). r[VEINP-HOIST-01] _(pending `flake.nix` pin of `vein 9841e63+`)_

## Phase 3: FCIS Carving & Vermilion Harness Automation

- [ ] [serial] Wire `vein --audit-arch`, `extract/vermilion_proof.rs`, and `verify-vermilion-core.ncl` onto `crates/noble-pcc-{elf-,}core/` and the 5 standalone tools, verifying `verify-verus` (`0` errors), `check-tcb-hygiene` (`14/14`), and `check-zero-posix` (`7/7`). r[VEINP-VERM-01] _(done: `xtask/src/vermilion.rs` expanded to all 44 userland / 45 total Verus TCB modules with 13/13 tests PASS + `workflows/noble-vein-audit.ncl` wires `--audit-arch` across TCB crates and all 5 tools + `check-tcb-hygiene` 14/14 PASS; remaining: post-merge `verify-verus`)_
