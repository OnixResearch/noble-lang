## Phase 1: AST Syntax, Alias Cycle Checker & Canonical Hashing

- [ ] [serial] Add `@type` refinement aliases, inline parameter/return refinements, and POD field invariants to `crates/noble-ssa-ast` with cycle-detection (`E_REFINE_ALIAS_CYCLE`) and capture-avoiding substitution. r[NREF-SYNTAX-01] r[NREF-DESUGAR-01]
- [ ] [serial] Add Verus-verified canonical predicate normalizer & `refine_type_id` (`BLAKE3("noble-refine-type/v1", ...)`) in `crates/noble-pcc-elf-core/src/nssa_merkle_core.rs` folded into `contract_id` and verified against `text_early_cutoff` (`SKIP_ALL_CALLERS`) on alias renames / reordered conjuncts; pin in `cargo xtask verify-verus`. r[NREF-CANON-01]

## Phase 2: Consumer-Owned Desugaring & `NobleNssaVcGen` Proof

- [ ] [serial] Wire consumer-owned refinement desugaring into `crates/noble-verify-core/src/vcgen_refine_pipeline/` (keeping `vcgen_refine_pipeline.rs` strictly under its bedrock LOC ceiling) and prove desugaring & field-invariant preservation in `NobleNssaVcGen.lean` under triple-kernel Lean 4.35 (`0` native axioms). r[NREF-SOUND-01]

## Phase 3: Negative Controls & Corpus Validation

- [ ] [serial] Add negative exploit tests (cyclic alias, binder capture, raw-u64 forgery into refined field/callee, out-of-range constant) and verify `check-tcb-hygiene` (`14/14`), `check-zero-posix` (`7/7`), `check-tcb-rule-ledger` (`0` errors), and `lean-core-uniqueness` (`0` violations). r[NREF-SOUND-01]
