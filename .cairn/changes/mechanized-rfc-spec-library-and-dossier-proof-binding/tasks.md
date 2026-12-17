## Phase 1: Mechanized Standards Spec Library (`NobleStandardsSpecLib.lean`)

- [ ] [serial] Author `verification/gpu-lower/proofs/NobleStandardsSpecLib.lean` unifying all 11 shipped crypto & parser RFC/FIPS/SP-800 mathematical specs + official KAT theorems under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms). r[RFCSPEC-LIB-01]
- [ ] [parallel] Wire `NobleStandardsSpecLib.lean` into `flake.nix`, `ACTIVE_CORE_PROOF_FILES`, and `REQUIRED_LEAN_FILES`. r[RFCSPEC-LIB-01]

## Phase 2: Dossier Correspondence Theorem Binding

- [ ] [serial] Extend `crates/noble-spec-dossier/` to require, verify, and hash-bind `standard_spec_theorem` correspondence proofs on all shipped crypto and parser dossiers (with `E_DOSSIER_STANDARD_SPEC_UNPROVED` fail-closed gate). r[RFCSPEC-BIND-01] r[RFCSPEC-GATE-01]

## Phase 3: End-to-End Verification

- [ ] [serial] Regenerate and verify all shipped crypto/parser dossiers against `NobleStandardsSpecLib.lean` and pass `lean-core-uniqueness`, `check-tcb-hygiene` (`14/14`), and `noble-spec-dossier` unit + negative tests. r[RFCSPEC-BIND-01] r[RFCSPEC-GATE-01]
