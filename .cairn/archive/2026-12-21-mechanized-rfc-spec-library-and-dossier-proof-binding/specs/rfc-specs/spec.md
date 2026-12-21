# Mechanized Lean 4.35 RFC/FIPS/SP-800 spec library and dossier proof binding

## ADDED Requirements

### Requirement: RFCSPEC-LIB-01
r[RFCSPEC-LIB-01]

`verification/gpu-lower/proofs/NobleStandardsSpecLib.lean` MUST index pure Lean 4.35 mathematical specifications for 100% of Noble's shipped crypto and parser standards (RFC 8439, BLAKE3, FIPS 202/203/204, SP 800-208, RFC 3629, RFC 9112, RFC 1035, RFC 8949, X.690 DER), passing triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms) and official KAT proofs.

#### Scenario: RFCSPEC-CASE-01 mechanized standards library passes triple-kernel verification and official KAT proofs

- GIVEN `NobleStandardsSpecLib.lean` with all 11 standard specifications and official RFC/FIPS KAT theorems
- WHEN built cold and replayed by `nanoda_bin` 8 MiB, `con-ron`, and `leanchecker-paranoid`
- THEN all 3 independent kernels pass with `0` native axioms and `0` duplicate core types (`lean-core-uniqueness`)

### Requirement: RFCSPEC-BIND-01
r[RFCSPEC-BIND-01]

Every shipped crypto and parser dossier in `tools/noble-spec-dossier/` MUST bind a verified Lean correspondence theorem equating its `pure_spec_ast` to its entry in `NobleStandardsSpecLib.lean` while retaining 100% mutation kill rate as a secondary check.

#### Scenario: RFCSPEC-CASE-02 tampered standard-spec correspondence rejected fail-closed

- GIVEN a crypto/parser dossier whose `pure_spec_ast` diverges from `NobleStandardsSpecLib.lean` (even if passing mutation tests)
- WHEN audited by `noble-spec-dossier verify`
- THEN verification fails closed on the correspondence proof mismatch

### Requirement: RFCSPEC-GATE-01
r[RFCSPEC-GATE-01]

Release-tier crypto and parser bundles MUST reject mutation-only dossiers lacking a verified standard-spec correspondence theorem (`E_DOSSIER_STANDARD_SPEC_UNPROVED`).

#### Scenario: RFCSPEC-CASE-03 mutation-only dossier refused in release profile

- GIVEN a release crypto dossier with 100% mutation kill rate but missing `standard_spec_theorem_blake3`
- WHEN submitted to release bundle certification
- THEN admission fails closed with `E_DOSSIER_STANDARD_SPEC_UNPROVED`
