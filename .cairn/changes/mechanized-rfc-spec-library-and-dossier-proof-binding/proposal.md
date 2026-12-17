## Why

`tools/noble-spec-dossier/` currently checks whether a frozen `.nssa` / Lean `spec_id` matches human intent primarily via **100% mutation kill-rate testing and dual-spec differential tests** (`E_SPEC_MUTANT_SURVIVED`). Mutation testing is a strong bug-finding check, not a formal proof that the frozen spec satisfies the canonical RFC/FIPS/SP-800 mathematical standard.

## What Changes

- Consolidate a canonical, triple-kernel-verified Lean 4.35 **Mechanized Standards Spec Library** (`verification/gpu-lower/proofs/NobleStandardsSpecLib.lean` indexing RFC 8439 ChaCha20-Poly1305, BLAKE3, FIPS 202 SHA-3/SHAKE256, FIPS 203 ML-KEM-1024, FIPS 204 ML-DSA-87, SP 800-208 LMS/HSS, RFC 3629 UTF-8, RFC 9112 HTTP/1.1, RFC 1035 DNS, RFC 8949 CBOR, and ITU-T X.690 ASN.1 DER) with zero native axioms and zero duplicate core types. r[RFCSPEC-LIB-01]
- Extend `crates/noble-spec-dossier/` so every shipped crypto and parser dossier carries a **consumer-replayed Lean correspondence theorem** proving `pure_spec_ast == CanonicalStandardSpec` (binding `standard_spec_theorem_blake3` into `spec_id` metadata), demoting mutation testing to a mandatory secondary sanity check rather than sole spec-intent authority. r[RFCSPEC-BIND-01]
- Enforce fail-closed rejection (`E_DOSSIER_STANDARD_SPEC_UNPROVED`) on release crypto/parser dossiers that carry mutation tests alone without a verified Lean standard-spec correspondence theorem. r[RFCSPEC-GATE-01]

## Impact

Closes the "verified against the wrong spec" risk across Noble's entire shipped crypto and parser surface by anchoring every `spec_id` to a mechanized RFC/FIPS/SP-800 specification in pure Lean 4.35.
