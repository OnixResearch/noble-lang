# `noble-rust-to-nssa` — Zero-TCB Rust-Subset → `.nssa` + Auto-Dossier Synthesizer

Strictly **untrusted** developer-ergonomics tool (`#![forbid(unsafe_code)]`, `0 #[allow]`, offline-only) that transpiles a clean deterministic pure-Rust subset into canonical Noble SSA (`.nssa`) and automatically synthesizes frozen 4-layer content-addressed Dual-Spec Dossiers with a fail-closed `100%` mutation kill-rate gate (`E_SPEC_MUTANT_SURVIVED`).

The Noble TCB (`noble-ssa-ast`, `noble-pcc`, Lean 4.35 + `nanoda_bin` + `con-ron` + `leanchecker-paranoid`) sees **ONLY** canonical `.nssa`, frozen `spec_id` dossiers, and pure Lean reflective machine-byte proofs.

## Included Hostile-Input Parsers

1. **X.509 / ITU-T X.690 ASN.1 DER Structural Validator (`asn1_der_parse`):**
   - Pure Rust source: `sources/asn1_der_parse.rs`
   - Generated `.nssa`: `kernels/parse/asn1_der_parse.nssa` (verified via `noble-ssa-ast`)
   - Frozen 4-layer dossier: `tools/noble-spec-dossier/dossiers/asn1_der_parse/` (`10/10` = `100%` mutation kill rate)
   - Reflective byte proof: `verification/gpu-lower/proofs/NobleAsn1DerByteProof.lean` (`148 B`, `46` x86-64 instrs, `< 250` LOC)
2. **RFC 8949 §4.2 Deterministic/Canonical CBOR Structural Gate (`cbor_canon_parse`):**
   - Pure Rust source: `sources/cbor_canon_parse.rs`
   - Generated `.nssa`: `kernels/parse/cbor_canon_parse.nssa` (verified via `noble-ssa-ast`)
   - Frozen 4-layer dossier: `tools/noble-spec-dossier/dossiers/cbor_canon_parse/` (`12/12` = `100%` mutation kill rate)
   - Reflective byte proof: `verification/gpu-lower/proofs/NobleCborCanonByteProof.lean` (`134 B`, `42` x86-64 instrs, `< 250` LOC)

## Usage

```bash
# Run offline unit tests (transpiler + noble-ssa-ast verification + 100% mutation kill + E_SPEC_MUTANT_SURVIVED negative control)
cargo test --offline -- --nocapture

# Regenerate both .nssa kernels and frozen 4-layer dossiers deterministically
cargo run --offline -- gen-all ../..

# Transpile a single Rust-subset file and verify with noble-ssa-ast
cargo run --offline -- transpile sources/asn1_der_parse.rs

# Run live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack silicon parity harness (20,026 calls)
clang -std=c11 -O2 -Wall -Wextra -Werror harness/verify_asn1_cbor_zen5.c -o /tmp/verify_asn1_cbor_zen5 && /tmp/verify_asn1_cbor_zen5
```
