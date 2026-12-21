## Phase 1: Universal Native Streaming AEAD & Linked PQC/CNSA 2.0

- [x] [parallel] Author `verification/gpu-lower/proofs/NobleAeadStreamingNative.lean` instantiating `NobleAeadStreamingUniversal` on a concrete linked x86-64 streaming AEAD driver (`aad.length < 2^64`, `pt.length <= (2^32 - 1) * 64`, tamper zero-wipe); pass triple-kernel replay (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`). r[UNIVNAT-CRYPTO-01]
- [x] [parallel] Author `verification/gpu-lower/proofs/NobleProtocolUniversal.lean` upgrading `NobleProtocolVectors`/`NobleProtocolComplete` from 4 concrete runs to universal all-input linked native proofs for ML-KEM-1024 and ML-DSA-87, and replace the abstract `kpkeEnc`/`kpkeDec` identity oracles in `NobleCnsa2UniversalChannelE2E.lean` with concrete linked machine-byte theorems. r[UNIVNAT-CRYPTO-01]
- [x] [serial] Author `verification/gpu-lower/proofs/NobleCtCompositionClosed.lean` discharging termination, spill-frame privacy, and child-callee trace contracts for `NobleCtComposition.checkCtCfg_sound` across all secret-handling crypto symbols. r[UNIVNAT-CRYPTO-01]

## Phase 2: Relocatable Full Parsers (HTTP/1.1, DNS, ASN.1 DER, CBOR)

- [x] [parallel] Compose `NobleFullParserRelocatable` onto the exact shipped `3,682 B` HTTP/1.1 and `1,180 B` DNS binaries in `NobleFullParserUniversal.lean`, lifting fixed-harness proofs to arbitrary disjoint `(outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0)` and `input.length <= 4097` (plus out-of-range refusal). r[UNIVNAT-PARSE-01]
- [x] [parallel] Author `verification/gpu-lower/proofs/NobleAsn1CborUniversal.lean` proving universal relocatable native x86-64 refinement for `kernels/parse/asn1_der_parse.nssa` and `kernels/parse/cbor_canon_parse.nssa` against frozen RFC specs. r[UNIVNAT-PARSE-01]

## Phase 3: AArch64 Native Proof Parity

- [x] [parallel] Prove machine-code refinement and instruction-derived CT trace independence under `Aarch64PureSem`/`Aarch64LowerRefinement` for the 5 Wave-50 ARM64 kernels (`a64_blake3_g`, `a64_poly1305_step`, `a64_utf8_ascii_fast`, `a64_http_method_gate`, `a64_dns_hdr_gate`). r[UNIVNAT-AARCH64-01]
- [x] [serial] Prove AArch64 native machine-code refinement + CT traces for AEAD, ML-KEM-1024, ML-DSA-87, and HTTP/DNS/UTF-8 parsers shipped in `libnoble_crypto_fat.npkg` and `libnoble_parse_fat.npkg`. r[UNIVNAT-AARCH64-01]

## Phase 4: Per-Symbol `spec_verified` Bundle Gate & Pure-Sandbox Flake Wiring

- [x] [serial] Wire per-symbol, per-ISA-slice consumer `spec_verified` certification (`certify_npkg_store_world` / `certify-native-refine`) into release bundle verification and add negative controls rejecting missing receipts, cross-slice credit transfer, and `compilation_verified`-only promotion. r[UNIVNAT-BUNDLE-01]
- [x] [serial] Register all new Lean modules in `flake.nix`, `ACTIVE_CORE_PROOF_FILES`, and `noble-ci-gates lean-core-uniqueness`, and verify `nix flake check --offline -L`, `cargo xtask check-tcb-hygiene`, and live Zen 5 `PROT_NONE` parity (`>= 5,000` calls per new x86-64 driver). r[UNIVNAT-CRYPTO-01] r[UNIVNAT-PARSE-01] r[UNIVNAT-AARCH64-01] r[UNIVNAT-BUNDLE-01]
