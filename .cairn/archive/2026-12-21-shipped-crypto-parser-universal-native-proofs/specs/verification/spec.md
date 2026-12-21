# Universal native refinement for shipped crypto, PQC, CT, and parsers

## ADDED Requirements

### Requirement: UNIVNAT-CRYPTO-01
r[UNIVNAT-CRYPTO-01]

Every cryptographic and post-quantum protocol symbol promoted to `spec_verified` in `libnoble_crypto.npkg` MUST have a universally quantified, triple-kernel-checked Lean 4.35 native machine-code refinement proof (`0 sorryAx`, axioms `⊆ [propext, Classical.choice, Quot.sound]`, `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`) with zero concrete-only vector shortcuts and zero abstract identity-oracle substitutions.

- **Streaming AEAD native instantiation:** Native x86-64 ChaCha20-Poly1305 seal/open MUST instantiate `NobleAeadStreamingUniversal` up to RFC 8439 §2.8's `(2^32 - 1) * 64` byte limit, proving counter non-wrap and full plaintext zero-wipe on tamper.
- **Concrete linked CNSA 2.0:** ML-KEM-1024, ML-DSA-87, and `NobleCnsa2UniversalChannelE2E` MUST link concrete verified machine bytes across all valid inputs rather than zero-polynomial samples or abstract `kpkeEnc`/`kpkeDec` identity oracles.
- **Discharged CT closure:** Secret-handling symbols MUST discharge termination, private spill-frame disjointness, ABI restoration, and concrete child-callee trace contracts required by `NobleCtComposition.checkCtCfg_sound`.

#### Scenario: UNIVNAT-CASE-01 concrete linked CNSA 2.0 and streaming AEAD replay

- GIVEN the exported Lean 4.35 proofs for `NobleAeadStreamingNative`, `NobleProtocolUniversal`, `NobleCnsa2UniversalChannelE2E`, and `NobleCtCompositionClosed`
- WHEN verified offline by `nix flake check --offline` (Lean 4.35 + `nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`)
- THEN all flagship theorems pass with `0` forbidden axioms, zero abstract `kpkeEnc`/`kpkeDec` identity-oracle premises, and discharged CT child-callee trace contracts

### Requirement: UNIVNAT-PARSE-01
r[UNIVNAT-PARSE-01]

Every parser symbol shipped in `libnoble_parse.npkg` (UTF-8, HTTP/1.1, DNS, ASN.1 DER, Canonical CBOR) MUST carry a universally quantified, pointer-and-register-relocatable native refinement theorem proving exact behavioral agreement with its frozen RFC specification over all valid disjoint memory layouts `(outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0)` and all inputs (accepting valid inputs and rejecting malformed or oversized inputs without out-of-bounds access or callee-saved clobber).

#### Scenario: UNIVNAT-CASE-02 relocatable HTTP/1.1 and DNS proof lifts fixed harness

- GIVEN `http1ShippedBytes` (`3,682 B`) and `dnsShippedBytes` (`1,180 B`) composed with `NobleFullParserRelocatable.pic_parser_universal_abi_wrapper_sound`
- WHEN evaluated at arbitrary non-canonical disjoint memory layouts and arbitrary initial canary fills
- THEN the theorem proves identical return code, four output words, SysV ABI restoration, and `memFramePreserved` without requiring `0x10000`/`0x20000`/`0x80008`/`0xAA`

### Requirement: UNIVNAT-AARCH64-01
r[UNIVNAT-AARCH64-01]

Every AArch64 slice shipped in multi-ISA fat containers (`libnoble_crypto_fat.npkg`, `libnoble_parse_fat.npkg`) claiming `T1_NATIVE_BYTES` / `spec_verified` MUST have its own AArch64 machine-code refinement and instruction-derived trace theorem under `Aarch64PureSem`/`Aarch64LowerRefinement` (covering BLAKE3, the 5 Wave-50 ARM64 kernels, AEAD, ML-KEM-1024, ML-DSA-87, and parsers); x86-64 proofs and ARM64 differential fuzzing MUST NEVER substitute for AArch64 formal proofs.

#### Scenario: UNIVNAT-CASE-03 ARM64 slice verified independently of x86-64 slice

- GIVEN a fat `.npkg` containing both `x86_64` and `aarch64` slices where the `aarch64` slice lacks its own Option B behavioral export
- WHEN audited by `noble-witness-check` for `spec_verified` release admission
- THEN the `aarch64` slice is rejected fail-closed (`E_RELEASE_MISSING_SPEC_VERIFIED`) with zero credit transferred from the `x86_64` slice
