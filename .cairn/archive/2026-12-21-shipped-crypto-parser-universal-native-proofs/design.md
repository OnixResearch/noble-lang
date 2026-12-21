# Design: Universal End-to-End Native Refinement for Shipped Crypto, PQC, CT, and Parsers

## 1. Grounded Baseline (`2f4e2dbd`, 2026-12-16)

- **Crypto `.npkg` (`libnoble_crypto.npkg`, 14 symbols, `12,967 B` `.text`):**
  - Proved individually/universally: `NobleBlake3FastByteProof` (`noble_blake3_compress`), `NobleStreamingLoopSem` (`∀ len < 2^62`), `NobleRfc8439FullAlgByteProof` (bounded single-buffer), `NobleAeadStreamingUniversal` (spec-level only).
  - Concrete/oracle-only today: `NobleProtocolVectors.lean` (20 B msg / 12 B AAD sample), `NobleProtocolComplete.lean` (zero-polynomial ML-KEM/ML-DSA runs), `NobleCnsa2UniversalChannelE2E.lean` (`cnsa2UnivOracles` instantiating abstract `kpkeEnc`/`kpkeDec` identity oracles).
- **Parsers (`libnoble_parse.npkg`):**
  - `NobleParseFastByteProof.utf8_fast_exec_refines_spec` (AVX2 UTF-8).
  - `NobleFullParserUniversal.lean`: universal over `(op, input.length <= 4097, stack)` under fixed harness (`0x10000`/`0x20000`/`0x80008`/`0x90000`/`0xAA`).
  - `NobleFullParserRelocatable.lean`: general PIC relocation lifting theorem + 118 B concrete PIC example.
  - `asn1_der_parse.nssa`, `cbor_canon_parse.nssa`: no universal native behavioral proof yet.
- **AArch64 (`libnoble_crypto_fat.npkg`):**
  - Proved: 448 B BLAKE3 (`Aarch64Blake3ByteProof.lean`), 5 small guard-page-safe kernels (`Aarch64LowerRefinement.lean`).
  - Checked by differential fuzzing only (`2,500/2,500`): `a64_blake3_g`, `a64_poly1305_step`, `a64_utf8_ascii_fast`, `a64_http_method_gate`, `a64_dns_hdr_gate`, plus unlowered/unproved AArch64 AEAD, ML-KEM-1024, ML-DSA-87, and full parsers.
- **Constant-Time (`NobleCtComposition.lean`):**
  - `checkCtCfg_sound` proves step-count & logged-trace equality for two **terminating** runs assuming public entry agreement, private spills, unique callees, ABI, and child-callee trace contracts.

## 2. Proof Decomposition & Compositional Closure

### 2.1 Universal Streaming AEAD & Concrete Linked CNSA 2.0 Channel
1. **Native streaming AEAD driver (`NobleAeadStreamingNative.lean`):**
   - Lower a chunked streaming ChaCha20-Poly1305 `.nssa` driver invoking `chacha20_block`, `poly1305_mac`, and `rfc8439_ct_verify` via `call_sw`.
   - Instantiate `NobleAeadStreamingUniversal`'s `ChaChaBlockContract` and `Poly1305StepContract` directly with the concrete x86-64 byte proofs, lifting native x86-64 seal/open refinement from the 1 KiB scratch cap to all `aad.length < 2^64` and `pt.length <= (2^32 - 1) * 64` (preserving RFC 8439 §2.8 counter non-wrap and tamper zero-wipe).
2. **Concrete linked ML-KEM-1024 & ML-DSA-87 (`NobleProtocolUniversal.lean`):**
   - Replace zero-polynomial witness checks in `NobleProtocolComplete.lean` with universally quantified proofs over arbitrary valid keys, messages, coins, and ciphertexts/signatures against `NobleMlKem1024E2E` and `NobleMlDsa87E2E` specs, linked against the exact placed x86-64 callee bytes.
   - Instantiate `NobleCnsa2UniversalChannelE2E` with the concrete linked ML-KEM-1024, ML-DSA-87, SHA3/SHAKE, and streaming AEAD machine-byte theorems—deleting the abstract identity `kpkeEnc`/`kpkeDec` oracle shortcut from the flagship release theorem.
3. **Discharged CT Closure (`NobleCtCompositionClosed.lean`):**
   - For every secret-handling symbol (`chacha20_block`, `poly1305_mac`, `aead_seal`, `aead_open`, `mlkem1024_*`, `mldsa87_*`, `lms_ct_root_eq`), prove: (a) termination within a concrete closed-form step bound, (b) spill-frame privacy disjointness, (c) concrete child-callee CT trace contracts from decoded machine bytes, and (d) discharge `checkCtCfg_sound` with zero residual undischarged premises (retaining the explicit permitted verdict-bit disclosure for `aead_open`).

### 2.2 Relocatable Full Parsers (HTTP/1.1, DNS, ASN.1 DER, CBOR)
1. **Lifting shipped HTTP/1.1 (`3,682 B`) and DNS (`1,180 B`):**
   - Prove `PicTracked` compliance and exact decoded-byte correspondence for `http1ShippedBytes` and `dnsShippedBytes`, then apply `NobleFullParserRelocatable.pic_parser_universal_abi_wrapper_sound` to discharge `UniversalRelocatable` over ALL arbitrary valid disjoint `(outPtr, inPtr, rsp0, retAddr, initRegs, initFlags, mem0)` and all `input.length <= 4097` (plus explicit length-overflow rejection for `> 4097`).
2. **Universal ASN.1 DER & Canonical CBOR (`NobleAsn1CborUniversal.lean`):**
   - Author frozen pure Lean RFC specs (`asn1DerParseSpec`, `cborCanonParseSpec`) and prove relocatable native x86-64 refinement (rejecting non-minimal lengths, indefinite encodings, duplicate/unsorted CBOR keys, and nesting overflow) for `asn1_der_parse.nssa` and `cbor_canon_parse.nssa`.

### 2.3 AArch64 Native Proof Parity
1. Extend `Aarch64PureSem.lean` / `Aarch64LowerRefinement.lean` (with `execA64AbiAuth` + `a64CalleeSavedPreserved` + `MemReadableRange`/`MemWritableRange`) to prove functional refinement and instruction-derived CT trace independence for:
   - The 5 additional Wave-50 ARM64 kernels (`a64_blake3_g`, `a64_poly1305_step`, `a64_utf8_ascii_fast`, `a64_http_method_gate`, `a64_dns_hdr_gate`),
   - Full AArch64 AEAD (ChaCha20-Poly1305), ML-KEM-1024, ML-DSA-87, and HTTP/DNS/UTF-8 parsers packaged in `libnoble_crypto_fat.npkg` and `libnoble_parse_fat.npkg`.

### 2.4 Per-Symbol, Per-Slice `spec_verified` Release Packaging
- Update `tools/noble-release/` and `noble_witness_check::option_b::certify_npkg_store_world` so release bundles ship real consumer-replayed Option B exports + entry non-vacuity witnesses + pinned behavioral spec-equality theorems for **every** exported symbol and **every** native ISA slice.
- Any symbol or slice missing its own consumer-derived `spec_verified` triple MUST fail release promotion (`E_RELEASE_MISSING_SPEC_VERIFIED`) rather than falling back to `authenticated_unreplayed` or `compilation_verified`.
- Add all new Lean modules to `flake.nix` (`nix flake check --offline`), `ACTIVE_CORE_PROOF_FILES`, and `noble-ci-gates lean-core-uniqueness`, verifying every root under strict 8 MiB `nanoda_bin`, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
