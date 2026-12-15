# Noble `v1.0-alpha` Honest Scope Card

> **Alpha Usage Boundary:** **Benchmark, break, and embed in dev — do not guard production funds yet.**
> Noble uses BLAKE3 and post-quantum signatures. **Authenticating a package, inspecting a container, replaying a theorem, and proving the behavior of a shipped symbol are separate checks.**

| Dimension | Scope |
|---|---|
| **Default Hash Everywhere** | **BLAKE3-256** (4-layer identity, `.npkg` container integrity, `BLAKE3SUMS`, verifier tool pinning, self-hosted `noble_blake3_compress` & full streaming BLAKE3 tree + XOF) |
| **Default Signatures & PQC** | **NIST SP 800-208 `LMS/HSS-SHAKE256`** (`H5`/`H10`, air-gapped `H10×H10` ceremony in `tools/noble-human-signer/` + [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md); zero classical defaults; keyless BLAKE3 `--pinned-spec-manifest`) + **FIPS 203 ML-KEM-1024** & **FIPS 204 ML-DSA-87** (incl. ACVP codecs) |
| **Native Targets & LAP** | `x86_64-linux` (`AVX2`, `BMI1`, `AVX-512VL`) and `aarch64-neon` (bidirectional Adapted LAP across x86-64 + AArch64 with **0 raw encoding sites**, live Lean 4.35 `X86_64EncodingDiff` & `Aarch64EncodingDiff`, and multi-ISA fat `.npkg`). `T1_NATIVE_BYTES` in package metadata is a producer label. |
| **Browser Target (`T2_PORTABLE_BYTECODE`)** | `wasm32` playground (host/browser JIT explicitly outside Lean TCB) |
| **Packaged Libraries** | `libnoble_crypto.npkg` (14 symbols), `libnoble_crypto_fat.npkg` (multi-ISA slices) and `libnoble_parse.npkg` (UTF-8, HTTP/1.1 and DNS). `unverified_text_bytes == 0` describes executable span coverage, not proof coverage. |
| **Release Replay & Flake Gate** | Lean 4.35 exports, permitted axioms `propext`, `Classical.choice` and `Quot.sound`; `nanoda_bin` (strict `8 MiB` stack), `con-ron --verified --jobs=1` and `leanchecker-paranoid --fresh`. Pure-sandbox `nix flake check --offline` passes **8/8** checks (`verifier-provenance`, `noble-base-oleans`, `rust-tcb-lap-and-gates`, `tcb-hygiene-and-zero-posix`, `lean-triple-kernel-master`, `lean-triple-kernel-universal`, `lean-triple-kernel-pqc-cnsa2`, `lean-triple-kernel-native-ext-aarch64`). |
| **Userland Option B / `.npkg` TCB** | **`35,125`** production lines of Zero-POSIX `#![no_std]` core (`noble-pcc-elf-core` `5,029` + `noble-ssa-ast` `4,082` + `noble-verify-core` `26,014`) + `noble-witness-check` **`8,612`** + `noble-pcc` **`16,463`** (hygiene ratchet ceiling `16,463`) = **`60,200`** live Rust prod LOC (`-37.45%` vs pre-cutover). With minimal `NobleBaseDefs.lean` (`639` LOC): **`60,839`** LOC (`108,507` with 7-mod Lean base / `133,856` with 13-mod transitive Lean closure). Optional PVH/OS extension (`noble-pcc-core`, `11,222` prod LOC) is accounted separately via `noble-ci-gates tcb-footprint-report`. |
| **Verus & Static Hygiene** | `./scripts/verify-verus.sh`: **532/532** verified, `0` errors (`91/91` named obligations & reviewed-property pins). `./scripts/check-tcb-hygiene.sh`: **12/12** PASS. `./scripts/check-zero-posix.sh`: **7/7** PASS. |
| **Mantle Store Compatibility** | `crates/noble-store-core` (`mantle_compat` + `mantle_adapter`) & `tools/noble-iroh-store` (`mantle-info`, `mantle-put-chunked`, `mantle-get-chunked`, `mantle-admit`) supporting both `Snix` and `Casita` capability profiles + newline-aligned chunked Option B `leanexport` dedup. Uses self-contained on-disk framing (plain directories, `NOBLE-MANTLE-CN1`, `noble-mantle-output-pathinfo/v1`), not `casita.sqlite` or Nix NAR postcard. |
| **Unified CLI & Auth Modes** | Unified `noble` CLI (`version`, `schemas`, `inspect-npkg`, `verify-manifest`, `build`, `verify`, `pack`, `store`, `tcb-footprint`). Keyless BLAKE3 `--pinned-spec-manifest` (`noble-pinned-spec-manifest/v2` exact-code + offset pins; v1 spec-only pins rejected) or SP 800-208 LMS/HSS. The `no_std` core authenticates whole text or verifies LMS/HSS, not individual dynamic exports. Alpha bundles ship CI development keys, not production trust roots. |

## 1. Supported Targets & Runtime Surfaces

- **`x86_64-linux` native `.npkg` & Multi-ISA Fat Containers:**
  - Zero-copy `mmap(PROT_READ|PROT_EXEC)` via `noble_npkg.h` (zero `DT_NEEDED`, zero `PT_INTERP`, zero relocations, zero `dlopen` / `-ldl`), fat multi-ISA selection (`noble pack fat-pack`/`inspect-isa`/`sql` + `noble_npkg_detect_host_isa_caps()`), native Rust embedding (`crates/noble-embed/`, `0` Octet findings), or zero-kernel-patch `binfmt_misc` execution via [`tools/noble-execd/`](../tools/noble-execd/README.md) (`62.9 µs` warm RPC).
  - **Unified User-Facing `noble` CLI (`crates/noble-tools/src/bin/noble.rs`):** `noble version`, `noble schemas` (fail-closed golden fixture validation for all 6 frozen wire/container schemas), `noble inspect-npkg` (read-only structural inspection with explicit non-admission notice), `noble verify-manifest` (`noble-pinned-spec-manifest/v2` strict validation), and direct `Command::new` sibling dispatchers (`build`, `verify`, `pack`, `store`, `tcb-footprint`).
  - **Standalone Verified AI Agent MCP Firewall ([`tools/noble-agent-firewall/`](../tools/noble-agent-firewall/)):** `#![forbid(unsafe_code)]`, `0 #[allow]`, `0` Octet errors, `16/16` adversarial E2E PASS enforcing `.npkg` SP 800-208 LMS / keyless policy bundles.
  - **Local Sandboxed Proving (`--require-replayed`):** Requires Linux `bwrap` + `prlimit` + cBPF `seccomp` (`Seccomp: 2`) and the BLAKE3-pinned Lean 4.35 toolchain (`$NOBLE_TOOLCHAIN_DIR` or `nix develop`).
- **Mantle-Compatible Content-Addressed Store (`Snix` + `Casita`):**
  - `crates/noble-store-core` (`#![no_std]` + `alloc` core + `std` `MantleFsStore`) and `noble store mantle-{info,put-chunked,get-chunked,admit}` interoperate with Mantle's `mantle-store-state-v2` identity, explicit `snix`/`casita` capability profiles, `casita-trusted-public-keys`, 1,024-root atomic batch limits, and newline-aligned chunked Option B `leanexport` deduplication. See [Vault #45](vault/45-mantle-store-compatibility-and-castore-optimization.adoc).
- **Browser `wasm32` Playground (`T2_PORTABLE_BYTECODE`):** Direct `.nssa -> .wasm` execution ([`tools/noble-wasm-unikernel/`](../tools/noble-wasm-unikernel/)). Host/browser JS & WASM JITs sit explicitly outside the Lean TCB.

## 2. What the Checks Establish

The proof results below concern specific **Lean 4.35** theorems, not every package accepted by an offline loader. The live replay path checks exports with `nanoda_bin` (strict `8 MiB` stack), `con-ron --verified --jobs=1` and `leanchecker-paranoid --fresh --from-export`. Check the actual target proposition as well as the replay status: byte identity alone does not prove execution refines a spec. See the [audit and release criteria](vault/37-proof-claims-and-release-evidence.adoc).

- **Zero-POSIX Freestanding Core (`./scripts/check-zero-posix.sh` — `7/7` PASS):** Pure Rust `#![no_std]` cores (`noble-pcc-elf-core`, `noble-pcc-core`, `noble-ssa-ast`, `noble-verify-core`, `noble-store-core` — `0` `libc`/`nix`/`rustix`) compile offline on bare-metal `x86_64-unknown-none`, `aarch64-unknown-none`, and `riscv64gc-unknown-none-elf`; strict freestanding C99 [`noble_npkg_core.h`](../tools/noble-pack/include/noble_npkg_core.h) + [`noble_npkg_port_baremetal.h`](../tools/noble-pack/include/noble_npkg_port_baremetal.h) (`<stddef.h>`/`<stdint.h>`/`<stdbool.h>` only) compile under `clang -ffreestanding -nostdlib -Werror` on `x86_64-unknown-none`, `aarch64-unknown-none`, and `wasm32-unknown-unknown`.
- **Bidirectional Adapted LAP (x86-64 + AArch64, `0` raw sites):** All lowered x86-64 and AArch64 machine code passes through typed bidirectional encoder/decoder pairs verified against live Lean 4.35 `X86_64EncodingDiff` & `Aarch64EncodingDiff` in `nix flake check --offline` (`rust-tcb-lap-and-gates`).
- **TCB Accounting:** `cargo run --offline -p noble-ci-gates -- tcb-footprint-report` (or `noble tcb-footprint`) reports the minimal base (`60,839` LOC), the 7-module Lean base (`108,507` LOC), the full transitive Lean closure (`133,856` LOC), and the optional `pvh-audit` extension (`noble-pcc-core`, `11,222` prod LOC) separately.
- **Reflective `ExecCert` Engine:** `NobleReflectiveExecCertSem.lean` + `NobleReflectiveCertDemo.lean` (`214` LOC vs `4,817` LOC = **`22.51×` proof-size collapse**; **`0.886s`** live hardened triple-kernel Option B replay, `1.29s` `ExecCert` demo).
- **Crypto:** The AArch64 BLAKE3 target requires both operations and instruction-derived trace independence for the 448-byte routine only. Universal CNSA 2.0 + AEAD+CT channel proofs (`lean-triple-kernel-pqc-cnsa2`) pass triple-kernel replay in `nix flake check --offline`. Separately, [seal and open](../verification/gpu-lower/proofs/NobleProtocolVectors.lean) and [ML-KEM/ML-DSA pipelines](../verification/gpu-lower/proofs/NobleProtocolComplete.lean) test linked x86 executions for concrete examples, not every possible external protocol harness.
- **Parsers:** `NobleParseFastByteProof.lean` includes `utf8_fast_exec_refines_spec` for AVX2 UTF-8. The 89-byte HTTP and 85-byte DNS gates consume five decoded fields. `NobleFullParserExecution.lean` and `NobleFullParserUniversal.lean` record concrete and universal parser proof layers separately; check the exact theorem bound to any packaged symbol.

## 3. Proof Replay and Authentication

- **Check the evidence.** The packer transports independently supplied receipts and exports, or packages authenticated bytes without receipts. `authenticated_unreplayed` and `statement_checked_unadmitted` both have `verified: false` and `admitted: false`. `noble inspect-npkg` is strictly structural (`inspected_unauthenticated`) and never admits code. Even `--require-replayed` checks the selected theorem; byte self-equality is not an implementation-correctness claim.
- **Post-Quantum SP 800-208 `LMS/HSS-SHAKE256` signatures authenticate `spec_id` rotation and release envelopes only (zero classical Ed25519/RSA/ECDSA in default paths).** Operators run the offline `H10×H10` root ceremony (`tools/noble-human-signer/` + [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md)); `tools/noble-ship/` rejects classical signatures fail-closed (`E_SHIP_CLASSICAL_SIG_FORBIDDEN`).
- **Keyless, Zero-Ceremony BLAKE3 Verification:** Consumers who pin each exported symbol's exact code (`noble-pinned-spec-manifest/v2`: `spec_id` + `artifact_blake3` + `exec_offset`) need zero signing keys (`"auth_mode": "pinned_spec_id_zero_key"`). Obtain pins from a trusted out-of-band channel, never the same untrusted download as the package. Spec-only v1 pins are rejected (`E_NPKG_PINNED_SPEC_V1_REJECTED`): a `spec_id` is public and does not authenticate code.
  ```sh
  noble verify-manifest --manifest pins/spec-pins.json
  noble verify verify-npkg --npkg lib/libnoble_crypto.npkg --pinned-spec-manifest pins/spec-pins.json
  ```

## 4. Explicit Remaining `v1.0` Limits & Residual TCB Assumptions

1. **Alpha Tarball Dev Keys vs. Production Ceremony:** The pre-built consumer tarball ships CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`) for quick testing. Production release distribution requires running an offline `H10×H10` root ceremony with `noble-human-signer ceremony-init`/`ceremony-delegate`/`ceremony-verify` (documented in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md)) or using keyless `--pinned-spec-manifest`.
2. **Native Coverage:** AArch64 BLAKE3 coverage does not extend to AEAD, ML-KEM or ML-DSA. `noble-execd` on ARM64 and macOS Mach-O lowering remain on the roadmap.
3. **Exact Constant-Time & Protocol Composition Scope:**
   - `NobleWholeProtocolCryptoByteProof.checkCtCfg_sound` in `NobleCtComposition.lean` proves equal step counts and complete logged traces for two terminating executions under public entry agreement, private spills, unique callees, ABI and child-trace contracts. Open permits the same disclosed verdict bit on both sides. The CFG checks alone do not prove child contracts, progress, or physical hardware timing.
   - FIPS 203/204 ACVP codec results and NTT/poly tests do not by themselves establish end-to-end key generation, encapsulation, or signing in external hosts.
4. **Proof Depth:** `certify_option_b_from_ssa` requires translation and a witness for the same entry precondition at the signed stack bound. `spec_verified` additionally requires equality of the program's return value and final memory with a pinned spec. Generic replay, silicon tests, and QEMU/CHV runs cannot establish this claim.
5. **Mantle Store Self-Contained On-Disk Framing:** `MantleFsStore` matches Mantle's `store-identity.json` (`v1`/`v2`), explicit `snix`/`casita` capability profiles, root naming (`mantle/outputs/<40-hex>`, `mantle/castore/<64-hex>`), `casita-trusted-public-keys`, 1,024-root batch limit, and error taxonomy, while storing blobs in symlink-hardened plain directories with `NOBLE-MANTLE-CN1` / `noble-mantle-output-pathinfo/v1` framing (rather than `casita/casita.sqlite`, `snix_castore::Node` postcard, or Nix NAR `snix_store::PathInfo`).
6. **Residual Assumptions Outside the Lean TCB:**
   - **Hardware & microarchitecture:** Physical CPU silicon, microarchitectural cache/power/speculative timing (x86-64 bounds are modeled instructions/steps and static stack bytes only — never fake cycle-WCET), and host OS/kernel (`Linux`, `bwrap`, `seccomp`, `mmap`).
   - **External BLAKE3-pinned verifier binaries:** `lean 4.35.0` (+ `libleanshared.so`, `libInit_shared.so`), `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`, plus browser JS/WASM JITs for `T2_PORTABLE_BYTECODE`.
   - **Optional PVH Unikernels:** Shipping PVH images carry explicit `HW_PVH_LOADER_INTEGRITY`, `HW_X86_MMU_WX_ENFORCEMENT`, `HW_SINGLE_CORE_IF0_POLL_MODE`, and `HW_NVME_PCI_DMA_BOUNDARY` assumptions alongside unverified boot/FFI shell bytes. See [`docs/vault/02-audit-postmortems-and-tcb-invariants.adoc`](vault/02-audit-postmortems-and-tcb-invariants.adoc) and [`docs/vault/05-nssa2b-direction-and-open-boundaries.adoc`](vault/05-nssa2b-direction-and-open-boundaries.adoc).

## 5. Try to Break It (3 Adversarial Tests)

1. **Flip 1 bit in `libnoble_crypto.npkg`:** Copy `lib/libnoble_crypto.npkg`, invert one bit inside `.text` or the payload, and verify fail-closed rejection (`E_NPKG_SECTION_HASH_MISMATCH` / `E_NPKG_HEADER_HASH_MISMATCH`) before any `PROT_EXEC` mapping:
   ```sh
   cp lib/libnoble_crypto.npkg tampered.npkg
   python3 -c 'b=bytearray(open("tampered.npkg","rb").read()); b[4096]^=1; open("tampered.npkg","wb").write(b)'
   bin/noble-witness-check verify-npkg --npkg tampered.npkg --pinned-spec-manifest pins/spec-pins.json
   ```
2. **Tamper 1 ciphertext byte in [`examples/ff-consumer-demo/demo.c`](../examples/ff-consumer-demo/demo.c):** Mutate one byte of the RFC 8439 §2.8.2 ciphertext or tag passed to `noble_aead_chacha20_poly1305_open`. The verified kernel returns non-zero and zero-wipes the entire output plaintext buffer.
3. **Run Schema Freeze v1, C1 Preflight Boundary & Ceremony Rollback Controls:**
   ```sh
   cargo test --offline -p noble-verify-core --test schema_freeze_v1
   cargo test --offline -p noble-pcc --test anneal_preflight_boundary
   cargo test --offline --manifest-path tools/noble-human-signer/Cargo.toml
   ```
   Tampered wire/container layouts, v1 spec-only pins, `u64::MAX` sentinel bounds, forbidden Lean syntax (`E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX`), forged Option B exports, and rolled-back ceremony leaf states (`E_CEREMONY_LEAF_REUSE`) all fail closed.

---
**Next:** Follow the 60-second Consumer or 5-minute Verifier path in [`docs/QUICKSTART.md`](QUICKSTART.md), run the offline root ceremony in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md), or inspect [Vault #44 (VCGen + AArch64 LAP + CNSA 2.0)](vault/44-vcgen-pipeline-aarch64-lap-universal-cnsa2-and-zerotrust-demo.adoc) and [Vault #45 (Mantle Store Compatibility)](vault/45-mantle-store-compatibility-and-castore-optimization.adoc).
