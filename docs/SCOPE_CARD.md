# Noble `v0.1-alpha` Honest Scope Card

> **Alpha Usage Boundary:** **Benchmark, break, and embed in dev — do not guard production funds yet.**
> Noble is **BLAKE3 + Post-Quantum by Default** (zero classical Ed25519/RSA/ECDSA in default paths), targets `x86_64-linux` native `.npkg` kernels plus a browser `wasm32` playground (`T2`), and bounds every claim below strictly to what its three independent proof kernels actually verify.

| Dimension | Verified Reality |
|---|---|
| **Default Hash Everywhere** | **BLAKE3-256** (4-layer identity, `.npkg` container integrity, `BLAKE3SUMS`, verifier tool pinning, self-hosted `noble_blake3_compress` & full streaming BLAKE3 tree + XOF) |
| **Default Signatures & PQC** | **NIST SP 800-208 `LMS/HSS-SHAKE256`** (`H5`/`H10`, air-gapped `H10×H10` ceremony in `tools/noble-human-signer/` + [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md); zero classical defaults; keyless BLAKE3 `--pinned-spec-manifest`) + **FIPS 203 ML-KEM-1024** & **FIPS 204 ML-DSA-87** (incl. ACVP codecs) |
| **Native Target (`T1_NATIVE_BYTES`)** | `x86_64-linux` (`AVX2`, `BMI1`, `AVX-512VL`) across all 14 crypto + 3 parser kernels, plus **`aarch64-neon` `T1_NATIVE_BYTES`** for `noble_blake3_compress` (`448 B`, `0 B` stack, `Aarch64Blake3ByteProof.lean`, shipped in `libnoble_crypto_fat.npkg`; full `aarch64` AEAD/PQC & macOS on roadmap) |
| **Browser Target (`T2_PORTABLE_BYTECODE`)** | `wasm32` playground (host/browser JIT explicitly outside Lean TCB) |
| **Verified `.npkg` Libraries** | **`libnoble_crypto.npkg`** (14 symbols, `12,967 B` `.text`, `0 B` unverified RX, `264 B` max stack), **`libnoble_crypto_fat.npkg`** (4-ISA `x86_64` + `aarch64-neon` `T1_NATIVE_BYTES` + `wasm32`), + **`libnoble_parse.npkg`** (`506 B` AVX2 UTF-8 at `28.88 ns` / `141.8 GB/s` = `32.49×` faster than Clang + reflective byte-proved HTTP/1.1 `89 B` & DNS `85 B` CT gates) |
| **Proof Kernels & Axioms** | Pure Lean 4.35 (`["propext", "Classical.choice", "Quot.sound"]` only; `0 sorry`, `0 bv_decide`) + `nanoda_bin` (8 MiB) + `con-ron` + `leanchecker-paranoid`; reflective `ExecCert` (`22.51×` proof-size collapse, **`0.886s`** live Option B replay) |
| **Userland Option B / `.npkg` TCB** | **`8,841`** prod LOC `#![no_std]` zero-POSIX core (`noble-pcc-elf-core` `2,703` + `noble-ssa-ast` `3,098` + `noble-verify-core` `3,040`, compiled on `x86_64/aarch64-unknown-none`) + `noble-witness-check` `6,803` + `noble-pcc` `16,733 <= 16,733` = **`32,377`** LIVE Rust prod LOC (`cargo-octet check`: `Status: clean`, `0` warnings across all 6 TCB crates) + **`639`** LOC `NobleBaseDefs.lean` = **`33,016` LOC (`-76.87%`)**; optional PVH/OS `noble-pcc-core` (`11,207` prod LOC, all 8/8 default Vermilion modules `2,118/2,118` 100.0% Zero-Z3, Verus `455/455`) disclosed separately |
| **Auth Modes** | Keyless BLAKE3 `--pinned-spec-manifest` (`0` keys) or SP 800-208 HSS/LMS (`v0.1-alpha` tarball ships CI dev keys; operators use `ceremony-init`/`delegate`/`verify` for production `H10×H10` roots) |

## 1. Supported Targets & Runtime Surfaces

- **`x86_64-linux` Native `.npkg` (`T1_NATIVE_BYTES`):**
  - Zero-copy `mmap(PROT_READ|PROT_EXEC)` via `noble_npkg.h` (zero `DT_NEEDED`, zero `PT_INTERP`, zero relocations, zero `dlopen` / `-ldl`), fat multi-ISA selection (`noble-pack fat-pack`/`inspect-isa`/`sql` + `noble_npkg_detect_host_isa_caps()`), native Rust embedding (`crates/noble-embed/`, `0` Octet findings), or zero-kernel-patch `binfmt_misc` execution via [`tools/noble-execd/`](../tools/noble-execd/README.md) (`62.9 µs` warm RPC).
  - **Standalone Verified AI Agent MCP Firewall ([`tools/noble-agent-firewall/`](../tools/noble-agent-firewall/)):** `#![forbid(unsafe_code)]`, `0 #[allow]`, `0` Octet errors, `16/16` adversarial E2E PASS enforcing `.npkg` SP 800-208 LMS / keyless policy bundles.
  - **Local Sandboxed Proving (`--require-replayed`):** Requires Linux `bwrap` + `prlimit` + cBPF `seccomp` (`Seccomp: 2`) and the BLAKE3-pinned Lean 4.35 toolchain (`$NOBLE_TOOLCHAIN_DIR` or `nix develop`).
- **Browser `wasm32` Playground (`T2_PORTABLE_BYTECODE`):** Direct `.nssa -> .wasm` execution ([`tools/noble-wasm-unikernel/`](../tools/noble-wasm-unikernel/)). Host/browser JS & WASM JITs sit explicitly outside the Lean TCB.

## 2. What Is Mathematically Verified (Zero-Trust Triple-Kernel)

Every admitted native symbol is proved in **pure Lean 4.35** (`0 sorryAx`, `0` native `bv_decide` / `native_decide` axioms) and independently re-checked across **three kernels** (`nanoda_bin` under strict `8 MiB` stack with `unpermitted_axiom_hard_error: true`, `con-ron --verified`, and `leanchecker-paranoid --fresh --from-export`):

- **Zero-POSIX Freestanding Core (`./scripts/check-zero-posix.sh`):** Pure Rust `#![no_std]` crates (`noble-pcc-elf-core`, `noble-pcc-core`, `noble-ssa-ast`, `noble-verify-core` — `0` `libc`/`nix`/`rustix`) compile offline on `x86_64-unknown-none` and `aarch64-unknown-none`; strict freestanding C99 [`noble_npkg_core.h`](../tools/noble-pack/include/noble_npkg_core.h) + [`noble_npkg_port_baremetal.h`](../tools/noble-pack/include/noble_npkg_port_baremetal.h) (`<stddef.h>`/`<stdint.h>`/`<stdbool.h>` only) compile under `clang -ffreestanding -nostdlib -Werror` on `x86_64-unknown-none`, `aarch64-unknown-none`, and `wasm32-unknown-unknown`; `noble-agent-firewall` core compiles with `--no-default-features` behind explicit Hexagonal ports.
- **Minimal, Zero-Warning Live Userland TCB (`bun scripts/tcb-footprint-report.mjs`):** **`32,377` prod LOC** across `noble-pcc-elf-core` (`2,703` LOC, `#![no_std]`, `0` external deps, **100.0% Zero-Z3 Vermilion `650/650`** + Verus verified) + `noble-ssa-ast` (`3,098` LOC, `#![no_std]` `blake3` pure) + `noble-verify-core` (`3,040` LOC, `#![no_std]` FIPS 202/LMS-HSS + `.npkg` binary verifier) + `noble-witness-check` (`6,803` LOC, zero `noble-ssa` / zero PVH dep) + `noble-pcc` (`16,733` LOC `<= 16,733`, `#![forbid(unsafe_code)]`, `0 #[allow]`, `cargo-octet check` `0` Findings / `0` Warnings / `0` Errors across all 6 TCB crates) + `639` LOC definition-only `NobleBaseDefs.lean` = **`33,016` LOC (`-76.87%`)**. Optional PVH/OS `noble-pcc-core` (`11,207` prod LOC; all 5 non-PVH OS modules **100.0% Zero-Z3 Vermilion `1,468/1,468`**, 8/8 default core modules **`2,118/2,118`**, full pinned Verus **`455/455`**, `0` errors) is gated behind feature `pvh-audit`.
- **Reflective `ExecCert` Engine:** `NobleReflectiveExecCertSem.lean` + `NobleReflectiveCertDemo.lean` (`214` LOC vs `4,817` LOC = **`22.51×` proof-size collapse**; **`0.886s`** live hardened triple-kernel Option B replay, `1.29s` `ExecCert` demo).
- **14-Symbol `libnoble_crypto.npkg`, Multi-ISA `libnoble_crypto_fat.npkg` (`x86_64` + `aarch64` `T1_NATIVE_BYTES`), & FIPS 203/204 ACVP Codecs:** `12,967 B` `.text`, `0 B` unverified RX, `264 B` max stack. Includes self-hosted `noble_blake3_compress` (`427 B` x86-64 at `54.89 ns/call`, `1.47×` faster than Clang; `448 B` ARMv8-A `aarch64-neon` `T1_NATIVE_BYTES` in `Aarch64Blake3ByteProof.lean` + `qemu-aarch64` KATs), arbitrary-length `∀ len < 2^62` streaming (`NobleStreamingLoopSem.lean`), hash-linked RFC 8439 AEAD + ML-KEM-1024 + ML-DSA-87 pipelines (`NobleWholeProtocolCryptoByteProof.lean`), plus FIPS 203/204 ACVP byte codecs and full streaming BLAKE3 Merkle-tree + XOF (`NobleFipsAcvpCodecSem.lean`; **`8,299`** AMD Zen 5 `PROT_NONE` calls, `0` mismatches).
- **Hostile-Input Parsers (`libnoble_parse.npkg`):** `NobleParseFastByteProof.lean` verifies `506 B` AVX2 `noble_utf8_validate_fast` (**`28.88 ns` / `141.8 GB/s` = `32.49×` faster than `clang 21.1.8 -O3 -march=native`**), and `291`-LOC `NobleReflectiveParseByteProof.lean` proves exact x86-64 machine-byte refinement + CT for RFC 9112 HTTP/1.1 anti-smuggling (`89 B`) and RFC 1035 DNS pointer-loop (`85 B`) gates (`2.012s` live Option B replay, `6,000` Zen 5 `PROT_NONE` calls), backed by 3 frozen Dual-Spec Dossiers (`8/8 = 100%` mutation kill rate each).

## 3. Zero-Trust Math vs. Spec Authority (BLAKE3 + Post-Quantum by Default)

- **Implementation correctness (`impl_bytes ⊑ spec_id`) is 100% zero-trust math.** Consumers never trust human authors, untrusted compilers (`noble-lower`), AI agents, or CI builders — `noble-pcc` owns theorem statement generation and verifies exact loader-view bytes directly.
- **Post-Quantum SP 800-208 `LMS/HSS-SHAKE256` signatures authenticate `spec_id` rotation and release envelopes only (zero classical Ed25519/RSA/ECDSA in default paths).** Operators run the offline `H10×H10` root ceremony (`tools/noble-human-signer/` + [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md)); `tools/noble-ship/` rejects classical signatures fail-closed (`E_SHIP_CLASSICAL_SIG_FORBIDDEN`).
- **Keyless, Zero-Ceremony BLAKE3 Verification:** Consumers who pin each exported symbol's exact code (`noble-pinned-spec-manifest/v2`: `spec_id` + `artifact_blake3` + `exec_offset`) need zero signing keys (`"auth_mode": "pinned_spec_id_zero_key"`). The pins are what authenticate the bytes, so get them from a channel you trust rather than the same download as the package. Spec-only v1 pins are rejected (`E_NPKG_PINNED_SPEC_V1_REJECTED`): a `spec_id` is public and does not authenticate code.
  ```sh
  noble-witness-check verify-npkg --npkg lib/libnoble_crypto.npkg --pinned-spec-manifest pins/spec-pins.json
  ```

## 4. Explicit Remaining `v1.0` Limits & Residual TCB Assumptions

1. **Alpha Tarball Dev Keys vs. Production Ceremony:** The pre-built `v0.1-alpha` consumer tarball ships CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`) for quick testing. Production release distribution requires running an offline `H10×H10` root ceremony with `noble-human-signer ceremony-init`/`ceremony-delegate`/`ceremony-verify` (documented in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md)) or using keyless `--pinned-spec-manifest`.
2. **Remaining `aarch64` & macOS Native Coverage:** `libnoble_crypto_fat.npkg` ships its first multi-ISA `x86_64` + **`aarch64-neon` `T1_NATIVE_BYTES`** kernel (`noble_blake3_compress`, `448 B`, `0 B` stack, triple-kernel verified in `Aarch64Blake3ByteProof.lean`), while full `aarch64` coverage for AEAD/ML-KEM/ML-DSA, `noble-execd` on ARM64, and macOS Mach-O lowering remain on the roadmap.
3. **Exact Constant-Time & Protocol Composition Scope:**
   - `noble_aead_chacha20_poly1305_seal`, `noble_mlkem1024_core_pipeline`, and `noble_mldsa87_verify_pipeline` are unconditionally constant-time in `NobleCtLeakageByteSem`; `noble_aead_chacha20_poly1305_open` constant-time holds **within each public accept/reject verdict class** (not across accept vs. reject).
   - FIPS 203/204 ACVP codecs (`mlkem1024_acvp_codec`, `mldsa87_acvp_codec`) and core NTT/poly pipelines are proved and silicon-tested; full outer keygen/encaps/sign NIST ACVP test-harness end-to-end integration remains ongoing.
4. **Proof Scope vs. Empirical Silicon Tests:** `compilation_verified` proves exact machine bytes refine parsed `.nssa`; `spec_verified` additionally binds a frozen behavioral `spec_id`. Live AMD Zen 5 `PROT_NONE` fuzzing (`26,119`+ calls) and QEMU/CHV KVM runs are classified strictly as `ObservedRun`, never formal proof authority.
5. **Residual Assumptions Outside the Lean TCB:**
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
3. **Attempt a C1 proof-export backdoor or ceremony leaf rollback:**
   ```sh
   cargo test --offline -p noble-pcc --test anneal_preflight_boundary
   cargo test --offline --manifest-path tools/noble-human-signer/Cargo.toml
   ```
   Forbidden Lean syntax is killed in `< 1 ms` (`E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX`), forged exports fail closed at C1 AST/value-binding and triple-kernel replay, and rolled-back ceremony leaf states fail closed with `E_CEREMONY_LEAF_REUSE`.

---
**Next:** Follow the 60-second Consumer or 5-minute Verifier path in [`docs/QUICKSTART.md`](QUICKSTART.md), run the offline root ceremony in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md), or inspect [Wave 24 Zero-POSIX Receipts](vault/29-wave24-zero-posix-core-freestanding-npkg-nostd-verify-firewall-ports-receipts.adoc).
