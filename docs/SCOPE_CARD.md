# Noble `v0.1-alpha` Honest Scope Card

> **Alpha Usage Boundary:** **Benchmark, break, and embed in dev — do not guard production funds yet.**
> Noble uses BLAKE3 and post-quantum signatures. **Authenticating a package, replaying a theorem and proving the behavior of a shipped symbol are separate checks.**

| Dimension | Scope |
|---|---|
| **Default Hash Everywhere** | **BLAKE3-256** (4-layer identity, `.npkg` container integrity, `BLAKE3SUMS`, verifier tool pinning, self-hosted `noble_blake3_compress` & full streaming BLAKE3 tree + XOF) |
| **Default Signatures & PQC** | **NIST SP 800-208 `LMS/HSS-SHAKE256`** (`H5`/`H10`, air-gapped `H10×H10` ceremony in `tools/noble-human-signer/` + [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md); zero classical defaults; keyless BLAKE3 `--pinned-spec-manifest`) + **FIPS 203 ML-KEM-1024** & **FIPS 204 ML-DSA-87** (incl. ACVP codecs) |
| **Native targets** | `x86_64-linux` (`AVX2`, `BMI1`, `AVX-512VL`) and `aarch64-neon` for `noble_blake3_compress`. `T1_NATIVE_BYTES` in package metadata is a producer label. |
| **Browser Target (`T2_PORTABLE_BYTECODE`)** | `wasm32` playground (host/browser JIT explicitly outside Lean TCB) |
| **Packaged libraries** | `libnoble_crypto.npkg` (14 symbols), `libnoble_crypto_fat.npkg` (four slices) and `libnoble_parse.npkg` (UTF-8, HTTP/1.1 and DNS). `unverified_text_bytes == 0` describes executable span coverage, not proof coverage. |
| **Release replay policy** | Lean 4.35 exports, permitted axioms `propext`, `Classical.choice` and `Quot.sound`; `nanoda_bin` (8 MiB), `con-ron` and `leanchecker-paranoid`. |
| **Userland Option B / `.npkg` TCB** | `8,998` production lines of `#![no_std]` core + `noble-witness-check` `7,311` + `noble-pcc` `16,719` = **`33,028`** Rust lines. With the minimal `NobleBaseDefs.lean` base: **`33,667`** lines. StoreWorld imports and optional PVH/OS code are accounted separately. |
| **Auth Modes** | Keyless BLAKE3 `--pinned-spec-manifest` v2 exact-code and offset pins or SP 800-208 LMS. The `no_std` core authenticates whole text or verifies LMS/HSS, not individual dynamic exports. The alpha bundle ships CI development keys, not production trust roots. |

## 1. Supported Targets & Runtime Surfaces

- **`x86_64-linux` native `.npkg`:**
  - Zero-copy `mmap(PROT_READ|PROT_EXEC)` via `noble_npkg.h` (zero `DT_NEEDED`, zero `PT_INTERP`, zero relocations, zero `dlopen` / `-ldl`), fat multi-ISA selection (`noble-pack fat-pack`/`inspect-isa`/`sql` + `noble_npkg_detect_host_isa_caps()`), native Rust embedding (`crates/noble-embed/`, `0` Octet findings), or zero-kernel-patch `binfmt_misc` execution via [`tools/noble-execd/`](../tools/noble-execd/README.md) (`62.9 µs` warm RPC).
  - **Standalone Verified AI Agent MCP Firewall ([`tools/noble-agent-firewall/`](../tools/noble-agent-firewall/)):** `#![forbid(unsafe_code)]`, `0 #[allow]`, `0` Octet errors, `16/16` adversarial E2E PASS enforcing `.npkg` SP 800-208 LMS / keyless policy bundles.
  - **Local Sandboxed Proving (`--require-replayed`):** Requires Linux `bwrap` + `prlimit` + cBPF `seccomp` (`Seccomp: 2`) and the BLAKE3-pinned Lean 4.35 toolchain (`$NOBLE_TOOLCHAIN_DIR` or `nix develop`).
- **Browser `wasm32` Playground (`T2_PORTABLE_BYTECODE`):** Direct `.nssa -> .wasm` execution ([`tools/noble-wasm-unikernel/`](../tools/noble-wasm-unikernel/)). Host/browser JS & WASM JITs sit explicitly outside the Lean TCB.

## 2. What the checks establish

The proof results below concern specific **Lean 4.35** theorems, not every package accepted by an offline loader. The live replay path checks exports with `nanoda_bin` (strict `8 MiB` stack), `con-ron --verified` and `leanchecker-paranoid --fresh --from-export`. Check the actual target proposition as well as the replay status: byte identity alone does not prove execution refines a spec. See the [audit and release criteria](vault/37-proof-claims-and-release-evidence.adoc).

- **Zero-POSIX Freestanding Core (`./scripts/check-zero-posix.sh`):** Pure Rust `#![no_std]` crates (`noble-pcc-elf-core`, `noble-pcc-core`, `noble-ssa-ast`, `noble-verify-core` — `0` `libc`/`nix`/`rustix`) compile offline on `x86_64-unknown-none` and `aarch64-unknown-none`; strict freestanding C99 [`noble_npkg_core.h`](../tools/noble-pack/include/noble_npkg_core.h) + [`noble_npkg_port_baremetal.h`](../tools/noble-pack/include/noble_npkg_port_baremetal.h) (`<stddef.h>`/`<stdint.h>`/`<stdbool.h>` only) compile under `clang -ffreestanding -nostdlib -Werror` on `x86_64-unknown-none`, `aarch64-unknown-none`, and `wasm32-unknown-unknown`; `noble-agent-firewall` core compiles with `--no-default-features` behind explicit Hexagonal ports.
- **TCB accounting:** `bun scripts/tcb-footprint-report.mjs --markdown` reports the minimal base, the StoreWorld closure and optional `pvh-audit` extension separately. Historical obligation counts are measurements of particular runs, not lower bounds guaranteed by every gate.
- **Reflective `ExecCert` Engine:** `NobleReflectiveExecCertSem.lean` + `NobleReflectiveCertDemo.lean` (`214` LOC vs `4,817` LOC = **`22.51×` proof-size collapse**; **`0.886s`** live hardened triple-kernel Option B replay, `1.29s` `ExecCert` demo).
- **Crypto:** The AArch64 BLAKE3 target requires both operations and instruction-derived trace independence for the 448-byte routine only. The streaming AEAD equations assume block and step oracles. Separately, [seal and open](../verification/gpu-lower/proofs/NobleProtocolVectors.lean) run to return for a nonempty RFC-model example, and the [ML-KEM core and ML-DSA verification pipelines](../verification/gpu-lower/proofs/NobleProtocolComplete.lean) run to return for zero-polynomial examples. These are linked x86 executions for specific inputs, not universal protocol proofs.
- **Parsers:** `NobleParseFastByteProof.lean` includes `utf8_fast_exec_refines_spec` for AVX2 UTF-8. The 89-byte HTTP and 85-byte DNS gates consume five decoded fields. `NobleFullParserExecution.lean` checks the actual full parsers on concrete accepting and rejecting inputs, including all four result words. `scripts/check-full-parser-refinement.mjs` checks the bytes against fresh compiler output and runs a larger corpus. Neither those examples nor the gate theorems prove full-parser correctness on every input.

## 3. Proof replay and authentication

- **Check the evidence.** The packer transports independently supplied receipts and exports, or packages authenticated bytes without receipts. `authenticated_unreplayed` and `statement_checked_unadmitted` both have `verified: false` and `admitted: false`. Even `--require-replayed` checks the selected theorem; byte self-equality is not an implementation-correctness claim.
- **Post-Quantum SP 800-208 `LMS/HSS-SHAKE256` signatures authenticate `spec_id` rotation and release envelopes only (zero classical Ed25519/RSA/ECDSA in default paths).** Operators run the offline `H10×H10` root ceremony (`tools/noble-human-signer/` + [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md)); `tools/noble-ship/` rejects classical signatures fail-closed (`E_SHIP_CLASSICAL_SIG_FORBIDDEN`).
- **Keyless, Zero-Ceremony BLAKE3 Verification:** Consumers who pin each exported symbol's exact code (`noble-pinned-spec-manifest/v2`: `spec_id` + `artifact_blake3` + `exec_offset`) need zero signing keys (`"auth_mode": "pinned_spec_id_zero_key"`). The pins are what authenticate the bytes, so get them from a channel you trust rather than the same download as the package. Spec-only v1 pins are rejected (`E_NPKG_PINNED_SPEC_V1_REJECTED`): a `spec_id` is public and does not authenticate code.
  ```sh
  noble-witness-check verify-npkg --npkg lib/libnoble_crypto.npkg --pinned-spec-manifest pins/spec-pins.json
  ```

## 4. Explicit Remaining `v1.0` Limits & Residual TCB Assumptions

1. **Alpha Tarball Dev Keys vs. Production Ceremony:** The pre-built `v0.1-alpha` consumer tarball ships CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`) for quick testing. Production release distribution requires running an offline `H10×H10` root ceremony with `noble-human-signer ceremony-init`/`ceremony-delegate`/`ceremony-verify` (documented in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md)) or using keyless `--pinned-spec-manifest`.
2. **Native coverage:** AArch64 BLAKE3 coverage does not extend to AEAD, ML-KEM or ML-DSA. `noble-execd` on ARM64 and macOS Mach-O lowering remain on the roadmap.
3. **Exact Constant-Time & Protocol Composition Scope:**
   - `NobleWholeProtocolCryptoByteProof.checkCtCfg_sound` in `NobleCtComposition.lean` proves equal step counts and complete logged traces for two terminating executions under public entry agreement, private spills, unique callees, ABI and child-trace contracts. Open permits the same disclosed verdict bit on both sides. The CFG checks alone do not prove the child contracts, progress or physical timing.
   - FIPS 203/204 ACVP codec results and NTT/poly tests do not establish end-to-end key generation, encapsulation or signing.
4. **Proof depth:** `certify_option_b_from_ssa` requires translation and a witness for the same entry precondition at the signed stack bound. `spec_verified` additionally requires equality of the program's return value and final memory with a pinned spec. Generic replay, silicon tests and QEMU/CHV runs cannot establish this claim.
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
