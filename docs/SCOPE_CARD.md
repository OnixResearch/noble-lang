# Noble `v0.1-alpha` Honest Scope Card

> **Alpha Usage Boundary:** **Benchmark, break, and embed in dev — do not guard production funds yet.**
> `v0.1-alpha` is **BLAKE3 + Post-Quantum by Default** (zero classical Ed25519/RSA/ECDSA in default paths), ships CI dev SP 800-208 LMS keys for testing, and targets `x86_64-linux` native `.npkg` kernels plus a browser `wasm32` playground (`T2`). Every claim below is bounded strictly to what the triple-kernel proof checkers actually verify.

| Dimension | `v0.1-alpha` Reality |
|---|---|
| **Default Hash Everywhere** | **BLAKE3-256** (4-layer identity, `.npkg` container integrity, `BLAKE3SUMS` release checksums, verifier tool pinning, plus self-hosted `noble_blake3_compress` inside default `libnoble_crypto.npkg`) |
| **Default Signatures & PQC** | **NIST SP 800-208 `LMS/HSS-SHAKE256`** (zero classical Ed25519/RSA/ECDSA defaults; keyless BLAKE3 `--pinned-spec-manifest` supported) + **FIPS 203 ML-KEM-1024** & **FIPS 204 ML-DSA-87** |
| **Native Target (`T1_NATIVE_BYTES`)** | `x86_64-linux` (`AVX2` for NTT/SHA-3, `BMI1` for Keccak, `AVX-512VL` for `noble_blake3_compress` & ChaCha20) |
| **Browser Target (`T2_PORTABLE_BYTECODE`)** | `wasm32` playground at `noble-lang.org` (host/browser JIT explicitly outside Lean TCB) |
| **Default Verified Library** | **14-symbol `libnoble_crypto.npkg`** (`12,967 B` `.text`, `0 B` unverified RX, `264 B` max static stack) |
| **Proof Kernels & Axioms** | Pure Lean 4.35 (`["propext", "Classical.choice", "Quot.sound"]` only) + `nanoda_bin` (8 MiB) + `con-ron` + `leanchecker-paranoid` |
| **Live Option B Rust + Minimal Lean TCB** | **`39,983`** Rust prod LOC (`17,622` `noble-pcc`) + **`639`** LOC `NobleBaseDefs.lean` (**`40,622`** LOC; `2.43s` live replay) |
| **Auth Modes** | Keyless BLAKE3 `--pinned-spec-manifest` (`0` keys) or post-quantum SP 800-208 LMS/HSS (`v0.1-alpha` ships CI dev keys only) |

## 1. Supported Targets (`v0.1-alpha`)

- **`x86_64-linux` Native `.npkg` (`T1_NATIVE_BYTES`):**
  - Zero-copy `mmap(PROT_READ|PROT_EXEC)` via `noble_npkg.h` (zero `dlopen`, zero `-ldl`) or zero-kernel-patch `binfmt_misc` execution via [`tools/noble-execd/`](../tools/noble-execd/README.md) (`62.9 µs` warm RPC).
  - **Local Sandboxed Proving (`--require-replayed`):** Requires Linux `bwrap` + `prlimit` + cBPF `seccomp` (`Seccomp: 2`) and the BLAKE3-pinned Lean 4.35 toolchain (`$NOBLE_TOOLCHAIN_DIR` or `nix develop`).
- **Browser `wasm32` Playground (`T2_PORTABLE_BYTECODE`):** Direct `.nssa -> .wasm` execution ([`tools/noble-wasm-unikernel/`](../tools/noble-wasm-unikernel/)). Host/browser JS & WASM JITs sit explicitly outside the Lean TCB.

## 2. What Is Mathematically Verified (Zero-Trust Triple-Kernel)

Every admitted native symbol is proved in **pure Lean 4.35** (`0 sorryAx`, `0` native `bv_decide` / `native_decide` axioms) and independently re-checked across **three kernels** (`nanoda_bin` under strict `8 MiB` stack with `unpermitted_axiom_hard_error: true`, `con-ron --verified`, and `leanchecker-paranoid --fresh --from-export`):

- **Default 14-Symbol `libnoble_crypto.npkg`:** `12,967 B` executable `.text`, `0 B` unverified RX, `264 B` max static stack, W^X clean, zero `DT_NEEDED`, zero relocations, zero `IFUNC`, zero constructors.
- **Self-Hosted `noble_blake3_compress` (`v2`, shipped in default `libnoble_crypto.npkg`):** `427 B`, `8 B` static stack (`NobleBlake3FastByteProof.lean`, `26` theorems), measured at `54.89–58.45 ns/call` on AMD Zen 5 (`1.47×` faster and `5.47×` smaller than `clang 21.1.8 -O3 -march=native`).
- **Symbolic Arbitrary-Length Streaming (`∀ len < 2^62`):** `NobleStreamingLoopSem.lean` lifts the `1,024 B` cap across ChaCha20, Poly1305, AEAD, and Keccak/SHA-3/SHAKE256, backed by 4 proved HW-47/48 non-refinement negative controls.
- **Hash-Linked Whole-Protocol Crypto & Instruction-Derived CT:** `NobleWholeProtocolCryptoByteProof.lean` certifies `noble_aead_chacha20_poly1305_seal` / `open` (RFC 8439 verify-then-decrypt with full-length tamper zero-wipe), `noble_mlkem1024_core_pipeline` (FIPS 203), and `noble_mldsa87_verify_pipeline` (FIPS 204) with `List LinkedCallee` call binding and instruction-derived `NobleCtLeakageByteSem` constant-time leakage proofs.
- **Minimal Live Option B TCB (`bun scripts/tcb-footprint-report.mjs`):** **`39,983` prod LOC** across `noble-pcc-core` (`13,532` Verus-verified `#![no_std]`, `400/400` obligations, `3` production TCB modules `100%` Zero-Z3 Vermilion `680/680`) + `noble-ssa-ast` (`3,099` LOC, `blake3`-only, zero `noble-ssa` dep) + `noble-witness-check` (`5,730` LOC) + `noble-pcc` (`17,622` LOC, `#![forbid(unsafe_code)]`, `0 #[allow]`, `0` Octet errors) + `639` LOC definition-only `NobleBaseDefs.lean` (`2.43s` live sandboxed triple-kernel replay; full transitive Lean closure is `73,532` LOC).

## 3. Zero-Trust Math vs. Spec Authority (BLAKE3 + Post-Quantum by Default)

- **Implementation correctness (`impl_bytes ⊑ spec_id`) is 100% zero-trust math.** Consumers never trust human authors, untrusted compilers (`noble-lower`), AI agents, or CI builders — `noble-pcc` owns theorem statement generation and verifies exact loader-view bytes directly.
- **Post-Quantum SP 800-208 `LMS/HSS-SHAKE256` signatures authenticate `spec_id` rotation and ship envelopes only (zero classical Ed25519/RSA/ECDSA in default paths).** They prevent a compromised AI or CI from rewriting *both* the spec and the code to `return 0` and proving `0 == 0`; `tools/noble-ship/` enforces `lms_shake_m32_h5` and rejects classical `ed25519` fail-closed (`E_SHIP_CLASSICAL_SIG_FORBIDDEN`).
- **100% Keyless, Zero-Ceremony BLAKE3 Verification:** Consumers who pin BLAKE3 `spec_id` hashes directly get zero-key verification (`"auth_mode": "pinned_spec_id_zero_key"`):
  ```sh
  noble-witness-check verify-npkg --npkg lib/libnoble_crypto.npkg --pinned-spec-manifest pins/spec-pins.json
  ```

## 4. Explicit `v0.1-alpha` Limits & Residual TCB Assumptions

1. **Dev LMS Keys Only:** `v0.1-alpha` ships CI dev LMS test keys (`pins/dev-ci-lms-pubkey.json`). An offline H10×H10 release root key ceremony is deferred until post-alpha.
2. **No `aarch64` or macOS Native `.npkg` Kernels Yet:** Native `T1_NATIVE_BYTES` `.npkg` libraries and `noble-execd` target `x86_64-linux` only in `v0.1-alpha`.
3. **Exact Composed PQC & Constant-Time Scope:**
   - `noble_mlkem1024_core_pipeline` and `noble_mldsa87_verify_pipeline` certify NTT + modular polynomial arithmetic + FO/verify gates; full NIST FIPS 203/204 byte-encoding and rejection-sampling outer wrappers remain explicit next-wave work.
   - `noble_aead_chacha20_poly1305_seal`, `noble_mlkem1024_core_pipeline`, and `noble_mldsa87_verify_pipeline` are unconditionally constant-time in `NobleCtLeakageByteSem`; `noble_aead_chacha20_poly1305_open` constant-time holds **within each public accept/reject verdict class** (`aeadOpen_ct_constant_time_within_verdict` in `NobleWholeProtocolCryptoByteProof.lean`, not across accept vs. reject).
4. **Proof Scope vs. Empirical Tests:** `compilation_verified` proves exact machine bytes refine parsed `.nssa`; `spec_verified` additionally binds a frozen behavioral `spec_id`. Live AMD Zen 5 `PROT_NONE` fuzzing (`11,449`+ calls) and QEMU/CHV KVM runs are classified strictly as `ObservedRun`, never formal proof authority.
5. **Residual Assumptions Outside the Lean TCB:**
   - **Hardware & microarchitecture:** Physical CPU silicon, microarchitectural cache/power/speculative timing (x86-64 bounds are modeled instructions/steps and static stack bytes only — never fake x86 cycle-WCET), and host OS/kernel (`Linux`, `bwrap`, `seccomp`, `mmap`).
   - **External BLAKE3-pinned verifier binaries:** `lean 4.35.0` (+ `libleanshared.so`, `libInit_shared.so`), `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`, plus browser JS/WASM JITs for `T2_PORTABLE_BYTECODE`.
   - **PVH Unikernels & Prototypes:** Shipping PVH images carry explicit `HW_PVH_LOADER_INTEGRITY`, `HW_X86_MMU_WX_ENFORCEMENT`, `HW_SINGLE_CORE_IF0_POLL_MODE`, and `HW_NVME_PCI_DMA_BOUNDARY` assumptions alongside unverified boot/FFI shell bytes; `os_pddb_basis.nssa` and `wan-mesh-daemon.mjs` are local-fixture prototypes. See [`docs/vault/02-audit-postmortems-and-tcb-invariants.adoc`](vault/02-audit-postmortems-and-tcb-invariants.adoc) and [`docs/vault/05-nssa2b-direction-and-open-boundaries.adoc`](vault/05-nssa2b-direction-and-open-boundaries.adoc).

## 5. Try to Break It (3 Adversarial Tests)

1. **Flip 1 bit in `libnoble_crypto.npkg`:** Copy `lib/libnoble_crypto.npkg`, invert one bit inside `.text` or the payload, and verify fail-closed rejection (`E_NPKG_SECTION_HASH_MISMATCH` / `E_NPKG_HEADER_HASH_MISMATCH`) with zero `PROT_EXEC` mappings:
   ```sh
   cp lib/libnoble_crypto.npkg tampered.npkg
   python3 -c 'b=bytearray(open("tampered.npkg","rb").read()); b[4096]^=1; open("tampered.npkg","wb").write(b)'
   bin/noble-witness-check verify-npkg --npkg tampered.npkg --pinned-spec-manifest pins/spec-pins.json
   ```
2. **Tamper 1 ciphertext byte in [`examples/ff-consumer-demo/demo.c`](../examples/ff-consumer-demo/demo.c):** Mutate one byte of the RFC 8439 §2.8.2 ciphertext or tag passed to `noble_aead_chacha20_poly1305_open` (already exercised live in `demo.c` — try flipping any other offset too). The verified kernel **must return non-zero and zero-wipe the entire output plaintext buffer**.
3. **Attempt a C1 proof-export backdoor:** Submit a rogue Lean proof containing `sorry`, `axiom`, `native_decide`, `bv_decide`, `IO`, or a mismatched artifact byte definition to `noble-pcc` / `noble-witness-check verify-option-b-export`:
   ```sh
   cargo test --offline -p noble-pcc --test anneal_preflight_boundary
   ```
   Forbidden syntax is killed in `< 1 ms` (`E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX`), and forged export definitions fail closed at `ExportDag` C1 AST/value-binding and triple-kernel replay.

---
**Next:** Follow the 60-second Consumer or 5-minute Verifier path in [`docs/QUICKSTART.md`](QUICKSTART.md), or inspect Wave 18 receipts in [`docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc`](vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc).
