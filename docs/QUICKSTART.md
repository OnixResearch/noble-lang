# Noble Quickstart (`x86_64-linux`)

Try Noble's reloc-free `.npkg` libraries as a **consumer** (no Nix, Rust, or Lean required) or as a **verifier / operator** with the unified `noble` CLI and pinned Lean 4.35 toolchain. The crypto bundle has 14 symbols covering all `12,967 B` of `.text`. **Authenticating or inspecting that text does not certify the behavior of those symbols.**

> **BLAKE3 + Post-Quantum by Default:**
> - **Default Hash Everywhere (BLAKE3-256):** 4-layer identity (`spec_id -> contract_id -> abi_id -> impl_cert`), `.npkg` container integrity, `BLAKE3SUMS`, portable verifier tool pinning, self-hosted `noble_blake3_compress` (`427 B`, `54.89 ns/call`, `1.47×` faster than Clang), and full streaming BLAKE3 tree + XOF (`8,299` Zen 5 `PROT_NONE` calls).
> - **Default Signatures & PQC (Zero Classical Defaults):** NIST SP 800-208 `LMS/HSS-SHAKE256` (`H5`/`H10`, air-gapped `H10×H10` ceremony in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md); keyless BLAKE3 `--pinned-spec-manifest` for zero-key verification), plus NIST FIPS 203 **ML-KEM-1024** and NIST FIPS 204 **ML-DSA-87** (including ACVP codecs).
>
> **CPU requirements:** `libnoble_crypto.npkg` targets `x86_64+avx2+bmi1+avx512f+avx512vl`. Fat multi-ISA `.npkg` containers (`tools/noble-pack/`, lowered via bidirectional x86-64 + AArch64 LAP) support C99 CPUID/HWCAP slice selection via `noble_npkg_detect_host_isa_caps()`. Proofs apply only to the exact bytes and claims checked, not automatically to every symbol or slice.

---

## Path 1 — 60-Second Consumer (Zero Nix, Zero Lean, Zero Rust)

**Requirements:** `x86_64-linux`, stock `tar`/`gzip`, `b3sum` (optional for `BLAKE3SUMS`), and any C99 compiler (`cc`, `gcc`, or `clang`).

### 1. Download (or build) & unpack the consumer tarball

Download `noble-v0.1-alpha-x86_64-linux-consumer.tar.gz` + `BLAKE3SUMS` from the release page (or build it locally inside `nix develop` with `cargo xtask build-consumer-bundle`), verify its BLAKE3 checksum, and unpack:

```sh
b3sum -c BLAKE3SUMS
tar -xzf noble-v0.1-alpha-x86_64-linux-consumer.tar.gz
cd noble-v0.1-alpha-x86_64-linux-consumer
```

Bundle layout (`~950 KiB` compressed):

```text
noble-v0.1-alpha-x86_64-linux-consumer/
├── bin/
│   ├── noble-witness-check              # Standalone zero-compiler-dep PCC verifier (15,480 prod LOC; incl. --show)
│   └── noble-pack                       # Standalone multi-ISA .npkg inspector & 6-gate verify-bundle CLI
├── lib/libnoble_crypto.npkg             # 14 symbols (12,967 B .text, 0 B uncovered RX)
├── include/
│   ├── noble_npkg.h                     # Zero-copy BLAKE3-verified mmap loader + CPUID fat dispatch (zero dlopen)
│   └── noble_crypto.h                   # C99 ABI & Lean-proved static stack bounds
├── pins/
│   ├── spec-pins.json                   # Keyless v2 pins: spec_id + code BLAKE3 + exec_offset (14 symbols) + abi_id
│   └── dev-ci-lms-pubkey.json           # Dev/CI post-quantum SP 800-208 LMS_SHAKE_M32_H5 test pubkey
└── examples/ff-consumer-demo/
    ├── demo.c                           # C99 demo (BLAKE3 + AEAD + ML-KEM-1024 + ML-DSA-87)
    ├── Makefile
    └── README.md
```

### 2. Run the 60-second turnkey verification & live demo

```sh
./bin/noble-pack verify-bundle
```

Pass `--run-unadmitted-demo` (`./bin/noble-pack verify-bundle --run-unadmitted-demo`) to also execute the demo kernels as explicitly labelled unadmitted code.

This standalone Rust subcommand executes all six end-to-end verification gates (~1 second on modern x86-64):

1. **Authenticates `lib/libnoble_crypto.npkg`** via `bin/noble-witness-check verify-npkg` (`14/14` symbols, `12,967 B` `.text`, `0` uncovered RX bytes, W^X clean, zero `DT_NEEDED`, zero relocations). Byte coverage is not proof coverage.
2. **Compiles `examples/ff-consumer-demo/demo.c`** with stock `cc -std=c99 -O2 -Wall -Wextra -Werror` (**zero `-ldl`**, zero Nix/Rust/Lean).
3. **Executes the authenticated code via zero-copy `mmap(PROT_READ | PROT_EXEC)`**:
   - **Self-Hosted `noble_blake3_compress`:** `427 B` `.text`, `8 B` static stack, `54.89 ns/call` (`1.47×` faster than `clang 21.1.8 -O3 -march=native`), bit-for-bit BLAKE3-256 parity.
   - **RFC 8439 §2.8.2 "Sunscreen" AEAD ChaCha20-Poly1305** seal, open, and 1-bit ciphertext tamper rejection (`-33`) + 114-byte plaintext zero-wipe.
   - **NIST FIPS 203 ML-KEM-1024 Core Pipeline** (`noble_mlkem1024_core_pipeline`): AVX2 NTT + polynomial arithmetic + constant-time Fujisaki-Okamoto accept (`K'`) & implicit reject (`K_bar`).
   - **NIST FIPS 204 ML-DSA-87 Verification Pipeline** (`noble_mldsa87_verify_pipeline`): AVX2 NTT + polynomial subtraction + Alg. 8 constant-time gate accept (`0`) & norm-bound reject (`-55`).
4. **Live 1-bit tamper check:** flips 1 bit at `exec_text_off` in a temporary copy and proves **both** `bin/noble-witness-check` (`E_NPKG_SECTION_HASH_MISMATCH`) and `noble_npkg_open_unadmitted()` (`E_NPKG_EXEC_TEXT_HASH_MISMATCH`) reject it fail-closed **before** any `PROT_EXEC` mapping is created.

### 3. Two Consumer Trust Modes (Keyless Exact-Code Pins vs Post-Quantum SP 800-208 LMS/HSS)

- **Keyless zero-trust (`pins/spec-pins.json`, zero signing keys required):**

  ```sh
  ./bin/noble-witness-check verify-npkg \
    --npkg lib/libnoble_crypto.npkg \
    --pinned-spec-manifest pins/spec-pins.json
  ```

  Enforces full `.npkg` BLAKE3 integrity, ELF64 `PF_X`/`.dynsym` equivalence, `0` unverified RX bytes, and exact per-symbol code BLAKE3, `exec_offset` and `spec_id` (plus `abi_id`) for all 14 exported symbols (`"auth_mode": "pinned_spec_id_zero_key"`). Obtain pins from a channel you trust: pins shipped inside the same tarball guard against corruption, not against whoever controls the download.

- **Post-Quantum SP 800-208 LMS/HSS pubkey (`pins/dev-ci-lms-pubkey.json` in alpha tarball; air-gapped `H10×H10` root in production):**

  ```sh
  ./bin/noble-witness-check verify-npkg \
    --npkg lib/libnoble_crypto.npkg \
    --pubkey-json pins/dev-ci-lms-pubkey.json
  ```

  > **Honest Key Disclosure:** `pins/dev-ci-lms-pubkey.json` is a deterministic dev/CI alpha signing key. For production release distribution, follow the air-gapped SP 800-208 `H10×H10` ceremony runbook in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md) or pin BLAKE3 hashes directly via `--pinned-spec-manifest`.

### 4. First-Class Admitted `.npkg` v3 SDKs (C99, Rust, Go & Bun — Zero Raw Non-Rust RX Mappings)

For production execution of `.npkg` v3 bundles, all four consumer SDKs route exclusively through the single Verus-verified `verify_npkg_v3_and_admit` + linear `SealPermit` + `OsExecMemoryPort` choke point (`libnoble_verify_abi` `noble_npkg_open_admitted_v3` / `noble-embed::npkg_v3`):

- **C99 ([`examples/ff-consumer-demo/demo.c`](../examples/ff-consumer-demo/demo.c)):** `noble_npkg_open_admitted()` delegates to `noble_npkg_open_admitted_v3` (`make -C examples/ff-consumer-demo admitted-check`), refusing legacy v1/v2, keyless, tampered, or dev-key packages fail-closed; standalone `make -C examples/ff-consumer-demo demo` compiles with zero `-ldl` and keeps `noble_npkg_open_unadmitted()` fail-closed (`E_EXEC_PORT_REQUIRED`).
- **Rust ([`examples/ff-consumer-demo/rust_embed_npkg_example.rs`](../examples/ff-consumer-demo/rust_embed_npkg_example.rs)):** 5-line `open_admitted_npkg_v3_lms()` calling `noble_embed::npkg_v3::verify_npkg_v3_and_seal_rx`.
- **Go ([`examples/sdk-go/npkg.go`](../examples/sdk-go/npkg.go)):** `OpenAdmitted()` & `AdmitNpkgV3()` with `LookupSymbol`, `CallScalar6`, and `Close` (`cd examples/sdk-go && go test -v ./...`).
- **Bun TypeScript ([`examples/sdk-bun/noble_npkg.ts`](../examples/sdk-bun/noble_npkg.ts)):** `openAdmittedNpkg()` & `admitNpkgV3()` (`bun test examples/sdk-bun/noble_npkg.test.ts`).

### 5. Authoring Kernels with the Structured Rust-Subset Frontend (`.nsrc` -> `.nssa`)

Author verified hot paths in Noble's strictly untrusted Rust-subset frontend ([`crates/noble-ssa/src/structured_frontend.rs`](../crates/noble-ssa/src/structured_frontend.rs)) with `#[repr(packed)]` big-endian/little-endian wire struct views (`u16be`/`u32be`/`u64be`), bounded `for i in 0..n` loops with `@pre`/`@invariant(...)`, `uses { ... }` effects, and lexical `split_mut` / `par_split_mut` annotations — lowering deterministically to canonical StoreWorld `.nssa` with alpha-normalized BLAKE3 identity parity:

```sh
cargo test --offline -p noble-ssa --test structured_frontend_e2e
```

---

## Path 2 — Verifier & Operator (`nix develop`, Unified `noble` CLI, or OCI Container)

Do not trust pre-computed receipts. Replay the requested statements with `nanoda_bin` under a strict `8 MiB` stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh --from-export`. The footprint report below measures the live userland Rust TCB (`137,978` prod LOC; `noble-pcc` `16,394 <= 16,396` prod LOC).

### Option A: Native `nix develop`

```sh
git clone https://github.com/OnixResearch/noble-lang.git
cd noble-lang
nix develop
```

Build the unified `noble` CLI plus trusted verifier, CI gates, packager, store, and ceremony binaries:

```sh
cargo build --locked --release -p noble-tools -p noble-witness-check -p noble-pcc -p noble-lower -p noble-ci-gates --bins
cargo build --locked --release --manifest-path tools/noble-pack/Cargo.toml --target-dir target/noble-pack
cargo build --locked --release --manifest-path tools/noble-iroh-store/Cargo.toml
cargo build --locked --release --manifest-path tools/noble-human-signer/Cargo.toml
```

#### 1. Unified `noble` CLI (Version, Frozen Schemas, Read-Only Inspection, Manifest & Dispatch)

```sh
# Print version, 4-layer BLAKE3 identity scheme, SP 800-208 PQC posture, and frozen schemas
noble version --json

# Validate embedded golden fixtures for all 9 frozen wire/container schemas fail-closed
noble schemas --json

# Read-only structural inspection of an .npkg container or NLD1/NDJSON proof export (NOT authentication or admission)
noble inspect-npkg --npkg lib/libnoble_crypto.npkg --json
noble verify show-export --help

# Validate a strict-JSON noble-pinned-spec-manifest/v2 file (rejects v1 spec-only pins)
noble verify-manifest --manifest pins/spec-pins.json --json

# Ergonomic sibling-binary dispatchers (direct Command::new forwarding, never sh -c)
noble tcb-footprint --markdown
noble verify verify-npkg --help
noble verify pcc --help
noble build --help
noble store mantle-info --help
```

#### 2. Live Hardened Triple-Kernel Option B Replay & Pure-Sandbox `nix flake check`

```sh
# Run pure-sandbox Nix flake checks (Lean triple-kernel master, universal, PQC CNSA 2.0, NativeRefineExt+AArch64, LAP & v2/CFG-RegAlloc modules)
nix flake check --offline -L

# Or run the live hardened bwrap + prlimit + cBPF seccomp Reflective ExecCert replay directly (0.886s / 1.29s demo)
cargo test --offline -p noble-pcc --test option_b_reflective_cert_bench -- --nocapture
```

#### 3. Authenticate `libnoble_crypto.npkg` and Run Hardware & Live Replay Checks

The default smoke test authenticates bytes and rejects a request for replay without receipts. Its hardware and ABI tests do not establish behavioral refinement. To check real translation evidence with the pinned toolchain, run the second command:

```sh
cargo run --offline -p noble-tools --bin noble-tools -- crypto-so verify-and-smoke
cargo test --offline -p noble-witness-check --test witness_check_cli -- --ignored --exact live_certified_symbol_round_trip_requires_receipt_export_and_entry_witness
```

#### 4. Static TCB Hygiene (`17/17`), Public-Release Gate, Zero-POSIX (`7/7`), Verus (`2,366` verified, `699/699` obligations), Schema Freeze & TCB Footprint Report

```sh
cargo xtask check-tcb-hygiene
cargo xtask check-public-release
cargo xtask check-zero-posix
cargo run --offline -p noble-ci-gates -- tcb-footprint-report
cargo test --offline -p noble-verify-core --test schema_freeze_v1
cargo xtask verify-verus
cargo xtask test-cleanroom
```

#### 5. Mantle Store (`Snix` + `Casita`) Chunked Option B Proof Dedup & Admission

```sh
# Inspect Mantle store capabilities and run chunked Option B leanexport put/get/admit
cargo test --offline -p noble-store-core --test mantle_store_compat
cargo test --offline --manifest-path tools/noble-iroh-store/Cargo.toml --test mantle_cli_interop
```

#### 6. Verified AI Agent MCP Gatekeeper, Skills & MCP Server

The verified MCP JSON-RPC egress gatekeeper lives in [`kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa`](../kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa), [`tools/noble-spec-dossier/dossiers/mcp-json-gatekeeper.v1.json`](../tools/noble-spec-dossier/dossiers/mcp-json-gatekeeper.v1.json), and [`tools/noble-verify-abi/src/stdlib_cabi.rs`](../tools/noble-verify-abi/src/stdlib_cabi.rs) (`noble_stdlib_mcp_policy_eval` / `AdmittedPqcGraphRuntime::eval_mcp_egress`):

```sh
# Test verified MCP JSON-RPC policy gatekeeper + admitted C-ABI bridge
cargo test --offline --manifest-path tools/noble-verify-abi/Cargo.toml --test stdlib_cabi_refusal_e2e
cargo test --offline --manifest-path tools/noble-verify-abi/Cargo.toml --test admit_open_v3_e2e

# List bundled AI agent skills and launch untrusted JSON-RPC 2.0 stdio MCP server
cargo xtask noble skill list
cargo xtask noble mcp
```

### Option B: Clean-Room OCI / Docker Verifier Container

Build and run the self-contained verifier image ([`tools/noble-release/Dockerfile.verifier`](../tools/noble-release/Dockerfile.verifier)) on any `x86_64-linux` host with Docker or Podman:

```sh
docker build -f tools/noble-release/Dockerfile.verifier -t noble-verifier:v1.0-alpha .

# Default: list agent skills, authenticate package bytes and run negative controls
docker run --rm noble-verifier:v1.0-alpha

# Run the live hardened reflective ExecCert triple-kernel Option B replay inside the container
docker run --rm noble-verifier:v1.0-alpha \
  nix develop --command cargo test --offline -p noble-pcc --test option_b_reflective_cert_bench -- --nocapture

# Launch the Noble MCP server over stdio from the container
docker run --rm -i noble-verifier:v1.0-alpha cargo xtask noble mcp
```

---

## Reproducible Consumer Bundle Builder

Rebuild the deterministic consumer tarball (`dist/noble-v0.1-alpha-x86_64-linux-consumer.tar.gz` + `BLAKE3SUMS`) inside `nix develop`:

```sh
cargo xtask build-consumer-bundle
cargo xtask test-cleanroom
```
