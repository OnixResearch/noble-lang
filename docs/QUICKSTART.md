# Noble Quickstart (`x86_64-linux`)

Try Noble's **BLAKE3 + Post-Quantum by Default** reloc-free `.npkg` libraries (`libnoble_crypto.npkg`: 14 symbols, `12,967 B` `.text`, `0 B` unverified RX, `264 B` max stack; plus `libnoble_parse.npkg` with `32.49×`-faster-than-Clang AVX2 UTF-8) in **60 seconds as a consumer** (zero Nix, zero Rust, zero Lean) or **5 minutes as a verifier / operator** (live triple-kernel Lean 4.35 proof replay and air-gapped SP 800-208 `H10×H10` key ceremony).

> **BLAKE3 + Post-Quantum by Default:**
> - **Default Hash Everywhere (BLAKE3-256):** 4-layer identity (`spec_id -> contract_id -> abi_id -> impl_cert`), `.npkg` container integrity, `BLAKE3SUMS`, portable verifier tool pinning, self-hosted `noble_blake3_compress` (`427 B`, `54.89 ns/call`, `1.47×` faster than Clang), and full streaming BLAKE3 tree + XOF (`8,299` Zen 5 `PROT_NONE` calls).
> - **Default Signatures & PQC (Zero Classical Defaults):** NIST SP 800-208 `LMS/HSS-SHAKE256` (`H5`/`H10`, air-gapped `H10×H10` ceremony in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md); keyless BLAKE3 `--pinned-spec-manifest` for zero-key verification), plus NIST FIPS 203 **ML-KEM-1024** and NIST FIPS 204 **ML-DSA-87** (including ACVP codecs).
>
> **CPU Note (`T1_NATIVE_BYTES`):** `libnoble_crypto.npkg` executes verbatim Lean-4.35-proved x86-64 machine code targeting `x86_64+avx2+bmi1+avx512f+avx512vl`. Fat multi-ISA `.npkg` containers (`tools/noble-pack/`) support C99 CPUID/HWCAP slice selection via `noble_npkg_detect_host_isa_caps()`.

---

## Path 1 — 60-Second Consumer (Zero Nix, Zero Lean, Zero Rust)

**Requirements:** `x86_64-linux`, stock `tar`/`gzip`, `b3sum` (optional for `BLAKE3SUMS`), and any C99 compiler (`cc`, `gcc`, or `clang`).

### 1. Download (or build) & unpack the consumer tarball

Download `noble-v0.1-alpha-x86_64-linux-consumer.tar.gz` + `BLAKE3SUMS` from the release page (or build it locally inside `nix develop` with `./tools/noble-release/build-consumer-bundle.sh`), verify its BLAKE3 checksum, and unpack:

```sh
b3sum -c BLAKE3SUMS
tar -xzf noble-v0.1-alpha-x86_64-linux-consumer.tar.gz
cd noble-v0.1-alpha-x86_64-linux-consumer
```

Bundle layout (`~950 KiB` compressed):

```text
noble-v0.1-alpha-x86_64-linux-consumer/
├── bin/noble-witness-check              # Standalone zero-compiler-dep PCC verifier (6,784 prod LOC)
├── lib/libnoble_crypto.npkg             # 14 verified kernels (12,967 B .text, 0 B unverified RX)
├── include/
│   ├── noble_npkg.h                     # Zero-copy BLAKE3-verified mmap loader + CPUID fat dispatch (zero dlopen)
│   └── noble_crypto.h                   # C99 ABI & Lean-proved static stack bounds
├── pins/
│   ├── spec-pins.json                   # Keyless v2 pins: spec_id + code BLAKE3 + exec_offset (14 symbols) + abi_id
│   └── dev-ci-lms-pubkey.json           # Dev/CI post-quantum SP 800-208 LMS_SHAKE_M32_H5 test pubkey
├── examples/ff-consumer-demo/
│   ├── demo.c                           # C99 demo (BLAKE3 + AEAD + ML-KEM-1024 + ML-DSA-87)
│   ├── Makefile
│   └── README.md
└── verify-and-run.sh                    # 60-second turnkey verify + compile + run + tamper test
```

### 2. Run the 60-second turnkey verification & live demo

```sh
./verify-and-run.sh
```

This single script executes four end-to-end checks (~1 second on modern x86-64):

1. **Verifies `lib/libnoble_crypto.npkg`** via `bin/noble-witness-check verify-npkg` (`14/14` symbols, `12,967 B` `.text`, `0` unverified RX bytes, W^X clean, zero `DT_NEEDED`, zero relocations).
2. **Compiles `examples/ff-consumer-demo/demo.c`** with stock `cc -std=c99 -O2 -Wall -Wextra -Werror` (**zero `-ldl`**, zero Nix/Rust/Lean).
3. **Executes verified machine code via zero-copy `mmap(PROT_READ | PROT_EXEC)`**:
   - **Self-Hosted `noble_blake3_compress`:** `427 B` `.text`, `8 B` static stack, `54.89 ns/call` (`1.47×` faster than `clang 21.1.8 -O3 -march=native`), bit-for-bit BLAKE3-256 parity.
   - **RFC 8439 §2.8.2 "Sunscreen" AEAD ChaCha20-Poly1305** seal, open, and 1-bit ciphertext tamper rejection (`-33`) + 114-byte plaintext zero-wipe.
   - **NIST FIPS 203 ML-KEM-1024 Core Pipeline** (`noble_mlkem1024_core_pipeline`): AVX2 NTT + polynomial arithmetic + constant-time Fujisaki-Okamoto accept (`K'`) & implicit reject (`K_bar`).
   - **NIST FIPS 204 ML-DSA-87 Verification Pipeline** (`noble_mldsa87_verify_pipeline`): AVX2 NTT + polynomial subtraction + Alg. 8 constant-time gate accept (`0`) & norm-bound reject (`-55`).
4. **Live 1-bit tamper check:** flips 1 bit at `exec_text_off` in a temporary copy and proves **both** `bin/noble-witness-check` (`E_NPKG_SECTION_HASH_MISMATCH`) and `noble_npkg_open()` (`E_NPKG_EXEC_TEXT_HASH_MISMATCH`) reject it fail-closed **before** any `PROT_EXEC` mapping is created.

### 3. Two Consumer Trust Modes (Keyless Exact-Code Pins vs Post-Quantum SP 800-208 LMS/HSS)

- **Keyless zero-trust (`pins/spec-pins.json`, zero signing keys required):**

  ```sh
  ./bin/noble-witness-check verify-npkg \
    --npkg lib/libnoble_crypto.npkg \
    --pinned-spec-manifest pins/spec-pins.json
  ```

  Enforces full `.npkg` BLAKE3 integrity, ELF64 `PF_X`/`.dynsym` equivalence, `0` unverified RX bytes, and exact per-symbol code BLAKE3, `exec_offset` and `spec_id` (plus `abi_id`) for all 14 exported symbols (`"auth_mode": "pinned_spec_id_zero_key"`). The pins authenticate the code, so take them from a channel you trust: pins shipped inside the same tarball guard against corruption, not against whoever controls the download.

- **Post-Quantum SP 800-208 LMS/HSS pubkey (`pins/dev-ci-lms-pubkey.json` in alpha tarball; air-gapped `H10×H10` root in production):**

  ```sh
  ./bin/noble-witness-check verify-npkg \
    --npkg lib/libnoble_crypto.npkg \
    --pubkey-json pins/dev-ci-lms-pubkey.json
  ```

  > **Honest Key Disclosure:** `pins/dev-ci-lms-pubkey.json` is a deterministic dev/CI alpha signing key. For production release distribution, follow the air-gapped SP 800-208 `H10×H10` ceremony runbook in [`docs/KEY_CEREMONY.md`](KEY_CEREMONY.md) or pin BLAKE3 hashes directly via `--pinned-spec-manifest`.

### 4. Inspect & build the C99 demo directly

Open [`examples/ff-consumer-demo/demo.c`](../examples/ff-consumer-demo/demo.c) to see how `noble_npkg_open()`, `noble_npkg_lookup()`, and `noble_npkg_close()` work without `dlopen`, or build via `make`:

```sh
make -C examples/ff-consumer-demo run
```

---

## Path 2 — 5-Minute Verifier & Operator (`nix develop` or OCI Container)

Do not trust pre-computed receipts — replay Noble's formal proofs live across **three independent proof kernels** (`nanoda_bin` under strict `8 MiB` stack, `con-ron --verified`, and `leanchecker-paranoid --fresh --from-export`) and audit the **`30,274`-LOC** userland Rust TCB (`30,913` LOC including `NobleBaseDefs.lean`, `-77.84%`).

### Option A: Native `nix develop`

```sh
git clone https://github.com/OnixResearch/noble-lang.git
cd noble-lang
nix develop
```

Build the trusted verifier, packager, and ceremony CLIs:

```sh
cargo build --locked --release -p noble-witness-check -p noble-pcc -p noble-lower --bins
cargo build --locked --release --manifest-path tools/noble-pack/Cargo.toml --target-dir target/noble-pack
cargo build --locked --release --manifest-path tools/noble-human-signer/Cargo.toml
```

#### 1. Live Hardened Triple-Kernel Option B Replay (`0.886s` Reflective / `1.29s` `ExecCert` Demo)

Runs the full hardened `bwrap` + `prlimit` + `cBPF seccomp` Option B sandbox + all 3 independent kernels on `NobleReflectiveCertDemo` (`22.51×` proof-size collapse, `214` LOC vs `4,817` LOC):

```sh
cargo test --offline -p noble-pcc --test option_b_reflective_cert_bench -- --nocapture
```

#### 2. Live `--require-replayed` Triple-Kernel Replay of `libnoble_crypto.npkg`

Replays all 14 symbols through `nanoda_bin` (strict `8 MiB` stack), `con-ron`, and `leanchecker-paranoid --fresh`, runs live zero-copy `mmap` KATs, `PROT_NONE` + poisoned-stack ABI fuzzing, and Iroh QUIC hot-swap tamper checks:

```sh
bun tools/noble-crypto-so/verify-and-smoke.mjs --live-replay
```

#### 3. Static TCB Hygiene (`10/10`), Verus (`409/409`), Footprint Report & Clean-Room Self-Test

```sh
./scripts/check-tcb-hygiene.sh
bun scripts/tcb-footprint-report.mjs
./scripts/verify-verus.sh
./tools/noble-release/test-cleanroom.sh
```

#### 4. Verified AI Agent MCP Firewall, Skills & MCP Server

```sh
# Test standalone Verified AI Agent MCP Firewall (16/16 adversarial E2E)
cargo test --offline --manifest-path tools/noble-agent-firewall/Cargo.toml

# List bundled AI agent skills and launch untrusted JSON-RPC 2.0 stdio MCP server
./scripts/noble skill list
./scripts/noble mcp
```

### Option B: Clean-Room OCI / Docker Verifier Container

Build and run the self-contained verifier image ([`tools/noble-release/Dockerfile.verifier`](../tools/noble-release/Dockerfile.verifier)) on any `x86_64-linux` host with Docker or Podman:

```sh
docker build -f tools/noble-release/Dockerfile.verifier -t noble-verifier:v0.1-alpha .

# Default: list agent skills + live --require-replayed triple-kernel .npkg replay
docker run --rm noble-verifier:v0.1-alpha

# Run the live hardened reflective ExecCert triple-kernel Option B replay inside the container
docker run --rm noble-verifier:v0.1-alpha \
  nix develop --command cargo test --offline -p noble-pcc --test option_b_reflective_cert_bench -- --nocapture

# Launch the Noble MCP server over stdio from the container
docker run --rm -i noble-verifier:v0.1-alpha ./scripts/noble mcp
```

---

## Reproducible Consumer Bundle Builder

Rebuild the deterministic consumer tarball (`dist/noble-v0.1-alpha-x86_64-linux-consumer.tar.gz` + `BLAKE3SUMS`) inside `nix develop`:

```sh
./tools/noble-release/build-consumer-bundle.sh
./tools/noble-release/test-cleanroom.sh
```
