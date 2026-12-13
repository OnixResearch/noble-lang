# Noble (`OnixResearch/noble-lang`)

**Noble** compiles small kernels into reloc-free **`.npkg`** machine-code containers. Its proof checker can replay **Lean 4.35** exports with `nanoda_bin` (strict `8 MiB` stack), `con-ron --verified`, and `leanchecker-paranoid --fresh`.

Hosted consumers authenticate code with v2 BLAKE3 symbol and offset pins or a pinned LMS key. The `no_std` Rust core supports whole-text pins and LMS/HSS signatures. **Package authentication is not proof replay.** A `spec_id` alone does not identify executable code, and replay establishes only the selected theorem. See the [proof audit](docs/vault/37-proof-claims-and-release-evidence.adoc).

- **Single-file `.npkg` container:** zero `DT_NEEDED`, zero `PT_INTERP`, zero relocations, zero `RUNPATH` stat storms, zero `dlopen` — direct `mmap(PROT_READ|PROT_EXEC)` via [`noble_npkg.h`](examples/ff-consumer-demo/), fat multi-ISA dispatch (`noble-pack` + `noble-embed`), SQLite metadata introspection (`noble-pack sql`), and zero-kernel-patch `binfmt_misc` execution (`tools/noble-execd/`, **`62.9 µs`** warm RPC).
- **ELF64 loader view:** [`noble-pcc-elf-core`](crates/noble-pcc-elf-core/) checks `PT_DYNAMIC` consistency and `PT_LOAD` overlap in `#![no_std]` Rust. Verus checks the annotated contracts. Vermilion reports on the obligations its frontend emits.
- **Native-byte proofs:** Examples include [AArch64 BLAKE3 compression](verification/gpu-lower/proofs/Aarch64Blake3ByteProof.lean), [AVX2 UTF-8 validation](verification/gpu-lower/proofs/NobleParseFastByteProof.lean) and [two small HTTP/DNS gates](verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean). Those gates consume five decoded fields each; they are not the full parsers shipped in `libnoble_parse.npkg`. Release policy restricts exported axioms to `propext`, `Classical.choice` and `Quot.sound`.
- **Zero-POSIX userland core:** `8,998` production lines of `#![no_std]` Rust. `./scripts/check-zero-posix.sh` checks bare-metal x86-64 and AArch64 builds and freestanding C99 [`noble_npkg_core.h`](tools/noble-pack/include/noble_npkg_core.h) on x86-64, AArch64 and wasm32. The [TCB report](scripts/tcb-footprint-report.mjs) counts the hosted verifier and optional PVH/OS extension separately.

**[60s / 5m Quickstart](docs/QUICKSTART.md)** · **[1-Page Honest Scope Card](docs/SCOPE_CARD.md)** · **[Key Ceremony & Keyless Pins](docs/KEY_CEREMONY.md)** · **[Zero-Dep C99 Demo](examples/ff-consumer-demo/)** · **[Portable `.npkg` Daemon](tools/noble-execd/README.md)**

> **Honest Scope (`v0.1-alpha`):** **Benchmark, break, and embed in dev — do not guard production funds yet.** See [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) for supported targets (`x86_64-linux` native `.npkg` + `wasm32` playground), exact PQC/CT boundaries, dev vs. air-gapped `H10×H10` LMS key status, and residual hardware/OS/pinned-binary assumptions.

---

## Try Noble Now

### 60-Second Consumer (`x86_64-linux` — Zero Nix, Zero Lean, Zero Rust)

Verify and execute the **14-symbol `libnoble_crypto.npkg`** (`12,967 B` `.text`, `0 B` uncovered RX, `264 B` max stack, zero-copy BLAKE3-verified `mmap`, zero `dlopen`) — containing self-hosted `noble_blake3_compress`, RFC 8439 ChaCha20-Poly1305 AEAD, NIST FIPS 203 ML-KEM-1024, and NIST FIPS 204 ML-DSA-87 — using any stock C99 compiler:

```sh
# Unpack the consumer bundle (or rebuild locally via ./tools/noble-release/build-consumer-bundle.sh)
b3sum -c BLAKE3SUMS
tar -xzf noble-v0.1-alpha-x86_64-linux-consumer.tar.gz && cd noble-v0.1-alpha-x86_64-linux-consumer

# Verify libnoble_crypto.npkg, compile & run demo.c, and confirm 1-bit tamper rejection before PROT_EXEC:
./verify-and-run.sh

# Or verify keyless against exact per-symbol code pins (spec_id + code BLAKE3 + exec_offset; zero keys):
./bin/noble-witness-check verify-npkg \
  --npkg lib/libnoble_crypto.npkg \
  --pinned-spec-manifest pins/spec-pins.json
```

### 5-Minute Verifier (`nix develop` or [`Dockerfile.verifier`](tools/noble-release/Dockerfile.verifier))

Replay live OS-sandboxed Option B proofs (`bwrap` + `prlimit` + cBPF `seccomp` + all 3 independent proof kernels) and inspect the TCB footprint directly:

```sh
# Enter pinned Nix devShell (exports BLAKE3-pinned Lean 4.35 + nanoda_bin + con-ron + leanchecker-paranoid)
nix develop

# Run live hardened triple-kernel Option B replay (0.886s reflective / 1.29s ExecCert demo)
cargo test --offline -p noble-pcc --test option_b_reflective_cert_bench -- --nocapture

# Run full workspace checks, 10/10 static TCB hygiene gate, and machine-counted TCB footprint report
./scripts/noble check && bun scripts/tcb-footprint-report.mjs
```

See [`docs/QUICKSTART.md`](docs/QUICKSTART.md) for OCI verifier container commands, fat multi-ISA `.npkg` inspection, and `noble-embed` Rust usage.

---

## 1. Architecture: 4-Layer Content-Addressed Identity & Zero-Trust Separation

Every specification, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3-256 layers (`nssa_merkle`, `sw_merkle_bridge`, `refinement_store`, `os_roles` v2 `SwImportId`, and `tools/noble-spec-dossier/`):

1. **`spec_id`** = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` — target- and ISA-agnostic behavioral spec, frozen via a Dual-Spec Dossier with `100%` mutation kill rate before implementation agents run.
2. **`contract_id`** = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` — portable capability, ownership, and resource contract.
3. **`abi_id`** = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` — concrete calling convention, stack bound, and clobber contract.
4. **`impl_cert`** = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` — exact verified machine-code binding.

For StoreWorld, `certify_option_b_from_ssa` constructs the expected statement from parsed `.nssa` and exact artifact bytes. It requires a witness that the same entry predicate is satisfiable under the signed stack bound. `compilation_verified` establishes translation; `spec_verified` additionally requires result equality with the pinned specification. Generic theorem replay is only `statement_checked`.

The bundle builder transports evidence, not proof authority. `authenticated_unreplayed` means the code was authenticated; `statement_checked_unadmitted` means the submitted exports also replayed. Neither authorizes a proof slot. To certify the individual contracts of every symbol, supply independently trusted profiles, programs and exports to `noble_witness_check::option_b::certify_npkg_store_world`. A missing receipt, an unmatched symbol or a digest mismatch stops certification.

---

## 2. 11-Crate Rust Workspace (`#![forbid(unsafe_code)]`, Zero-POSIX `#![no_std]` Core)

```text
noble-lang/
├── Cargo.toml                       # 11-crate workspace; workspace.lints.rust.unsafe_code = "forbid"
├── crates/
│   ├── noble-pcc-elf-core/          # TRUSTED ZERO-POSIX (#![no_std], 0 deps, 2,703 prod LOC):
│   │                                #   ELF64 loader-view parser, interval/extent math
│   ├── noble-ssa-ast/               # TRUSTED ZERO-POSIX (#![no_std]+alloc, 3,098 prod LOC, single dep: blake3 pure):
│   │                                #   Minimal zero-codegen .nssa AST/parser, alpha-normalized BLAKE3 Merkle, os_roles
│   ├── noble-verify-core/           # TRUSTED ZERO-POSIX (#![no_std]+alloc, 3,197 prod LOC, blake3 pure + elf-core):
│   │                                #   Pure FIPS 202 / SP 800-208 LMS-HSS + .npkg v1/v2 binary container verifier
│   ├── noble-pcc/                   # TRUSTED (Option-B-only TCB: 16,719 prod LOC <= ceiling 16,733;
│   │                                #   ZERO dep on noble-ssa/noble-lower/noble-research/noble-pcc-legacy/noble-embed):
│   │                                #   LoaderImage, ReleaseChecker::certify, certify_option_b / _from_ssa,
│   │                                #   bwrap+prlimit+cBPF seccomp sandbox, BaseExportCheckpointCache,
│   │                                #   parallel triple-kernel runner, SP 800-208 LMS/HSS (pvh-audit optional feature)
│   ├── noble-witness-check/         # TRUSTED (standalone verifier CLI, 7,311 prod LOC; zero noble-ssa / PVH dep):
│   │                                #   verify-npkg (SP 800-208 LMS or keyless --pinned-spec-manifest v2 exact-code pins),
│   │                                #   verify-lms-manifest, verify-receipt, verify-package-so, verify-option-b-export
│   ├── noble-pcc-core/              # OPTIONAL PVH/OS EXTENSION (#![no_std], 11,207 prod LOC):
│   │                                #   4-level static-PVH page-table audit + 5 OS modules
│   ├── noble-ssa/                   # OUTSIDE OPTION B TCB (28,748 prod LOC): full IR for lower/research/pcc-legacy
│   ├── noble-pcc-legacy/            # OUTSIDE OPTION B TCB: legacy Option A reflective CLIs
│   ├── noble-research/              # UNTRUSTED: experimental GPU/MLIR/MLX/RWKV-7/LSP prototypes
│   ├── noble-lower/                 # UNTRUSTED: x86-64/AVX2/AVX-512 emitters, PVH builder, noble-synth-check
│   └── noble-embed/                 # CONSUMER BOUNDARY: native single/fat .npkg Rust embedding (0 Octet findings)
├── examples/
│   └── ff-consumer-demo/            # Zero-dep C99 demo (noble_npkg.h mmap + CPUID/HWCAP fat dispatch) + Rust embed demo
├── kernels/                         # Pure .nssa kernels: os/, crypto/ (BLAKE3 + AEAD + FIPS 203/204), parse/, gatekeeper/, search/
├── verification/gpu-lower/proofs/   # Pure Lean 4.35 semantics & proofs (zero committed .olean files)
├── skills/                          # 4 bundled AI agent skills (`./scripts/noble skill {list,show,install}`)
├── tools/
│   ├── noble-pack/                  # Single & multi-ISA fat .npkg packer (`fat-pack`, `inspect-isa`, `sql`)
│   ├── noble-execd/                 # Portable zero-kernel-patch .npkg execution daemon & binfmt_misc (62.9 µs warm RPC)
│   ├── noble-human-signer/          # Air-gapped SP 800-208 2-level HSS/LMS (H10xH10) key ceremony & dossier signer
│   ├── noble-agent-firewall/        # Standalone Verified AI Agent MCP Firewall (.npkg policies, 16/16 E2E)
│   ├── noble-release/               # Clean-room consumer bundle builder (tar.gz + BLAKE3SUMS) & Dockerfile.verifier
│   ├── noble-crypto-so/             # Default 14-symbol libnoble_crypto.npkg builder, KATs & Zen 5 PROT_NONE harness
│   ├── noble-ship/                  # AI-to-Silicon pipeline signed with PQ SP 800-208 LMS + BLAKE3 (0 classical sigs)
│   ├── noble-mcp/                   # UNTRUSTED zero-dep JSON-RPC 2.0 stdio MCP server
│   ├── noble-spec-dossier/          # Frozen 4-layer Dual-Spec Dossiers (100% mutation kill) + Spec-Breaker
│   ├── noble-proof-oracle/          # Lean 4.35 theorem catalog, counterexample & tactic diagnosis helper
│   ├── pqc-silicon-harness/         # Reproducible AMD Zen 5 PROT_NONE + poisoned-stack silicon parity runner
│   └── noble-wasm-unikernel/        # Direct .nssa -> .wasm compiler & browser WASM unikernel (T2)
├── workflows/                       # Typed Lattice Nickel DAGs (`workflows/*.ncl`)
├── scripts/                         # `./scripts/noble` CLI dispatcher, Verus/Vermilion/hygiene/KVM gates
└── docs/                            # `QUICKSTART.md`, `SCOPE_CARD.md`, `KEY_CEREMONY.md`, `tcb.lock`, `vault/`
```

### 2.1 Honest Total Option B Receipt-Dependency TCB Accounting

Reproduce with **`bun scripts/tcb-footprint-report.mjs`**. The v2 report counts Rust production LOC excluding `#[cfg(test)]` and pinned Lean 4.35 base semantics LOC. It drops the `vermilion_100pct_subset_*` fields: a file list measures neither proof coverage nor solver use.

| TCB Layer | Scope | Prod LOC | Total LOC |
|---|---|---:|---:|
| `crates/noble-pcc-elf-core/src/` | `#![no_std]` ELF64/interval/extent core (`0` external deps) | **2,703** | 3,019 |
| `crates/noble-ssa-ast/src/` | `#![no_std]` zero-POSIX `.nssa` AST/parser/Merkle/roles (`blake3` pure only) | **3,098** | 3,100 |
| `crates/noble-verify-core/src/` | `#![no_std]` zero-POSIX SP 800-208 LMS/HSS & `.npkg` v1/v2 binary verifier (`x86_64/aarch64-unknown-none`) | **3,197** | 3,806 |
| `crates/noble-witness-check/src/` | Standalone Option B / `.npkg` verifier CLI (zero `noble-ssa` & zero PVH-OS dep) | **7,311** | 7,353 |
| `crates/noble-pcc/src/` | Option-B-only TCB consumer (ratchet ceiling `16,733`; `pvh-audit` optional) | **16,719** | 33,583 |
| **Zero-POSIX `#![no_std]` Userland Core** | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` (`./scripts/check-zero-posix.sh`) | **8,998** | — |
| **Total LIVE Userland Option B / `.npkg` Rust TCB** | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` + `noble-witness-check` + `noble-pcc` | **33,028** | — |
| `NobleBaseDefs.lean` | Pure definition-only Lean 4.35 minimal base semantics (`0` local imports) | **639** | 639 |
| **Option B receipt dependency** | Userland Rust + minimal `NobleBaseDefs.lean` / seven-module base / transitive Lean closure | **33,667** / **81,335** / **106,684** | — |
| *Optional PVH/OS Extension* | `crates/noble-pcc-core/src/` (`7` files; gated behind `pvh-audit`) | *11,207* | *12,115* |

The minimal base is not the cost of a StoreWorld proof. Use `bun scripts/tcb-footprint-report.mjs --markdown` for the seven-module base, its transitive Lean closure, the corresponding Rust-plus-Lean totals and the excluded `noble-ssa` and `noble-pcc-legacy` crates.

External BLAKE3-pinned verifier binaries outside repo LOC (`lean 4.35.0`, `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`) are recorded in [`flake.nix`](flake.nix) (`nix eval --offline .#verifierProvenance --json`) and verified portably via content-addressed BLAKE3 in [`crates/noble-pcc/src/pcc_elf/toolchain.rs`](crates/noble-pcc/src/pcc_elf/toolchain.rs).

---

## 3. Historical measurements and proof scope

Each record describes its own run, not the current release. For the difference between theorem replay and proof of a packaged symbol, see [Vault 37](docs/vault/37-proof-claims-and-release-evidence.adoc).

| Area | Artifact / Profile | Formal Verification & Empirical Parity | Receipt |
|---|---|---|---|
| **Userland TCB Split, Zero-Warning Audit & Reflective `ExecCert`** | Userland Rust TCB **`30,335` prod LOC** (`noble-pcc-elf-core` `2,703`, `noble-pcc` `17,654`) + `NobleBaseDefs.lean` (`639` LOC) = **`30,974` LOC (`-77.99%`)**; `NobleReflectiveExecCertSem.lean` + `NobleReflectiveCertDemo.lean` (`214` LOC) | **`22.51×` proof-size collapse** (`214` vs `4,817` LOC), **`0.886s`** live hardened `bwrap`+`prlimit`+`seccomp` triple-kernel Option B replay; `cargo-octet check` **`Status: clean` (`0` Findings, `0` Warnings, `0` Errors)** across all 5 TCB crates; **`0` open P0/P1/P2** Wave 22 red-team audit items | [Vault 28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Audit](docs/audit-wave22-redteam-report.md) |
| **UTF-8 and standalone gates** | `noble_utf8_validate_fast` (`506 B` AVX2), `http1SmugglingGateCodeBytes` (`89 B`), `dnsPtrLoopGateCodeBytes` (`85 B`) | Execution theorems for these byte lists. Zen 5 UTF-8 benchmark: `28.88 ns` for 4 KiB ASCII. No transfer of the gate results to full parser symbols. | [Vault 28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Vault 26](docs/vault/26-wave21-100x-swarm-tcb-split-reflective-fat-npkg-acvp-rsi-firewall-receipts.adoc) |
| **Crypto `.npkg`, Self-Hosted BLAKE3 & FIPS 203/204 ACVP** | 14-symbol `libnoble_crypto.npkg` (`12,967 B` `.text`, `0 B` uncovered RX, `264 B` max stack) + `mlkem1024_acvp_codec`, `mldsa87_acvp_codec`, `blake3_streaming_tree` (`0..64 KiB` + `256 B` XOF) | `NobleBlake3FastByteProof.lean` (**`54.89 ns/call`**, **`1.47×` faster** & `5.47×` smaller than Clang), `NobleStreamingLoopSem.lean` (`∀ len < 2^62`), `NobleWholeProtocolCryptoByteProof.lean`, `NobleFipsAcvpCodecSem.lean` (triple-kernel PASS); **`8,299`** ACVP/streaming Zen 5 `PROT_NONE` calls (`32,119` across 14 kernels, `0` mismatches) | [Vault 26](docs/vault/26-wave21-100x-swarm-tcb-split-reflective-fat-npkg-acvp-rsi-firewall-receipts.adoc), [Vault 23](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc) |
| **Multi-ISA bundle** | `libnoble_crypto_fat.npkg` (`x86_64-avx512vl`, `x86_64-avx2`, `aarch64-neon`, `wasm32`) | The AArch64 BLAKE3 target requires both execution modes and instruction-derived traces. QEMU known-answer tests are separate observations; evidence never transfers between slices. | [Vault 37](docs/vault/37-proof-claims-and-release-evidence.adoc) |
| **Rust verification** | Eight default Vermilion modules; Verus also covers `pvh_pt_audit` | Reported `2,118/2,118` Vermilion obligations and `455/455` Verus items. The aggregate alone does not establish module completeness or solver provenance. | [Vault 28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Vault 27](docs/vault/27-wave22-v1-closure-public-flake-fat-bundles-ceremony-vermilion-audit-receipts.adoc) |
| **Verified AI Agent MCP Firewall & Air-Gapped HSS Ceremony** | [`tools/noble-agent-firewall/`](tools/noble-agent-firewall/) (`0` unsafe, `0 #[allow]`, `0` Octet errors) + [`tools/noble-human-signer/`](tools/noble-human-signer/) (`ceremony-init`/`delegate`/`sign-artifact`/`verify`) | **`16/16`** adversarial MCP firewall E2E (`.npkg` SP 800-208 LMS/keyless policy bundles, strict duplicate-key JSON rejection, zero-ReDoS egress filter, BLAKE3 audit log); `H10×H10` / `H10×H5` ceremony with monotonic `state.json` + hash-chained `leaf_journal.ndjson` anti-reuse guard | [Vault 26](docs/vault/26-wave21-100x-swarm-tcb-split-reflective-fat-npkg-acvp-rsi-firewall-receipts.adoc), [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md) |
| **PVH Unikernel NVMe Composition & Browser WASM (`T2`)** | Composed PVH NVMe-auth images (`6,623 B` unverified RX, `-88.58%`; blind cross-family AI replacement) + `tools/noble-wasm-unikernel/` | Verus 4-level PT audit + triple-kernel Lean 4.35 + `6,000`-call `PROT_NONE` parity + `14/14` live QEMU KVM `ObservedRun` checks; direct `.nssa -> .wasm` browser VM | [Vault 06](docs/vault/06-step2-composed-auth-nvme-receipts.adoc), [Vault 07](docs/vault/07-step3-blind-ai-nvme-replacement-receipts.adoc), [Vault 05](docs/vault/05-nssa2b-direction-and-open-boundaries.adoc) |

---

## 4. Honest Capability & Trust Boundaries

See **[`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md)**. Treat a package's `T1_NATIVE_BYTES` label as a claim to check, not a verification result.

1. **Signing Keys (`v0.1-alpha` Tarball vs. Air-Gapped `H10×H10` Ceremony):** The pre-built `v0.1-alpha` consumer tarball ships CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`) for testing. Operators ready for production key custody should run the air-gapped SP 800-208 `H10×H10` root ceremony in [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md), or use 100% keyless BLAKE3 pinning (`--pinned-spec-manifest pins/spec-pins.json`).
2. **Target coverage:** The bundle builder packages 14 crypto and three parser symbols for `x86_64-linux` and BLAKE3 compression for `aarch64-neon`. That inventory is not a count of machine-code refinement proofs.
3. **Theorem scope:** Inspect the expected postcondition, entry conditions and exact bytes. [Full-parser examples](verification/gpu-lower/proofs/NobleFullParserExecution.lean) are not universal parser proofs. The [constant-time composition theorem](verification/gpu-lower/proofs/NobleCtComposition.lean) covers terminating runs and requires private frames, ABI and child leakage contracts; a passing caller CFG does not discharge them.
4. **Rust verification:** Vermilion requires audited obligations for every requested module and distinguishes unknown solver provenance from measured use. Verus checks the reviewed contracts as well as verifier success.
5. **Residual Assumptions Outside the Lean TCB:** Physical CPU silicon, microarchitectural cache/power/speculative timing (x86-64 resource bounds are modeled instructions/steps and static stack bytes, never fake cycle-WCET), Linux OS/kernel (`bwrap`, `seccomp`, `mmap`), external BLAKE3-pinned verifier binaries (`lean 4.35`, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`), and browser JS/WASM JITs (`T2`). Live AMD Zen 5 `PROT_NONE` and QEMU KVM runs are strictly classified as `ObservedRun`.

---

## 5. Developer Commands (`./scripts/noble` & Lattice DAGs)

```sh
# 1. Enter pinned Nix devShell (Rust toolchain, Lean 4.35 + triple kernels, Bun 1.3.10, b3sum, gcc/binutils)
nix develop

# 2. Build all 10-crate workspace release binaries
cargo build --locked --release --workspace --bins

# 3. Run full Rust workspace tests, 11/11 static TCB hygiene gate (noble-pcc prod_loc <= 16,733), Zero-POSIX gate & TCB report
./scripts/noble check
./scripts/check-zero-posix.sh
bun scripts/tcb-footprint-report.mjs

# 4. Check reviewed Verus contracts and measure per-module Vermilion coverage and solver provenance
./scripts/noble verus
./scripts/verify-vermilion-core.sh

# 5. Trusted CLIs, agent firewall, ceremony tool, and untrusted MCP server
./scripts/noble verify --help            # Trusted noble-pcc consumer
./scripts/noble witness --help           # Standalone zero-compiler-dep noble-witness-check
./scripts/noble skill list               # List bundled AI agent skills
./scripts/noble mcp                      # Run untrusted JSON-RPC 2.0 stdio MCP server
```

Multi-stage pipelines are orchestrated as typed **Lattice Nickel DAGs** under [`workflows/`](workflows/) (`noble-rsi-campaign.ncl`, `noble-synth-rsi-fleet.ncl`, `noble-agent-firewall-e2e.ncl`, `anneal-certify-pipeline.ncl`, `generic-synth-spec-breaker.ncl`, `step3-build-admit-kvm.ncl`, `phase2-gatekeeper-package.ncl`).

### Byte Levenshtein (development benchmark, Linux x86-64)

Use `noble_distance` or `noble_distances` from [`levenshtein.h`](kernels/search/levenshtein.h) with the [bit-parallel kernel](kernels/search/levenshtein.nssa) or [rolling-row scalar kernel](kernels/search/levenshtein_scalar.nssa). The host accepts byte spans into a shared buffer, normalizes the shorter span first, and emits all `i < j` pairs in index order. Limit: 1,073,741,823 bytes per span. These kernels are not release-certified.

```sh
# After building noble-lower. Run from the repository root with Bun and Clang on PATH.
lattice import workflows/noble-levenshtein.ncl
lattice authority inspect noble-levenshtein
lattice run noble-levenshtein --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_LEV_OUT="$PWD/target/levenshtein-$$"
```

`NOBLE_LEV_OUT` must not already exist. Open `balls.html` in that directory for the animated comparison. The default is the 64-word batch (2,016 pairs, including allocation). The selector switches between ten local workloads and a separate transcription of [@t64_bv's timings](https://x.com/t64_bv/status/2131716689989702130). Local speeds are proportional to the reciprocal of median nanoseconds per pair. The C rows translate the paste; they are not binaries from the original language toolchain. The directory also contains four native libraries, compiler reports, raw samples and `report.json`.

The [scalar and Myers models](verification/gpu-lower/proofs/NobleByteLevenshtein.lean) and two packed Wagner–Fischer models attain minimum edit cost for **all finite byte strings** and preserve ordered all-pairs output with the shorter input first. [Pipeline](verification/gpu-lower/proofs/NoblePackedLevenshtein.lean) stores distances relative to the row index modulo four. [Blocks](verification/gpu-lower/proofs/NobleBlocksLevenshtein.lean) stores consecutive differences plus one. Both proofs cover 64-column updates, carries between words and partial final words.

The [Blocks benchmark entry](verification/levenshtein/blocks.nssa) is separate from the chart and release kernels. Compile it with `noble-lower compile-store-world-superopt --ssa verification/levenshtein/blocks.nssa --out-elf blocks.so --out-bin blocks.bin`. Its `noble_levenshtein_two` symbol uses `noble_lev_pair` with a fresh context per pair: two 64-bit byte offsets followed by `8 * (shorter_length + 1)` bytes of scratch.

Replay the algorithms with `bash scripts/verify-pqc-ci.sh --mode byte-levenshtein` using the pinned Lean 4.35 tools. All four models must agree on the [fixture](verification/levenshtein/corpus.lean) compiled into the [native benchmark](verification/levenshtein/bench.c).

For the exact Blocks image, [`valid_run`](verification/gpu-lower/proofs/NobleBlocksComplete.lean) proves that **every call meeting the [ABI preconditions](verification/gpu-lower/proofs/NobleBlocksMachine.lean)** reaches `RET` in the scalar x86-64 model within a derived fragment bound, restores the SysV callee-saved registers and returns the minimum edit cost in `RAX`. Checker acceptance is no longer a premise: `check_complete` proves that the checker accepts such a call and returns the same state as the plain machine. The bound counts decoded fragments, not cycles. This is not a proof of the compiler, host allocator or physical CPU, or a release certificate.

`--mode blocks-native` replays the embedded image. To also rebuild the benchmark and match all 3,660 bytes against the timed ELF's executable segment, run the [binding workflow](workflows/noble-blocks-native.ncl) with Bash, Python 3 and the pinned tools available:

```sh
lattice import workflows/noble-blocks-native.ncl
lattice authority inspect noble-blocks-native
lattice run noble-blocks-native --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_BLOCKS_OUT="$(mktemp -d)/blocks"
```

The superoptimized build of the [chart Myers kernel](kernels/search/levenshtein.nssa) has the same kind of result for its exact 1,917-byte image. [`valid_run`](verification/gpu-lower/proofs/NobleMyersComplete.lean) covers every call meeting the [ABI preconditions](verification/gpu-lower/proofs/NobleNativeMachine.lean), including `2048 + 40 * m` scratch bytes after the two offsets: the plain machine returns within `fragmentBound`, restores the callee-saved registers and returns the minimum edit cost in `RAX`. The regalloc build has a theorem with the same conclusion and an existential fuel bound (below); the scalar kernel has no native proof.

An untrusted [generator](verification/superopt/Generate.lean) writes the mechanical layer from the image bytes: the decoded fragments, one step equation per fragment and per-register and per-slot projections (3,675 lines). `--mode myers-native` regenerates both modules from the image and requires byte-identical output. Lean checks every generated equation, so a generator bug can stop the build but cannot weaken the theorem. The hand-written proof is 4,172 lines over 87 fragments (entry and exit paths, table setup, and one, two, and three or more pattern words), plus 765 lines of [Myers word lemmas](verification/gpu-lower/proofs/NobleMyersModel.lean) shared with the regalloc proof. The reusable machine and memory laws add 734 lines. Excluding its image module, the Blocks proof used 13,238 hand-written lines for 3,660 bytes: 3.6 lines per image byte, against 2.6 here (3.0 with the shared laws). The kernels and proof structures differ, so this is one data point, not a controlled comparison.

As for Blocks, `--mode myers-native` checks the embedded image. The [binding workflow](workflows/noble-myers-native.ncl) also rebuilds the kernel and matches all 1,917 bytes against the ELF's executable segment:

```sh
lattice import workflows/noble-myers-native.ncl
lattice authority inspect noble-myers-native
lattice run noble-myers-native --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_MYERS_OUT="$(mktemp -d)/myers"
```

The regalloc build of the same kernel (2,195 bytes, 613 instructions) has a [`valid_run`](verification/gpu-lower/proofs/NobleRegMyersComplete.lean) with the same conclusion, with two differences: the fuel is existential (some `N` for each call, with no closed-form bound), and `restored` no longer pins the final program counter. It is proved by translation validation rather than by reasoning about the image, and it is stated over a [machine that takes the call contract as data](verification/gpu-lower/proofs/NobleRegionMachine.lean): the caller's memory regions (base, size, writability, initial bytes) and the prologue's saved registers and frame size. Byte-levenshtein/v1 is one such [region call](verification/gpu-lower/proofs/NobleByteLevRegions.lean): the header read-only, scratch writable and unwritten, the input read-only. `compile-store-world-regalloc --out-locations` writes the parsed source program (schema `noble-store-world-locations/v2`), where each SSA slot is stored, which slots are live at every loop head, loop exit and the epilogue, and the saved registers and frame size. From that report the untrusted [generator](verification/superopt/Generate.lean) writes `NobleRegMyersSource`: the layout, the source as a `NobleBoundedBreakSem` term and the locations as hints. [`validate`](verification/gpu-lower/proofs/NobleNativeRefine.lean) checks the prologue and epilogue against the layout by effect, then runs the source and the image side by side with the [symbolic executor](verification/gpu-lower/proofs/NobleNativeSym.lean) and compares them at loop heads, loop exits and the epilogue; a wrong hint makes it return `false`. `validate_run` is proved once (3,443 lines in `NobleNativeRefine*`): if `validate` accepts and the source's own loads and stores stay inside the call's regions, every valid call returns the source's result with the frame restored. `validated` runs `validate` on this image by `decide +kernel`. What remains is a proof about the source program, not the binary: 2,451 lines (`NobleRegMyersSrc*`, on the kernel-independent rules of `NobleNativeSrc`) show it returns the edit distance with every access in bounds, using the shared Myers lemmas. They mention no register, frame offset or instruction, so a different allocation of the same source needs only a new `validated`. The superoptimized build's own location report carries the same source program, and `validate` accepts that image too once sums are normalized, so [`NobleSupMyersComplete`](verification/gpu-lower/proofs/NobleSupMyersComplete.lean) gives the superoptimized image the same conclusion from the same source proof (with existential fuel, beside the fragment-by-fragment proof above). The same validator, unchanged, accepts the regalloc build of [literal_find](kernels/search/literal_find.nssa) (1,026 bytes, a 72-byte read-only needle region and a read-only haystack whose length arrives in `rcx`, five nested loops, a 96-byte frame). Its [`find_run`](verification/gpu-lower/proofs/NobleLitFindComplete.lean) holds for every call with a 72-byte context and the haystack length in `rcx`: the image returns the source program's result with the frame restored. The source half, [`NobleLitFindSrc`](verification/gpu-lower/proofs/NobleLitFindSrc.lean), shows every load stays inside the two regions, on the same `NobleNativeSrc` rules; what the source computes (the first match) is not proved. `--mode regmyers-native` regenerates the three images' `Bytes` and `Source` modules byte-identically. The [binding workflow](workflows/noble-regmyers-native.ncl) also matches each rebuilt executable segment and requires each fresh location report to equal the committed one:

```sh
lattice import workflows/noble-regmyers-native.ncl
lattice authority inspect noble-regmyers-native
lattice run noble-regmyers-native --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_REGMYERS_OUT="$(mktemp -d)/regmyers"
```

The superopt decoder also reads 32-bit and 16-bit loads and stores, 32-bit register moves, `r12`-based operands and byte stores of `al`, `cl`, `dl` or `bl` without REX; the machine model reads and writes them at their width. Of the 64 kernels the superopt backend lowers, 41 decode completely (22 before). In the rest, the first unsupported instruction is `imul` with a 32-bit immediate (9), `rol` (8), 32-bit ALU (2), AVX2 (2) or `bswap` (2). Decoding is necessary for a native proof, not sufficient: the machine still assumes the Myers prologue (`rbx`, `r12`–`r15` and `rbp` pushed) and the Levenshtein call regions.

---

## 6. Documentation Map

- [`docs/QUICKSTART.md`](docs/QUICKSTART.md) — 60-second Consumer (zero Nix/Lean) & 5-minute Verifier/Agent onboarding guide
- [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) — Crisp 1-page honest scope card, limits, and adversarial tamper tests
- [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md) — Air-gapped SP 800-208 `H10×H10` release root ceremony & keyless BLAKE3 pin runbook
- [`examples/ff-consumer-demo/`](examples/ff-consumer-demo/) — Zero-dep C99 consumer demo (`noble_npkg.h` zero-copy `mmap` + CPUID dispatch) & `noble-embed` Rust example
- [`tools/noble-execd/README.md`](tools/noble-execd/README.md) — Portable zero-kernel-patch `.npkg` execution daemon (`noble-execd` + `binfmt_misc`)
- [`tools/noble-agent-firewall/`](tools/noble-agent-firewall/) — Standalone Verified AI Agent MCP Firewall enforcing `.npkg` policy bundles
- [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md) — Detailed architecture, integration status matrix, and roadmap
- [`docs/vault/`](docs/vault/) — Source-first Mneme Vault receipts (`02` 18 Never-Regress TCB invariants, `05` open boundaries, `06`–`29` full milestone & wave verification receipts, including [Wave 24 Zero-POSIX Core Receipts](docs/vault/29-wave24-zero-posix-core-freestanding-npkg-nostd-verify-firewall-ports-receipts.adoc))
- [`AGENTS.md`](AGENTS.md) — Agent operating rules, TCB invariants, and pinned toolchain reference

> **Canonical Docs Note:** `README.md`, `docs/SCOPE_CARD.md`, `docs/QUICKSTART.md`, `docs/KEY_CEREMONY.md`, `AGENTS.md`, and `docs/vault/` are the canonical documentation for active Noble (`Noble SSA` / `.nssa`). Concatenative Noble v0 (`specs/README.md`, `REVIEW.md`, legacy `proofs/m2..mc2`) is archived at git tag **`v0-final`** (`bf3f4403`).
