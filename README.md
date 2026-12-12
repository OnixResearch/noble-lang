# Noble (`OnixResearch/noble-lang`)

**Noble** compiles small, security-critical kernels into reloc-free **`.npkg`** machine-code containers paired with byte-level **Lean 4.35** proofs checked by three independent proof kernels (`nanoda_bin` under a strict `8 MiB` stack, `con-ron --verified`, and `leanchecker-paranoid --fresh`).

No compiler trust, no dynamic linker, no `dlopen`, and no classical Ed25519/RSA/ECDSA signing defaults — consumers either verify exact BLAKE3 `spec_id` pins with zero keys or verify NIST SP 800-208 post-quantum HSS/LMS signatures.

- **Single-file `.npkg` container:** zero `DT_NEEDED`, zero `PT_INTERP`, zero relocations, zero `RUNPATH` stat storms, zero `dlopen` — direct `mmap(PROT_READ|PROT_EXEC)` via [`noble_npkg.h`](examples/ff-consumer-demo/), fat multi-ISA dispatch (`noble-pack` + `noble-embed`), SQLite metadata introspection (`noble-pack sql`), and zero-kernel-patch `binfmt_misc` execution (`tools/noble-execd/`, **`62.9 µs`** warm RPC).
- **Formally verified `#![no_std]` ELF64 loader-view parser ([`crates/noble-pcc-elf-core/`](crates/noble-pcc-elf-core/)):** **`2,703` prod LOC**, `#![forbid(unsafe_code)]`, `0` external Cargo dependencies, **100.0% Zero-Z3 Lean 4 Vermilion (`650/650` obligations across `extent_math`, `interval_math`, `elf64_loader`)** + pinned Verus verified — catching `PT_DYNAMIC` split-view and `PT_LOAD` physical aliasing bugs at admission time.
- **Pure Lean 4.35 triple-kernel native-byte proofs (`0 sorry`, `0 bv_decide`):** axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, with a reflective `ExecCert` proof engine (**`22.51×` proof-size collapse**, `214` LOC vs `4,817` LOC; **`0.886s`** live sandboxed triple-kernel Option B replay), multi-ISA `x86_64` + `aarch64` **`T1_NATIVE_BYTES`** fat `.npkg` proofs (`Aarch64Blake3ByteProof.lean` `448 B` ARMv8-A NEON BLAKE3 + `NobleReflectiveParseByteProof.lean` `291`-LOC HTTP/1.1 & DNS smuggling/loop gates), outperforming `clang 21.1.8 -O3 -march=native` on AMD Zen 5 (**`noble_blake3_compress` `1.47×` faster**, **`noble_utf8_validate_fast` `32.49×` faster** at `28.88 ns` / `141.8 GB/s`), and rejecting any 1-bit tamper before `PROT_EXEC`.
- **Minimal, zero-warning, zero-POSIX-core userland TCB (`bun scripts/tcb-footprint-report.mjs`):** **`8,841` prod LOC** of `#![no_std]` zero-POSIX core (`noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core`, compiled offline on `x86_64-unknown-none` & `aarch64-unknown-none`, plus strict freestanding C99 [`noble_npkg_core.h`](tools/noble-pack/include/noble_npkg_core.h) verified on `x86_64`/`aarch64`/`wasm32` via `./scripts/check-zero-posix.sh`); full LIVE Userland Option B Rust TCB = **`32,377` prod LOC** (`noble-pcc` `16,733 <= 16,733`, `cargo-octet check`: **`0` Findings, `0` Warnings, `0` Errors** across all 6 TCB crates) + `639` LOC `NobleBaseDefs.lean` (**`33,016` LOC**, `-76.87%`); optional PVH/OS extension `noble-pcc-core` (Verus **`455/455`**, all 8 default Vermilion core modules **100.0% Zero-Z3 `2,118/2,118`**) disclosed separately.

**[60s / 5m Quickstart](docs/QUICKSTART.md)** · **[1-Page Honest Scope Card](docs/SCOPE_CARD.md)** · **[Key Ceremony & Keyless Pins](docs/KEY_CEREMONY.md)** · **[Zero-Dep C99 Demo](examples/ff-consumer-demo/)** · **[Portable `.npkg` Daemon](tools/noble-execd/README.md)**

> **Honest Scope (`v0.1-alpha`):** **Benchmark, break, and embed in dev — do not guard production funds yet.** See [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) for supported targets (`x86_64-linux` native `.npkg` + `wasm32` playground), exact PQC/CT boundaries, dev vs. air-gapped `H10×H10` LMS key status, and residual hardware/OS/pinned-binary assumptions.

---

## Try Noble Now

### 60-Second Consumer (`x86_64-linux` — Zero Nix, Zero Lean, Zero Rust)

Verify and execute the **14-symbol `libnoble_crypto.npkg`** (`12,967 B` `.text`, `0 B` unverified RX, `264 B` max stack, zero-copy BLAKE3-verified `mmap`, zero `dlopen`) — containing self-hosted `noble_blake3_compress`, RFC 8439 ChaCha20-Poly1305 AEAD, NIST FIPS 203 ML-KEM-1024, and NIST FIPS 204 ML-DSA-87 — using any stock C99 compiler:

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

Renaming variables, reformatting source, or moving files invalidates zero proofs. Untrusted compilers (`noble-lower`) and adapters (`tools/noble-mcp/`) never author Lean theorem statements, proof tactics, or `ReleaseReceipt`s: `noble-pcc` owns statement generation, pins Lean sources and base closures in memory, enforces Option B confinement (`< 1 ms` pre-flight + `bwrap`+`prlimit`+`cBPF seccomp` + Merkle-pinned base + 3 standard axioms + parallel triple-kernel replay), and checks exact loader-view ELF bytes from one immutable `LoaderImage`.

---

## 2. 11-Crate Rust Workspace (`#![forbid(unsafe_code)]`, Zero-POSIX `#![no_std]` Core)

```text
noble-lang/
├── Cargo.toml                       # 11-crate workspace; workspace.lints.rust.unsafe_code = "forbid"
├── crates/
│   ├── noble-pcc-elf-core/          # TRUSTED ZERO-POSIX (Verus + 100% Zero-Z3 Vermilion #![no_std], 0 deps, 2,703 prod LOC):
│   │                                #   ELF64 loader-view parser, interval/extent math (650/650 Zero-Z3 obligations)
│   ├── noble-ssa-ast/               # TRUSTED ZERO-POSIX (#![no_std]+alloc, 3,098 prod LOC, single dep: blake3 pure):
│   │                                #   Minimal zero-codegen .nssa AST/parser, alpha-normalized BLAKE3 Merkle, os_roles
│   ├── noble-verify-core/           # TRUSTED ZERO-POSIX (#![no_std]+alloc, 3,040 prod LOC, blake3 pure + elf-core):
│   │                                #   Pure FIPS 202 / SP 800-208 LMS-HSS + .npkg v1/v2 binary container verifier
│   ├── noble-pcc/                   # TRUSTED (Option-B-only TCB: 16,733 prod LOC <= ceiling 16,733;
│   │                                #   ZERO dep on noble-ssa/noble-lower/noble-research/noble-pcc-legacy/noble-embed):
│   │                                #   LoaderImage, ReleaseChecker::certify, certify_option_b / _from_ssa,
│   │                                #   bwrap+prlimit+cBPF seccomp sandbox, BaseExportCheckpointCache,
│   │                                #   parallel triple-kernel runner, SP 800-208 LMS/HSS (pvh-audit optional feature)
│   ├── noble-witness-check/         # TRUSTED (standalone verifier CLI, 6,879 prod LOC; zero noble-ssa / PVH dep):
│   │                                #   verify-npkg (SP 800-208 LMS or keyless --pinned-spec-manifest v2 exact-code pins),
│   │                                #   verify-lms-manifest, verify-receipt, verify-package-so, verify-option-b-export
│   ├── noble-pcc-core/              # OPTIONAL PVH/OS EXTENSION (Verus 455/455 #![no_std], 11,207 prod LOC):
│   │                                #   4-level static-PVH page-table audit + 5 OS modules 100% Zero-Z3 Vermilion (1,468/1,468)
│   ├── noble-ssa/                   # OUTSIDE OPTION B TCB (28,748 prod LOC): full IR for lower/research/pcc-legacy
│   ├── noble-pcc-legacy/            # OUTSIDE OPTION B TCB (66,989 prod LOC): legacy Option A reflective CLIs
│   ├── noble-research/              # UNTRUSTED: experimental GPU/MLIR/MLX/RWKV-7/LSP prototypes
│   ├── noble-lower/                 # UNTRUSTED: x86-64/AVX2/AVX-512 emitters, PVH builder, noble-synth-check
│   └── noble-embed/                 # CONSUMER BOUNDARY: native single/fat .npkg Rust embedding (0 Octet findings)
├── examples/
│   └── ff-consumer-demo/            # Zero-dep C99 demo (noble_npkg.h mmap + CPUID/HWCAP fat dispatch) + Rust embed demo
├── kernels/                         # Pure .nssa kernels: os/, crypto/ (BLAKE3 + AEAD + FIPS 203/204), parse/, gatekeeper/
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

Reproducible via **`bun scripts/tcb-footprint-report.mjs`** (machine-counted Rust production LOC excluding `#[cfg(test)]` + pinned Lean 4.35 base semantics LOC):

| TCB Layer | Scope | Prod LOC | Total LOC |
|---|---|---:|---:|
| `crates/noble-pcc-elf-core/src/` | Verus + 100% Zero-Z3 Vermilion `#![no_std]` ELF64/interval/extent core (`0` external deps) | **2,703** | 3,019 |
| `crates/noble-ssa-ast/src/` | `#![no_std]` zero-POSIX `.nssa` AST/parser/Merkle/roles (`blake3` pure only) | **3,098** | 3,100 |
| `crates/noble-verify-core/src/` | `#![no_std]` zero-POSIX SP 800-208 LMS/HSS & `.npkg` v1/v2 binary verifier (`x86_64/aarch64-unknown-none`) | **3,040** | 3,550 |
| `crates/noble-witness-check/src/` | Standalone Option B / `.npkg` verifier CLI (zero `noble-ssa` & zero PVH-OS dep) | **6,803** | 6,845 |
| `crates/noble-pcc/src/` | Option-B-only TCB consumer (ratchet ceiling `16,733`, `-85.08%` from `112,171`; `pvh-audit` optional) | **16,733** | 33,583 |
| **Zero-POSIX `#![no_std]` Userland Core** | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` (`./scripts/check-zero-posix.sh`) | **8,841** | — |
| **Total LIVE Userland Option B / `.npkg` Rust TCB** | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` + `noble-witness-check` + `noble-pcc` (**`-53.24%`** vs pre-cutover) | **32,377** | — |
| `NobleBaseDefs.lean` | Pure definition-only Lean 4.35 minimal base semantics (`0` local imports) | **639** | 639 |
| `verification/gpu-lower/proofs/` | Full pinned Lean 4.35 base closure (7 core modules / 13-file transitive closure) | **48,183** / **73,532** | 48,183 / 73,532 |
| **Total Option B Receipt Dependency** | LIVE Userland Rust + `NobleBaseDefs.lean` (**`-76.87%`**) / + 7-mod / + transitive Lean | **33,016** / **80,560** / **105,909** | — |
| *Optional PVH/OS Extension* | `crates/noble-pcc-core/src/` (`7` files; Verus `455/455`, 5 OS modules 100% Zero-Z3; gated behind `pvh-audit`) | *11,207* | *12,115* |
| *Outside Option B Admission* | `crates/noble-ssa/src/` (`13` files) & `crates/noble-pcc-legacy/src/` (`29` files) | *28,748* / *66,989* | *36,318* / *123,755* |

External BLAKE3-pinned verifier binaries outside repo LOC (`lean 4.35.0`, `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`) are recorded in [`flake.nix`](flake.nix) (`nix eval --offline .#verifierProvenance --json`) and verified portably via content-addressed BLAKE3 in [`crates/noble-pcc/src/pcc_elf/toolchain.rs`](crates/noble-pcc/src/pcc_elf/toolchain.rs).

---

## 3. Verified Results (Backed by Committed Vault Receipts)

| Area | Artifact / Profile | Formal Verification & Empirical Parity | Receipt |
|---|---|---|---|
| **Userland TCB Split, Zero-Warning Audit & Reflective `ExecCert`** | Userland Rust TCB **`30,335` prod LOC** (`noble-pcc-elf-core` `2,703`, `noble-pcc` `17,654`) + `NobleBaseDefs.lean` (`639` LOC) = **`30,974` LOC (`-77.99%`)**; `NobleReflectiveExecCertSem.lean` + `NobleReflectiveCertDemo.lean` (`214` LOC) | **`22.51×` proof-size collapse** (`214` vs `4,817` LOC), **`0.886s`** live hardened `bwrap`+`prlimit`+`seccomp` triple-kernel Option B replay; `cargo-octet check` **`Status: clean` (`0` Findings, `0` Warnings, `0` Errors)** across all 5 TCB crates; **`0` open P0/P1/P2** Wave 22 red-team audit items | [Vault 28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Audit](docs/audit-wave22-redteam-report.md) |
| **Hostile-Input Parsers (`libnoble_parse.npkg`)** | `noble_utf8_validate_fast` (`506 B` AVX2, `8 B` stack), `http1_req_parse` (`89 B` CT RFC 9112 smuggling gate), `dns_wire_parse` (`85 B` CT RFC 1035 pointer-loop gate) + 3 frozen dossiers (`8/8 = 100%` mutants killed each) | `NobleParseFastByteProof.lean` + `291`-LOC `NobleReflectiveParseByteProof.lean` triple-kernel PASS + live Option B replay (`2.012s`); AMD Zen 5 4 KiB ASCII **`28.88 ns` (`141.8 GB/s`)** vs `clang 21.1.8 -O3 -march=native` `938.26 ns` = **`32.49×` faster than Clang**; `11,421` `PROT_NONE` calls (`0` mismatches) | [Vault 28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Vault 26](docs/vault/26-wave21-100x-swarm-tcb-split-reflective-fat-npkg-acvp-rsi-firewall-receipts.adoc) |
| **Crypto `.npkg`, Self-Hosted BLAKE3 & FIPS 203/204 ACVP** | 14-symbol `libnoble_crypto.npkg` (`12,967 B` `.text`, `0 B` unverified RX, `264 B` max stack) + `mlkem1024_acvp_codec`, `mldsa87_acvp_codec`, `blake3_streaming_tree` (`0..64 KiB` + `256 B` XOF) | `NobleBlake3FastByteProof.lean` (**`54.89 ns/call`**, **`1.47×` faster** & `5.47×` smaller than Clang), `NobleStreamingLoopSem.lean` (`∀ len < 2^62`), `NobleWholeProtocolCryptoByteProof.lean`, `NobleFipsAcvpCodecSem.lean` (triple-kernel PASS); **`8,299`** ACVP/streaming Zen 5 `PROT_NONE` calls (`32,119` across 14 kernels, `0` mismatches) | [Vault 26](docs/vault/26-wave21-100x-swarm-tcb-split-reflective-fat-npkg-acvp-rsi-firewall-receipts.adoc), [Vault 23](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc) |
| **Multi-ISA `x86_64` + `aarch64` `T1_NATIVE_BYTES` Fat `.npkg`** | `libnoble_crypto_fat.npkg` (`x86_64-avx512vl`, `x86_64-avx2`, **`aarch64-neon` `T1_NATIVE_BYTES`**, `wasm32`), `Aarch64Blake3ByteProof.lean` (`448 B` ARMv8-A NEON BLAKE3, `0 B` stack), `crates/noble-embed/` (`0` Octet findings), `tools/noble-execd/` | First true multi-ISA `x86_64` + `aarch64` **`T1_NATIVE_BYTES`** fat `.npkg`; triple-kernel PASS + live Option B receipt + `qemu-aarch64` KATs PASS; clean-room bundle **`5/5` PASS** (`bwrap+ro-bundle+env-i`); **`62.9 µs`** warm `noble-execd` RPC | [Vault 28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Vault 27](docs/vault/27-wave22-v1-closure-public-flake-fat-bundles-ceremony-vermilion-audit-receipts.adoc) |
| **8/8 Default Modules 100.0% Zero-Z3 Vermilion & Verus `455/455`** | All 8 default core modules across `noble-pcc-elf-core` (`extent_math`, `interval_math`, `elf64_loader`) + `noble-pcc-core` (`ca_fs`, `cap_arena`, `linear_ring`, `mesh_proto`, `sip_loader`) + `pvh_pt_audit` | **`2,118/2,118` (100.0%)** Zero-Z3 pure Lean 4 Vermilion obligations (`194/194` functions `#vrml_audit`-clean, `0` failures, `0` Z3 on pinned `vermilion@e73578c7`) + pinned Verus **`455/455` (`0` errors)** across all modules | [Vault 28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Vault 27](docs/vault/27-wave22-v1-closure-public-flake-fat-bundles-ceremony-vermilion-audit-receipts.adoc) |
| **Verified AI Agent MCP Firewall & Air-Gapped HSS Ceremony** | [`tools/noble-agent-firewall/`](tools/noble-agent-firewall/) (`0` unsafe, `0 #[allow]`, `0` Octet errors) + [`tools/noble-human-signer/`](tools/noble-human-signer/) (`ceremony-init`/`delegate`/`sign-artifact`/`verify`) | **`16/16`** adversarial MCP firewall E2E (`.npkg` SP 800-208 LMS/keyless policy bundles, strict duplicate-key JSON rejection, zero-ReDoS egress filter, BLAKE3 audit log); `H10×H10` / `H10×H5` ceremony with monotonic `state.json` + hash-chained `leaf_journal.ndjson` anti-reuse guard | [Vault 26](docs/vault/26-wave21-100x-swarm-tcb-split-reflective-fat-npkg-acvp-rsi-firewall-receipts.adoc), [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md) |
| **PVH Unikernel NVMe Composition & Browser WASM (`T2`)** | Composed PVH NVMe-auth images (`6,623 B` unverified RX, `-88.58%`; blind cross-family AI replacement) + `tools/noble-wasm-unikernel/` | Verus 4-level PT audit + triple-kernel Lean 4.35 + `6,000`-call `PROT_NONE` parity + `14/14` live QEMU KVM `ObservedRun` checks; direct `.nssa -> .wasm` browser VM | [Vault 06](docs/vault/06-step2-composed-auth-nvme-receipts.adoc), [Vault 07](docs/vault/07-step3-blind-ai-nvme-replacement-receipts.adoc), [Vault 05](docs/vault/05-nssa2b-direction-and-open-boundaries.adoc) |

---

## 4. Honest Capability & Trust Boundaries

For the crisp 1-page summary, see **[`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md)**. Noble strictly separates **triple-kernel native-byte release proofs (`T1_NATIVE_BYTES`)** from **`T2`/`T3` tiers** and **empirical `ObservedRun` silicon tests**:

1. **Signing Keys (`v0.1-alpha` Tarball vs. Air-Gapped `H10×H10` Ceremony):** The pre-built `v0.1-alpha` consumer tarball ships CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`) for testing. Operators ready for production key custody should run the air-gapped SP 800-208 `H10×H10` root ceremony in [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md), or use 100% keyless BLAKE3 pinning (`--pinned-spec-manifest pins/spec-pins.json`).
2. **Target Coverage:** Shipping verified native `.npkg` machine bytes target `x86_64-linux` (`AVX2`, `BMI1`, `AVX-512VL`) across all 14 crypto + 3 parser kernels, plus **`aarch64-neon` `T1_NATIVE_BYTES`** for `noble_blake3_compress` (`448 B`, `0 B` stack, triple-kernel verified in `Aarch64Blake3ByteProof.lean` and shipped in `libnoble_crypto_fat.npkg`); full `aarch64` coverage for AEAD/ML-KEM/ML-DSA and macOS Mach-O lowering remain on the roadmap.
3. **`compilation_verified` vs. `spec_verified` & Constant-Time Scope:** `compilation_verified` proves exact machine bytes refine parsed `.nssa`; `spec_verified` additionally binds a frozen behavioral `spec_id`. `noble_aead_chacha20_poly1305_open` constant-time holds within each public accept/reject verdict class (not across accept vs. reject).
4. **Vermilion Zero-Z3 Core vs. Full Verus Gate:** All **8/8 default Vermilion core modules** (`noble-pcc-elf-core`: `extent_math`, `interval_math`, `elf64_loader`; `noble-pcc-core`: `ca_fs`, `cap_arena`, `linear_ring`, `mesh_proto`, `sip_loader`) are **100.0% Zero-Z3 pure Lean 4 Vermilion-verified (`2,118/2,118`, `194/194` functions `#vrml_audit`-clean)** on pinned `vermilion@e73578c7`. Static-PVH `pvh_pt_audit` and full crate proofs are additionally gated by mandatory pinned Verus (**`455/455`**, `0` errors).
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

# 4. Run pinned Verus gate (455/455) & Zero-Z3 Vermilion core gate (8/8 modules, 2,118/2,118)
./scripts/noble verus
./scripts/verify-vermilion-core.sh

# 5. Trusted CLIs, agent firewall, ceremony tool, and untrusted MCP server
./scripts/noble verify --help            # Trusted noble-pcc consumer
./scripts/noble witness --help           # Standalone zero-compiler-dep noble-witness-check
./scripts/noble skill list               # List bundled AI agent skills
./scripts/noble mcp                      # Run untrusted JSON-RPC 2.0 stdio MCP server
```

Multi-stage pipelines are orchestrated as typed **Lattice Nickel DAGs** under [`workflows/`](workflows/) (`noble-rsi-campaign.ncl`, `noble-synth-rsi-fleet.ncl`, `noble-agent-firewall-e2e.ncl`, `anneal-certify-pipeline.ncl`, `generic-synth-spec-breaker.ncl`, `step3-build-admit-kvm.ncl`, `phase2-gatekeeper-package.ncl`).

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
