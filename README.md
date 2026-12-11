# Noble (`OnixResearch/noble-lang`)

**Noble** is an AI-authored, **BLAKE3 + Post-Quantum by Default** Proof-Carrying Code (PCC) substrate verified down to exact x86-64 machine bytes in **pure Lean 4.35** (`⊆ ["propext", "Classical.choice", "Quot.sound"]` — `0 sorryAx`, `0` native `bv_decide` / `native_decide` axioms), independently replayed across **three proof kernels** (`nanoda_bin` under strict `8 MiB` stack, `con-ron --verified`, and `leanchecker-paranoid --fresh`), and backed by a **Verus-verified `#![no_std]` TCB core** whose 3 production TCB modules are **100.0% Zero-Z3 Vermilion-verified** (`680/680` obligations).
**Humans freeze specs (`spec_id -> contract_id -> abi_id`)** via Dual-Spec Dossiers (`100%` mutation kill rate); AI agents write and optimize `.nssa` implementations and Lean proofs, while a minimal live Rust consumer (**`39,983` prod LOC** + `639` LOC `NobleBaseDefs.lean`) verifies exact machine bytes fail-closed.
Zero compiler trust, zero AI trust, zero runtime `dlopen`, zero classical Ed25519/RSA/ECDSA defaults — and zero keys needed when pinning BLAKE3 `spec_id` hashes directly.

**[60s / 5m Quickstart](docs/QUICKSTART.md)** · **[1-Page Honest Scope Card (`v0.1-alpha`)](docs/SCOPE_CARD.md)** · **[Zero-Dep C99 Demo](examples/ff-consumer-demo/)** · **[Portable `.npkg` Daemon](tools/noble-execd/README.md)** · **[Wave 18 Receipts](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc)**

> **`v0.1-alpha` Status:** **Benchmark, break, and embed in dev — do not guard production funds yet.** See [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) for supported targets (`x86_64-linux` native `.npkg` + `wasm32` playground), exact PQC/CT boundaries, dev LMS key status, and residual TCB assumptions.

### BLAKE3 + Post-Quantum by Default

- **Default Hash Everywhere (BLAKE3-256):** 4-layer content-addressed identity (`spec_id -> contract_id -> abi_id -> impl_cert`), `.npkg` container integrity & zero-copy `mmap` checks (`noble_npkg.h`), `BLAKE3SUMS` release checksums, portable verifier tool pinning, **and** self-hosted `noble_blake3_compress` (`427 B` `.text`, `8 B` stack, `54.89 ns/call`, `1.47×` faster than `clang 21.1.8 -O3 -march=native`) shipped directly inside the default `libnoble_crypto.npkg`.
- **Default Signatures & Post-Quantum Cryptography (Zero Classical Defaults):** NIST SP 800-208 `LMS/HSS-SHAKE256` (`LMS_SHAKE_M32_H5`/`H10` across `.npkg` manifests, detached dossier approvals, and `tools/noble-ship/` — zero Ed25519/RSA/ECDSA in default paths; keyless BLAKE3 `--pinned-spec-manifest` for zero-key verification), plus NIST FIPS 203 **ML-KEM-1024** and NIST FIPS 204 **ML-DSA-87** shipped in the default **14-symbol `libnoble_crypto.npkg` (`12,967 B` `.text`, `0 B` unverified RX, `264 B` max stack)**.

## Try Noble Now

### 60-Second Consumer (`x86_64-linux` — Zero Nix, Zero Lean, Zero Rust)

Verify and run the **14-symbol `libnoble_crypto.npkg`** (`12,967 B` `.text`, `0 B` unverified RX, `264 B` max stack, zero-copy BLAKE3-verified `mmap`, zero `dlopen`) — shipping self-hosted `noble_blake3_compress`, RFC 8439 ChaCha20-Poly1305 AEAD, NIST FIPS 203 ML-KEM-1024, and NIST FIPS 204 ML-DSA-87 — with a stock C compiler (`cc`/`clang`/`gcc`):

```sh
# Unpack the v0.1-alpha consumer bundle (or build locally via tools/noble-release/build-consumer-bundle.sh)
b3sum -c BLAKE3SUMS
tar -xzf noble-v0.1-alpha-x86_64-linux-consumer.tar.gz && cd noble-v0.1-alpha-x86_64-linux-consumer

# Verify libnoble_crypto.npkg, compile & run examples/ff-consumer-demo/demo.c, and confirm 1-bit tamper rejection:
./verify-and-run.sh

# Or verify 100% keyless by pinning expected BLAKE3 spec_id hashes directly (zero keys, zero ceremony):
./bin/noble-witness-check verify-npkg \
  --npkg lib/libnoble_crypto.npkg \
  --pinned-spec-manifest pins/spec-pins.json
```

### 5-Minute Verifier & Agent (`nix develop` or [`Dockerfile.verifier`](tools/noble-release/Dockerfile.verifier))

Replay live sandboxed Option B proofs (`bwrap` + `prlimit` + cBPF `seccomp` + all 3 independent kernels) and audit the TCB locally:

```sh
# Enter pinned Nix devShell (exports BLAKE3-pinned Lean 4.35 + nanoda_bin + con-ron + leanchecker-paranoid via $NOBLE_TOOLCHAIN_DIR)
nix develop

# Run 2.43s live sandboxed triple-kernel Option B replay (NobleBaseDefs-anchored)
cargo test --offline -p noble-pcc --test option_b_fast_delta_bench -- --nocapture

# Run full workspace tests, 10/10 static TCB hygiene gate, and honest TCB footprint report
./scripts/noble check && bun scripts/tcb-footprint-report.mjs
```

See [`docs/QUICKSTART.md`](docs/QUICKSTART.md) for full walkthroughs, OCI verifier setup, and `./scripts/noble mcp` / `skills/` agent integration.

> **Single Canonical Source of Truth (`M6`):** [`README.md`](README.md), [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md), [`docs/QUICKSTART.md`](docs/QUICKSTART.md), [`AGENTS.md`](AGENTS.md), and [`docs/vault/`](docs/vault/) are the canonical documentation for active Noble (`Noble SSA` / `.nssa`). Concatenative Noble v0 (`crates/noble-{kernel,contracts,wasm,cli,syndicate,ngraph*}`, [`specs/README.md`](specs/README.md), [`REVIEW.md`](REVIEW.md)) is archived at git tag **`v0-final`** (`bf3f4403`). Legacy milestone proofs under `proofs/m2..mc2` (historical `native_decide`) are archived pre-NSSA history strictly excluded from the canonical NSSA proof set (`verification/gpu-lower/proofs/`). The `.ncore` surface frontend is deprecated/retired — all verified hot paths are authored directly in pure `Noble SSA` (`.nssa`).

---

## 1. Architecture: 4-Layer Content-Addressed Identity & Zero-Trust Separation

Every specification, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3 layers (`nssa_merkle`, `sw_merkle_bridge`, `refinement_store`, `os_roles` v2 `SwImportId`, and `tools/noble-spec-dossier/`):

1. **`spec_id`** = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` — target- and ISA-agnostic behavioral spec, frozen via a Dual-Spec Dossier with `100%` mutation kill rate before implementation agents run.
2. **`contract_id`** = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` — portable capability/ownership/resource contract (sparse-grade invariant).
3. **`abi_id`** = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` — concrete calling convention, stack bound, and clobber contract.
4. **`impl_cert`** = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` — exact verified artifact binding.

Renaming variables, reformatting source, or moving files invalidates zero proofs. Untrusted compilers (`noble-lower`) and adapters (`tools/noble-mcp/`) NEVER author Lean theorem statements, proof tactics, or `ReleaseReceipt`s — `noble-pcc` owns statement generation, pins Lean sources/base closures in memory, enforces Option B confinement (`< 1 ms` pre-flight + `bwrap`+`prlimit`+`cBPF seccomp` + Merkle-pinned base & 3 standard axioms + triple-kernel replay), and checks exact loader-view ELF bytes from one immutable `LoaderImage`.

---

## 2. 9-Crate Rust Workspace (`#![forbid(unsafe_code)]`)

```text
noble-lang/
├── Cargo.toml                       # 9-crate workspace; workspace.lints.rust.unsafe_code = "forbid"
├── crates/
│   ├── noble-pcc-core/              # TRUSTED (Verus-verified #![no_std], 0 external deps, 13,532 prod LOC):
│   │                                #   ELF64 loader, interval/extent math (100% zero-Z3 Vermilion 680/680),
│   │                                #   4-level PVH page-table & OS boot audit (400/400 Verus, 0 errors)
│   ├── noble-ssa-ast/               # TRUSTED (LIVE Wave 18 cutover, 3,099 prod LOC, single dep: blake3):
│   │                                #   Minimal zero-codegen .nssa AST/parser, alpha-normalized BLAKE3 Merkle
│   │                                #   hashing, os_roles / SwImportId (replaces noble-ssa in Option B TCB)
│   ├── noble-pcc/                   # TRUSTED (Option-B-only TCB: 17,622 prod LOC, -84.3% from 112,171;
│   │                                #   ZERO dep on noble-ssa/noble-lower/noble-research/noble-pcc-legacy/noble-embed):
│   │                                #   LoaderImage, ReleaseChecker::certify, certify_option_b / _from_ssa,
│   │                                #   consumer-owned Option B statement builder (C1/C2), <1 ms pre-flight,
│   │                                #   bwrap+prlimit+cBPF seccomp sandbox, hardlinked VerifiedBaseOleanStage,
│   │                                #   VerifiedBaseExportCheckpoint, parallel triple-kernel runner, SP 800-208 LMS
│   ├── noble-witness-check/         # TRUSTED (standalone out-of-tree witness checker, 5,730 prod LOC;
│   │                                #   ZERO dep on noble-ssa/compiler/legacy/research/embed):
│   │                                #   verify-npkg (LMS or keyless --pinned-spec-manifest / --pinned-spec-id),
│   │                                #   verify-lms-manifest, verify-receipt, verify-package-so,
│   │                                #   verify-option-b-export (--ssa), self-disclosure
│   ├── noble-ssa/                   # OUTSIDE OPTION B TCB (28,748 prod LOC; replaced by noble-ssa-ast in W18):
│   │                                #   Full .nssa IR & utilities used only by noble-lower/research/pcc-legacy
│   ├── noble-pcc-legacy/            # LEGACY (66,985 prod LOC, one-way dep ON noble-pcc): outside Option B
│   │                                #   admission path; legacy Option A reflective verifiers, linkset & CLIs
│   ├── noble-research/              # UNTRUSTED (out of TCB): experimental GPU/MLIR/MLX/RWKV-7/LSP prototypes
│   ├── noble-lower/                 # UNTRUSTED (100% out of TCB): x86-64 StoreWorld/regalloc/AVX2 superopt
│   │                                #   emitters, Pure Noble OS PVH builder, generic --dossier blind pre-screener
│   │                                #   (`noble-synth-check`, 1-2 ms), PIC `.so` packager (`noble-package`)
│   └── noble-embed/                 # CONSUMER BOUNDARY: hash-addressed Rust embedding (`noble_bind_contract!`)
├── examples/
│   └── ff-consumer-demo/            # Zero-dep C99 consumer demo (noble_npkg.h mmap, BLAKE3 + RFC 8439 AEAD + ML-KEM/ML-DSA)
├── kernels/                         # Pure .nssa kernels: os/, crypto/ (BLAKE3 + RFC 8439 + CNSA 2.0), gatekeeper/
├── verification/gpu-lower/proofs/   # Pure Lean 4.35 semantics & proofs (zero committed .olean files)
├── skills/                          # 4 bundled AI agent skills (`./scripts/noble skill {list,show,install}`)
├── tools/
│   ├── noble-execd/                 # Portable zero-kernel-patch .npkg execution daemon & binfmt_misc handler (62.9 µs warm RPC)
│   ├── noble-release/               # Clean-room consumer bundle builder (tar.gz + BLAKE3SUMS), OCI Dockerfile.verifier, clean-room test
│   ├── noble-crypto-so/             # Default 14-symbol libnoble_crypto.npkg builder, KATs, & Zen 5 PROT_NONE fuzz harness
│   ├── noble-ship/                  # AI-to-Silicon pipeline signed with PQ SP 800-208 LMS_SHAKE_M32_H5 + BLAKE3 (0 classical sigs)
│   ├── noble-mcp/                   # UNTRUSTED zero-dep JSON-RPC 2.0 stdio MCP server (`101/101` gate)
│   ├── noble-spec-dossier/          # Frozen 4-layer Dual-Spec Dossiers (100% mutation kill) + Spec-Breaker
│   ├── noble-rsi-factory/           # Autonomous multi-round RSI campaign & Zen 5 screening harness
│   ├── noble-proof-oracle/          # Lean 4.35 theorem catalog & tactic diagnosis helper
│   ├── pqc-silicon-harness/         # Reproducible AMD Zen 5 PROT_NONE + poisoned-stack PQC silicon runner
│   └── noble-wasm-unikernel/        # Direct .nssa -> .wasm compiler & browser WASM unikernel (T2)
├── workflows/                       # Typed Lattice Nickel DAGs (`noble-rsi-campaign.ncl`, `anneal-certify-pipeline.ncl`,
│                                    #   `generic-synth-spec-breaker.ncl`, `step3-build-admit-kvm.ncl`, ...)
├── scripts/                         # `./scripts/noble` CLI dispatcher, Verus/Vermilion/hygiene/KVM gates
└── docs/                            # `QUICKSTART.md`, `SCOPE_CARD.md`, architecture, `tcb.lock`, & Mneme Vault (`docs/vault/`)
```

**Strict One-Way Live Option B TCB Dependency Graph** (enforced fail-closed in `docs/tcb.lock` + `cargo tree` + unit tests):
- `noble-pcc-core` (**TRUSTED, Verus `#![no_std]`, `13,532` prod LOC**; `3,962` prod LOC in 100% Zero-Z3 Vermilion core) → *(zero dependencies)*
- `noble-ssa-ast` (**TRUSTED, LIVE W18 cutover, `3,099` prod LOC**) → `blake3` *(only)*
- `noble-pcc` (**TRUSTED, Option-B-only TCB: `17,622` prod LOC**) → `noble-pcc-core`, `noble-ssa-ast`, `blake3`, `serde`, `serde_json` *(ZERO dep on `noble-ssa`, `noble-lower`, `noble-research`, `noble-pcc-legacy`, or `noble-embed`)*
- `noble-witness-check` (**TRUSTED, standalone CLI: `5,730` prod LOC**) → `noble-pcc`, `noble-pcc-core`, `noble-ssa-ast`, `blake3`, `serde`, `serde_json` *(ZERO dep on `noble-ssa`, compiler, legacy, research, or embed)*
- `noble-ssa` (**`28,748` prod LOC**), `noble-pcc-legacy` (**`66,985` prod LOC**), `noble-research`, `noble-lower`, `noble-embed` → strictly outside `noble-pcc` and `noble-witness-check`

### 2.1 Honest Total Option B Receipt-Dependency TCB Accounting (`H3` — Wave 18 Live Cutover)

Reproducible via **`bun scripts/tcb-footprint-report.mjs`** (machine-verified Rust production LOC excluding `#[cfg(test)]` + pinned Lean 4.35 base semantics LOC):

| TCB Layer | Scope | Prod LOC | Total LOC |
|---|---|---:|---:|
| `crates/noble-pcc/src/` | Option-B-only TCB consumer (hygiene ratchet `PCC_LOC_CEILING=17659`, `-84.3%` from `112,171`) | **17,622** | 34,347 |
| `crates/noble-pcc-core/src/` | Verus-verified `#![no_std]` core (`3,962` prod LOC in 100% Zero-Z3 Vermilion core) | **13,532** | 13,532 |
| `crates/noble-witness-check/src/` | Standalone Option B & `.npkg` witness verifier CLI (zero `noble-ssa` dep) | **5,730** | 5,771 |
| `crates/noble-ssa-ast/src/` | LIVE minimal zero-codegen AST/parser/Merkle/roles (`blake3` only; `-25,649` LOC vs `noble-ssa`) | **3,099** | 3,099 |
| **Total LIVE Option B Rust TCB** | `noble-pcc-core` + `noble-ssa-ast` + `noble-witness-check` + `noble-pcc` (**`-39.08%`** vs full `noble-ssa`) | **39,983** | — |
| `NobleBaseDefs.lean` | Pure definition-only Lean 4.35 minimal base semantics (`0` local imports, `2.43s` live 3-kernel replay) | **639** | 639 |
| `verification/gpu-lower/proofs/` | Full pinned Lean 4.35 base closure (7 core modules / 13-file transitive closure) | **48,183** / **73,532** | 48,183 / 73,532 |
| **Total Option B Receipt Dependency** | LIVE Rust + `NobleBaseDefs.lean` (**`-70.81%`**) / LIVE Rust + 7-mod / LIVE Rust + transitive Lean | **40,622** / **88,166** / **113,515** | — |
| *Separate Disclosure (Outside Option B)* | `crates/noble-ssa/src/` (`13` files) & `crates/noble-pcc-legacy/src/` (`29` files) | *28,748* / *66,985* | *36,318* / *123,744* |

External BLAKE3-pinned verifier binaries outside repo LOC (`lean 4.35.0`, `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`) and pinned `brittonr/vermilion` revision (`ce38109a2fa49adefa76c0305236d36d68dc96bf`) are recorded in [`flake.nix`](flake.nix) (`nix eval --offline .#verifierProvenance --json`) and verified portably via content-addressed BLAKE3 + directory hygiene across `$NOBLE_TOOLCHAIN_DIR` / `PATH` / Nix store in [`crates/noble-pcc/src/pcc_elf.rs`](crates/noble-pcc/src/pcc_elf.rs) and [`scripts/verify-vermilion-core.sh`](scripts/verify-vermilion-core.sh).

---

## 3. Headline Verified Results (Backed by Committed Vault Receipts)

Every metric below is traced to committed receipts in [`docs/vault/`](docs/vault/) and current `main`:

| Area | Artifact / Profile | Formal Verification & Empirical Parity | Receipt |
|---|---|---|---|
| **Live TCB Cutover & `2.43s` Delta Option B (`W18`)** | Live Rust TCB **`39,983` prod LOC** (`noble-pcc` **`17,622`**, `noble-ssa-ast` **`3,099`**, `0` `noble-ssa` dep) + `NobleBaseDefs.lean` (`639` LOC); hardlinked `VerifiedBaseOleanStage` (`61 ms`, `149×`), `VerifiedBaseExportCheckpoint` (`6.39×–7.70×`), `con-ron --verified --jobs=N` (`3.06×`) | **`2.43s`** end-to-end live hardened `bwrap`+`prlimit`+`seccomp` + all 3 independent kernels (`142×` faster than pre-W17 `346.5s`); `./scripts/check-tcb-hygiene.sh` `10/10` PASS, `cargo-octet check` `0` errors, `#![forbid(unsafe_code)]`, `0 #[allow]` across TCB, `docs/tcb.lock` enforced | [Vault 23](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc), [Vault 21](docs/vault/21-wave16-soundness-closure-carbon-gate-npkg-default-receipts.adoc), [Vault 22](docs/vault/22-wave17-exponential-self-improvement-swarm-receipts.adoc) |
| **14-Symbol Whole-Protocol `.npkg` & Symbolic Streaming (`∀ len < 2^62`)** | Default `libnoble_crypto.npkg`: **14 symbols**, **`12,967 B`** `.text`, **`0 B`** unverified RX, **`264 B`** max stack (`noble_blake3_compress`, `noble_aead_chacha20_poly1305_{seal,open}`, `noble_mlkem1024_core_pipeline`, `noble_mldsa87_verify_pipeline`, plus 9 fast SIMD/regalloc primitives) | `NobleStreamingLoopSem.lean` lifts the `1,024 B` cap (`∀ len < 2^62`, 4 HW-47/48 negative controls); `NobleWholeProtocolCryptoByteProof.lean` proves hash-linked `List LinkedCallee` protocols + instruction-derived `NobleCtLeakageByteSem` CT across all 3 kernels; `64 KiB` streaming AEAD at **`541.7–569.8 MB/s`** (`901` tamper zero-wipes), `11,449`+ Zen 5 `PROT_NONE` calls, `6/6` `verify-and-smoke.mjs` + Iroh QUIC hot-swap | [Vault 23](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc), [Vault 22](docs/vault/22-wave17-exponential-self-improvement-swarm-receipts.adoc) |
| **Self-Hosted `noble_blake3_compress` & 34-Node Lattice RSI** | `v2` AVX2+AVX-512VL (`427 B`, `8 B` stack, `0` `.rodata`, shipped in default `libnoble_crypto.npkg`) + `workflows/noble-rsi-campaign.ncl` (`34` nodes, `6` `Condition`, `3` `Merge`) + `tools/noble-proof-oracle/` | `NobleBlake3FastByteProof.lean` (`26` theorems, `0 sorryAx`, triple-kernel PASS: `nanoda_bin` `3,613` decls + `con-ron` `3,199` + `leanchecker-paranoid`); live AMD Zen 5 **`54.89–58.45 ns/call`** — **`1.47×` faster and `5.47×` smaller** than `clang 21.1.8 -O3 -march=native` (`2,337 B`, `80.69–85.91 ns`), `6,000` `PROT_NONE` calls + `65/65` `blake3::hash` parity; 1-bit rot bug auto-killed in `0.018 ms` and diagnosed by live Lean oracle | [Vault 23](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc) |
| **Portable Zero-Kernel-Patch `.npkg` Execution Daemon** | [`tools/noble-execd/`](tools/noble-execd/README.md) (`noble-execd` Unix-socket daemon + `noble-exec` `binfmt_misc` handler + `flake.nix` packages) | `#![forbid(unsafe_code)]`, `0 #[allow]`, `0` Octet errors; `O_NOFOLLOW` single-read + in-process `noble-witness-check` + atomic `0o500`/`fs-verity` cache + `LibraryAdmit` RPC; **`62.9 µs`** warm RPC median, `7/7` E2E PASS (incl. 5 tamper/wrong-pubkey controls) | [Vault 23](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc) |
| **100.0% Zero-Z3 Vermilion Core Verification (`M4`)** | All 3 production `noble-pcc-core` TCB modules: `extent_math` (`135/135`), `interval_math` (`307/307`), `elf64_loader` (`238/238`) | **`680/680` obligations (`100.0%`), `57/57` functions `#vrml_audit`-clean** strictly on `["propext", "Classical.choice", "Quot.sound"]` with **zero Z3** (`./scripts/verify-vermilion-core.sh`); pinned Verus (`400/400`, `0` errors) remains mandatory across all 9 modules | [Vault 14](docs/vault/14-wave5-audit-keccak-sub50k-tcb-vermilion-100pct-core-receipts.adoc) |
| **Option B + Compositional Linking (`H4`)** | `option_b_sandbox.rs`, `certify_option_b` façade, `option_b_linked_callee_proof.rs`, `BoundaryAuditLedger`, `skills/`, `tools/noble-mcp/` (`101/101` gate) | `< 1 ms` default-deny syntactic pre-flight gate (`E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX`), `bwrap`+`prlimit`+`cBPF seccomp` (`Seccomp: 2`), Merkle-pinned base + 3 standard axioms, parallel triple-kernel replay, LMS-signed `VerifiedSpecProfileManifest` or keyless `--pinned-spec-manifest` | [Vault 10](docs/vault/10-100x-ai-native-swarm-receipts.adoc), [Vault 13](docs/vault/13-wave4-audit-mldsa87-phase3-tcb-vermilion-elf64-100-receipts.adoc) |
| **RFC 8259 JSON MCP Gatekeeper & AVX2 Superopt** | `mcp_json_egress_gatekeeper.nssa` (`20,366 B`, `808 B` stack) + `X86_64RegAllocSuperoptSem.lean` (`43` theorems) | `1,567` dual-spec cases, `25/25` (`100%`) mutants killed, live triple-kernel `noble-pcc` + `5,000/5,000` Zen 5 parity + W^X hot-swap; `Subject::StoreWorldSuperopt` wired in `ReleaseChecker::certify` + `6,000/6,000` Zen 5 parity (`os_nvme_queue_v2_ai_b` `-53.9%` size / `2.19×` faster) | [Vault 10](docs/vault/10-100x-ai-native-swarm-receipts.adoc), [Vault 11](docs/vault/11-wave2-audit-cutover-tcb-diet-vermilion-receipts.adoc), [Vault 12](docs/vault/12-wave3-audit-tcb-slimming-mlkem-vermilion-receipts.adoc) |
| **Step 2 Composed NVMe & Step 3 Blind Cross-Family AI PVH** | `r5-hw-composed-authorized-nvme` (`6,623 B` unverified RX, `-88.58%`), `r5-hw-full` (`7,503 B` covered), `r5-hw-authorized-nvme-submit` (Candidate A `3,523 B` & blind AI Impl B `3,944 B` on identical frozen `noble-pcc`) | Verus `400/400` 4-level PT audit + triple-kernel Lean 4.35 (`NobleComposedNvmeAuthE2E`, `NobleNvmeQueueReflectiveSem`, `NobleGpuConnectedE2E`) + `6,000`-call `PROT_NONE` parity + `14/14` live post-admission QEMU KVM `ObservedRun` checks + crossed A/B negative controls | [Vault 06](docs/vault/06-step2-composed-auth-nvme-receipts.adoc), [Vault 07](docs/vault/07-step3-blind-ai-nvme-replacement-receipts.adoc), [Vault 08](docs/vault/08-step3b-phase2-optb-r5full-swarm-receipts.adoc) |
| **Pure-Noble Browser WASM Unikernel (`T2`)** | `tools/noble-wasm-unikernel/` (`nssa-to-wasm.mjs`) | Direct `.nssa -> .wasm` compilation, `NobleUnikernel.boot()` VM, terminable Web Worker peer isolation (`join/wasm-job-worker.mjs`) | [Vault 05](docs/vault/05-nssa2b-direction-and-open-boundaries.adoc) |

---

## 4. Honest Capability & Trust Boundaries

For the crisp 1-page summary, see **[`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md)**. Noble strictly separates **triple-kernel native-byte release proofs (`T1_NATIVE_BYTES`)** from **standalone prototypes**, **`T2`/`T3` tiers**, and **empirical `ObservedRun` hardware tests**:

1. **Shipping PVH Hardware & Scope Assumptions (`T1_NATIVE_BYTES`):**
   - Admitted PVH images carry explicit residual hardware/VMM assumptions: `HW_PVH_LOADER_INTEGRITY`, `HW_X86_MMU_WX_ENFORCEMENT` (Verus `audit_static_pvh_boot_image` verifies initial embedded boot mappings; one-shot BAR0 MMIO mapping is audited by `bridge_audit`), `HW_SINGLE_CORE_IF0_POLL_MODE`, and `HW_NVME_PCI_DMA_BOUNDARY` (hardware IOMMU isolation remains future work).
   - Step 3's parametric reflective profile currently parameterizes **Child 3 (`os_nvme_queue_v2*`)** inside the 5-node composed NVMe-auth root; children `0..2` remain pinned.
   - `NobleGpuConnectedE2E.lean` proves exact behavioral semantics for `op == 1` (CREATE), `op == 2` (COMPOSITE), OOB/denied guards, and invalid-op rejection on `os_gpu_compositor_exec`; `op == 3` / `op == 4` remain queued.
2. **Vermilion Zero-Z3 Core vs. Full 9-Module Verus Gate:**
   - All 3 production `noble-pcc` TCB modules (`extent_math`, `interval_math`, `elf64_loader`) are **100.0% zero-Z3 verified (`680/680` obligations, `57/57` functions `#vrml_audit`-clean)** in Vermilion. Across the remaining OS/PVH modules in `noble-pcc-core`, `sip_loader`, `cap_arena`, `mesh_proto`, `linear_ring`, and `ca_fs` are partially discharged while `pvh_pt_audit` remains in progress. **Pinned Verus (`400/400`, `0` errors) remains mandatory in CI for all 9 modules** until 100% clear `#vrml_audit`.
3. **Whole-Protocol Crypto Scope, Constant-Time, & `compilation_verified` vs. `spec_verified` (`M7` / `W18`):**
   - **`compilation_verified` vs. `spec_verified`:** `compilation_verified` proves exact x86-64 machine bytes refine the parsed `.nssa` program under pinned Lean semantics; `spec_verified` additionally proves refinement against a frozen behavioral specification bound to `spec_id`.
   - **Arbitrary-length RFC 8439 AEAD & Streaming:** `NobleStreamingLoopSem.lean` lifts the old `len <= 1,024` cap to `∀ len < 2^62` across ChaCha20, Poly1305, AEAD, and Keccak/SHA-3/SHAKE256. `NobleWholeProtocolCryptoByteProof.lean` proves hash-linked `noble_aead_chacha20_poly1305_seal` (unconditionally CT) and `noble_aead_chacha20_poly1305_open` (verify-then-decrypt with full-length tamper zero-wipe; CT proved **within each public accept/reject verdict class**).
   - **Composed PQC Core Pipelines:** `noble_mlkem1024_core_pipeline` and `noble_mldsa87_verify_pipeline` certify NTT + polynomial arithmetic + FO/verify gates with unconditional `NobleCtLeakageByteSem` CT proofs; full NIST FIPS 203/204 byte-encoding and rejection-sampling outer wrappers remain explicit next-wave work.
   - **Dev Keys in `v0.1-alpha`:** `v0.1-alpha` ships CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`); consumers who want zero-key verification should pin `spec_id` hashes directly via `--pinned-spec-manifest`.
   - **Option A vs. Option B Proof Scaling (`H4`):** Option A reflective certification (zero bespoke per-function Lean) governs general OS / `StoreWorld` `.nssa` services (`kernels/os/*.nssa`), while Option B permits untrusted producer-authored Lean proofs checked by the fixed small consumer for flagship crypto, SIMD, and concurrency kernels (see [`docs/nssa-roadmap.md`](docs/nssa-roadmap.md)).
4. **Untrusted Adapters & Pre-Production Prototypes (`T2`/`T3`):**
   - `tools/noble-mcp/server.mjs` is strictly untrusted (`trust_role: "untrusted-mcp-adapter"`), enforces repo-root path confinement and closed allowlists, and never mints `ReleaseReceipt`s or fabricates kernel claims.
   - `noble-pcc boundary-audit` and `noble-witness-check verify-receipt` perform strict offline structural verification (`admitted: false, live_replayed: false`) unless backed by live triple-kernel replay.
   - **`T2_PORTABLE_BYTECODE` (Browser WASM)** and **`T3_ACCEL_IR` (GPU/PTX/MLIR/MLX):** browser JITs and vendor drivers remain explicitly outside the Lean TCB.
5. **Timing Bounds & Empirical Evidence Discipline:**
   - Out-of-order x86-64 resource bounds are stated strictly in **modeled instructions/steps and static stack bytes** — never fake x86 cycle-WCET.
   - Live QEMU KVM and AMD Zen 5 `PROT_NONE` runs are classified strictly as `"evidence_class": "ObservedRun"` — never conflated with formal `ByteRefinement` or `ImageComposition` proof authority.

---

## 5. Developer Commands (`./scripts/noble` & Lattice DAGs)

```sh
# 1. Enter pinned Nix devShell (Rust toolchain, Lean 4.35 + triple kernels, Bun 1.3.10, b3sum, gcc/binutils)
nix develop

# 2. Build all 9-crate workspace release binaries
cargo build --locked --release --workspace --bins

# 3. Run full Rust workspace tests + 10/10 static TCB hygiene gate (noble-pcc prod_loc <= 17,659) + total TCB report
./scripts/noble check
bun scripts/tcb-footprint-report.mjs

# 4. Run pinned Verus proof gate (400/400) & pinned Vermilion zero-Z3 core gate (680/680)
./scripts/noble verus
./scripts/verify-vermilion-core.sh

# 5. Invoke trusted & untrusted CLIs, skills, and untrusted MCP server
./scripts/noble verify --help            # Trusted noble-pcc consumer
./scripts/noble witness --help           # Standalone zero-compiler-dep noble-witness-check
./scripts/noble boundary-audit --help    # Honest BoundaryAuditLedger offline/live auditor
./scripts/noble skill list               # List all 4 bundled AI agent skills
./scripts/noble mcp                      # Run untrusted JSON-RPC 2.0 stdio MCP server
./scripts/noble synth-check --dossier tools/noble-spec-dossier/dossiers/mcp-json-gatekeeper.v1.json \
  --ssa kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa --json
```

Multi-stage pipelines are orchestrated as typed **Lattice Nickel DAGs** under [`workflows/`](workflows/):
- [`workflows/noble-rsi-campaign.ncl`](workflows/noble-rsi-campaign.ncl) — 34-node autonomous multi-round RSI campaign (`noble_blake3_compress` promotion, fast-kill screening, live Lean proof oracle diagnosis, `.npkg` certification).
- [`workflows/anneal-certify-pipeline.ncl`](workflows/anneal-certify-pipeline.ncl) — AI-native Anneal+Noble boundary certification DAG (Spec-Breaker, MCP/skills, TCB hygiene, witness-check + `< 1 ms` pre-flight, Vermilion `680/680` zero-Z3 core → `Merge` → `Condition`).
- [`workflows/generic-synth-spec-breaker.ncl`](workflows/generic-synth-spec-breaker.ncl) — Spec-Breaker → parallel `noble-synth-check --dossier` → Pareto selection → `noble-pcc` triple-kernel verification.
- [`workflows/step3-build-admit-kvm.ncl`](workflows/step3-build-admit-kvm.ncl) — Parallel Candidate A / Blind AI B build → triple-kernel admission → post-admission QEMU KVM → cross-A/B negative controls.
- [`workflows/phase2-gatekeeper-package.ncl`](workflows/phase2-gatekeeper-package.ncl) — Dossier check → `noble-package` `.so` → manifest & StoreWorld sibling PCC verification.

---

## 6. Documentation Map

- [`docs/QUICKSTART.md`](docs/QUICKSTART.md) — 60-second Consumer (zero Nix/Lean) & 5-minute Verifier/Agent onboarding guide
- [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) — Crisp 1-page honest `v0.1-alpha` scope card, limits, and adversarial tests
- [`examples/ff-consumer-demo/`](examples/ff-consumer-demo/) — Zero-dependency C99 consumer demo using `noble_npkg.h` zero-copy `mmap`
- [`tools/noble-execd/README.md`](tools/noble-execd/README.md) — Portable zero-kernel-patch `.npkg` execution daemon (`noble-execd` + `noble-exec` `binfmt_misc`)
- [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md) — Detailed architecture, current Integration Status Matrix, and active AI-native roadmap
- [`docs/noble-workspace-split-audit.md`](docs/noble-workspace-split-audit.md) — Empirical LOC/module audit and phased workspace split plan
- [`docs/vault/`](docs/vault/) — Source-first Mneme Vault receipts (`02` 18 Never-Regress TCB invariants, `05` open boundaries, `06`–`09` PVH & PQC foundation, `10`–`24` Waves 1–19 receipts through live TCB cutover, `2.43s` delta replay, self-hosted BLAKE3, 14-symbol whole-protocol `.npkg`, and `noble-execd`)
- [`AGENTS.md`](AGENTS.md) — Agent operating rules, TCB invariants, and pinned toolchain reference
