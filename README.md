# Noble (`OnixResearch/noble-lang`)

> [!WARNING]
> **Research Preview:** Noble is an active **research preview** exploring proof-carrying machine-code containers (`.npkg`), minimal `#![no_std]` proof replay, and multi-target formal refinement. It is **not** a production-hardened release; container formats, CLIs, and proof coverage are under active research and carry explicit non-dischargeable residual assumptions. See the **[1-Page Honest Scope Card](docs/SCOPE_CARD.md)** and the **[Proof Claims & Release Evidence Audit](docs/vault/37-proof-claims-and-release-evidence.adoc)** before relying on any artifact.

**Noble** compiles small kernels (`.nssa`) into reloc-free **`.npkg`** machine-code containers. Its proof checker replays **Lean 4.35** exports with `nanoda_bin` (strict `8 MiB` stack), `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.

Hosted consumers authenticate code with v2 BLAKE3 symbol and offset pins (`noble-pinned-spec-manifest/v2`) or a pinned NIST SP 800-208 LMS/HSS key. The `#![no_std]` Rust core supports whole-text pins and LMS/HSS signatures. **Package authentication or structural inspection is not proof replay.** A `spec_id` alone does not identify executable code, and replay establishes only the selected theorem. See the [proof audit](docs/vault/37-proof-claims-and-release-evidence.adoc).

- **Single-file `.npkg` v3 container, Minimal Admitter & Stage0 C89 full CIC checker:** zero `DT_NEEDED`, zero `PT_INTERP`, zero relocations, zero `dlopen` — direct `mmap(PROT_READ|PROT_EXEC)` via [`noble_npkg.h`](examples/ff-consumer-demo/) with unconditional `#![no_std]` `NoStdLeanKernel` CIC replay (`1.485 ms` / 14 symbols; DAG-parallel `Schedule::Chaos` parity & read-only `noble-witness-check --show` audit view) + mandatory consumer statement binding, fat multi-ISA dispatch (`x86_64` / `aarch64` / `riscv64`), standalone minimal `#![no_std]` admitter facade ([`tools/noble-pcc-self/`](tools/noble-pcc-self/), `1,477` prod LOC `< 1,500`, backed only by `noble-pcc-elf-core` + self-hosted `.nssa` admitter kernels), freestanding zero-libc ISO C89 Stage0 full CIC checker ([`tools/noble-stage0-check/`](tools/noble-stage0-check/), **`stage0_cic.c`**: `77,776 B` `.text`, `nm -u` = `0`, `150/150` ASAN/UBSAN, `18/18` CIC parity vs `NoStdLeanKernel`), and zero-kernel-patch `binfmt_misc` / sub-2 ms AI `eval()` execution ([`tools/noble-execd/`](tools/noble-execd/README.md), `AgentEvalRuntime`: `1.461 ms` cold / `8.486 µs` warm / `3/3` tamper rejection).
- **Verus `#![no_std]` TCB core (`2,366` verified, `0` errors):** `cargo xtask verify-verus` verifies **2,366 items** (`0` errors, `13` pinned closure artifacts, **`699/699`** named obligations, **`654`** `spec_fns`, **`394`** `pub const`s, strict `verus-ast-audit` `0` truncated pins / `0` cfg bypasses; **`49/49`** Verus/Vermilion modules) across `noble-pcc-elf-core` (`33` modules, incl. FastVC `vc_cert_checker_core` & Verus-proved open-addressing `KExprArena` in `lean_kernel_arena_core.rs`) and `noble-pcc-core` (`16` modules), alongside the A6 `plain-way` differential CI gate (`plain_way_diff_gate.rs`) and zero-cost `UnfoldObserver`.
- **Multi-ISA LAP, FastVC, CFG/RegAlloc Validator, Direct `NLD1`, Oracle & Lean 4.35 Suite:** Bidirectional Adapted LAP across `x86_64`, `aarch64`, and `riscv64` (`lap-constructor-audit`: `x86 47/47`, `a64 58/58`, `0` violations), pure-Rust WASM emitter + Verus `wasm_interp_core` (`T2_PORTABLE_BYTECODE`), live Lattice ECP5 P&R + bitstream-decompilation formal equivalence (`T1_RTL_HARDWARE`, [`workflows/noble-rtl-equiv.ncl`](workflows/noble-rtl-equiv.ncl)), Goldilocks batched-FRI ZK-AIR ([`NobleZkAirSem.lean`](verification/gpu-lower/proofs/NobleZkAirSem.lean)), FastVC ([`NobleFastVcSound.lean`](verification/gpu-lower/proofs/NobleFastVcSound.lean)), e-graph MIR superopt + AVX2 ([`NobleNativeRefineExt3.lean`](verification/gpu-lower/proofs/NobleNativeRefineExt3.lean)), equation-based CFG & RegAlloc witness validator ([`NobleCfgRegAllocValid.lean`](verification/gpu-lower/proofs/NobleCfgRegAllocValid.lean), triple-kernel verified), Direct Lean 4.35 → `NLD1` exporter ([`tools/noble-nld1-export/`](tools/noble-nld1-export/), standalone untrusted `0` TCB LOC, forward-only `BaseProfileAllowlist`), isolated non-TCB x86-64 differential oracle ([`tools/x86-oracle-ci/`](tools/x86-oracle-ci/), `0` TCB LOC, `manual`-only lock, `948/948` insns), and **`238`** `.lean` files (`lean-core-uniqueness`: **`391`** unique active core types, `0` violations; triple-kernel Lean 4.35 `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`, `0` native axioms).
- **Zero-POSIX core, Hygiene & Mantle / `spec_id` Store:** **`104,044`** prod LOC of Zero-POSIX `#![no_std]` userland core (`noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core`), `cargo xtask check-zero-posix` **`7/7` PASS**, `cargo xtask check-tcb-hygiene` **`16/16` PASS** (`noble-pcc` `16,394 <= 16,396` prod LOC, incl. Gate 15 Lean anti-bypass/import-graph & Gate 16 docs-sync), `cargo xtask check-public-release`, `check-tcb-rule-ledger` **`0` errors**, `diff-fuzz-5-verifiers` **`250/250` PASS** (`0` divergences), and [`noble-store-core`](crates/noble-store-core/) + [`noble-iroh-store`](tools/noble-iroh-store/) Mantle (`Snix` + `Casita`) compatibility with `VerifiedLeafAsm` `spec_market` attachment, compositional `.nsto` DAG stack/CT composition, refinement subtyping edges, and `bao-tree` incremental streaming verification. Live TCB LOC is audited via `cargo run --offline -p noble-ci-gates -- tcb-footprint-report` (or `noble tcb-footprint`).

**[60s / 5m Quickstart](docs/QUICKSTART.md)** · **[1-Page Honest Scope Card](docs/SCOPE_CARD.md)** · **[Key Ceremony & Keyless Pins](docs/KEY_CEREMONY.md)** · **[Zero-Dep C99 Demo](examples/ff-consumer-demo/)** · **[Portable `.npkg` Daemon](tools/noble-execd/README.md)** · **[Pass-3 (`v1.0`) Audit](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc)** · **[Pass-4 (`v2.0`) Swarm Audit](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc)**

> **Audit & Scope Snapshot (Pass-3 & Pass-4 Red-Team Re-Audits: `0` Open P0, `0` Open P1):** Validated via [`workflows/noble-v1-release-gate.ncl`](workflows/noble-v1-release-gate.ncl), [`workflows/noble-minimal-tcb.ncl`](workflows/noble-minimal-tcb.ncl), and [`workflows/noble-spec-superopt-market.ncl`](workflows/noble-spec-superopt-market.ncl). See [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) for supported targets (`x86_64`, `aarch64`, `riscv64` `.npkg` v3 + `wasm32` `T2_PORTABLE_BYTECODE` + Lattice ECP5 `T1_RTL_HARDWARE`), mandatory consumer statement binding, `DEV_CI_LMS_PUBKEY_BLAKE3` fail-closed rejection, air-gapped `H10×H10` LMS key ceremony, and all non-dischargeable `ResidualAssumption` disclosures (physical CPU/FPGA silicon, microarchitectural side channels, Linux kernel, pinned external verifier binaries, browser JITs).

> [!IMPORTANT]
> **Auditing Noble: Minimal TCB vs. Experimental Quarantine**
> - **Minimal Auditable TCB (Start Here):**
>   - [`tools/noble-stage0-check/`](tools/noble-stage0-check/) — Freestanding zero-libc ISO C89 `.npkg` v1–v3 + full iterative CIC typechecker (`stage0_cic.c`: `77,776 B` `.text`, `nm -u = 0`, `150/150` ASAN/UBSAN, `18/18` CIC parity).
>   - [`tools/noble-pcc-self/`](tools/noble-pcc-self/) — Minimal standalone `#![no_std]` `.npkg` v3 admitter facade (`1,477` prod LOC `< 1,500`, backed solely by `noble-pcc-elf-core`).
>   - [`crates/noble-pcc-elf-core/`](crates/noble-pcc-elf-core/) (`47,295` prod LOC, Verus-verified `#![no_std]`, `0` external deps) & [`crates/noble-verify-core/`](crates/noble-verify-core/) (`49,983` prod LOC, `#![no_std]` zero-POSIX verifier & `NoStdLeanKernel`).
>   - Full hosted Option B replay adds [`crates/noble-ssa-ast/`](crates/noble-ssa-ast/) (`6,766`), [`crates/noble-witness-check/`](crates/noble-witness-check/) (`15,480`), and [`crates/noble-pcc/`](crates/noble-pcc/) (`16,394 <= 16,396`) = **`135,918`** live Rust prod LOC (`cargo run --offline -p noble-ci-gates -- tcb-footprint-report`).
> - **Untrusted Compiler & Offline Tooling (Outside Soundness TCB):** [`crates/noble-lower/`](crates/noble-lower/), [`crates/noble-ssa/`](crates/noble-ssa/), [`crates/noble-isa-lap/`](crates/noble-isa-lap/), [`tools/noble-nld1-export/`](tools/noble-nld1-export/) (`0` TCB LOC), and [`tools/x86-oracle-ci/`](tools/x86-oracle-ci/) (`0` TCB LOC, `replaces_silicon_fuzzing=false, replaces_lean_proofs=false`). Bugs here can fail builds or emit rejected proofs, never forge admission.
> - **Experimental Research Quarantine (Outside TCB & Outside Release Gate):** [`crates/noble-research/`](crates/noble-research/) houses exploratory GPU/MLIR/MLX/RWKV-7/LSP prototypes. Zero TCB crates depend on it.

---

## Try Noble Now

### 60-Second Consumer (`x86_64-linux` — Zero Nix, Zero Lean, Zero Rust)

Verify and execute the **14-symbol `libnoble_crypto.npkg`** (`12,967 B` `.text`, `0 B` uncovered RX, `264 B` max stack, zero-copy BLAKE3-verified `mmap`, zero `dlopen`) — containing self-hosted `noble_blake3_compress`, RFC 8439 ChaCha20-Poly1305 AEAD, NIST FIPS 203 ML-KEM-1024, and NIST FIPS 204 ML-DSA-87 — using any stock C99 compiler:

```sh
# Unpack the consumer bundle (or rebuild locally via `cargo xtask build-consumer-bundle`)
b3sum -c BLAKE3SUMS
tar -xzf noble-v0.1-alpha-x86_64-linux-consumer.tar.gz && cd noble-v0.1-alpha-x86_64-linux-consumer

# Verify libnoble_crypto.npkg, compile & run demo.c, and confirm 1-bit tamper rejection before PROT_EXEC:
./verify-and-run.sh

# Or verify keyless against exact per-symbol code pins (spec_id + code BLAKE3 + exec_offset; zero keys):
./bin/noble-witness-check verify-npkg \
  --npkg lib/libnoble_crypto.npkg \
  --pinned-spec-manifest pins/spec-pins.json
```

### 5-Minute Verifier (`nix develop`, Unified `noble` CLI, or [`Dockerfile.verifier`](tools/noble-release/Dockerfile.verifier))

Replay live OS-sandboxed Option B proofs (`bwrap` + `prlimit` + cBPF `seccomp` + all 3 independent proof kernels), validate frozen wire/container schemas, and inspect the TCB footprint directly:

```sh
# Enter pinned Nix devShell (exports BLAKE3-pinned Lean 4.35 + nanoda_bin + con-ron + leanchecker-paranoid)
nix develop

# Run unified `noble` CLI (version, 9/9 frozen schema golden self-check, read-only .npkg inspection, manifest check)
cargo run --offline -p noble-tools --bin noble -- version --json
cargo run --offline -p noble-tools --bin noble -- schemas --json

# Run pure-sandbox Nix flake checks (Lean triple-kernel master, universal, PQC CNSA 2.0, LAP, AArch64, RV64, VCGen & v2 modules)
nix flake check --offline -L

# Run live hardened triple-kernel Option B replay (0.886s reflective / 1.29s ExecCert demo)
cargo test --offline -p noble-pcc --test option_b_reflective_cert_bench -- --nocapture

# Run 16/16 static TCB hygiene & docs-sync gate, 7/7 Zero-POSIX gate, Schema Freeze v1 suite & live TCB footprint report
cargo xtask check-tcb-hygiene
cargo xtask check-zero-posix
cargo test --offline -p noble-verify-core --test schema_freeze_v1
cargo run --offline -p noble-ci-gates -- tcb-footprint-report
```

See [`docs/QUICKSTART.md`](docs/QUICKSTART.md) for OCI verifier container commands, Mantle store (`Snix` + `Casita`) chunked proof dedup, fat multi-ISA `.npkg` inspection, and `noble-embed` Rust usage.

---

## 1. Architecture: 4-Layer Content-Addressed Identity & Zero-Trust Separation

Every specification, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3-256 layers (`nssa_merkle`, `sw_merkle_bridge`, `refinement_store`, `os_roles` v2 `SwImportId`, and [`crates/noble-spec-dossier/`](crates/noble-spec-dossier/)):

1. **`spec_id`** = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` — target- and ISA-agnostic behavioral spec, frozen via a Dual-Spec Dossier with `100%` mutation kill rate before implementation agents run.
2. **`contract_id`** = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` — portable capability, ownership, and resource contract.
3. **`abi_id`** = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` — concrete calling convention, stack bound, and clobber contract.
4. **`impl_cert`** = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` — exact verified machine-code binding.

For StoreWorld, `certify_option_b_from_ssa` constructs the expected statement from parsed `.nssa` and exact artifact bytes. It requires a witness that the same entry predicate is satisfiable under the signed stack bound. `compilation_verified` establishes translation; `spec_verified` additionally requires result equality with the pinned specification. Generic theorem replay is only `statement_checked`.

The bundle builder transports evidence, not proof authority. `authenticated_unreplayed` means the code was authenticated; `statement_checked_unadmitted` means the submitted exports also replayed. Neither authorizes a proof slot. To certify the individual contracts of every symbol, supply independently trusted profiles, programs and exports to `noble_witness_check::option_b::certify_npkg_store_world` (or use `noble-witness-check certify-native-refine` with compiled-in Merkle pins). A missing receipt, an unmatched symbol, or a digest mismatch stops certification.

---

## 2. 17-Member Rust Workspace (`#![forbid(unsafe_code)]`, Zero-POSIX `#![no_std]` Core)

```text
noble-lang/
├── Cargo.toml                       # 17-member workspace (16 crates + xtask); workspace.lints.rust.unsafe_code = "forbid"
├── crates/
│   ├── noble-pcc-elf-core/          # TRUSTED ZERO-POSIX (#![no_std], 0 deps, 47,295 prod LOC, 35 files):
│   │                                #   Verus-verified ELF64/RV64 loader-view, .npkg v1-v3, #![no_std] CIC kernel &
│   │                                #   open-addressing KExprArena, BLAKE3, SP 800-208 LMS/HSS, FastVC, 7 tcb_parsers/* & W^X
│   ├── noble-ssa-ast/               # TRUSTED ZERO-POSIX (#![no_std]+alloc, 6,766 prod LOC, single dep: blake3 pure):
│   │                                #   Minimal zero-codegen .nssa AST/parser, alpha-normalized BLAKE3 Merkle, os_roles
│   ├── noble-verify-core/           # TRUSTED ZERO-POSIX (#![no_std]+alloc, 49,983 prod LOC, blake3 pure + elf-core):
│   │                                #   Pure FIPS 202 / SP 800-208 LMS-HSS, .npkg v1/v2/v3 verifier, #![no_std] Lean kernel,
│   │                                #   BaseProfileAllowlist, Option B DAG C1 auditor, VC/refine pipeline & schema freeze v1
│   ├── noble-witness-check/         # TRUSTED (standalone verifier CLI, 15,480 prod LOC, 21 files; zero noble-ssa/PVH dep):
│   │                                #   verify-npkg (LMS or keyless --pinned-spec-manifest v2), --show read-only audit view,
│   │                                #   DAG-parallel NoStdLeanKernel, certify-native-refine, verify-lms-manifest, verify-receipt
│   ├── noble-pcc/                   # TRUSTED (Option-B-only TCB: 16,394 prod LOC <= ceiling 16,396;
│   │                                #   ZERO dep on noble-ssa/noble-lower/noble-research/noble-embed):
│   │                                #   LoaderImage, ReleaseChecker::certify, certify_option_b / _from_ssa,
│   │                                #   bwrap+prlimit+cBPF seccomp sandbox, BaseExportCheckpointCache,
│   │                                #   parallel triple-kernel runner, SP 800-208 LMS/HSS (pvh-audit optional feature)
│   ├── noble-pcc-core/              # OPTIONAL PVH/OS EXTENSION (#![no_std], 20,334 prod LOC, 17 files):
│   │                                #   Verus-verified 4-level static-PVH page-table audit + 15 OS/daemon/ceremony modules
│   ├── noble-store-core/            # ZERO-POSIX STORE CORE (#![no_std]+alloc + std MantleFsStore adapter):
│   │                                #   Mantle (Snix + Casita) compat, castore chunked dedup, .nsto DAG stack/CT & VerifiedLeafAsm market
│   ├── noble-isa-lap/               # UNTRUSTED: pure bidirectional x86-64/AVX2/AVX-512 + AArch64 Adapted LAP codec
│   ├── noble-ssa/                   # OUTSIDE OPTION B TCB (29,614 prod LOC): full IR for lower/research
│   ├── noble-lower/                 # UNTRUSTED: x86-64/AVX2/AVX-512 + AArch64 + RV64 + WASM + ZK-AIR emitters, superopt, PVH
│   ├── noble-embed/                 # CONSUMER BOUNDARY: native single/fat .npkg Rust embedding & live W^X SpecHandle hot-swap
│   ├── noble-tools/                 # UNIFIED USER CLI (`noble`) & Rust developer tools (`noble-tools`)
│   ├── noble-ci-gates/              # CI gates & machine-counted `tcb-footprint-report`
│   ├── noble-spec-dossier/          # Frozen 4-layer Dual-Spec Dossiers (100% mutation kill, 11/11 standards) + Spec-Breaker
│   ├── noble-workflow-tools/        # Rust workflow/sandbox/benchmark helpers for Lattice DAGs
│   └── noble-research/              # EXPERIMENTAL QUARANTINE (UNTRUSTED): exploratory GPU/MLIR/MLX/RWKV-7/LSP prototypes
├── xtask/                           # Pure-Rust repo automation (`cargo xtask ...`: Verus, 16/16 hygiene, public-release, PQC CI)
├── examples/
│   ├── ff-consumer-demo/            # Zero-dep C99 demo (noble_npkg.h mmap + CPUID/HWCAP fat dispatch) + Rust embed demo
│   └── verified-stdlib/             # Drop-in verified C-ABI stdlib (`noble_stdlib.h`, C11 tests & Rust FFI example)
├── kernels/                         # Pure .nssa kernels: os/, crypto/ (BLAKE3 + AEAD + FIPS 203/204 + adler32_swar), parse/, gatekeeper/, search/, data/, graph/, nssa1/, nssa2/
├── verification/gpu-lower/proofs/   # Pure Lean 4.35 semantics & proofs (238 .lean files; zero committed .olean files)
├── skills/                          # 4 bundled AI agent skills (`cargo xtask noble skill {list,show,install}`)
├── tools/                           # Standalone tool crates & harnesses (outside workspace where isolated):
│   ├── noble-pcc-self/              # Minimal zero-glue #![no_std] .npkg v3 admitter facade (1,477 prod LOC < 1,500)
│   ├── noble-stage0-check/          # Freestanding zero-libc ISO C89 Stage0 full CIC checker (`stage0_cic.c`: 77,776 B .text, nm -u = 0)
│   ├── noble-nld1-export/           # UNTRUSTED direct Lean 4.35 -> NLD1 Merkle-delta exporter (0 TCB LOC)
│   ├── x86-oracle-ci/               # UNTRUSTED isolated manual-only Lean 4.35 x86-64 differential oracle (0 TCB LOC)
│   ├── noble-verify-abi/            # Bare-metal #![no_std] staticlib ABI (`libnoble_verify_abi.a`) & verified C-ABI stdlib
│   ├── noble-rust-to-nssa/          # Rust/C -> .nssa lifter with @requires/@ensures/@invariant & dossier emission
│   ├── noble-rtl/                   # Lattice ECP5 FPGA RTL lowering & formal equivalence tooling (T1_RTL_HARDWARE)
│   ├── noble-pack/                  # Single & multi-ISA fat .npkg packer (`fat-pack`, `inspect-isa`, `sql`)
│   ├── noble-iroh-store/            # Distributed Iroh + Mantle (`Snix`/`Casita`) store CLI + bao-tree streaming verifier
│   ├── noble-execd/                 # Portable zero-kernel-patch .npkg daemon, binfmt_misc & sub-2 ms AI `eval()` runtime
│   ├── noble-human-signer/          # Air-gapped SP 800-208 2-level HSS/LMS (H10xH10) key ceremony & dossier signer
│   ├── noble-agent-firewall/        # Standalone Verified AI Agent MCP Firewall (.npkg policies, 16/16 E2E)
│   ├── noble-release/               # Consumer bundle `verify-and-run.sh` & `Dockerfile.verifier`
│   ├── noble-crypto-so/             # Default 14-symbol libnoble_crypto.npkg KATs & Zen 5 PROT_NONE harness
│   ├── pqc-silicon-harness/         # Reproducible AMD Zen 5 PROT_NONE + poisoned-stack silicon parity runner
│   └── noble-wasm-unikernel/        # Direct .nssa -> .wasm compiler & browser WASM unikernel (T2)
├── workflows/                       # Typed Lattice Nickel DAGs (`workflows/*.ncl`)
├── scripts/                         # Pinned `verus-reviewed-properties.json` + test fixtures (shell scripts migrated to `xtask/`)
└── docs/                            # `QUICKSTART.md`, `SCOPE_CARD.md`, `KEY_CEREMONY.md`, `tcb.lock`, `vault/`
```

### 2.1 Honest Total Option B Receipt-Dependency TCB Accounting

Reproduce live with **`cargo run --offline -p noble-ci-gates -- tcb-footprint-report`** (or **`noble tcb-footprint`**). The report counts Rust production LOC excluding `#[cfg(test)]` and pinned Lean 4.35 base semantics LOC separately across minimal, 7-module, and full transitive closures.

| TCB Layer | Scope | Prod LOC | Total LOC |
|---|---|---:|---:|
| `crates/noble-pcc-elf-core/src` | `#![no_std]` Verus-verified ELF64/interval/extent/CIC/KExprArena/LMS/FastVC core (`0` external deps, `35` files) | **47,295** | 50,209 |
| `crates/noble-ssa-ast/src` | `#![no_std]` zero-POSIX `.nssa` AST/parser/Merkle/roles (`blake3` pure only, `9` files) | **6,766** | 7,244 |
| `crates/noble-verify-core/src` | `#![no_std]` zero-POSIX SP 800-208 LMS/HSS, `.npkg` v1/v2/v3, Option B DAG & `#![no_std]` kernel (`26` files) | **49,983** | 59,155 |
| `crates/noble-witness-check/src` | Standalone Option B / `.npkg` verifier CLI + `--show` + DAG-parallel kernel (zero `noble-ssa` & zero PVH-OS dep, `21` files) | **15,480** | 16,099 |
| `crates/noble-pcc/src` | Option-B-only TCB consumer (ratchet ceiling `16,396`; `pvh-audit` optional, `29` files) | **16,394** | 34,242 |
| **Zero-POSIX `#![no_std]` Userland Core** | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` (`cargo xtask check-zero-posix` `7/7`) | **104,044** | — |
| **Total LIVE Userland Option B / `.npkg` Rust TCB** | `noble-pcc-elf-core` + `noble-ssa-ast` + `noble-verify-core` + `noble-witness-check` + `noble-pcc` (`-24.11%` vs pre-cutover) | **135,918** | — |
| `NobleBaseDefs.lean` | Pure definition-only Lean 4.35 minimal base semantics (`0` local imports, `1` file) | **639** | 639 |
| **Option B Receipt Dependency** | LIVE Rust + `NobleBaseDefs.lean` / 7-module base (`48,307`) / 13-module transitive closure (`73,656`) | **136,557** / **184,225** / **209,574** | — |
| *Optional PVH/OS Extension* | `crates/noble-pcc-core/src` (`17` files; gated behind `pvh-audit`; Rust TCB + PVH = `156,252`) | *20,334* | *23,412* |
| *Outside Option B Admission* | `crates/noble-ssa/src` (`13` files; used only by untrusted `noble-lower`/`noble-research`) | *29,614* | *37,700* |

For minimal-footprint deployments, [`tools/noble-pcc-self/`](tools/noble-pcc-self/) provides a standalone `#![no_std]` `.npkg` v3 admitter facade (`1,477` prod LOC `< 1,500`) backed solely by `noble-pcc-elf-core` (zero `std`, `noble-pcc`, `noble-witness-check`, `noble-verify-core`, or `serde`), alongside the freestanding zero-libc ISO C89 Stage0 full CIC checker in [`tools/noble-stage0-check/`](tools/noble-stage0-check/) (`stage0_cic.c`: `77,776 B` `.text`, `nm -u = 0`).

The minimal base is not the cost of a StoreWorld proof. Run `cargo run --offline -p noble-ci-gates -- tcb-footprint-report` for the full per-module Markdown + JSON breakdown.

External BLAKE3-pinned verifier binaries outside repo LOC (`lean 4.35.0`, `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`) are recorded in [`flake.nix`](flake.nix) (`verifierProvenance`) and verified portably via content-addressed BLAKE3 in [`crates/noble-pcc/src/pcc_elf/toolchain.rs`](crates/noble-pcc/src/pcc_elf/toolchain.rs).

---

## 3. Verified Milestones & Proof Scope

Each record describes its verified wave receipts. For the difference between theorem replay and proof of a packaged symbol, see [Vault #37](docs/vault/37-proof-claims-and-release-evidence.adoc).

| Area | Artifact / Profile | Formal Verification & Empirical Parity | Receipt |
|---|---|---|---|
| **Pass-3 (`v1.0`) Gate, Flake Checks & Standards** | [`workflows/noble-v1-release-gate.ncl`](workflows/noble-v1-release-gate.ncl), `flake.nix` (`46` base + `4` v2/CFG-RegAlloc Lean triple-kernel checks), x86-64 + AArch64 + RV64 LAP, [`NobleStandardsSpecLib.lean`](verification/gpu-lower/proofs/NobleStandardsSpecLib.lean) (`11/11` RFC/FIPS/SP-800 dossiers), [`NobleLeakageContract.lean`](verification/gpu-lower/proofs/NobleLeakageContract.lean), [`NobleNssaVcGen.lean`](verification/gpu-lower/proofs/NobleNssaVcGen.lean) | Independent Pass-3 red-team audit + 6-track remediation + re-audit (`0` open P0, `0` open P1); `check-tcb-hygiene` **`16/16`**, `check-zero-posix` **`7/7`**, `check-public-release`, `diff-fuzz-5-verifiers` **`250/250`**, `lap-constructor-audit` `0` violations (`x86 47/47`, `a64 58/58`), `noble-spec-dossier` `30/30` | [Vault #64](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc), [Vault #46](docs/vault/46-production-readiness-wave.adoc) |
| **100× Moonshots (`stage0_cic.c`, Direct `NLD1`, `NobleCfgRegAllocValid`, `x86-oracle-ci`, `--show` & `plain-way`)** | [`tools/noble-stage0-check/stage0_cic.c`](tools/noble-stage0-check/stage0_cic.c), [`tools/noble-nld1-export/`](tools/noble-nld1-export/), [`NobleCfgRegAllocValid.lean`](verification/gpu-lower/proofs/NobleCfgRegAllocValid.lean), [`tools/x86-oracle-ci/`](tools/x86-oracle-ci/), `noble-witness-check --show` + DAG-parallel kernel, `plain_way_diff_gate.rs`, [`kernels/crypto/adler32_swar.nssa`](kernels/crypto/adler32_swar.nssa) | Freestanding zero-libc C89 full CIC checker **`stage0_cic.c`** (`77,776 B` `.text`, `nm -u = 0`, `150/150` ASAN/UBSAN, `18/18` CIC parity vs `NoStdLeanKernel`); Direct Lean 4.35 → `NLD1` exporter (`0` TCB LOC, pure-Lean BLAKE3-256, forward-only `BaseProfileAllowlist`); `NobleCfgRegAllocValid.lean` triple-kernel verified; isolated non-TCB `tools/x86-oracle-ci/` (`0` TCB LOC, `manual`-only lock, `948/948` insns Intel==AMD across 6 kernels, `10/10` step checks, `15/15` negative controls; `replaces_silicon_fuzzing=false, replaces_lean_proofs=false`); `noble-witness-check --show` + `Schedule::Chaos` parity + `plain-way` CI gate; `adler32_swar.nssa` (**UNPROVED IN LEAN** — `8/8` RFC 1950 KATs, `1,288 B` scalar x86-64) | [`tools/noble-stage0-check/README.md`](tools/noble-stage0-check/README.md), [`tools/x86-oracle-ci/README.md`](tools/x86-oracle-ci/README.md) |
| **FastVC, `NobleNativeRefineExt3` Superopt/AVX2 & ZK-AIR (`v2.0` Preview)** | [`NobleFastVcSound.lean`](verification/gpu-lower/proofs/NobleFastVcSound.lean), [`NobleNativeRefineExt3.lean`](verification/gpu-lower/proofs/NobleNativeRefineExt3.lean), [`NobleZkAirSem.lean`](verification/gpu-lower/proofs/NobleZkAirSem.lean), `vc_cert_checker_core.rs`, `superopt.rs`, `simd_kit.rs`, `zk_air_emit.rs` | Pass-4 red-team audit + 6-track remediation + re-audit (`0` open P0, `0` open P1); all 3 new Lean modules triple-kernel verified (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`, `0` native axioms); **`14,192+`** AMD Zen 5 `PROT_NONE` calls (`0` mismatches, `-60.2%` size on `superopt_arith`, `10.36×` speedup on `avx2_vpaddq_512u64`); Goldilocks batched-FRI ZK-AIR `9/9` exploit tests PASS | [Vault #65](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc) |
| **Minimal `#![no_std]` Admitter, Stage0 C89 & Sub-2 ms AI `eval()`** | [`tools/noble-pcc-self/`](tools/noble-pcc-self/) (`1,477` prod LOC facade), [`tools/noble-stage0-check/`](tools/noble-stage0-check/), `noble-exec eval`, [`examples/verified-stdlib/`](examples/verified-stdlib/), [`tools/noble-rust-to-nssa/`](tools/noble-rust-to-nssa/) | [`workflows/noble-minimal-tcb.ncl`](workflows/noble-minimal-tcb.ncl) (`9/9` nodes PASS), `266` 3-way Rust + `.nssa` + Stage0 parity cases (`5,586` Zen 5 `PROT_NONE` calls); Stage0 ISO C89 **`150/150`** ASAN/UBSAN + **`18/18`** full CIC parity (`0` undefined symbols); `AgentEvalRuntime` **`1.461 ms` cold / `8.486 µs` warm / `3/3` tamper rejection** (`agent_eval_flagship_e2e.rs`); Rust/C→`.nssa` lifter `6,000+` fuzz cases (`0` divergences) | [Vault #65](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc), [Vault #64](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc) |
| **Rust Verification (Verus & Vermilion)** | `noble-pcc-elf-core` (`33` modules, incl. open-addressing `KExprArena`, `vc_cert_checker_core` & `wx_hotswap_core`) & `noble-pcc-core` (`16` modules, incl. `pvh_pt_audit`) | `cargo xtask verify-verus`: **`2,366` verified, `0` errors** (`13` pinned closure hashes, **`699/699`** named obligations, **`654`** `spec_fns`, **`394`** `pub const`s, strict `verus-ast-audit` `0` truncated pins / `0` cfg bypasses); **`49/49`** Verus/Vermilion modules; zero-cost `UnfoldObserver` | [Vault #65](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc), [Vault #64](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc) |
| **Mantle Store, `spec_id` Market, `bao-tree` & Live W^X Hot-Swap** | [`crates/noble-store-core/`](crates/noble-store-core/) (`mantle_compat`, `nsto_dag_linker`, `spec_market`) + [`tools/noble-iroh-store/`](tools/noble-iroh-store/) (`bao_stream_verify`) + `noble-embed` (`spec_hotswap`) | `Snix` & `Casita` profiles, `mantle-store-state-v2`, newline-aligned Option B chunked dedup, `VerifiedLeafAsm` `spec_market` attachment + compositional `.nsto` DAG stack/CT composition, O(log N) 4 KiB BLAKE3 `bao-tree` streaming verification, zero-RX-leak `SpecHandle` W^X hot-swap & rollback; [`workflows/noble-spec-superopt-market.ncl`](workflows/noble-spec-superopt-market.ncl) (`8/8` nodes PASS) | [Vault #65](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc), [Vault #45](docs/vault/45-mantle-store-compatibility-and-castore-optimization.adoc) |
| **Reflective `ExecCert` & Option B Sandbox** | `NobleReflectiveExecCertSem.lean` + `NobleReflectiveCertDemo.lean` (`214` LOC) | **`22.51×` proof-size collapse** (`214` vs `4,817` LOC), **`0.886s`** live hardened `bwrap`+`prlimit`+`seccomp` triple-kernel Option B replay; `cargo-octet check` clean | [Vault #28](docs/vault/28-wave23-8of8-zero-z3-clean-tcb-aarch64-t1-reflective-parsers-receipts.adoc), [Audit](docs/audit-wave22-redteam-report.md) |
| **Crypto `.npkg`, Self-Hosted BLAKE3 & FIPS 203/204 ACVP** | 14-symbol `libnoble_crypto.npkg` (`12,967 B` `.text`, `0 B` uncovered RX, `264 B` max stack) + `mlkem1024_acvp_codec`, `mldsa87_acvp_codec`, `blake3_streaming_tree` | `NobleBlake3FastByteProof.lean` (**`54.89 ns/call`**, **`1.47×` faster** & `5.47×` smaller than Clang), `NobleStreamingLoopSem.lean` (`∀ len < 2^62`), `NobleWholeProtocolCryptoByteProof.lean`, `NobleFipsAcvpCodecSem.lean`; **`32,119`** Zen 5 `PROT_NONE` parity calls (`0` mismatches) | [Vault #26](docs/vault/26-wave21-100x-swarm-tcb-split-reflective-fat-npkg-acvp-rsi-firewall-receipts.adoc), [Vault #23](docs/vault/23-wave18-tcb-cutover-delta-blake3-protocol-execd-receipts.adoc) |
| **Multi-ISA Bundles, Parsers & AI MCP Firewall** | `libnoble_crypto_fat.npkg` (`x86_64`, `aarch64`, `riscv64`, `wasm32`) + `libnoble_parse.npkg` + [`tools/noble-agent-firewall/`](tools/noble-agent-firewall/) + [`tools/noble-human-signer/`](tools/noble-human-signer/) | AArch64 (`5,300/5,300` `qemu-aarch64` `PROT_NONE`) & RV64 (`34` zero-`Raw` `Rv64Inst`) lowering proofs; **`16/16`** adversarial MCP firewall E2E (`.npkg` SP 800-208 LMS/keyless policy bundles); `H10×H10` air-gapped HSS ceremony with monotonic state + hash-chained leaf journal | [Vault #37](docs/vault/37-proof-claims-and-release-evidence.adoc), [Vault #64](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc), [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md) |
| **FPGA RTL (`T1_RTL_HARDWARE`), PVH Unikernels & Browser WASM (`T2`)** | [`workflows/noble-rtl-equiv.ncl`](workflows/noble-rtl-equiv.ncl) (Lattice ECP5), composed PVH NVMe-auth images + `pvh_tcp_arp_tx.nssa`, [`tools/noble-wasm-unikernel/`](tools/noble-wasm-unikernel/) | `4/4` ECP5 kernels formally equivalent pre-synth through post-bitstream-decompilation (`5/5` mutants rejected incl. 1-bit CRAM flip); PVH 4-level PT audit + `14/14` live QEMU KVM `ObservedRun` checks + `-960 B` equal-`-O2` `unikernel_net.o` `.text` shrink (`5,400` Zen 5 calls); pure-Rust WASM emitter + Verus `wasm_interp_core` | [Vault #64](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc), [Vault #65](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc), [Vault #06](docs/vault/06-step2-composed-auth-nvme-receipts.adoc) |

---

## 4. Honest Capability & Trust Boundaries

See **[`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md)**. Treat a package's `T1_NATIVE_BYTES` label as a claim to check, not a verification result.

1. **Signing Keys (Preview Tarball vs. Air-Gapped `H10×H10` Ceremony):** The pre-built consumer tarball ships CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`) for testing; `DEV_CI_LMS_PUBKEY_BLAKE3` is rejected fail-closed across production loaders, verifiers, SDKs, and Stage0 C89. Operators evaluating real key custody should run the air-gapped SP 800-208 `H10×H10` root ceremony in [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md), or use 100% keyless BLAKE3 pinning (`--pinned-spec-manifest pins/spec-pins.json`).
2. **Target & Proof Coverage:** The consumer bundle packages 14 crypto and three parser symbols for `x86_64-linux` and BLAKE3 compression for `aarch64-neon`, while `.npkg` v3, LAP, and bare-metal `#![no_std]` verifiers also support `riscv64`, `wasm32` (`T2_PORTABLE_BYTECODE`), and Lattice ECP5 (`T1_RTL_HARDWARE`). Packaging inventory is never a count of machine-code refinement proofs, and evidence never transfers implicitly between slices or symbols.
3. **Theorem Scope & Consumer Statement Binding:** `.npkg` v3 admission (`admitted: true, spec_verified: true`) requires both a monomorphic `Thm` root and consumer-owned statement binding covering 100% of symbols; unbound replay is always `admitted: false, spec_verified: false`. Single-kernel in-process `NoStdLeanKernel` replay honestly reports `independent_kernel_verified: false`. The [constant-time composition theorem](verification/gpu-lower/proofs/NobleCtComposition.lean) covers terminating runs and requires private frames, ABI, and child leakage contracts; a passing caller CFG does not discharge them.
4. **Mantle Store Framing:** `MantleFsStore` provides self-contained on-disk compatibility (`store-identity.json` v1/v2, `snix`/`casita` capability profiles, `casita-trusted-public-keys`, 1,024-root batch limit, chunked `leanexport` dedup) using plain symlink-hardened directories and `NOBLE-MANTLE-CN1` / `noble-mantle-output-pathinfo/v1`, rather than `casita.sqlite` or Nix NAR postcard.
5. **Residual Assumptions Outside the Lean/Verus TCB:** Physical CPU/FPGA silicon, microarchitectural cache/power/speculative timing beyond the modeled `MicroArchObserver` DIT contract (x86-64 resource bounds are modeled instructions/steps and static stack bytes, never fake cycle-WCET), Linux OS/kernel (`bwrap`, `seccomp`, `mmap`), external BLAKE3/SHA-256-pinned verifier binaries (`lean 4.35`, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`, `verus`), FPGA P&R/bitstream tooling (`yosys`/`nextpnr-ecp5`/`ecppack`/`ecpunpack`/`pytrellis`), and browser JS/WASM JITs (`T2`). Live AMD Zen 5 `PROT_NONE`, `qemu-aarch64`, and QEMU KVM runs are strictly classified as `ObservedRun`.

---

## 5. Developer Commands (`noble` CLI, `cargo xtask` Gates & Lattice DAGs)

```sh
# 1. Enter pinned Nix devShell (Rust toolchain, Lean 4.35 + triple kernels, Bun 1.3.10, b3sum, gcc/binutils)
nix develop

# 2. Build all 17-member workspace release binaries (including unified `noble` CLI)
cargo build --locked --release --workspace --bins

# 3. Run unified `noble` CLI checks & machine-counted TCB footprint report
noble version --json
noble schemas --json
noble tcb-footprint --markdown

# 4. Run pure-sandbox Nix flake checks, 16/16 static TCB hygiene & docs-sync, public-release gate, 7/7 Zero-POSIX & Schema Freeze v1
nix flake check --offline -L
cargo xtask check-tcb-hygiene
cargo xtask check-public-release
cargo xtask check-zero-posix
cargo test --offline -p noble-verify-core --test schema_freeze_v1
cargo run --offline -p noble-ci-gates -- tcb-footprint-report

# 5. Check pinned Verus contracts (2,366 verified, 0 errors, 699/699 obligations) and Vermilion coverage (49/49 modules)
cargo xtask verify-verus
cargo xtask verify-vermilion-core

# 6. Trusted CLIs, read-only --show audit view, agent firewall, skills, and untrusted MCP server
noble verify --help                      # Standalone zero-compiler-dep noble-witness-check (incl. --show audit view)
noble verify pcc --help                  # Trusted noble-pcc consumer
noble store mantle-info --help           # Mantle (Snix + Casita) / Iroh store CLI
cargo xtask noble skill list             # List bundled AI agent skills
cargo xtask noble mcp                    # Run untrusted JSON-RPC 2.0 stdio MCP server
```

Multi-stage pipelines are orchestrated as typed **Lattice Nickel DAGs** under [`workflows/`](workflows/) (`noble-v1-release-gate.ncl`, `noble-minimal-tcb.ncl`, `noble-spec-superopt-market.ncl`, `noble-rtl-equiv.ncl`, `noble-stage0-verify.ncl`, `noble-rsi-campaign.ncl`, `noble-synth-rsi-fleet.ncl`, `noble-agent-firewall-e2e.ncl`, `anneal-certify-pipeline.ncl`, `generic-synth-spec-breaker.ncl`, `step3-build-admit-kvm.ncl`, `phase2-gatekeeper-package.ncl`).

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

Replay the algorithms with `cargo xtask verify-pqc-ci --mode byte-levenshtein` using the pinned Lean 4.35 tools. All four models must agree on the [fixture](verification/levenshtein/corpus.lean) compiled into the [native benchmark](verification/levenshtein/bench.c).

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

- [`docs/QUICKSTART.md`](docs/QUICKSTART.md) — 60-second Consumer (zero Nix/Lean) & 5-minute Verifier/Operator onboarding guide
- [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) — Crisp 1-page honest scope card, limits, and non-dischargeable residual assumptions
- [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md) — Air-gapped SP 800-208 `H10×H10` release root ceremony & keyless BLAKE3 pin runbook
- [`LICENSE`](LICENSE) — Apache-2.0 license
- [`NOTICE`](NOTICE) — Third-party attributions (including Apache-2.0 `x86-model` / Intel XED)
- [`SECURITY.md`](SECURITY.md) — Vulnerability disclosure policy & TCB soundness vs. untrusted compiler/research boundary
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — Contributor workflow, verification gates, and TCB hygiene rules
- [`CHANGELOG.md`](CHANGELOG.md) — Release & milestone changelog
- [`examples/ff-consumer-demo/`](examples/ff-consumer-demo/) — Zero-dep C99 consumer demo (`noble_npkg.h` zero-copy `mmap` + CPUID dispatch) & `noble-embed` Rust example
- [`examples/verified-stdlib/`](examples/verified-stdlib/) — Drop-in verified C-ABI stdlib (`noble_stdlib.h`, C11 tests & Rust FFI example)
- [`tools/noble-pcc-self/`](tools/noble-pcc-self/) — Minimal standalone zero-glue `#![no_std]` `.npkg` v3 admitter facade (`1,477` prod LOC `< 1,500`)
- [`tools/noble-stage0-check/`](tools/noble-stage0-check/) — Freestanding zero-libc ISO C89 Stage0 full CIC checker (`stage0_cic.c`: `77,776 B` `.text`, `nm -u = 0`, `150/150` ASAN/UBSAN, `18/18` CIC parity)
- [`tools/noble-nld1-export/`](tools/noble-nld1-export/) — Standalone untrusted direct Lean 4.35 → `NLD1` binary Merkle-delta exporter (`0` TCB LOC)
- [`tools/x86-oracle-ci/`](tools/x86-oracle-ci/) — Isolated non-TCB `manual`-only Lean 4.35 x86-64 differential oracle (`0` TCB LOC, `948/948` insns)
- [`tools/noble-execd/README.md`](tools/noble-execd/README.md) — Portable zero-kernel-patch `.npkg` execution daemon (`noble-execd`, `binfmt_misc` & `noble-exec eval`)
- [`tools/noble-agent-firewall/`](tools/noble-agent-firewall/) — Standalone Verified AI Agent MCP Firewall enforcing `.npkg` policy bundles
- [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md) — Detailed architecture, integration status matrix, and roadmap
- [`docs/vault/`](docs/vault/) — Source-first Mneme Vault receipts (`02` 18 Never-Regress TCB invariants, `05` open boundaries, `37` proof claims & release evidence, `06`–`65` milestone, wave & adversarial audit receipts, including [Vault #64 (`v1.0` Pass-3 Audit & Gate)](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc) and [Vault #65 (`v2.0` 100x Swarm & Pass-4 Audit)](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc))
- [`AGENTS.md`](AGENTS.md) — Agent operating rules, TCB invariants, and pinned toolchain reference

> **Canonical Docs Note:** `README.md`, `docs/SCOPE_CARD.md`, `docs/QUICKSTART.md`, `docs/KEY_CEREMONY.md`, `AGENTS.md`, and `docs/vault/` are the canonical documentation for active Noble (`Noble SSA` / `.nssa`). Concatenative Noble v0 (`specs/README.md`, `REVIEW.md`, legacy `proofs/m2..mc2`) is archived at git tag **`v0-final`** (`bf3f4403`).
