# Noble (`OnixResearch/noble-lang`)

**Noble** is an **AI-authored, 100% BLAKE3 content-addressed Proof-Carrying Code (PCC) substrate** verified down to exact target machine bytes in **pure Lean 4.35** (`⊆ ["propext", "Classical.choice", "Quot.sound"]` — `0 sorryAx`, `0` native `bv_decide` / `native_decide` axioms), independently replayed across **three proof kernels** (`nanoda_bin` under strict `8 MiB` stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`), backed by a **Verus-verified `#![no_std]` TCB core** (`noble-pcc-core`, `400/400` obligations, `0` errors) whose **3 production TCB modules are 100.0% Zero-Z3 Vermilion-verified** (`680/680` obligations, `57/57` functions `#vrml_audit`-clean).

**Humans never write `.nssa`.** Humans freeze and approve target-agnostic behavioral specifications (`spec_id -> contract_id -> abi_id`) via Dual-Spec Dossiers (`100%` mutation kill rate + adversarial Spec-Breaker red-teaming) and consume verified foreign boundaries; AI agents author and optimize `.nssa` implementations and Lean proofs, while the minimal trusted consumer (`noble-pcc`) and standalone `noble-witness-check` admit or reject exact machine bytes fail-closed.

> **Historical Notes:** Concatenative Noble v0 (`crates/noble-{kernel,contracts,wasm,cli,syndicate,ngraph*}`) is archived at git tag **`v0-final`** (`bf3f4403`). The `.ncore` surface frontend is deprecated/retired — all verified hot paths are authored directly in pure `Noble SSA` (`.nssa`).

---

## 1. Architecture: 4-Layer Content-Addressed Identity & Zero-Trust Separation

Every specification, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3 layers (`nssa_merkle`, `sw_merkle_bridge`, `refinement_store`, `os_roles` v2 `SwImportId`, and `tools/noble-spec-dossier/`):

1. **`spec_id`** = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` — target- and ISA-agnostic behavioral spec, frozen via a Dual-Spec Dossier with `100%` mutation kill rate before implementation agents run.
2. **`contract_id`** = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` — portable capability/ownership/resource contract (sparse-grade invariant).
3. **`abi_id`** = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` — concrete calling convention, stack bound, and clobber contract.
4. **`impl_cert`** = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` — exact verified artifact binding.

Renaming variables, reformatting source, or moving files invalidates zero proofs. Untrusted compilers (`noble-lower`) and adapters (`tools/noble-mcp/`) NEVER author Lean theorem statements, proof tactics, or `ReleaseReceipt`s — `noble-pcc` owns statement generation, pins Lean sources/base closures in memory, enforces Option B confinement (`< 1 ms` pre-flight + `bwrap`+`prlimit`+`cBPF seccomp` + Merkle-pinned base & 3 standard axioms + triple-kernel replay), and checks exact loader-view ELF bytes from one immutable `LoaderImage`.

---

## 2. 8-Crate Rust Workspace (`#![forbid(unsafe_code)]`)

```text
noble-lang/
├── Cargo.toml                       # 8-crate workspace; workspace.lints.rust.unsafe_code = "forbid"
├── crates/
│   ├── noble-pcc-core/              # TRUSTED (Verus-verified #![no_std], 0 external deps):
│   │                                #   ELF64 loader, interval/extent math (100% zero-Z3 Vermilion 680/680),
│   │                                #   4-level PVH page-table & OS boot audit (400/400 Verus, 0 errors)
│   ├── noble-pcc/                   # TRUSTED (minimal consumer: 44,992 prod LOC, -59.9% from 112,171;
│   │                                #   ZERO dep on noble-lower/noble-research/noble-pcc-legacy/noble-embed):
│   │                                #   LoaderImage<StaticPvh>, ReleaseChecker::certify, public certify_option_b
│   │                                #   facade, <1 ms Option B syntactic pre-flight, bwrap+prlimit+cBPF seccomp
│   │                                #   sandbox, parallel triple-kernel runner, SP 800-208 LMS manifests,
│   │                                #   BoundObligationSexp, BoundaryAuditLedger, CertifiedRootGraph
│   ├── noble-witness-check/         # TRUSTED (standalone out-of-tree witness checker, 1,457 prod LOC;
│   │                                #   ZERO compiler/legacy/research/embed deps):
│   │                                #   verify-lms-manifest, verify-receipt, verify-package-so,
│   │                                #   verify-option-b-export, self-disclosure
│   ├── noble-ssa/                   # MIXED (minimal parser/AST subset transitively in TCB):
│   │                                #   .nssa StoreWorld/Call/BlockParam IR, noble-merkle-ssa/v1 alpha-normalized
│   │                                #   BLAKE3 hashing, os_roles / v2 SwImportId, definite-assignment & linearity
│   ├── noble-pcc-legacy/            # LEGACY (one-way dep ON noble-pcc): extracted pre-StoreWorld verifiers
│   ├── noble-research/              # UNTRUSTED (out of TCB): experimental GPU/MLIR/MLX/RWKV-7/LSP prototypes
│   ├── noble-lower/                 # UNTRUSTED (100% out of TCB): x86-64 StoreWorld/regalloc/AVX2 superopt
│   │                                #   emitters, Pure Noble OS PVH builder, generic --dossier blind pre-screener
│   │                                #   (`noble-synth-check`, 1-2 ms), PIC `.so` packager (`noble-package`)
│   └── noble-embed/                 # CONSUMER BOUNDARY: hash-addressed Rust embedding (`noble_bind_contract!`)
│                                    #   pinned to caller-supplied SP 800-208 LMS root public key
├── kernels/                         # Pure .nssa kernels: os/, crypto/ (RFC 8439 + CNSA 2.0 PQC), gatekeeper/
├── verification/gpu-lower/proofs/   # Pure Lean 4.35 semantics & proofs (zero committed .olean files)
├── skills/                          # 4 bundled AI agent skills (`./scripts/noble skill {list,show,install}`)
├── tools/
│   ├── noble-mcp/                   # UNTRUSTED zero-dep JSON-RPC 2.0 stdio MCP server (`101/101` gate)
│   ├── noble-spec-dossier/          # Frozen 4-layer Dual-Spec Dossiers (100% mutation kill) + Spec-Breaker
│   ├── pqc-silicon-harness/         # Reproducible AMD Zen 5 PROT_NONE + poisoned-stack PQC silicon runner
│   └── noble-wasm-unikernel/        # Direct .nssa -> .wasm compiler & browser WASM unikernel (T2)
├── workflows/                       # Typed Lattice Nickel DAGs (`anneal-certify-pipeline.ncl`,
│                                    #   `generic-synth-spec-breaker.ncl`, `step3-build-admit-kvm.ncl`,
│                                    #   `phase2-gatekeeper-package.ncl`)
├── scripts/                         # `./scripts/noble` thin CLI dispatcher, Verus/Vermilion/hygiene/KVM gates
└── docs/                            # Architecture, workspace split audit, and source-first Mneme Vault (`docs/vault/`)
```

**Strict One-Way TCB Dependency Graph** (enforced in CI via `cargo tree` + unit tests):
- `noble-pcc-core` (**TRUSTED, Verus `#![no_std]`**) → *(zero dependencies)*
- `noble-ssa` → `blake3`, `serde`, `serde_json`
- `noble-pcc` (**TRUSTED, `44,992` prod LOC**) → `noble-pcc-core`, `noble-ssa`, `blake3`, `serde`, `serde_json` *(NEVER depends on `noble-lower`, `noble-research`, `noble-pcc-legacy`, or `noble-embed`)*
- `noble-witness-check` (**TRUSTED, `1,457` prod LOC**) → `noble-pcc`, `noble-pcc-core`, `noble-ssa`, `blake3`, `serde`, `serde_json` *(ZERO compiler, legacy, research, or embed dependencies)*
- `noble-pcc-legacy`, `noble-research`, `noble-lower`, `noble-embed` → strictly outside `noble-pcc` and `noble-witness-check`

---

## 3. Headline Verified Results (Backed by Committed Vault Receipts)

Every metric below is traced to committed receipts in [`docs/vault/05`..`14`](docs/vault/) and current `main`:

| Area | Artifact / Profile | Formal Verification & Empirical Parity | Receipt |
|---|---|---|---|
| **TCB Shrinkage & Standalone Witness Checker** | `crates/noble-pcc/src/` (`112,171 -> 44,992` prod LOC, **`-59.9%`**) + standalone `crates/noble-witness-check` (`1,457` prod LOC, zero compiler/legacy deps) | Enforced by `./scripts/check-tcb-hygiene.sh` (`10/10` PASS, downward ceiling `PCC_LOC_CEILING=44992`), `cargo tree` zero-dep CI assertions, `#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero `Deserialize` on proof witnesses | [Vault 12](docs/vault/12-wave3-audit-tcb-slimming-mlkem-vermilion-receipts.adoc), [Vault 14](docs/vault/14-wave5-audit-keccak-sub50k-tcb-vermilion-100pct-core-receipts.adoc) |
| **100.0% Zero-Z3 Vermilion Core Verification** | All 3 production `noble-pcc-core` TCB modules: `extent_math` (`135/135`), `interval_math` (`307/307`), `elf64_loader` (`238/238`) | **`680/680` obligations (`100.0%`), `57/57` functions `#vrml_audit`-clean** strictly on `["propext", "Classical.choice", "Quot.sound"]` with **zero Z3** (`all_target_modules_fully_verified: true` via `./scripts/verify-vermilion-core.sh`); pinned Verus (`400/400`, `0` errors) remains mandatory across all 9 modules | [Vault 14](docs/vault/14-wave5-audit-keccak-sub50k-tcb-vermilion-100pct-core-receipts.adoc) |
| **Option B + Anneal AI-Native Upgrades** | `option_b_sandbox.rs`, `certify_option_b` façade, `BoundaryAuditLedger`, `skills/` (4 skills), `tools/noble-mcp/` (`101/101` gate) | `< 1 ms` default-deny syntactic pre-flight gate (`E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX`), `bwrap`+`prlimit`+`cBPF seccomp` (`Seccomp: 2`), Merkle-pinned 5,298-decl base + 3 standard axioms, parallel triple-kernel (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`), LMS-signed `VerifiedSpecProfileManifest`, Serialize-only `BoundaryAuditLedger`, `101/101` MCP/skill confinement assertions | [Vault 10](docs/vault/10-100x-ai-native-swarm-receipts.adoc), [Vault 13](docs/vault/13-wave4-audit-mldsa87-phase3-tcb-vermilion-elf64-100-receipts.adoc) |
| **CNSA 2.0 + RFC 8439 Machine-Byte Proofs** | Verbatim x86-64 binaries: **ChaCha20 (`4,226 B`)**, **ML-KEM-1024 NTT (`7,171 B`)**, **ML-DSA-87 NTT (`6,390 B`)**, **Keccak-f[1600]/SHA3/SHAKE256 (`14,509 B`)** | All 4 formally proved end-to-end (full algebraic specs, official KATs, universal `INTT(NTT(f)) = f` & convolution for ML-KEM/ML-DSA, exact machine bytes) across **all 3 proof kernels** AND replayed live through **Option B + LMS manifest bindings** (`0 sorryAx`, `0` native axioms); backed by `12,020` RFC 8439 + `17,820` PQC Zen 5 `PROT_NONE` calls | [Vault 11](docs/vault/11-wave2-audit-cutover-tcb-diet-vermilion-receipts.adoc), [Vault 12](docs/vault/12-wave3-audit-tcb-slimming-mlkem-vermilion-receipts.adoc), [Vault 13](docs/vault/13-wave4-audit-mldsa87-phase3-tcb-vermilion-elf64-100-receipts.adoc), [Vault 14](docs/vault/14-wave5-audit-keccak-sub50k-tcb-vermilion-100pct-core-receipts.adoc) |
| **RFC 8259 JSON MCP Gatekeeper & AVX2 Superopt** | `mcp_json_egress_gatekeeper.nssa` (`20,366 B`, `808 B` stack) + `X86_64RegAllocSuperoptSem.lean` (`43` theorems) | `1,567` dual-spec cases, `25/25` (`100%`) mutants killed, live triple-kernel `noble-pcc` + `5,000/5,000` Zen 5 parity + W^X hot-swap; `Subject::StoreWorldSuperopt` wired in `ReleaseChecker::certify` + `6,000/6,000` Zen 5 parity (`os_nvme_queue_v2_ai_b` `-53.9%` size / `2.19x` faster) | [Vault 10](docs/vault/10-100x-ai-native-swarm-receipts.adoc), [Vault 11](docs/vault/11-wave2-audit-cutover-tcb-diet-vermilion-receipts.adoc), [Vault 12](docs/vault/12-wave3-audit-tcb-slimming-mlkem-vermilion-receipts.adoc) |
| **Step 2 Composed NVMe & Step 3 Blind Cross-Family AI PVH** | `r5-hw-composed-authorized-nvme` (`6,623 B` unverified RX, `-88.58%`), `r5-hw-full` (`7,503 B` covered), `r5-hw-authorized-nvme-submit` (Candidate A `3,523 B` & blind AI Impl B `3,944 B` on identical frozen `noble-pcc`) | Verus `400/400` 4-level PT audit + triple-kernel Lean 4.35 (`NobleComposedNvmeAuthE2E`, `NobleNvmeQueueReflectiveSem`, `NobleGpuConnectedE2E`) + `6,000`-call `PROT_NONE` parity + `14/14` live post-admission QEMU KVM `ObservedRun` checks + crossed A/B negative controls | [Vault 06](docs/vault/06-step2-composed-auth-nvme-receipts.adoc), [Vault 07](docs/vault/07-step3-blind-ai-nvme-replacement-receipts.adoc), [Vault 08](docs/vault/08-step3b-phase2-optb-r5full-swarm-receipts.adoc) |
| **Pure-Noble Browser WASM Unikernel (`T2`)** | `tools/noble-wasm-unikernel/` (`nssa-to-wasm.mjs`) | Direct `.nssa -> .wasm` compilation, `NobleUnikernel.boot()` VM, terminable Web Worker peer isolation (`join/wasm-job-worker.mjs`) | [Vault 05](docs/vault/05-nssa2b-direction-and-open-boundaries.adoc) |

---

## 4. Honest Capability & Trust Boundaries

Noble strictly separates **triple-kernel native-byte release proofs (`T1_NATIVE_BYTES`)** from **standalone cryptographic/target prototypes**, **`T2`/`T3` tiers**, and **empirical `ObservedRun` hardware tests**:

1. **Shipping PVH Hardware & Scope Assumptions (`T1_NATIVE_BYTES`):**
   - Admitted PVH images carry explicit residual hardware/VMM assumptions: `HW_PVH_LOADER_INTEGRITY`, `HW_X86_MMU_WX_ENFORCEMENT` (Verus `audit_static_pvh_boot_image` verifies initial embedded boot mappings; one-shot BAR0 MMIO mapping is audited by `bridge_audit`), `HW_SINGLE_CORE_IF0_POLL_MODE`, and `HW_NVME_PCI_DMA_BOUNDARY` (hardware IOMMU isolation remains future work).
   - Step 3's parametric reflective profile currently parameterizes **Child 3 (`os_nvme_queue_v2*`)** inside the 5-node composed NVMe-auth root; children `0..2` remain pinned.
   - `NobleGpuConnectedE2E.lean` proves exact behavioral semantics for `op == 1` (CREATE), `op == 2` (COMPOSITE), OOB/denied guards, and invalid-op rejection on `os_gpu_compositor_exec`; `op == 3` / `op == 4` remain queued.
2. **Vermilion Zero-Z3 Core vs Full 9-Module Verus Gate:**
   - All 3 production `noble-pcc` TCB modules (`extent_math`, `interval_math`, `elf64_loader`) are **100.0% zero-Z3 verified (`680/680` obligations, `57/57` functions `#vrml_audit`-clean)** in Vermilion. Across the 6 remaining OS/PVH modules in `noble-pcc-core`, `sip_loader`, `cap_arena`, `mesh_proto`, `linear_ring`, and `ca_fs` are partially discharged (`1,377/2,738` total across all 9 modules), while `pvh_pt_audit` remains in progress. **Pinned Verus (`400/400`, `0` errors) remains mandatory in CI for all 9 modules** until 100% clear `#vrml_audit`.
3. **Machine-Byte Crypto Proofs vs Remaining Multi-Loop Kernels:**
   - **ChaCha20 (`4,226 B`)**, **ML-KEM-1024 NTT (`7,171 B`)**, **ML-DSA-87 NTT (`6,390 B`)**, **Keccak-f[1600]/SHA3/SHAKE256 (`14,509 B`)**, and all 4 constant-time decision gates (`436 B`, `700 B`, `922 B`, `1,536 B`) carry full triple-kernel + Option B x86-64 machine-byte proofs.
   - Remaining multi-loop kernels (Poly1305 MAC/AEAD, full ML-KEM/ML-DSA polynomial/sampling wrappers, full LMS hash tree loop) are backed by live AMD Zen 5 `PROT_NONE` + poisoned-stack parity (`12,020` RFC 8439 + `17,820` PQC calls) and queued for full machine-byte proof expansion.
4. **Untrusted Adapters & Pre-Production Prototypes (`T2`/`T3`):**
   - `tools/noble-mcp/server.mjs` is strictly untrusted (`trust_role: "untrusted-mcp-adapter"`), enforces repo-root path confinement and closed allowlists, and never mints `ReleaseReceipt`s or fabricates kernel claims.
   - `noble-pcc boundary-audit` and `noble-witness-check verify-receipt` perform strict offline structural verification (`admitted: false, live_replayed: false`) unless backed by live triple-kernel replay.
   - **`T2_PORTABLE_BYTECODE` (Browser WASM)** and **`T3_ACCEL_IR` (GPU/PTX/MLIR/MLX):** browser JITs and vendor drivers remain explicitly outside the Lean TCB.
5. **Timing Bounds & Empirical Evidence Discipline:**
   - Out-of-order x86-64 resource bounds are stated strictly in **modeled instructions/steps and static stack bytes** — never fake x86 cycle-WCET.
   - Live QEMU KVM and AMD Zen 5 `PROT_NONE` runs are classified strictly as `"evidence_class": "ObservedRun"` — never conflated with formal `ByteRefinement` or `ImageComposition` proof authority.

---

## 5. Quick Start (`./scripts/noble` & Lattice DAGs)

```sh
# 1. Enter pinned Nix devShell (Rust toolchain, Bun 1.3.10, b3sum, gcc/binutils)
nix develop

# 2. Build all 8-crate workspace release binaries
cargo build --locked --release --workspace --bins

# 3. Run full Rust workspace tests + 10/10 static TCB hygiene gate (prod_loc <= 44,992)
./scripts/noble check

# 4. Run pinned Verus proof gate (400/400) & Vermilion zero-Z3 core gate (680/680)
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
- [`workflows/anneal-certify-pipeline.ncl`](workflows/anneal-certify-pipeline.ncl) — AI-native Anneal+Noble boundary certification DAG (Spec-Breaker, MCP/skills, TCB hygiene, witness-check + `< 1 ms` pre-flight, Vermilion `680/680` zero-Z3 core → `Merge` → `Condition`).
- [`workflows/generic-synth-spec-breaker.ncl`](workflows/generic-synth-spec-breaker.ncl) — Spec-Breaker → parallel `noble-synth-check --dossier` → Pareto selection → `noble-pcc` triple-kernel verification.
- [`workflows/step3-build-admit-kvm.ncl`](workflows/step3-build-admit-kvm.ncl) — Parallel Candidate A / Blind AI B build → triple-kernel admission → post-admission QEMU KVM → cross-A/B negative controls.
- [`workflows/phase2-gatekeeper-package.ncl`](workflows/phase2-gatekeeper-package.ncl) — Dossier check → `noble-package` `.so` → manifest & StoreWorld sibling PCC verification.

---

## 6. Documentation Map

- [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md) — Detailed architecture, current Integration Status Matrix, and active AI-native roadmap
- [`docs/noble-workspace-split-audit.md`](docs/noble-workspace-split-audit.md) — Empirical LOC/module audit and phased workspace split plan
- [`docs/vault/`](docs/vault/) — Source-first Mneme Vault receipts (`02` 18 Never-Regress TCB invariants, `05` open boundaries, `06`–`09` PVH & PQC foundation, `10`–`14` Waves 1–5 AI-native swarm, Option B, TCB slimming, CNSA 2.0 machine-byte proofs, and 100% Vermilion zero-Z3 core)
- [`AGENTS.md`](AGENTS.md) — Agent operating rules, TCB invariants, and pinned toolchain reference
