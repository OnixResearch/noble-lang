# Noble (`OnixResearch/noble-lang`)

**Noble** is an **AI-authored, 100% BLAKE3 content-addressed Proof-Carrying Code (PCC) substrate** verified down to exact target machine bytes in **pure Lean 4.35** (`⊆ ["propext", "Classical.choice", "Quot.sound"]` — `0 sorryAx`, `0` native `bv_decide` / `native_decide` axioms), independently replayed across **three proof kernels** (`nanoda_bin` under strict `8 MiB` stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`), backed by a **Verus-verified `#![no_std]` TCB core** (`noble-pcc-core`, `400/400` verified obligations, `0` errors).

**Humans never write `.nssa`.** Humans freeze and approve target-agnostic behavioral specifications (`spec_id -> contract_id -> abi_id`) via Dual-Spec Dossiers (`100%` mutation kill rate) and consume verified foreign boundaries; AI agents author and optimize `.nssa` implementations, while the minimal trusted consumer (`noble-pcc`) admits or rejects exact machine bytes fail-closed.

> **Historical Notes:** Concatenative Noble v0 (`crates/noble-{kernel,contracts,wasm,cli,syndicate,ngraph*}`) is archived at git tag **`v0-final`** (`bf3f4403`). The `.ncore` surface frontend is deprecated/retired — all verified hot paths are authored directly in pure `Noble SSA` (`.nssa`).

---

## 1. Architecture: 4-Layer Content-Addressed Identity & Zero-Trust Separation

Every specification, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3 layers (`nssa_merkle`, `refinement_store`, `os_roles` v2 `SwImportId`, and `tools/noble-spec-dossier/`):

1. **`spec_id`** = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` — target- and ISA-agnostic behavioral spec, frozen via a Dual-Spec Dossier with `100%` mutation kill rate before implementation agents run.
2. **`contract_id`** = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` — portable capability/ownership/resource contract (sparse-grade invariant).
3. **`abi_id`** = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` — concrete calling convention, stack bound, and clobber contract.
4. **`impl_cert`** = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` — exact verified artifact binding.

Renaming variables, reformatting source, or moving files invalidates zero proofs. Untrusted compilers (`noble-lower`) NEVER author Lean theorem statements, proof tactics, or `ReleaseReceipt`s — `noble-pcc` owns statement generation, pins Lean sources/base `.olean`s in memory (`0o500`/`0o400` `src_snapshot/`), and checks exact loader-view ELF bytes from one immutable `LoaderImage`.

---

## 2. 4-Crate Rust Workspace (`#![forbid(unsafe_code)]`)

```text
noble-lang/
├── Cargo.toml                       # 4-crate workspace; workspace.lints.rust.unsafe_code = "forbid"
├── crates/
│   ├── noble-pcc-core/              # TRUSTED (Verus-verified #![no_std], 0 external deps):
│   │                                #   ELF64 loader geometry, interval/extent math, 4-level PVH page-table audit (400/400)
│   ├── noble-pcc/                   # TRUSTED (minimal consumer, ZERO dep on noble-lower):
│   │                                #   LoaderImage<StaticPvh>, ReleaseChecker::certify, ExportDag AST verifier,
│   │                                #   triple-kernel runner, bridge_audit, CertifiedRootGraph, ClaimRegistry,
│   │                                #   and SP 800-208 LMS signature verification (`noble-pcc`)
│   ├── noble-ssa/                   # MIXED (minimal parser/AST subset transitively in TCB):
│   │                                #   .nssa StoreWorld/Call/BlockParam IR, alpha-normalized BLAKE3 Merkle hashing,
│   │                                #   os_roles / v2 SwImportId, definite-assignment & linearity checks
│   └── noble-lower/                 # UNTRUSTED (100% out of TCB):
│                                    #   x86-64 StoreWorld & regalloc emitters, Pure Noble OS PVH builder,
│                                    #   blind pre-screener (`noble-synth-check`), PIC `.so` packager (`noble-package`)
├── kernels/                         # Pure .nssa kernels: os/, crypto/ (RFC 8439 + CNSA 2.0 PQC), gatekeeper/, nssa1/, nssa2/
├── verification/gpu-lower/proofs/   # Pure Lean 4.35 semantics & proofs (zero committed .olean files)
├── tools/
│   ├── noble-spec-dossier/          # Frozen 4-layer Dual-Spec Dossiers (100% mutation kill rate)
│   ├── pqc-silicon-harness/         # Reproducible AMD Zen 5 PROT_NONE + poisoned-stack PQC silicon parity runner
│   └── noble-wasm-unikernel/        # Direct .nssa -> .wasm compiler & browser WASM unikernel (T2)
├── workflows/                       # Typed Lattice Nickel DAGs (`step3-build-admit-kvm.ncl`, `phase2-gatekeeper-package.ncl`)
├── scripts/                         # `./scripts/noble` unified CLI, Verus/hygiene/KVM/PQC gates
└── docs/                            # Architecture, workspace split audit, and source-first Mneme Vault (`docs/vault/*.adoc`)
```

**Strict One-Way TCB Dependency Graph** (enforced in CI via `cargo tree` + unit tests):
- `noble-pcc-core` (**TRUSTED, Verus `#![no_std]`**) → *(zero dependencies)*
- `noble-ssa` → `blake3`, `serde`, `serde_json`
- `noble-pcc` (**TRUSTED**) → `noble-pcc-core`, `noble-ssa`, `blake3`, `serde`, `serde_json` *(NEVER depends on `noble-lower`)*
- `noble-lower` (**UNTRUSTED**) → `noble-ssa`, `noble-pcc`, `blake3`, `serde`, `serde_json`

---

## 3. Headline Verified Results (Backed by Committed Vault Receipts)

Every metric below is traced to committed receipts in [`docs/vault/05`..`09`](docs/vault/):

| Area | Artifact / Profile | Formal Verification & Empirical Parity | Receipt |
|---|---|---|---|
| **Step 2 Composed Authorized NVMe PVH** | `r5-hw-composed-authorized-nvme` (`45,056 B` PVH ELF, 5-node `CertifiedRootGraph`, `14` verified 3-way call sites, `0` direct non-root bridge edges) | Verus `400/400` 4-level PT audit + closed 4-child triple-kernel theorem `NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified` (`con-ron` `7,661` decls); unverified RX reduced **`58,007 B -> 6,623 B`** (**`-51,384 B` / `-88.58%`**); `13/13` live post-admission QEMU KVM `ObservedRun` checks (`1` authorized SQ1 doorbell, `0` post-revocation) | [Vault 06](docs/vault/06-step2-composed-auth-nvme-receipts.adoc) |
| **Step 3 / 3B Blind Cross-Family AI Replacement** | `r5-hw-authorized-nvme-submit` (same frozen, unchanged `noble-pcc` admits Gemini 4 Neon Candidate A `3,523 B` AND blind clean-room Anthropic Fable 5.2 Candidate B `3,944 B`, `BLINDNESS_VIOLATIONS = 0`) | Option A parametric reflective checking (`NobleNvmeQueueReflectiveSem`, Step 3B `P1-2` hardened with zero external `cq_phase` antecedent, `con-ron` `9,120` decls); `0` per-candidate Lean files; `6,000`-call `PROT_NONE` + poisoned-stack AMD Zen 5 parity on both A & B; `14/14` post-admission QEMU KVM `ObservedRun` checks + crossed A/B negative controls | [Vault 07](docs/vault/07-step3-blind-ai-nvme-replacement-receipts.adoc), [Vault 08](docs/vault/08-step3b-phase2-optb-r5full-swarm-receipts.adoc) |
| **`r5-hw-full` Connected NVMe + GPU PVH** | `ReleaseProfile::R5HwFull` (`os_nvme_queue_exec` `3,433 B` + `os_gpu_compositor_exec` `4,070 B`) | Frozen `r5-gpu-compositor.v1.json` (`2,010/2,010` dual-spec, `9/9` mutants killed) + `NobleGpuConnectedE2E.lean` (`17` triple-kernel theorems, `con-ron` `5,203` decls); `r5-hw-full` honestly GREEN with `7,503 B` covered (`53,937 B` unverified RX, `-4,070 B` vs `r5-hw-nvme-connected`) | [Vault 08](docs/vault/08-step3b-phase2-optb-r5full-swarm-receipts.adoc) |
| **RFC 8439 ChaCha20-Poly1305 AEAD** | 4 pure-`.nssa` kernels (`chacha20_block`, `poly1305_mac`, `chacha20_poly1305_aead`, `rfc8439_ct_verify`, zero Clang/LLVM) | Frozen dossier (`512/512` cases, `10/10` mutants killed, exact RFC 8439 §2.3.2/§2.4.2/§2.5.2/§2.8.2 vectors) + `NobleRfc8439Sem.lean` (`16` triple-kernel theorems, incl. `436 B` `rfc8439_ct_verify` machine-byte proof) + **`12,020`** live Zen 5 `PROT_NONE` parity calls (`0` mismatches, `2,000/2,000` tamper rejections) | [Vault 08](docs/vault/08-step3b-phase2-optb-r5full-swarm-receipts.adoc) |
| **CNSA 2.0 Post-Quantum Cryptography Suite + Trusted LMS** | 9 pure-`.nssa` kernels (FIPS 202 Keccak/SHA3-384/SHA3-512/SHAKE256, SP 800-208 LMS `LMS_SHAKE_M32_H5`/`LMOTS_SHAKE_N32_W8`, FIPS 203 ML-KEM-1024, FIPS 204 ML-DSA-87) + trusted `noble-pcc` LMS (`pqc_lms.rs`, `verify-lms-envelope`) | 3 frozen Dual-Spec Dossiers (`100%` mutation kill each) + **`62` triple-kernel Lean 4.35 theorems** (`15` LMS + `24` ML-KEM-1024 + `23` ML-DSA-87, incl. exact machine-byte proofs for all 3 CT decision gates: `700 B`, `922 B`, `1,536 B`) + **`17,820`** live AMD Zen 5 `PROT_NONE` + poisoned-stack parity calls via `tools/pqc-silicon-harness/run-all.sh` (`0` mismatches, `0` SIGSEGV, `0` ABI clobbers) | [Vault 09](docs/vault/09-cnsa2-pqc-lms-mlkem1024-receipts.adoc) |
| **Pure-Noble Browser WASM Unikernel (`T2`)** | `tools/noble-wasm-unikernel/` (`nssa-to-wasm.mjs`, zero Clang/LLVM for Noble kernels) | Direct `.nssa -> .wasm` compilation, `NobleUnikernel.boot()` VM, terminable Web Worker peer isolation (`join/wasm-job-worker.mjs`) | [Vault 05](docs/vault/05-nssa2b-direction-and-open-boundaries.adoc) |

---

## 4. Honest Capability & Trust Boundaries

Noble strictly separates **triple-kernel native-byte release proofs (`T1_NATIVE_BYTES`)** from **standalone cryptographic/target prototypes**, **`T2`/`T3` tiers**, and **empirical `ObservedRun` hardware tests**:

1. **Shipping PVH Hardware & Scope Assumptions (`T1_NATIVE_BYTES`):**
   - Admitted PVH images carry explicit residual hardware/VMM assumptions: `HW_PVH_LOADER_INTEGRITY` (VMM loads `PT_LOAD`s verbatim at `p_paddr == p_vaddr`), `HW_X86_MMU_WX_ENFORCEMENT` (CPU/VMM enforces 4 KiB W^X + `P=0` guard page; Verus `audit_static_pvh_boot_image` verifies initial embedded boot mappings only, while one-shot BAR0 MMIO mapping is audited by `bridge_audit`), `HW_SINGLE_CORE_IF0_POLL_MODE` (single-core `IF=0` poll mode), and `HW_NVME_PCI_DMA_BOUNDARY` (hardware IOMMU isolation remains future work).
   - Step 3's parametric reflective profile currently parameterizes **Child 3 (`os_nvme_queue_v2*`)** inside the 5-node composed NVMe-auth root; children `0..2` remain pinned.
   - `NobleGpuConnectedE2E.lean` proves exact behavioral semantics for `op == 1` (CREATE), `op == 2` (COMPOSITE), OOB/denied guards, and invalid-op rejection on `os_gpu_compositor_exec`; `op == 3` / `op == 4` do not yet have connected behavioral theorems.
   - Cryptographic SP 800-208 LMS approval verification (`lms_shake_m32_h5_cnsa2`) is live in `noble-pcc`, while the historical Step 2/3 `r5-composed-auth-nvme.v1.approval.json` retains its pinned repository approval record (`detached_repository_approval_record_no_external_pk_key`) for backwards-compatible replay until rotated to an external LMS root key.
2. **Standalone Crypto Modules vs Multi-Loop Native-Byte Refinement:**
   - `NobleRfc8439Sem.lean`, `NoblePqcLmsSem.lean`, `NobleMlKem1024Sem.lean`, and `NobleMlDsa87Sem.lean` formally verify the full mathematical algorithms, official test vectors/invariants, AND exact x86-64 machine bytes for their constant-time decision gates (`436 B` `rfc8439_ct_verify`, `700 B` `lms_ct_root_eq`, `922 B` `mlkem1024_ct_select`, `1,536 B` `ml_dsa87_verify_gate`) as standalone Lean modules.
   - Full machine-byte refinement of the multi-loop AEAD/Keccak/LMS/NTT/poly kernels is currently backed by live AMD Zen 5 `PROT_NONE` + poisoned-stack differential silicon parity (`12,020` RFC 8439 + `17,820` CNSA 2.0 PQC calls) and queued for loop-refined `StoreWorld` PCC wiring.
3. **Option B OS-Sandboxed Proof Confinement (Hard-Disabled in Release Gate):**
   - `crates/noble-pcc/src/release/option_b_sandbox.rs` implements `bwrap --unshare-all` + `prlimit` NDJSON `ExportDag` confinement with a 5-attack adversarial kill suite, but remains **hard-disabled in shipping `ReleaseChecker::certify`** until all production hardening blockers (`RLIMIT_NPROC`/bounded tmpfs, compiled-in base closure, 3rd-kernel `leanchecker-paranoid --fresh`, live `bwrap`+`leanexport` adversarial kills) are closed.
4. **`T2`/`T3` Tiers & Pre-Production Prototypes:**
   - **`T2_PORTABLE_BYTECODE` (Browser WASM):** Browser/host WASM JIT and full module linking remain explicitly outside the Lean TCB.
   - **`T3_ACCEL_IR` (GPU/PTX/MLIR/MLX):** Vendor compilers/drivers remain outside the Lean TCB.
   - **Phase 2 MCP Egress Prefilter & `noble-package`:** `kernels/gatekeeper/mcp_egress_filter.nssa` is a fixed-offset wire byte prefilter prototype (not a full RFC 8259 JSON parser), and `noble-package` `.so` manifests honestly report `"admission_status": "unverified-build-artifact"` until certified by `noble-pcc`.
   - **Local Fixtures & Standalone Target Prototypes:** `kernels/os/os_pddb_basis.nssa`, `tools/noble-sandbox/wan-mesh-daemon.mjs`, and standalone target proof modules (`Riscv64InOrderSem`, `FpgaRtlPipelineSem`, `NobleCoreWasmT2Sem`, `NobleJsonPortableSem`, etc.) remain clearly labeled fixtures/prototypes outside shipping PVH release admission.
5. **Timing Bounds & Empirical Evidence Discipline:**
   - Out-of-order x86-64 resource bounds are stated strictly in **modeled instructions/steps and static stack bytes** — never fake x86 cycle-WCET.
   - Live QEMU KVM and AMD Zen 5 `PROT_NONE` runs are classified strictly as `"evidence_class": "ObservedRun"` — never conflated with formal `ByteRefinement` or `ImageComposition` proof authority.

---

## 5. Quick Start (`./scripts/noble`)

```sh
# 1. Enter pinned Nix devShell (Rust toolchain, Bun 1.3.10, b3sum, gcc/binutils)
nix develop

# 2. Build all workspace release binaries (noble-pcc, noble-lower, noble-synth-check, noble-package)
cargo build --locked --release --workspace --bins

# 3. Run full Rust workspace tests + static TCB hygiene gate
./scripts/noble check

# 4. Run pinned Verus proof gate over crates/noble-pcc-core (400/400 obligations, self-hosted Nix)
./scripts/noble verus

# 5. Invoke individual binaries through the unified CLI
./scripts/noble verify --help          # Trusted noble-pcc consumer
./scripts/noble lower --help           # Untrusted noble-lower emitter
./scripts/noble synth-check --ssa kernels/os/os_nvme_queue_v2_ai_b.nssa --json
./scripts/noble package --help         # Standalone ET_DYN PIC .so packager

# 6. Run reproducible 17,820-call CNSA 2.0 PQC Zen 5 PROT_NONE silicon parity suite
./scripts/noble pqc-silicon

# 7. Verify Pure-Noble Browser WASM Unikernel MVP (T2)
bun tools/noble-wasm-unikernel/pure-noble-mvp/verify-pure-noble-mvp.mjs
```

Multi-stage pipelines (parallel candidate build → live triple-kernel admission → post-admission QEMU KVM → cross-A/B negative controls) are orchestrated via typed **Lattice Nickel DAGs** under [`workflows/`](workflows/) (e.g., [`workflows/step3-build-admit-kvm.ncl`](workflows/step3-build-admit-kvm.ncl)).

---

## 6. Documentation Map

- [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md) — Detailed architecture, current Integration Status Matrix, and active AI-native 100x roadmap
- [`docs/noble-workspace-split-audit.md`](docs/noble-workspace-split-audit.md) — Empirical LOC/module audit and zero-breakage workspace split plan for `noble-pcc` and `noble-lower`
- [`docs/vault/`](docs/vault/) — Source-first Mneme Vault receipts (`05` open boundaries, `06` Step 2 composed NVMe, `07` Step 3 blind AI replacement, `08` Step 3B / `r5-hw-full` / RFC 8439 / Option B, `09` CNSA 2.0 PQC)
- [`AGENTS.md`](AGENTS.md) — Agent operating rules, TCB invariants, and pinned toolchain reference
