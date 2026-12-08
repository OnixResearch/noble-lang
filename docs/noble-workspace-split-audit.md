# Noble Workspace Split & Legacy Retirement Audit

> **Scope:** Empirical file-level LOC, Cargo dependency graph, cross-module coupling, and CI gate audit across all four workspace crates (`noble-pcc-core`, `noble-pcc`, `noble-ssa`, `noble-lower`), producing a concrete zero-breakage extraction and retirement plan to shrink the trusted `noble-pcc` audit surface and accelerate `noble-lower` builds.

---

## 1. Executive Summary & Workspace Baseline Measurements

As measured across `crates/*/src/**/*.rs` (`84` Rust source files, **`324,043` total LOC**):

| Crate | Trust Role | Files | Total LOC | Approx. Prod LOC | Approx. Inline `#[cfg(test)]` LOC | Inline Test Share |
|---|---|---:|---:|---:|---:|---:|
| `crates/noble-pcc-core` | **Verus-Verified `#![no_std]` TCB Core** | 10 | 13,501 | 11,080 | 2,421 | 17.9% |
| `crates/noble-pcc` | **Trusted PCC Consumer** (zero dep on `noble-lower`) | 25 | 177,457 | 110,019 | 67,438 | 38.0% |
| `crates/noble-ssa` | **Mixed** (canonical `.nssa` IR/Merkle/OS-roles) | 12 | 34,674 | 27,741 | 6,933 | 20.0% |
| `crates/noble-lower` | **Untrusted Compiler & Packager** | 37 | 98,411 | 84,050 | 14,361 | 14.6% |
| **Workspace Total** | **`#![forbid(unsafe_code)]` across all 4 crates** | **84** | **324,043** | **232,890** | **91,153** | **28.1%** |

*(Note: Production vs. inline test splits are computed from each file's final `mod *test*` module boundary and give an exact engineering baseline for separating library compilation/audit surface from inline tests.)*

### Key Empirical Findings
1. **External dependency hygiene is already exemplary:** The entire 4-crate workspace depends on only **three external crates** (`blake3 = 1.5`, `serde = 1.0`, `serde_json = 1.0`), and `noble-pcc-core` has **zero** external dependencies (`#![no_std]`).
2. **Untrusted `noble-lower` carries `29,053` LOC (`29.5%`) of zero-CI experimental/legacy modules** (`lower_rwkv7_*`, `rwkv7_*`, `lower_cuda_hip`, `lower_mlx`, `lower_mlir`, `lower_gemm_tiled`, `lower_llvm_gpu`, `lsp_server`, `crossover_search`, `lower_noble_native`, `certify_pipeline`, `build_ffi`), plus **`20,998` LOC (`21.3%`)** of pre-`pure_noble_os` legacy unikernel builders (`unikernel*.rs`) — **up to `50,051` LOC (`50.9%`)** cleanly extractable from `noble-lower` without breaking any CI gate!
3. **Trusted `noble-pcc` carries `1,268` LOC of strictly non-TCB modules (`certify.rs` + `equiv.rs`)** referenced *only* by untrusted `noble-lower` (zero trusted `noble-pcc` callers, zero CI gates), **`45,657` LOC** of pre-`StoreWorld` verifier modules (`pcc_elf`, `pcc_mem`, `pcc_leaf`, `pcc_linked`, `verify_elf`), and **`67,438` LOC (`38.0%`)** of inline `#[cfg(test)]` suites inside `src/`.
4. **Critical coupling warning (why blind deletion breaks builds):** `pcc_elf.rs`, `pcc_mem.rs`, `pcc_leaf.rs`, and `pcc_linked.rs` are **hybrid modules** — they embed small shared TCB primitives (~`1,800` LOC combined: `PINNED_*_SHA256`, `apply_scrubbed_lean_env_with_paths`, `LeanTrustOptions`, `extract_elf_symbol_text*`, `VerifiedOleanBytes`, `validate_leanchecker_paranoid_output`, `ExpectedManifestPin`, `ManifestFileLock`) imported by `release/`, `pcc_store_world*`, `pcc_report`, and `linkset`. Extracting those shared primitives first unlocks **~`45,125` LOC** of clean legacy extraction out of `noble-pcc` with zero breakage.

---

## 2. Cargo Dependency & Complete Per-File LOC Inventory

### 2.1 Cargo Workspace Dependency Graph

```text
noble-pcc-core  (no_std, Verus 400/400)  ──►  (no dependencies)
noble-ssa                                ──►  blake3, serde, serde_json
noble-pcc       (TRUSTED TCB consumer)   ──►  noble-pcc-core, noble-ssa, blake3, serde, serde_json
noble-lower     (UNTRUSTED emitters)     ──►  noble-ssa, noble-pcc, blake3, serde, serde_json
```

Workspace binaries:
- `crates/noble-pcc`: `noble-pcc` (`src/main.rs`)
- `crates/noble-lower`: `noble-lower` (`src/main.rs`), `noble-synth-check` (`src/bin/noble_synth_check.rs`), `noble-package` (`src/bin/noble_package.rs`), plus standalone source `src/bin/noble-multi-isa.rs` (`3,680` LOC, auto-discovered bin target)

### 2.2 Per-File LOC Inventory

#### `crates/noble-pcc-core/src/` (`13,501` LOC — Verus `#![no_std]` TCB Core, Keep Intact)
| File | Total LOC | Prod LOC | Test LOC | Role |
|---|---:|---:|---:|---|
| `pvh_pt_audit.rs` | 6,097 | 4,894 | 1,203 | Verus static PVH 4-level page-table audit (`audit_r5_boot_image`, `audit_static_pvh_boot_image`) |
| `lib.rs` | 1,233 | 15 | 1,218 | Crate root (`#![no_std]`, `#![forbid(unsafe_code)]`) + integration tests |
| `elf64_loader.rs` | 996 | 996 | 0 | Verus-verified ELF64 header & `PT_LOAD` geometry |
| `cap_arena.rs` | 977 | 977 | 0 | Verus-verified capability arena |
| `interval_math.rs` | 917 | 917 | 0 | Verus-verified canonical interval union math |
| `extent_math.rs` | 809 | 809 | 0 | Verus-verified checked memory extent arithmetic |
| `sip_loader.rs` | 700 | 700 | 0 | Verus-verified SIP segment bounds & loader checks |
| `mesh_proto.rs` | 640 | 640 | 0 | Verus-verified mesh frame header checks |
| `linear_ring.rs` | 596 | 596 | 0 | Verus-verified bounded ring arithmetic |
| `ca_fs.rs` | 536 | 536 | 0 | Verus-verified content-addressed storage invariants |

#### `crates/noble-ssa/src/` (`34,674` LOC — Canonical `.nssa` Frontend & Hashing)
| File | Total LOC | Prod LOC | Test LOC | Role |
|---|---:|---:|---:|---|
| `os_roles.rs` | 6,911 | 4,831 | 2,080 | Active TCB: `os_roles`, permit flow, v2 `SwImportId` |
| `nssa_store_world_ir.rs` | 6,306 | 5,349 | 957 | Active TCB: canonical `StoreWorld` `.nssa` parser + `CheckedDefInit` |
| `nssa_call_ir.rs` | 5,238 | 4,437 | 801 | Active/Legacy hybrid: `NSSA-1` call IR & `CalleeRegistry` |
| `nssa_module.rs` | 4,911 | 4,035 | 876 | Legacy/mixed module container (`NSSA-0/1`) |
| `pcc_ssa.rs` | 2,920 | 2,100 | 820 | Legacy pre-`StoreWorld` `pcc_mem` SSA parser + shared hash helpers |
| `block_params.rs` | 2,557 | 2,137 | 420 | Active: block-parameter SSA (`br bb(%a, %b)`) |
| `nssa_merkle.rs` | 2,187 | 1,804 | 383 | Active: alpha-normalized BLAKE3 Merkle hashing (`noble-merkle-ssa/v1`) |
| `ssa_surface.rs` | 1,703 | 1,299 | 404 | Legacy surface IR used by older lowerers |
| `identity.rs` | 834 | 696 | 138 | Active: 4-layer BLAKE3 identity helpers |
| `affine_check.rs` | 604 | 550 | 54 | Active: affine linearity static checks |
| `ir.rs` | 479 | 479 | 0 | Core SSA IR types |
| `lib.rs` | 24 | 24 | 0 | Crate root (`#![forbid(unsafe_code)]`) |

#### `crates/noble-pcc/src/` (`177,457` LOC — Trusted PCC Consumer)
| File | Total LOC | Prod LOC | Test LOC | Category / Status |
|---|---:|---:|---:|---|
| `pcc_report.rs` | 29,092 | 13,274 | 15,818 | Active release profiles + legacy coverage/leaf/linked reports (split candidate) |
| `linkset.rs` | 17,920 | 8,223 | 9,697 | Active `CertifiedRootGraph` + D2 linkset solver (heavy inline tests) |
| `pcc_elf.rs` | 17,168 | 8,816 | 8,352 | **Hybrid Legacy**: ~1,200 LOC shared pins/env/ELF extractor + ~15,968 LOC legacy `prove-elf-btv`/`verify-elf-pcc` |
| `bridge_audit.rs` | 14,949 | 12,273 | 2,676 | Active TCB: hardened composed NVMe x86-64/PM32 bridge decoder |
| `refinement_store.rs` | 13,325 | 7,651 | 5,674 | Active/Legacy hybrid: `ProofScope` + Alive2/pinned refinement store |
| `pcc_mem.rs` | 12,411 | 7,664 | 4,747 | **Hybrid Legacy**: `ProofMode` enum + legacy `prove-mem-btv`/`verify-mem-pcc` |
| `pcc_store_world.rs` | 11,603 | 8,118 | 3,485 | Active TCB: `StoreWorld` verifier & chained callee store |
| `release/check.rs` | 11,069 | 8,954 | 2,115 | Active TCB: `ReleaseChecker::certify` & 5 sealed `BoundObligation`s |
| `pcc_linked.rs` | 8,688 | 5,746 | 2,942 | **Hybrid Legacy**: `VerifiedOleanBytes`/paranoid sentinel + legacy `NSSA-1` `verify-linked-pcc` |
| `pcc_store_world_regalloc.rs` | 8,374 | 6,181 | 2,193 | Active TCB: linked regalloc `StoreWorld` PCC verifier |
| `pcc_leaf.rs` | 6,094 | 4,242 | 1,852 | **Hybrid Legacy**: `ExpectedManifestPin`/`ManifestFileLock` + legacy `verify-leaf-pcc` |
| `loader_image.rs` | 5,016 | 3,766 | 1,250 | Active TCB: `LoaderImage<StaticPvh>`, `AdmittedOsImage`, detached & LMS approvals |
| `release/runner.rs` | 4,764 | 3,221 | 1,543 | Active TCB: private triple-kernel runner + `ExportDag` AST verifier |
| `cli.rs` | 4,056 | 2,197 | 1,859 | Active + legacy CLI dispatchers |
| `release/option_b_sandbox.rs` | 3,362 | 2,416 | 946 | Active prototype (hard-disabled in `ReleaseChecker::certify`) |
| `release/custody.rs` | 1,995 | 1,740 | 255 | Active TCB: `PinnedToolchain`, `SourceSnapshot`, `AdmittedBaseClosure` |
| `main.rs` | 1,465 | 1,145 | 320 | Active binary entrypoint |
| `pqc_lms.rs` | 1,328 | 1,043 | 285 | Active TCB: SP 800-208 LMS verifier |
| `verify_elf.rs` | 1,296 | 990 | 306 | **Legacy**: `NobleFfiCert` / `verify-elf` (used only by `cli.rs` & `noble-lower/src/build_ffi.rs`) |
| `claim_registry.rs` | 1,261 | 569 | 692 | Active TCB: closed `ClaimRegistry` gate |
| `release/receipt.rs` | 841 | 701 | 140 | Active TCB: v2 `ReleaseReceipt` + LMS offline receipt verification |
| `equiv.rs` | 650 | 582 | 68 | **Non-TCB Legacy**: used ONLY by untrusted `noble-lower` (`0` trusted `noble-pcc` callers) |
| `certify.rs` | 618 | 429 | 189 | **Non-TCB Legacy**: used ONLY by untrusted `noble-lower` (`0` trusted `noble-pcc` callers) |
| `lib.rs` | 67 | 33 | 34 | Crate root + `noble_pcc_has_zero_dependency_on_noble_lower` guard |
| `release/mod.rs` | 45 | 45 | 0 | Sealed `release` module exports |

#### `crates/noble-lower/src/` (`98,411` LOC — Untrusted Compilers & Builders)
| Group | Files | Total LOC | Prod LOC | Test LOC | Active CI Gates? |
|---|---|---:|---:|---:|---|
| **Active Production Core** | `pure_noble_os.rs` (`13,194`), `store_world_regalloc.rs` (`9,358`), `store_world_emit.rs` (`3,850`), `bin/noble-multi-isa.rs` (`3,680`), `main.rs` (`3,071`), `bp_o1_dispatch.rs` (`2,116`), `bin/noble_synth_check.rs` (`2,118`), `package_so.rs` (`1,642`), `bin/noble_package.rs` (`140`), `lib.rs` (`51`) | 39,220 | 33,241 | 5,979 | **YES** (Steps 1–3B, `r5-hw-full`, PQC, Phase 2, Lattice DAG) |
| **Active/Legacy Bridge (`NSSA-0/1` & hash propagation)** | `propagate_hash.rs` (`5,082`), `avx2_emit.rs` (`1,831`), `emit_kernels.rs` (`1,146`), `nssa_call_emit.rs` (`1,081`) | 9,140 | 6,049 | 3,091 | Partial (`s1_live_producer...`, `NSSA-0/1` leaf/linked tests) |
| **Legacy Pre-R5 Unikernel Builders** | `unikernel.rs` (`7,716`), `unikernel_net.rs` (`3,881`), `unikernel_mesh.rs` (`2,785`), `unikernel_os.rs` (`2,570`), `unikernel_resp.rs` (`2,378`), `unikernel_blk.rs` (`1,668`) | 20,998 | 17,677 | 3,321 | Unit tests only (`0` refs in `.github/`, `scripts/`, `workflows/`) |
| **Experimental RWKV-7 GPU/PTX Suite** | `lower_rwkv7_scaled.rs` (`4,182`), `lower_rwkv7_1b5_fast.rs` (`2,852`), `lower_rwkv7_1b5.rs` (`1,837`), `rwkv7_tensor_superopt.rs` (`1,676`), `lower_rwkv7_layer.rs` (`1,424`), `lower_wkv7_scan.rs` (`941`), `rwkv7_constrained_decode.rs` (`824`) | 13,736 | 13,441 | 295 | **NONE** (`0` CI/script/workflow refs; historical `milestone-42..46` scripts only) |
| **Dead LSP Server** | `lsp_server.rs` (`4,949`) | 4,949 | 4,122 | 827 | **NONE** (`0` CI/script/workflow refs; humans never author `.nssa`) |
| **Experimental CUDA/MLX/MLIR/GEMM/LLVM-GPU** | `lower_gemm_tiled.rs` (`1,164`), `lower_llvm_gpu.rs` (`607`), `lower_mlx.rs` (`527`), `lower_cuda_hip.rs` (`373`), `lower_mlir.rs` (`306`) | 2,977 | 2,977 | 0 | **NONE** (`0` CI/script/workflow refs; note 2 shared target-triple consts in `lower_llvm_gpu.rs`) |
| **Legacy Native/FFI/Crossover/Certify Glue** | `build_ffi.rs` (`2,054`), `lower_noble_native.rs` (`1,963`), `crossover_search.rs` (`1,856`), `certify_pipeline.rs` (`1,518`) | 7,391 | 6,698 | 693 | **NONE** (`0` CI/script/workflow refs; `certify_pipeline.rs` pulls in `lower_{cuda_hip,mlx,mlir,llvm_gpu,noble_native}` + `noble_pcc::{certify,equiv}`) |

---

## 3. Exact Module Coupling & Reclaimability Analysis

### 3.1 `crates/noble-lower` Experimental & Legacy Coupling
Every experimental module in `crates/noble-lower` has clean, shallow edges:
- **RWKV-7 cluster (`13,736` LOC):** Only referenced by `crates/noble-lower/src/lib.rs`, `src/main.rs` (5 CLI match arms: `lower-rwkv7-1b5`, `emit-rwkv7-constrained`, `lower-rwkv7-1b5-fast`, `emit-rwkv7-tensor-superopt`, `emit-rwkv7-scaled`), internal pairs (`rwkv7_constrained_decode -> lower_rwkv7_1b5`, `rwkv7_tensor_superopt -> lower_rwkv7_1b5_fast`), and `lower_wkv7_scan` importing `X86_64_DATALAYOUT`/`X86_64_TRIPLE` from `lower_llvm_gpu` + `InputRelation` from `noble_pcc::equiv`.
- **GPU/MLIR/MLX/GEMM cluster (`2,977` LOC):** Referenced only by `lib.rs`, `main.rs`, and `certify_pipeline.rs` — plus `lower_llvm_gpu::{X86_64_DATALAYOUT, X86_64_TRIPLE}` imported by `lower_noble_native.rs`, `build_ffi.rs`, and `lower_wkv7_scan.rs`. Copying those 2 string constants (or moving them together into `noble-lower-experimental`) decouples the entire cluster immediately.
- **Dead LSP server (`lsp_server.rs`, `4,949` LOC):** Referenced ONLY by `lib.rs` and 2 lines in `main.rs` (`lsp`, `check`). Zero external consumers anywhere in `.github/`, `scripts/`, `tools/`, `workflows/`, or `verification/`.
- **Legacy FFI/Crossover/Certify cluster (`7,391` LOC):** Referenced only by `lib.rs` and `main.rs` (`build-native`, `build-ffi`, `certify-kernel`, `unified-certify`, `crossover-search`). Moving `certify_pipeline.rs` + `lower_gemm_tiled.rs` + `lower_rwkv7_layer.rs` + `lower_wkv7_scan.rs` simultaneously eliminates **100% of external references** to `noble_pcc::certify` and `noble_pcc::equiv`!

### 3.2 `crates/noble-pcc` Legacy Pre-`StoreWorld` Coupling
1. **Immediate zero-coupling TCB ejection (`certify.rs` + `equiv.rs` = `1,268` LOC):**
   - Zero callers inside `noble-pcc` outside `certify.rs -> equiv.rs` itself.
   - Only callers are untrusted `noble-lower` (`main.rs`, `certify_pipeline.rs`, `lower_gemm_tiled.rs`, `lower_rwkv7_layer.rs`, `lower_wkv7_scan.rs`, `lib.rs` re-export).
   - Moving `certify.rs` + `equiv.rs` into `noble-lower-experimental` removes `1,268` LOC from trusted `noble-pcc` with zero CI risk.
2. **Pre-`StoreWorld` verifiers (`pcc_elf.rs`, `pcc_mem.rs`, `pcc_leaf.rs`, `pcc_linked.rs`, `verify_elf.rs` = `45,657` LOC):**
   - **Shared TCB primitives to extract FIRST (~`1,800` LOC total) into `crates/noble-pcc/src/release/` (or `elf_extract.rs`):**
     - From `pcc_elf.rs`: `PINNED_LEAN_435_BINARY_SHA256`, `PINNED_CON_RON_435_SHA256`, `DEFAULT_LEAN_BIN`, `LeanTrustOptions`, `apply_scrubbed_lean_env_with_paths`, `extract_elf_symbol_text*`, `extract_elf_dynamic_symbol_text_loader_view_only`, `MAX_PCC_LINKED_TEXT_BYTES` (~`1,200` LOC).
     - From `pcc_leaf.rs` & `pcc_linked.rs`: `VerifiedOleanBytes`, `validate_leanchecker_paranoid_output`, `ExpectedManifestPin`, `ManifestFileLock`, `VerifiedCallSiteInfo`, `LeafKernel` (~`600` LOC).
   - **Active CI gates that currently exercise `pcc_leaf` / `pcc_linked`:**
     - `.github/workflows/noble-ci.yml`: `release::check::tests::live_triple_kernel_certify_all_five_families` and `pcc_report::tests::s1_live_producer_to_pcc_report_and_linkset_v2_leaf_roundtrip`, plus `tools/noble-linkset/verify-linkset-solve.mjs` (`check-linkset`/`admit-linkset`).
     - Therefore, `pcc_leaf` and `pcc_linked` must move cleanly into a sibling `crates/noble-pcc-legacy` crate (or Cargo feature `legacy-verifiers` disabled by default on the minimal shipping `noble-pcc` binary and enabled in the legacy CI job) rather than being deleted abruptly.
3. **Inline `#[cfg(test)]` separation (`67,438` LOC = `38.0%` of `noble-pcc/src/`):**
   - Moving the large integration/negative-control test suites out of `crates/noble-pcc/src/{pcc_report,linkset,pcc_elf,refinement_store,pcc_mem,pcc_store_world,pcc_linked,bridge_audit}.rs` into `crates/noble-pcc/tests/` reduces `noble-pcc` production library source files from `177,457` LOC down to ~`110,019` LOC immediately (zero tests removed, faster `cargo build --release -p noble-pcc` and cleaner TCB code review).

---

## 4. Concrete Zero-Breakage Extraction & Retirement Plan

| Phase | Target Crate / Source Files | Action & Destination | Prerequisite Decoupling (Zero Breakage) | Exact LOC Reclaimed from `noble-pcc` | Exact LOC Reclaimed from `noble-lower` | CI Gates Preserved |
|---|---|---|---:|---:|---:|---|
| **Phase 1A** | `noble-lower`: `lsp_server.rs` (`4,949`) | **Retire / Delete** (humans never write `.nssa`; `0` CI/script refs) | Remove `pub mod lsp_server;` and 2 `main.rs` arms (`lsp`, `check`) | 0 | **4,949** | 100% (`0` CI refs) |
| **Phase 1B** | `noble-lower`: 7 RWKV-7 files (`13,736`) + 5 GPU/MLIR/MLX/GEMM files (`2,977`) + 4 legacy native/FFI/crossover/certify files (`7,391`) | **Extract** to optional workspace crate `crates/noble-lower-experimental` (excluded from default `noble-lower` release build) | Move `certify.rs` + `equiv.rs` (`1,268` LOC) from `noble-pcc` into `noble-lower-experimental` simultaneously; remove 10 legacy CLI arms from `noble-lower/src/main.rs` (~`600` LOC) | **1,268** | **24,104** *(+~600 `main.rs`)* | 100% (`0` CI refs; preserves historical `milestone-26..46` scripts via `noble-lower-experimental` binary) |
| **Phase 2** | `noble-pcc`: `pcc_elf.rs` (`17,168`), `pcc_mem.rs` (`12,411`), `verify_elf.rs` (`1,296`) | **Extract shared ~1,200 LOC** pins/env/ELF-extract helpers into `release/env.rs` + `elf_extract.rs`; move remaining **~`29,675` LOC** to `crates/noble-pcc-legacy` | Move `ProofMode` shared enum or gate legacy `prove-elf-btv`/`verify-elf-pcc`/`prove-mem-btv`/`verify-mem-pcc`/`verify-elf` behind `noble-pcc-legacy` | **~29,675** | 0 | 100% (`verify-release-claims.mjs`, `connected-pcc-live-replay-gate`, `verus-pinned-proof-gate`) |
| **Phase 3** | `noble-pcc`: `pcc_leaf.rs` (`6,094`), `pcc_linked.rs` (`8,688`) | **Extract shared ~600 LOC** (`VerifiedOleanBytes`, paranoid sentinel, manifest pin/lock) into `release/custody.rs`; move remaining **~`14,182` LOC** to `crates/noble-pcc-legacy` | Update `live_triple_kernel_certify_all_five_families` and `s1_live_producer...` in CI to test `noble-pcc-legacy` or migrate to `StoreWorld`-only families | **~14,182** | 0 | 100% (keeps `NSSA-0/1` tests runnable in `noble-pcc-legacy`) |
| **Phase 4** | `noble-lower`: 6 legacy `unikernel*.rs` files (`20,998`) + `avx2_emit`/`emit_kernels`/`nssa_call_emit` (`4,058`) | **Extract** to `crates/noble-unikernel-legacy` | Keep `pure_noble_os.rs` (`13,194` LOC) as the sole shipping PVH builder in `noble-lower` | 0 | **25,056** | 100% (`r5-hw-*`, Step 2/3, PQC, Phase 2 untouched) |
| **Phase 5** | `noble-pcc`: inline `#[cfg(test)]` modules in remaining active `src/*.rs` (`pcc_report`, `linkset`, `refinement_store`, `pcc_store_world*`, `bridge_audit`, `release/*`) | **Move** integration/adversarial test suites into `crates/noble-pcc/tests/` | Expose minimal `pub(crate)` / test-helper hooks where needed; zero test deletions | **~48,000** *(moved from `src/` to `tests/`)* | 0 | 100% (`cargo test --locked --workspace` count unchanged) |

### Summary of Total Reclaimable Surface

| Metric | Current Baseline | After Phases 1–3 (Zero-Breakage Core Split) | After Phases 1–5 (Full Hygiene + Test Separation) |
|---|---:|---:|---:|
| **`crates/noble-pcc/src/` LOC** | `177,457` | **`~132,332`** (`-45,125` LOC, `-25.4%`) | **`~84,332`** (`-93,125` LOC, **`-52.5%`**) |
| **`crates/noble-lower/src/` LOC** | `98,411` | **`~68,758`** (`-29,653` LOC, `-30.1%`) | **`~43,702`** (`-54,709` LOC, **`-55.6%`**) |
| **Combined `noble-pcc` + `noble-lower` `src/` LOC** | `275,868` | **`~201,090`** (`-74,778` LOC, `-27.1%`) | **`~128,034`** (`-147,834` LOC, **`-53.6%`**) |

*(Note: Combined with Track 2's data-driven `SpecProfileManifest` collapse of repetitive Rust profile glue in `pcc_report.rs`, the trusted `noble-pcc` production audit surface can shrink even further below `60,000` LOC while preserving 100% of Verus and triple-kernel Lean guarantees.)*

---

## 5. Mandatory Verification Checklist for Executing Any Split Phase

Before merging any phase above to `main`, all of the following gates MUST pass cleanly:

1. `cargo test --locked --workspace` (zero test count regression unless an explicitly retired dead module like `lsp_server` is deleted).
2. `cargo clippy --locked --workspace --all-targets -- -D warnings`.
3. `cargo test --locked -p noble-pcc -- --nocapture noble_pcc_has_zero_dependency_on_noble_lower` AND `! cargo tree --locked -p noble-pcc | grep -q noble-lower`.
4. `./scripts/check-tcb-hygiene.sh` (zero `#[allow(...)]` in hardened modules, `#![forbid(unsafe_code)]`, zero `Deserialize` on proof witnesses, zero `.olean` files, `AGENTS.md <= 22,000 B`).
5. `bun scripts/verify-release-claims.mjs --check-only` + `bash scripts/verify-pqc-ci.sh --mode hosted`.
6. Self-hosted Nix gates: `./scripts/verify-verus.sh` (`400/400`) and `.github/workflows/noble-ci.yml`'s `connected-pcc-live-replay-gate` + `lattice-workflow-dag-gate`.

---

Upstream Friction: none
