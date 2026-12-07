# Noble (`OnixResearch/noble-lang`) — Detailed Architecture, Integration Matrix & Historical Roadmap

> Companion reference document extracted from [`AGENTS.md`](../AGENTS.md) to keep `AGENTS.md` strictly under the `22,000`-byte rule-size ratchet. For live milestone status, receipts, and open capability boundaries, see [`docs/vault/05-nssa2b-direction-and-open-boundaries.adoc`](vault/05-nssa2b-direction-and-open-boundaries.adoc), [`docs/vault/06-step2-composed-auth-nvme-receipts.adoc`](vault/06-step2-composed-auth-nvme-receipts.adoc), and [`docs/vault/07-step3-blind-ai-nvme-replacement-receipts.adoc`](vault/07-step3-blind-ai-nvme-replacement-receipts.adoc).

## 1. Hourglass Architecture & 4-Layer Content-Addressed Identity

Noble is an **AI-authored, general-purpose, ISA-agnostic & execution-fabric-agnostic, total, UB-free, content-addressed multi-target language** built on an **Hourglass Architecture** with **Proof-Carrying Code (PCC)** down to exact target artifacts — anchored by a minimal first-order **`Noble SSA` waist** and **pluggable generic target validators below** targeting bare-metal Ring-0 unikernels (Cloud Hypervisor / QEMU KVM, zero Linux/BIOS/libc), in-order CPUs/DSPs (`riscv64`/`rv32`/VLIW), FPGA/RTL hardware pipelines, reusable **WebAssembly (`wasm32`)** browser deployment, GPU/TPU/systolic accelerators (`PTX`/`SPIR-V`), and region-linear Interaction-Net dataflow fabrics.

Every specification, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3 layers (`nssa_merkle` + `refinement_store` + `tools/noble-spec-dossier/`):

1. **`spec_id`** = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` — 100% target-, ISA-, and fabric-agnostic.
2. **`contract_id`** = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` — portable across targets; absent/unconstrained grades omitted (**sparse-grade invariance**).
3. **`abi_id`** = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` — target calling convention, stack bound, and clobbers.
4. **`impl_cert`** = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` — concrete verified binding.

Renaming variables, reformatting, or moving files invalidates zero proofs; compositional calls (`NSSA-1`) and zero-trust hot-swaps bind callees by BLAKE3 hash/contract with directional subsumption (`c_new ⊑ c_old`); and the same hash chain extends down to in-guest Ring-0 RX and browser WASM boot verification.

### Honest Pluggable Verification Tiers (`T1` / `T2` / `T3`)
- **`T1_NATIVE_BYTES`:** Out-of-order CPUs (`x86_64`/`aarch64`) with step/instruction-count grades only; in-order CPUs/DSPs (`riscv64`/`rv32`/VLIW) where exact cycle-WCET grades are provable.
- **`T1_RTL_HARDWARE`:** FPGAs / hardware pipelines with exact cycle latency, initiation interval `II`, LUT/BRAM grades, POD-only streaming buffers.
- **`T2_PORTABLE_BYTECODE`:** `wasm32` bytecode — browser/host WASM JIT explicitly disclosed outside Lean TCB.
- **`T3_ACCEL_IR`:** GPU/TPU/systolic `PTX`/`SPIR-V` — pure data-parallel `par_for`, `exact`/`approx` float grades, vendor compiler/driver explicitly disclosed outside Lean TCB.

### Type-Theory Feature Priorities (Detailed)
1. **Compositional `call` & linking:** Separate certification of callers and callees via exported contracts (values, owned spans, frame preservation, ABI resources, static stack bound, sparse grades, and OOM success regions) without reopening callee instruction traces.
2. **Narrow integers, packed big-endian wire views (`PackedLayout`), and tagged enums** for protocol state (explicitly distinguishing partial/truncated stream input from invalid frames).
3. **Length-indexed slices & extents as proof obligations:** Ghost lengths/offsets checked in mathematical integers via `omega` or reflective Farkas LIA ACC certificates *before* wrapping machine pointer arithmetic — never post-wrap bounds checks.
4. **Disjointness by construction & POD-Only Index-Based Store Invariant:** Linear/affine `buf` ownership with region-branded `split_at`/`join`, path-sensitive linearity across `if`/loop joins, second-class `let`/`inout`/`sink` borrows, and **POD-only arenas/pools addressed strictly by typed integer handles (`Handle<T, ρ>` / generational indices)** — zero raw pointers stored in memory.
5. **Volatile, DMA & Host I/O Typestate Regions:** Explicit CPU-owned vs device-owned buffer states, adversarial fresh-read semantics, ordered observable MMIO/DMA writes, mandatory copy-out → validate → use (zero double-fetch), and unified linear typestate tokens under finite-trace Omnisemantics (`omniExec`).
6. **Bounded step execution & Fabric-Honest Timing Grades:** Verify `poll_step` / `step(State, Event)` / `process_batch` against explicit iteration/probe/stack budgets — instruction/step-count bounds on out-of-order CPUs; exact cycle-WCET / initiation interval (`II`) grades strictly on deterministic in-order CPUs/DSPs and FPGA/RTL targets.
7. **Single linear `World` state & Race-Free Concurrency:** Thread explicit linear state through per-event `step(State, Event)` handlers (no hidden mutable globals; poll-mode single-core `IF=0` hypothesis stated explicitly on bare metal), scaling strictly via share-nothing linear-message actors and disjoint `par_for`.

## 2. Integration Status Matrix

Distinguish strictly between **Production Rust ↔ Lean/Verus Wired** pipelines and **Standalone Verified Prototype Modules**:

| Integration Status | Components / Proof Modules | Notes |
|---|---|---|
| **Production Shipping PVH Release Profiles (`noble-lower` → ELF → `noble-pcc` → Verus + Triple-Kernel Lean)** | Step 1 `r5-hw-nvme-connected` (`NobleNvmeConnectedE2E`), Step 2 `r5-hw-composed-authorized-nvme` (`NobleComposedNvmeAuthE2E`), Step 3 Option-A parametric `r5-hw-authorized-nvme-submit` (`NobleNvmeQueueReflectiveSem`, admitting both Candidate A and post-freeze blind Anthropic Fable 5.2 Candidate B on the same frozen `noble-pcc` binary) | Single immutable `LoaderImage<StaticPvh>` + Verus `audit_static_pvh_boot_image` (`400/400`) + hardened bridge audit (`0` non-root edges) + `CertifiedRootGraph` + Lean 4.35 / `nanoda_bin` 8 MiB / `con-ron --verified --jobs=1` / `leanchecker-paranoid --fresh` + live post-admission QEMU KVM `ObservedRun`. |
| **Production Core PCC Pipelines** | `NSSA-1.5` scalar callers (`X86_64CallLinkSem`), `NSSA-1.6` contract-bound late binding (`X86_64ContractSwapSem`), `NSSA-2A/2B/2C` `StoreWorld` & linked regalloc (`X86_64StoreWorldSem`, `X86_64RegAllocSem`, `X86_64RegAllocLinkedSem`), `HW-56` / `NSSA-3C` VirtIO RX+TX unikernel | Full untrusted Rust emitter → loader-view ELF64 → consumer-owned `noble-pcc` → triple-kernel Lean; `CalleeRegistry` resolves certified callees while `refinement_store` serves Alive2/pinned refinements. |
| **Linkset Policy / Structural Interop** | `D1/D2` Linkset Checker/Solver (`NobleLinksetSem`, `linkset.rs`, `solve.mjs`) | Live JS↔Rust `check-linkset`/`admit-linkset` interop (`structural_policy_ok` vs receipt-backed `admitted`). |
| **Portable Browser WASM (`T2_PORTABLE_BYTECODE`)** | Pure-Noble Browser WASM MVP (`tools/noble-wasm-unikernel/`) | Compiled via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` (NOT `noble-lower --target wasm32`); browser JIT outside Lean TCB. |
| **Standalone Verified Research / Target Prototype Modules** | `NobleAccBoundsSem`, `NobleCoreWasmT2Sem`, `NobleOmniActorsSem`, `NobleHintCutSem`, `Riscv64InOrderSem`, `FpgaRtlPipelineSem`, `NobleJsonPortableSem`, `X86_64PccTcbSem`, `X86_64CheckEnvSem`, `NobleBlockParamBvSem`, `NobleSpecializerRelSem`, `NobleRtlRecurrenceEquivSem`, `NoblePddbAeadSpec`, `NoblePtBootInitBridge` | Pure Lean 4.35 + `nanoda_bin` verified against standalone `.mjs` harnesses; pending full Rust pipeline integration where applicable. |

## 3. Historical Foundation Roadmap (`NSSA-0` .. `NSSA-3`, Completed)

1. **`NSSA-0` — Clean Cutover & 3-Crate Split (Complete):** Tagged `v0-final`; replaced `tools/noble-gpu-lower` with `crates/noble-ssa`, `crates/noble-lower`, and `crates/noble-pcc` (later joined by Verus-verified `#![no_std]` `crates/noble-pcc-core`); wired all 4 leaf kernels (`resp_index_lf_avx512`, `bytes_eq_avx512`, `rfc1071_cksum_u8`, `fnv1a_hash_u8`).
2. **`NSSA-1` — Generic Compositional `call` & Hash-Bound Linking (Complete):** Reusable Lean validator + linking theorem + static stack-bound theorem over `CalleeRegistry` with linear `nanoda_bin` check-time scaling and zero bespoke per-function Lean.
3. **`NSSA-2` — Packed Wire Views, Linear `World` State, Chained `StoreWorld` & Browser WASM MVP (Complete):** Generic `.nssa -> StoreWorldProg` acceptance, monotonic `unverified_text_bytes` CI gate, chained `call_sw` certified stores (`NSSA-2C`), and 100% pure-Noble browser WASM unikernel (`tools/noble-wasm-unikernel/`).
4. **`NSSA-3` — Volatile/DMA 3-Tier Semantics & Verified VirtIO RX+TX Hot Path (Complete):** Instruction-derived 3-tier DMA isolation (`X86_64VirtioDmaSem`), verified VirtIO 1.0 TX reclaim/submit (`X86_64VirtioTxSem`), and Pure Noble OS PVH microkernel progression into Steps 1–3 (`docs/vault/05..07`).
