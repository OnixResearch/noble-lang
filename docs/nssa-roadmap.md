# Noble SSA — Architecture & Execution Plan (`NSSA-0` → `NSSA-3`)

> Canonical post-`GPU-HW-54` engineering plan synthesized from architectural review (`GPT 6.2 Astra`, `Claude Fable 5.2`) and finalized project decisions. Governs all milestones after `GPU-HW-54`. See also root [`AGENTS.md`](../AGENTS.md).

## 1. Strategic Architecture

Noble is a **single-language, single-proof-pipeline systems language (`Noble SSA`)** built around four pillars:

1. **Unison-Style BLAKE3 Content-Addressed Functions & Proofs:**
   - Every Noble SSA function and module is identified by its canonical alpha-normalized BLAKE3 Merkle hash (`nssa_merkle`).
   - Verified compositional linked callees resolve via `CalleeRegistry` (in `noble-ssa`/`noble-pcc`), while `refinement_store` serves Alive2/pinned refinement records keyed by `(ssa_blake3, text_blake3, proof_scope)`.
   - Renaming, formatting, or moving files invalidates **zero** proofs; compositional calls bind callees cryptographically by BLAKE3 hash; and the exact same BLAKE3 chain extends into Ring-0 bare-metal RX verification and browser WASM boot checks.
2. **Proof-Carrying Code (PCC) Down to Exact Machine Bytes:**
   - The compiler (`noble-lower`) is **100% untrusted** (it can emit aggressive AVX-512BW, BMI1/BMI2, or AI-superoptimized schedules freely).
   - A minimal trusted consumer (`noble-pcc`) binds the top-level theorem statement by hash and runs **pure Lean 4.35** (`["propext", "Classical.choice", "Quot.sound"]` only — `0 sorryAx`, `0` native axioms), independently re-checked by **`nanoda_bin` (strict 8 MB stack)** and **`leanchecker-paranoid --fresh`**.
3. **Pure Ring-0 Bare-Metal HFT/SmartNIC Model + Explicit FFI Cold Path:**
   - Hot-path code runs in Ring 0 bare-metal (Cloud Hypervisor / QEMU KVM PVH unikernel, zero Linux/BIOS/libc, 4 KB hardware W^X + unmapped `P=0` guard pages) — no Ring 3↔0 `syscall` detour.
   - Cold-path glue (boot, PCI setup, host/OS integration) crosses an **explicit FFI boundary** with explicit call-contract preconditions rather than maintaining a second Charon/Aeneas verification pipeline. The FFI shell shrinks monotonically as **absolute unverified `.text` bytes decrease** over time (never a ratio gate that codegen bloat could game).
4. **Reusable Browser WebAssembly Target (`tools/noble-wasm-unikernel/`):**
   - Second-tier portable deployment (`unkernel`-style `NobleUnikernel.boot()`, `vm.connect()`, `vm.fetch()`, `vm.ping()`) with direct **Noble SSA → WebAssembly 1.0** compilation (`nssa-to-wasm.mjs`, zero Clang/LLVM for Noble code). Browser JIT stays in its TCB.

---

## 2. Current Verified Baseline (End of `GPU-HW-54` / `HW-55`)

| Component | Status | Key Verified Metrics |
|---|---|---|
| `resp_index_lf_avx512` (`.nssa` → x86_64) | **Proved & Load-Bearing Live** | `191 B` AVX-512BW+BMI1/BMI2, `nanoda_bin` `2.45–2.76 s` (`0` native axioms), `5,959` dual-`PROT_NONE` checks, `16.09 GB/s` (`2.84×` scalar Clang), live stub ablation `0/13 FAIL` |
| `bytes_eq_avx512` (`.nssa` → x86_64) | **Proved & Silicon-Fuzzed** | `134 B` AVX-512BW, `nanoda_bin` `6.61 s` (`0` native axioms), `6,882` dual-`PROT_NONE` checks, `354 GB/s` at 4 KiB (`1.67×` `libc memcmp`) |
| `rfc1071_cksum_u8` (`.nssa` → x86_64) | **Proved & Silicon-Fuzzed** | `215 B` 32B carry-chain x86_64, `nanoda_bin` `7.35 s` (`0` native axioms), `6,054` `PROT_NONE` checks, `39.3 GB/s` |
| `fnv1a_hash_u8` (`.nssa` → x86_64) | **Proved & Silicon-Fuzzed** | `47 B` x86_64, `nanoda_bin` `0.90 s` (`0` native axioms), `5,566` `PROT_NONE` checks, `1.22 GB/s` |
| Bare-Metal PVH Unikernel (`Cloud Hypervisor 54.0` + `QEMU KVM`) | **Live Modern VirtIO 1.0 MMIO** | `75.9 KB`, `0` W+X, `22.7 ms` cold boot to ready, `26.6 ms` to first live TCP `PONG`, `12.48 µs` p50 `PING`, `815k req/s` `P=64`, `13/13` conformance on both VMMs |
| Browser WASM Unikernel (`tools/noble-wasm-unikernel/`) | **Live Hybrid (5 `.nssa` → `.wasm` kernels + C shell)** | `791 B` direct-compiled `.nssa`→`.wasm` (`1,250/1,250` diff pass), `0.10 ms` boot, `13/13` virtual Ethernet/TCP conformance, `1.42M req/s` `P=64`, live in-browser compile & hot-swap |

**Honest Gap:** The 4 proved x86_64 leaf kernels total `587 B` (`< 1%` of the `75.9 KB` bare-metal image). Crossing from a verified leaf-kernel collection to a scalable verified systems compiler requires `NSSA-1` → `NSSA-3` below.

### 2.1 Current Integration Status Matrix

To avoid conflating end-to-end Rust compiler/verifier wiring with standalone Lean research proofs, every verified module is tracked explicitly by integration tier:

| Integration Tier | Modules / Milestones | Pipeline & Status |
|---|---|---|
| **Production End-to-End (Rust `noble-lower` → ELF → `noble-pcc` → Lean/`nanoda_bin`)** | **`NSSA-1.5`** scalar callers | `noble-lower compile-linked-call` → ELF64 `.so` + data-only witness → `noble-pcc verify-linked-pcc` (`X86_64CallLinkSem` + `nanoda_bin` 8 MB) |
| **Production End-to-End (Rust `noble-lower` → ELF → `noble-pcc` → Lean/`nanoda_bin`)** | **`NSSA-1.6`** contract-bound late binding | `noble-lower compile-linked-call --contract-impl` → `noble-pcc verify-linked-pcc --target-profile` (`X86_64ContractSwapSem` + `CalleeRegistry`/`ContractRegistry`) |
| **Production End-to-End (Rust `noble-lower` → ELF → `noble-pcc` → Lean/`nanoda_bin`)** | **`NSSA-2A`** `StoreWorld` mutable KV/wire transactions | `noble-lower compile-store-world` (`wire_echo_be` `366 B`, `kv_wire_tx` `3,030 B`) → `noble-pcc verify-store-world-pcc --independent-kernel` (`X86_64StoreWorldSem` + `nanoda_bin` 8 MB + `leanchecker-paranoid --fresh`) + live AMD Zen 5 `PROT_NONE` execution |
| **Production End-to-End (Rust `noble-pcc` + Solver)** | **`D1/D2`** Linkset checker/solver | `tools/noble-linkset/solve.mjs` (D2 solver) + `noble-pcc check-linkset` / `admit-linkset` (D1 trusted Rust checker aligned with `NobleLinksetSem`) |
| **Production End-to-End (Rust Unikernel + PCC Kernels)** | **`HW-56`** 6-kernel live Cloud Hypervisor / QEMU PVH unikernel | `noble-lower build-unikernel` wiring all 6 `nanoda_bin`-proved kernels (4 leaf kernels + VirtIO RX consume/recycle) live on Cloud Hypervisor & QEMU KVM |
| **Portable Browser WASM (`T2_PORTABLE_BYTECODE`)** | Pure-Noble Browser WASM MVP (`tools/noble-wasm-unikernel/`) | Compiled directly via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` (NOT `noble-lower --target wasm32`; browser JIT remains outside Lean TCB) |
| **Standalone Verified Research / Target Prototype Modules** *(Lean 4.35 + `nanoda_bin` verified against standalone harnesses; pending future Rust `noble-lower`/`noble-pcc` integration)* | `NobleAccBoundsSem`, `NobleCoreWasmT2Sem`, `NobleOmniActorsSem`, `NobleHintCutSem`, `Riscv64InOrderSem`, `FpgaRtlPipelineSem`, `NobleJsonPortableSem`, `X86_64PccTcbSem`, `X86_64CheckEnvSem` | Pure Lean 4.35 + `nanoda_bin` 8 MB verified via dedicated `.mjs` harnesses; NOT yet wired into production Rust `noble-lower` → `noble-pcc` CLI subcommands |

> **Store & Target Honesty Notes:**
> - Portable `wasm32` currently compiles via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` (there is no `noble-lower --target wasm32` backend yet).
> - Compositional linked callers (`verify-linked-pcc`, `verify-store-world-pcc`) resolve callees through `CalleeRegistry` (plus `--callee-store` JSON), whereas `refinement_store` serves Alive2/pinned refinement records.

---

## 3. Target Crate & Directory Layout (`NSSA-0`)

```text
noble/
├── Cargo.toml                  # Clean root workspace: noble-ssa, noble-lower, noble-pcc
├── crates/
│   ├── noble-ssa/              # Canonical SSA AST/parser, Unison BLAKE3 Merkle store (nssa_merkle), CalleeRegistry/ContractRegistry, linearity & bounds checks, target profiles (minimal parser/AST subset imported by noble-pcc is transitively part of the statement-binding TCB)
│   ├── noble-lower/            # Untrusted: x86_64/AVX2/AVX-512, StoreWorld, GPU/PTX emitters, PVH unikernel builder, data-only witnesses (ZERO Lean source emission; wasm32 currently lives in tools/noble-wasm-unikernel/nssa-to-wasm.mjs)
│   └── noble-pcc/              # TRUSTED (minimal, #![forbid(unsafe_code)]): loader-view ELF parser, BLAKE3 refinement_store (Alive2/pinned refinements), exclusive consumer-owned hash-pinned Lean statement binder, linkset checker, Lean/nanoda_bin/leanchecker-paranoid runner
├── lean/Noble/                 # TRUSTED semantics (migrated cleanly after NSSA-0 stabilizes)
├── kernels/                    # Canonical .nssa source modules (indexed by BLAKE3)
├── tools/noble-wasm-unikernel/ # Reusable browser WASM unikernel & live SSA->WASM console
├── proofs/                     # Frozen historical v0 foundations (out of SSA dependencies; cherry-pick lemmas like PackedLayout/RegionProtocol on merit)
└── verification/               # End-to-end milestone & Zen 5 silicon fuzz harnesses
```

---

## 4. Milestone Plan (`NSSA-0` → `NSSA-3`)

> **Hard Gate & Option A / Option B Kill-Criterion Reconciliation (`H4`):**
> Noble explicitly separates two complementary verification lanes so the `NSSA-1` scaling gate is never conflated with untrusted-prover cryptography/SIMD proofs:
> 1. **Option A Reflective Path (Zero Bespoke Per-Function Lean):** Governs general OS / `StoreWorld` `.nssa` services (`kernels/os/*.nssa`). New OS/service callers MUST certify reflectively (`validateStoreWorldLinked_sound` + `checkStoreWorldSafeWithCallees_sound`) with linear `nanoda_bin` check time and **zero bespoke per-function Lean scripts**.
> 2. **Option B Untrusted-Prover Path (Bespoke Producer Proofs Checked by Fixed Small Consumer):** Explicitly **permitted** for flagship cryptography, SIMD/AVX2, TSO concurrency, and deep algebraic equivalence proofs (e.g., ChaCha20, ML-KEM-1024 NTT/poly, ML-DSA-87 NTT/poly, Keccak-f[1600]/SHA-3). Proof **production** is untrusted and may use arbitrary pure Lean 4.35 proofs (`⊆ ["propext", "Classical.choice", "Quot.sound"]`), while consumer **checking** (`noble-pcc` / `noble-witness-check` + triple-kernel replay) remains fixed, small, and independent of proof-script complexity.
> 3. **Compositional Hash-Bound Linking in Both Lanes:** Hash-bound compositional linking (`call` / `call_sw` with non-empty `List LinkedCallee`, NOT `nil_link`) is exercised end-to-end in both Option A (`verify-store-world-pcc`) and Option B (`crates/noble-pcc/tests/option_b_linked_callee_proof.rs`).

### `NSSA-0` — Clean Cutover & 3-Crate Split
- **Archive v0:** Create git tag `v0-final` preserving 100% of concatenative Noble (`crates/noble-{kernel,contracts,wasm,cli,syndicate,ngraph*}`, Octet policy, `proofs/`).
- **Clean Workspace:** Remove deprecated v0 crates and the broken host-local `/nix/store/26a8...` Wasmtime pin from root `Cargo.toml` / `flake.nix` (keeping the pinned Lean 4.35 / `nanoda_bin` / LLVM 21 / Clang 21 / `wasm-ld` / Bun devShell intact).
- **3-Crate Split:** Split `tools/noble-gpu-lower` into `crates/noble-ssa`, `crates/noble-lower`, and `crates/noble-pcc`, enforcing a strict one-way dependency boundary (`noble-pcc` depends ONLY on `noble-ssa`, **never** on `noble-lower`).
- **Wire All 4 Proved Kernels:** Expose `resp_index_lf_avx512`, `bytes_eq_avx512`, `rfc1071_cksum_u8`, and `fnv1a_hash_u8` uniformly through `noble-lower` + `noble-pcc` and retire the `GPU-HW-` prefix.
- **Exit Gate:** `cargo test --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, `milestone-52`, `milestone-54`, and `verify-wasm-unikernel.mjs` all 100% green.

### `NSSA-1` — Generic Compositional `call` & Hash-Bound Linking (Make-or-Break Scaling Gate)
- **Language / IR:** Add `call @callee#<ssa_blake3>(args...)` with exported callee contracts (input/output values, readable/writable spans, frame preservation, callee-saved ABI, static stack bound).
- **Proof Architecture:** Build ONE reusable generic Lean validator + compositional linking theorem + static stack-bound theorem for scalar Noble SSA with `call`. Callees are resolved solely from their immutable BLAKE3-indexed contracts in `CalleeRegistry` (while `refinement_store` serves Alive2/pinned refinements) — **never** by reopening callee EVEX/x86 instruction traces.
- **Litmus Demo:** Hand `noble-lower` an unseen `>= 2 KB` caller:
  - Bounded KV lookup calling separately certified `fnv1a_hash_u8` + `bytes_eq_avx512`, and/or
  - Ethernet/IPv4/TCP header validator calling separately certified `rfc1071_cksum_u8`.
  Certify result, frame, ABI, and stack bound with **zero hand-written per-function Lean**, plus reject mismatched callee hash / unmet extent precondition fail-closed.
- **Kill Criterion (Scoped to Option A Reflective General-Purpose Pipeline — `H4` Reconciled):** Superlinear `nanoda_bin` check-time growth across 3 caller sizes, OR requiring bespoke per-function Lean proofs for general Option A OS / `StoreWorld` services (`kernels/os/*.nssa`). Untrusted-prover Option B bespoke proofs for flagship crypto, SIMD/AVX2, TSO concurrency, and algebraic equivalence theorems checked by the fixed Option B consumer are explicitly permitted outside this Option A kill criterion (see Hard Gate above).

### `NSSA-2` — Packed Wire Views, Tagged Enums, Bounded Slices, Linear `World` State & Pure-Noble Browser WASM MVP
- **Language / IR:**
  - Narrow integers (`u8`, `u16`, `u32`, `u64`) and packed big-endian wire views (importing `PackedLayout` arithmetic where useful).
  - Tagged enums distinguishing partial/truncated stream frames from invalid frames.
  - Length-indexed slices with linear/affine `split_at`/`join` disjointness checked via mathematical integers (`omega`) before wrapping machine pointer arithmetic.
  - Single linear `World` state threaded through bounded `poll_step` / `process_batch` handlers (no hidden mutable globals).
- **Bare-Metal Verification Gate:** Prove one bounded wire decode + stateful fixed-capacity KV/packet transaction against an executable Lean reference spec (covering collisions, truncation, full table, and rejected-frame state invariance).
- **Pure-Noble Browser WASM Unikernel MVP:** Compile a **100% pure Noble SSA** guest (L2/L3/L4 framing + protocol handler + stateful table — **0 lines of C, 0 Clang/LLVM**) directly via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` (portable JS/Bun compiler; not yet inside Rust `noble-lower`) into a standalone `.wasm` image running live in `tools/noble-wasm-unikernel/index.html`.
- **CI Metric Gate:** Publish **absolute unverified `.text` bytes** (`unverified_text_bytes`) on every build and fail CI if absolute unverified `.text` bytes increase (preventing slot-template code bloat from gaming a percentage ratio).

### `NSSA-3` — Volatile/DMA Semantics & Verified VirtIO 1.0 Split-Ring Hot Path
- **Device/DMA Semantics:** Formalize explicit CPU-owned vs device-owned descriptor/buffer states, adversarial fresh-read DMA semantics, ordered observable MMIO/DMA writes, and mandatory copy-out → validate → use (zero double-fetch) under an explicit single-core poll-mode `IF=0` hypothesis.
- **VirtIO Hot Path:** Implement and PCC-verify the VirtIO 1.0 split-ring RX/TX hot path (`consume used ring -> validate descriptor ID/len -> process verified transaction -> recycle to avail ring`), including ring wraparound and malformed/out-of-range device completions.
- **Exit Gate:** Live Cloud Hypervisor KVM execution trace proving every fast-path instruction between used-ring read and avail-ring write executes inside PCC-proven bytes, with remaining boot/PCI/device/hypervisor assumptions documented explicitly.

---

## 5. AI-Only General-Purpose Hourglass + CA-Store Architecture

To scale Noble from a verified bare-metal kernel pipeline into a **general-purpose, AI-authored, ISA-agnostic and execution-fabric-agnostic language** without inflating the Lean 4.35 / `nanoda_bin` Trusted Computing Base, Noble adopts an **Hourglass + Content-Addressed (CA) Store Architecture** built on **six load-bearing theories**, a **four-layer cryptographic identity**, and **Dual-Spec Dossiers**.

### 5.1 The Hourglass Architecture (ISA- & Fabric-Agnostic)

```text
  Above the Waist:  Noble Core (structured POD structs/enums, let/inout/sink borrows,
                    region-branded Arena/Handle<T, ρ>, rank-1 generics + layout dicts,
                    defunctionalized closures, bounded for, total step(State, Event))
                                     │
                     Single generic soundness theorem (elaborateCore_sound)
                                     ▼
  Narrow Waist:     Noble SSA / NobleMemSem (tiny first-order, total, UB-free SSA IR;
                    explicit regions, spans, contracts, sparse grades; linear nanoda_bin)
                                     │
                 Pluggable generic target/fabric validators (zero bespoke per-fn Lean)
         ┌───────────────┬───────────┴──────────┬──────────────────┬──────────────────┐
         ▼               ▼                      ▼                  ▼                  ▼
   OoO & In-Order     FPGA / RTL             Portable           GPUs / TPUs /     Dataflow /
    CPUs & DSPs     Hardware Pipes           Bytecode          Systolic Accel    Interaction-Net
  (T1_NATIVE_BYTES) (T1_RTL_HARDWARE)  (T2_PORTABLE_BYTECODE)  (T3_ACCEL_IR)    (OnixResearch/inets)
```

Every target and execution fabric plugs behind the **exact same portable `spec_id` and `contract_id`**:
- **Out-of-order CPUs (`x86_64`, `aarch64`) — `T1_NATIVE_BYTES`:** Verified down to exact machine bytes; timing grades use **step/instruction counts only** (never fake cycle-WCET claims on out-of-order silicon).
- **In-order / deterministic CPUs & DSPs (`riscv64`, `rv32`, VLIW) — `T1_NATIVE_BYTES`:** Verified down to exact machine bytes; **exact cycle-WCET grades** are provable and permitted.
- **FPGAs / hardware pipelines — `T1_RTL_HARDWARE`:** Verified to deterministic RTL pipelines with **exact cycle latency**, **initiation interval (`II`)**, **LUT/BRAM resource grades**, and POD-only streaming buffers.
- **Portable bytecode (`wasm32`) — `T2_PORTABLE_BYTECODE`:** Verified to exact WebAssembly 1.0 bytecode semantics; host/browser JIT compiler and VM runtime are explicitly disclosed outside the Lean TCB.
- **GPUs / TPUs / systolic accelerators (`PTX`, `SPIR-V`) — `T3_ACCEL_IR`:** Verified to structured accelerator IR for pure data-parallel `par_for` with explicit **`exact`/`approx` float grades**; vendor backend compiler (`ptxas`/SPIR-V compiler) and driver remain explicitly outside the Lean TCB.
- **Verified Dataflow / Interaction-Net Coordination Fabric (`OnixResearch/inets`):** Noble's byte-identically vendored `proofs/inets/InteractionNets.lean` (`1.93 MB`, zero-Mathlib Lean 4.35 — proving strong confluence, unique normal forms in exact step counts, simultaneous firing of independent pairs, compaction, and thread-machine work/time refinement) serves as Noble's verified dataflow/interaction-net coordination fabric for **dynamic non-series-parallel pipelines, speculative erasure, and bit-reproducible reductions**, plugged into the 4-layer CA store. Per `AGENTS.md §1`, `proofs/inets/` stays **strictly outside `noble-pcc`'s mandatory SSA checker dependencies** and connects strictly through the narrowed region-linear active-pair bridge.

### 5.2 The 6 Load-Bearing Theories

1. **Graded Contracts & Directional Subsumption:**
   - Sparse, content-addressed contract grades (`max_steps`, fabric-conditional `exact_cycles_wcet`, `initiation_interval_cycles`, `lut_budget`, `bram_bytes`, `float_mode`, capabilities, stack/clobber bounds, and explicit `oom_success_region`). Absent/unconstrained grades are omitted from canonical hashing (**sparse-grade invariance**).
   - Pointwise directional subsumption (`c_new ⊑ c_old`: weaker precondition, subset effects/clobbers, tighter stack/grades, `exact ⊑ approx` floats, wider OOM success region) emits a cryptographic `subsumption_blake3` edge enabling zero-trust implementation hot-swapping.
2. **Region Ownership + POD-Only Handles + Second-Class Borrows:**
   - Region-branded sorted interval ownership (`O(k)` reflective `checkFootprintDisjoint`), `split_at`/`join`, and second-class `let`/`inout`/`sink` borrows.
   - **POD-only index-based store invariant:** Bump arenas and generational pools (`Handle<T, ρ>`) store strictly POD data addressed by typed integer indices/generations — **zero raw pointers stored in memory**, reducing every handle dereference to slice-bounds + region linearity.
3. **Abstraction-Carrying Code (ACC) / Reflective Farkas LIA:**
   - The untrusted compiler / AI agent emits per-block interval hints, ownership facts, decreasing loop variants, and Farkas LIA multipliers as **plain data** (zero tactics).
   - A tiny reflective Lean checker (`checkFarkasCert` + `checkAccProg` + fixed bit-op bridge lemmas such as `and_mask_pow2_lt` and `u16_wrap_diff_bound`) discharges `EntryPre → ProgSafe` by `rfl` with **zero `omega` invocations at verification time** and emits structured 3-way AI repair diagnostics (`E_REFUTED`, `E_NOT_INDUCTIVE`, `E_CERT_INVALID_STEP`).
4. **Omnisemantics + Unified Linear Typestate Tokens:**
   - Finite-trace Omnisemantics (`omniExec` over observable `IoEvent` traces) universally quantifies over all admissible external device/host replies, restoring compositional forward simulation under nondeterministic I/O without coinductive ITrees.
   - A single linear token conservation law governs both bare-metal VirtIO DMA descriptors (`Free → Avail → Used(id, len) → Free`, zero double-fetch) and general-purpose host I/O handles (`Closed → Open → PendingIO → Ready → Closed`, use-after-close refuted).
5. **Rank-1 Generics + Content-Addressed Hash Dictionaries:**
   - Rank-1 parametric modules (`Vec<T, ρ>`) above the waist in `Noble Core` take explicit POD layout dictionaries `(size, align, stride)` and elaborate to first-order `Noble SSA` via a single reusable proof (`elaborateCore_sound`).
   - Compiled artifacts and proofs are cached in the CA store by `(core_hash, layout_hash, target)`, so repeated instantiations incur zero re-lowering and zero re-proving; explicit **OOM success-region** theorems mathematically refute vacuous `"always return Err(OOM)"` cheats.
6. **Total `step(State, Event)` + Share-Nothing Linear Actors + Disjoint `par_for` + Narrowed Interaction-Net Bridge:**
   - Long-lived services are structured as total, bounded `step(State, Event)` transitions preserving an inductive invariant across arbitrary finite event traces (no `Diverges` in core).
   - Concurrency is strictly race-free by construction via **share-nothing linear-message actors** (ownership transfer on send, post-send sender mutation refuted, bounded mailbox conservation) and **disjoint `par_for`** (schedule-independent deterministic final memory).
   - Non-series-parallel dataflow pipelines connect to `OnixResearch/inets` (`proofs/inets/InteractionNets.lean`) under Fable's narrowed **region-linear active-pair confluence** discipline: region-indexed linear agents with explicit read/write footprints and **zero implicit `DUP` on buffers**.

### 5.3 4-Layer Content-Addressed Identity & Honest `T1`/`T2`/`T3` Verification Tiers

Every artifact in the CA store is indexed across four decoupled cryptographic layers (`tools/noble-spec-dossier/dossier.mjs`):

| Layer | Formula / Schema | Scope & Invariance |
|---|---|---|
| **1. `spec_id`** | `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` | 100% target-, ISA-, and fabric-agnostic behavioral truth. Frozen via Spec Dossier before impl agents run. |
| **2. `contract_id`** | `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` | Portable across ISAs/fabrics; absent/null optional grades are stripped (**sparse-grade invariance**). |
| **3. `abi_id`** | `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` | Target-specific calling convention, stack bound, and clobber mask (`x86_64`, `riscv64`, `fpga-rtl`, `wasm32`, `nvptx64`, `inet`). |
| **4. `impl_cert`** | `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` | Concrete verified implementation binding with mandatory honest tier & residual-TCB assumption disclosure. |

| Verification Tier | Target Fabric | Timing / Resource Grades | Residual TCB Disclosure |
|---|---|---|---|
| **`T1_NATIVE_BYTES`** | OoO CPUs (`x86_64`, `aarch64`); In-order CPUs & DSPs (`riscv64`, `rv32`, VLIW) | OoO: `max_steps` only (exact cycle-WCET forbidden); In-order: `exact_cycles_wcet` allowed | Hardware ISA silicon + cold-path boot/PCI shell outside verified `.text` |
| **`T1_RTL_HARDWARE`** | FPGAs / hardware pipelines (AXI4-Stream, POD BRAM) | `exact_cycles_wcet`, initiation interval (`II`), `lut_budget`, `bram_bytes` | Synthesis / place-and-route toolchain under timing closure |
| **`T2_PORTABLE_BYTECODE`** | WebAssembly 1.0 (`wasm32`) | `max_steps` | Host/browser WASM JIT compiler & VM runtime explicitly outside Lean TCB |
| **`T3_ACCEL_IR`** | GPUs / TPUs / systolic accelerators (`PTX`, `SPIR-V`) | `max_steps`, `float_mode` (`exact` / `approx`) | Vendor backend compiler (`ptxas`/SPIR-V compiler) & driver outside Lean TCB |

### 5.4 Dual-Spec Dossiers & Spec/Impl Separation of Duties (`tools/noble-spec-dossier/`)

Because formal verification proves *implementation refines specification* rather than *specification matches human intent*, Noble enforces a fail-closed specification front gate before implementation agents run:
- **Dual-Spec Equivalence & Minimal Distinguishing Examples:** Two independent AI-authored executable specs (`spec_A`, `spec_B`) are differentially tested across exhaustive boundary cases and seeded random sweeps; any discrepancy is automatically shrunk to a **minimal distinguishing concrete input `(input, out_A, out_B)`** for human adjudication (`E_REFUTED`).
- **100% Mutation Kill-Rate Gate:** Deliberately broken mutants (`reject-all`, `accept-truncation`, `mutate-on-reject`, `always-return-oom`, `wrong-checksum-accept`) are executed against the spec; any surviving mutant fails closed with **`E_SPEC_MUTANT_SURVIVED`**.
- **Human-Signable Spec Dossier & Freeze:** A canonical JSON + Markdown dossier (`dossier_blake3`) captures the hash-bound requirement, ordered decision table (`NeedMore` / `Invalid` / `TableFull` / `Accepted`), satisfiability witnesses, mutation kill rate, external oracle vectors, capability manifest, OOM success region, and `T1`/`T2`/`T3` assumption ledger. Once signed and frozen, `impl_agent` write attempts to `spec_id` or the dossier fail closed with **`E_SPEC_WRITE_FORBIDDEN`**.
- **Structured 3-Way AI Repair Diagnostics (`noble-diag/v1`):** `E_REFUTED`, `E_NOT_INDUCTIVE`, `E_CERT_INVALID_STEP`, `E_SPEC_MUTANT_SURVIVED`, `E_SUBSUMPTION_VIOLATED`, and `E_SPEC_WRITE_FORBIDDEN`.

### 5.5 Explicit Architectural Refusal List

To keep the TCB small, predictable, and strictly linear in `nanoda_bin` (8 MB stack), Noble explicitly refuses:
- **Tracing garbage collection** (language-wide — destroys bounded memory, region linearity, and deterministic timing).
- **Async/await heap-allocated task runtimes** (language-wide — use total `step(State, Event)` + share-nothing linear actors).
- **Shared-memory multithreading / lock-based data races** (language-wide — use linear-message actors and disjoint `par_for`).
- **Coinductive Interaction Trees (ITrees)** in the core proof kernel (use finite-trace Omnisemantics + inductive `step` invariants).
- **E-graphs / equality saturation inside `noble-pcc`** (untrusted optimizers may use e-graphs offline, but `noble-pcc` checks only tiny deterministic data witnesses / Farkas certificates).
- **`bv_decide` / native axioms** in canonical PCC proofs (language-wide — strictly `["propext", "Classical.choice", "Quot.sound"]`).
