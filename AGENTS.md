# Noble (`OnixResearch/noble-lang`) — Agent Operating Rules & Architecture Outline

## 1. Core Architectural Direction
Noble is an **AI-authored, general-purpose, ISA-agnostic & execution-fabric-agnostic, total, UB-free, content-addressed multi-target language** built on an **Hourglass Architecture** with **Proof-Carrying Code (PCC)** down to exact target artifacts — anchored by a minimal first-order **`Noble SSA` waist**, a structured/rank-1 **`Noble Core` layer above**, and **pluggable generic target validators below** targeting **HFT FPGA/SmartNIC-style bare-metal Ring-0 unikernels** (Cloud Hypervisor / QEMU KVM, zero Linux/BIOS/libc), in-order CPUs/DSPs (`riscv64`/`rv32`/VLIW), FPGA/RTL hardware pipelines, reusable **WebAssembly (`wasm32`)** browser deployment, GPU/TPU/systolic accelerators (`PTX`/`SPIR-V`), and region-linear Interaction-Net dataflow fabrics.

- **One Language, One Proof Pipeline (Hourglass + 4-Layer Content-Addressed Identity):**
  - **4-Layer Unison-Style BLAKE3 Content-Addressed Identity:** Every specification, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3 layers (`nssa_merkle` + `refinement_store` + `tools/noble-spec-dossier/`):
    1. **`spec_id`** = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` — 100% target-, ISA-, and fabric-agnostic.
    2. **`contract_id`** = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` — portable across targets; absent/unconstrained grades omitted (**sparse-grade invariance**).
    3. **`abi_id`** = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})` — target calling convention, stack bound, and clobbers.
    4. **`impl_cert`** = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }` — concrete verified binding.
    Renaming variables, reformatting, or moving files invalidates zero proofs; compositional calls (`NSSA-1`) and zero-trust hot-swaps bind callees by BLAKE3 hash/contract with directional subsumption (`c_new ⊑ c_old`); and the same hash chain extends all the way down to in-guest Ring-0 RX and browser WASM boot verification.
  - **Honest Pluggable Verification Tiers (`T1` / `T2` / `T3`):** Every `impl_cert` MUST declare its honest tier and residual TCB assumptions:
    - **`T1_NATIVE_BYTES`** (OoO CPUs `x86_64`/`aarch64` with step-count grades only; in-order CPUs/DSPs `riscv64`/`rv32`/VLIW where exact cycle-WCET grades are provable),
    - **`T1_RTL_HARDWARE`** (FPGAs / hardware pipelines with exact cycle latency, initiation interval `II`, LUT/BRAM grades, POD-only streaming buffers),
    - **`T2_PORTABLE_BYTECODE`** (`wasm32` bytecode — browser/host WASM JIT explicitly disclosed outside Lean TCB),
    - **`T3_ACCEL_IR`** (GPU/TPU/systolic `PTX`/`SPIR-V` — pure data-parallel `par_for`, `exact`/`approx` float grades, vendor compiler/driver explicitly disclosed outside Lean TCB).
  - **Spec/Impl Author Separation:** Before implementation agents run, freeze `spec_id` via a signed **Dual-Spec Dossier** (`tools/noble-spec-dossier/`) backed by independent dual-spec agreement and a **100% mutation kill rate** (`E_SPEC_MUTANT_SURVIVED` fails closed). Implementation agents MUST NEVER modify a frozen `spec_id`, `pure_spec_ast`, or dossier (`E_SPEC_WRITE_FORBIDDEN`).
  - **Hot path & verified core:** Authored strictly in **pure `Noble SSA` (`.nssa`)** (pulling certified callees directly from the BLAKE3 Content-Addressed store by hash; `.ncore` / `Noble Core` surface syntax is **deprecated/retired** — do NOT add `.ncore` crates or surface frontends!), compiled by an **untrusted** compiler (`noble-lower`), and independently verified down to exact target bytes/IR in **pure Lean 4.35 kernel** (`["propext", "Classical.choice", "Quot.sound"]` ONLY — `0 sorryAx`, `0` native `bv_decide` axioms), re-checked by the independent Rust Lean kernel **`nanoda_bin` (strict 8 MB stack)** and **`leanchecker-paranoid --fresh`**.
  - **Cold-path glue (boot, PCI setup, OS/host integration):** Stays behind an **explicit FFI boundary** with explicit call-contract preconditions rather than adding a second verification toolchain (do **not** introduce Charon/Aeneas dual-toolchain complexity for cold-path glue). Shrink the FFI shell monotonically as Noble SSA expands (**absolute unverified `.text` bytes must decrease** monotonically over time — never a `verified_bytes / total_text_bytes` ratio that could be gamed by codegen bloat).
  - **Pure Ring-0 Bare-Metal Model:** Do **not** add Ring 3↔0 `syscall` OS isolation overhead to the bare-metal PVH unikernel; protect memory via 4 KB hardware W^X (`CR0.WP=1`, `EFER.NXE=1`), unmapped `P=0` guard pages, in-guest RX BLAKE3 verification before opening VirtIO networking, and replacing C hot-path code with PCC-verified Noble SSA.
- **Legacy Concatenative Noble v0 (`crates/noble-*`):**
  - **Frozen / deprecated.** Do **not** add features to the concatenative stack frontend, do **not** put concatenative Noble on the critical path, and do **not** self-host v0 in Noble SSA (self-hosting is dogfooding, not TCB reduction).
  - Preserve v0 history via a `v0-final` git tag before cutover. Keep `proofs/foundation/` and `proofs/inets/` out of the SSA checker's dependencies; import individual lemmas (e.g. `PackedLayout`, `RegionProtocol`, `Binary32`) strictly on merit, and plug `proofs/inets/InteractionNets.lean` solely as an external dataflow coordination fabric via the region-linear active-pair bridge.

---

## 2. Type-Theory & Language Design Principles
Under PCC, **Lean is the type theory** and the source language exists to make refinement proofs cheap and compositional — **not** to duplicate a massive soundness metatheory for a trusted frontend.

- **Admission Rule:** Add a feature to `Noble Core` / `Noble SSA` **only** if it eliminates per-function proof burden or unlocks real verified systems or general-purpose code while preserving the minimal first-order waist.
- **What Noble Needs (Priority Order):**
  1. **Compositional `call` & linking:** Separate certification of callers and callees via exported contracts (values, owned spans, frame preservation, ABI resources, static stack bound, sparse grades, and OOM success regions) without reopening callee instruction traces.
  2. **Narrow integers, packed big-endian wire views (`PackedLayout`), and tagged enums** for protocol state (explicitly distinguishing partial/truncated stream input from invalid frames).
  3. **Length-indexed slices & extents as proof obligations** (ghost lengths/offsets checked in mathematical integers via `omega` or reflective Farkas LIA ACC certificates *before* wrapping machine pointer arithmetic — never post-wrap bounds checks).
  4. **Disjointness by construction & POD-Only Index-Based Store Invariant:** Linear/affine `buf` ownership with region-branded `split_at`/`join`, path-sensitive linearity across `if`/loop joins, second-class `let`/`inout`/`sink` borrows, and **POD-only arenas/pools addressed strictly by typed integer handles (`Handle<T, ρ>` / generational indices)** — zero raw pointers stored in memory, reducing every handle access to slice-bounds + linearity.
  5. **Volatile, DMA & Host I/O Typestate Regions:** Explicit CPU-owned vs device-owned buffer states, adversarial fresh-read semantics, ordered observable MMIO/DMA writes, mandatory copy-out → validate → use (zero double-fetch), and unified linear typestate tokens under finite-trace Omnisemantics (`omniExec`).
  6. **Bounded step execution & Fabric-Honest Timing Grades:** Verify `poll_step` / `step(State, Event)` / `process_batch` against explicit iteration/probe/stack budgets — **instruction/step-count bounds on out-of-order CPUs** (never fake out-of-order x86 cycle-WCET claims); **exact cycle-WCET / initiation interval (`II`) grades** permitted strictly on deterministic in-order CPUs/DSPs and FPGA/RTL targets.
  7. **Single linear `World` state & Race-Free Concurrency:** Thread explicit linear state through per-event `step(State, Event)` handlers (no hidden mutable globals; poll-mode single-core `IF=0` hypothesis stated explicitly on bare metal), scaling to general-purpose concurrency strictly via share-nothing linear-message actors and disjoint `par_for`.
- **Waist Invariants (`Noble SSA` / `NobleMemSem`):**
  - Keep the first-order waist strictly free of stack polymorphism (`forall-stack`), higher-order closures, unmonomorphized generics, unbounded recursion, and hot-path heap allocation. (Rank-1 parametric generics with POD layout dictionaries and defunctionalized closures live strictly *above the waist* in `Noble Core` and elaborate away into first-order `Noble SSA` via a single generic soundness theorem.)
- **Language-Wide Hard Refusals:**
  - **Zero tracing GC**, **zero async/await task runtimes**, **zero shared-memory multithreading**, **zero coinductive ITrees or e-graphs inside `noble-pcc`**, and **zero `bv_decide` / native axioms** in canonical PCC proofs.

---

## 3. Trusted Computing Base (TCB) & Target Crate Layout
Planned 3-crate split replacing `tools/noble-gpu-lower`:

| Crate / Path | Trust Role | Responsibility |
|---|---|---|
| `crates/noble-ssa` | **Mixed (Untrusted frontend; minimal parser/AST subset transitively in TCB)** | Canonical SSA syntax, Unison-style alpha-normalized BLAKE3 Merkle function/module hashing (`nssa_merkle`), linearity & bounds checks, target profiles. **TCB Disclosure:** Because `noble-pcc` imports the minimal `noble-ssa` parser/AST subset (`pcc_ssa`, `nssa_call_ir`) to independently parse `.nssa` source and bind consumer-owned Lean theorem statements, that imported parser/AST subset is **transitively part of the statement-binding TCB** (and must remain minimal, `#![forbid(unsafe_code)]`, and free of codegen/ELF/Lean emission). |
| `crates/noble-lower` | Untrusted | x86_64/AVX2/AVX-512, `StoreWorld`, GPU/PTX emitters, PVH unikernel builder, data-only proof/link/StoreWorld witnesses (NEVER emits authoritative Lean source or proof tactics; note: portable `wasm32` currently compiles via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`, not `noble-lower --target wasm32`) |
| `crates/noble-pcc` | **Trusted Rust (minimal)** | Loader-view ELF parser, `refinement_store` (Alive2/pinned refinements), `CalleeRegistry`/`ContractRegistry`-backed linked-ELF & `StoreWorld` consumer-owned Lean theorem/statement binders (pinned by hash; **never** calls `noble-lower` to ask what bytes meant; **never** accepts producer tactics), D1 linkset checker, SHA-256-pinned Lean 4.35 + `nanoda_bin` + `leanchecker-paranoid` runner |
| `lean/Noble/` *(currently `verification/gpu-lower/proofs/`)* | **Trusted Semantics (minimal)** | Formal semantics of `NobleMemSem`, x86_64/AVX-512 & pluggable target subsets, System V ABI, compositional call/link rules, reflective ACC & Omnisemantics |
| `tools/noble-core/` | Untrusted Hourglass frontend | Structured `Noble Core` parser, rank-1 layout-dictionary elaborator, and CA-store cache targeting `Noble SSA` / `wasm32` (`T2_PORTABLE_BYTECODE`) |
| `tools/noble-spec-dossier/` | Spec Front-Gate & Identity Tooling | 4-layer BLAKE3 identity (`spec_id`/`contract_id`/`abi_id`/`impl_cert`), directional subsumption, Dual-Spec differential & shrinking engine, 100% mutation kill-rate harness, human-signable Spec Dossiers, and spec/impl separation enforcement |
| `tools/noble-wasm-unikernel/` | Second-tier portable target (`T2_PORTABLE_BYTECODE`) | Reusable `unkernel`-style browser WASM unikernel (`noble-vm.mjs`, direct `nssa-to-wasm.mjs` compiler); browser JIT is in its TCB, so do **not** spend machine-code proof effort on WASM JIT internals |

- **Rust Safety & Dependency Discipline:** `#![forbid(unsafe_code)]` across all Noble-owned Rust crates; zero gratuitous external Cargo/Nix/Lake dependencies.
- **Statement Binding Rule:** The top-level PCC theorem statement schema is owned and generated solely by `noble-pcc` (pinned by hash) — never supplied by an untrusted compiler or agent.
- **Make Invalid States Unrepresentable (Types, Proofs & Compile-Time Errors Over Tests):** Do **not** rely on unit tests, runtime checks, or conventions to guard TCB invariants when the type system or proof obligation can enforce them at compile time:
  - **Rust TCB (`noble-pcc` / `noble-ssa` / `noble-lower`):** Wrap validated/authenticated values in private-constructor **newtypes** and closed **enums** (e.g., `VerifiedOleanBytes`, `CanonicalCalleeIdentifiers`, `ExtractionPolicy`, checked AST wrappers) so passing raw/unvalidated strings, destination-reread bytes, or policy-unbound receipts is a **compile error**. **FORBID `..` struct wildcards** inside TCB digest, binding, serialization-check, and admission functions so adding any new field forces an immediate compile error until explicitly handled. Share build/compiler invariants via single compile-time `const`s and compile-time `#ifdef` exclusion rather than mode-conditional branches or runtime fallbacks.
  - **Lean Proofs (`verification/gpu-lower/proofs/`):** Encode hardware assumptions (e.g., arbitrary initial `stackMem0 : Mem`, concrete `peakStackFn` fields on `LinkedCallee`, instruction-derived `execX86MemLogged` traces) as required, non-default type parameters/fields rather than zero-filled defaults, unconstrained existentials (`∃ peakFn`), or self-reported logs. Tests remain a secondary defense-in-depth layer, never the primary enforcement mechanism.

### Current Integration Status Matrix
Distinguish strictly between **Production Rust ↔ Lean Wired** pipelines and **Standalone Verified Prototype Modules**:

| Integration Status | Components / Lean Modules | Notes |
|---|---|---|
| **Production End-to-End (Rust `noble-lower` → ELF → `noble-pcc` → Lean/`nanoda_bin`)** | `NSSA-1.5` scalar callers (`X86_64CallLinkSem`), `NSSA-1.6` contract-bound late binding (`X86_64ContractSwapSem`), `NSSA-2A` `StoreWorld` mutable KV/wire transactions (`X86_64StoreWorldSem`: `compile-store-world` → `verify-store-world-pcc --independent-kernel`), `HW-56` 6-kernel live Cloud Hypervisor/QEMU PVH unikernel | Full untrusted Rust emitter → loader-view ELF64 → consumer-owned `noble-pcc` → Lean 4.35 + `nanoda_bin` 8 MB (+ `leanchecker-paranoid --fresh`); linked callers resolve callees via `CalleeRegistry` while `refinement_store` serves Alive2/pinned refinements. |
| **Linkset Policy / Structural Interop (JS ↔ Rust `noble-pcc`; Standalone Lean)** | `D1/D2` Linkset Checker/Solver (`NobleLinksetSem`, `linkset.rs`, `solve.mjs`) | Live JS↔Rust `check-linkset`/`admit-linkset` interop (`structural_policy_ok` vs receipt-backed `admitted`); standalone Lean `NobleLinksetSem` conditional on per-node `CertHolds`. |
| **Portable Browser WASM (`T2_PORTABLE_BYTECODE`)** | Pure-Noble Browser WASM MVP (`tools/noble-wasm-unikernel/`) | Compiled via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` (NOT `noble-lower --target wasm32`); browser JIT outside Lean TCB. |
| **Standalone Verified Research / Target Prototype Modules** | `NobleAccBoundsSem`, `NobleCoreWasmT2Sem`, `NobleOmniActorsSem`, `NobleHintCutSem`, `Riscv64InOrderSem`, `FpgaRtlPipelineSem`, `NobleJsonPortableSem`, `X86_64PccTcbSem`, `X86_64CheckEnvSem` | Pure Lean 4.35 + `nanoda_bin` verified against dedicated standalone `.mjs` harnesses; pending future Rust `noble-lower`/`noble-pcc` integration. |

---

## 4. Binding Roadmap (Post-`GPU-HW-54`)
> **Gate Rule:** Until **`NSSA-1`** passes, do **not** add new unverified shell/deployment milestones or additional bespoke leaf-kernel scripts.

1. **`NSSA-0` — Clean Cutover & 3-Crate Split:**
   - Tag `v0-final` before removing deprecated v0 crates from the default workspace.
   - Replace `tools/noble-gpu-lower` with `crates/noble-ssa` (owning `nssa_merkle` Unison-style BLAKE3 hashing), `crates/noble-lower`, and `crates/noble-pcc` (owning `refinement_store`); remove the host-local Wasmtime `/nix/store/26a8...` pin; retire the `GPU-HW-` prefix.
   - Wire all 4 already-proved Noble kernels (`resp_index_lf_avx512`, `bytes_eq_avx512`, `rfc1071_cksum_u8`, `fnv1a_hash_u8`) cleanly into the new layout.
2. **`NSSA-1` — Generic Compositional `call` & Hash-Bound Linking (Make-or-Break Scaling Gate):**
   - Any well-typed scalar Noble SSA function containing `call` (resolving callees by canonical BLAKE3 identity from `CalleeRegistry`, while `refinement_store` serves Alive2/pinned refinements — zero re-verification of immutable callees!) compiles to x86_64 bytes plus a checked refinement proof with **zero bespoke per-function Lean** (one reusable Lean validator + linking theorem + static stack-bound theorem).
   - **Litmus Demo:** Hand `noble-lower` an unseen `>= 2 KB` caller (e.g., bounded KV lookup calling separately certified `fnv1a_hash_u8` + `bytes_eq_avx512`, or Ethernet/IPv4/TCP header validation calling `rfc1071_cksum_u8`) and certify the linked caller's result, frame, stack bound, and ABI **solely from exported callee contracts** — without unfolding callee instruction proofs.
   - **Kill Criterion:** Superlinear `nanoda_bin` check-time growth across 3 caller sizes, OR any hand-written per-function Lean proof.
3. **`NSSA-2` — Packed Wire Views, Enums, Bounded Slices, Linear `World` State & Pure-Noble Browser WASM Unikernel MVP:**
   - Add packed big-endian views, tagged enums, length-indexed slices, and fixed-capacity mutable tables/state.
   - Prove bounded wire decode + stateful KV/packet transition agreement against an executable reference spec (handling collisions, truncation, full table, and rejected-frame invariance) across x86_64 and portable WASM.
   - **Browser WASM Unikernel MVP:** Compile a **100% pure Noble SSA** guest (Ethernet/ARP/IPv4/ICMP/TCP-or-UDP + protocol handler + stateful table — **0 lines of C, 0 Clang/LLVM**) directly via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` to a standalone `.wasm` image running live in `tools/noble-wasm-unikernel/index.html`.
   - **CI Gate:** Publish **absolute unverified `.text` bytes** (`unverified_text_bytes`) on every build and fail CI if absolute unverified `.text` bytes increase (preventing slot-template code bloat from gaming a percentage ratio).
4. **`NSSA-3` — Volatile/DMA Semantics & Verified VirtIO Split-Ring Hot Path:**
   - Formalize adversarial device/DMA memory semantics (fresh reads, observable write ordering, no double-fetch, CPU↔device descriptor ownership conservation).
   - Verify the VirtIO 1.0 split-ring RX/TX hot path (`consume -> validate used ID/len -> process -> recycle`) including wraparound and invalid completions.
   - **Exit Gate:** Execution trace proving every fast-path instruction between used-ring read and avail-ring write executes inside PCC-proven bytes, with remaining boot/device/hypervisor assumptions documented plainly.

---

## 5. Verification, Toolchain & Host Hygiene (`aspen3`)

### Pinned Local Toolchain Paths
- **Lean 4.35.0 + Independent Kernels:** `/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/{lean,leanexport,nanoda_bin,leanchecker-paranoid}`
- **LLVM 21.1.8:** `/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin`
- **Unwrapped Clang 21.1.8 (`--target=wasm32` / bare-metal):** `/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang`
- **Clang Wrapper 21.1.8:** `/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang`
- **`wasm-ld` 21.1.8:** `/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/wasm-ld`
- **Bun 1.3.10:** `/nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun`
- **VMMs:** `/run/current-system/sw/bin/cloud-hypervisor` (54.0), `/run/current-system/sw/bin/qemu-system-x86_64` (11.1.2 KVM)

### Mandatory Verification & Build Invariants
1. **Strict `nanoda_bin` 8 MB Stack Check:** Every canonical Lean proof module MUST pass `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`) AND `leanchecker-paranoid --fresh`. Factor per-instruction decode lemmas into separate top-level `private theorem`s to prevent deep recursion stack overflows.
2. **Zero Native Axioms:** `#print axioms` on every exported theorem MUST be a subset of `["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0 Lean.ofReduceBool` / `bv_decide`).
3. **Live AMD Zen 5 `PROT_NONE` Silicon Fuzzing:** Every new x86_64/AVX-512 codegen path requires `>= 5,000` live hardware checks with `PROT_NONE` guard pages flush against input/output boundaries (`0` mismatches, `0` SIGSEGV, `0` callee-saved clobbers) plus semantic well-formed fail-closed negative controls (tampered opcode/constant, unauthorized axiom, ill-typed proof term).
4. **Nix Compiler Pitfalls:**
   - Always set `NIX_ENFORCE_NO_NATIVE=0` when benchmarking `clang -O3 -march=native`.
   - Always set `NIX_HARDENING_ENABLE=""` and `-fno-stack-protector` when compiling freestanding `-nostdlib` C objects.
5. **Host & Git Discipline:**
   - **NEVER** disturb running host VMs on `aspen3` (specifically `molten-vm-a3-1`, `tap-mvm-a3-1`, IP `172.16.2.21`). Cloud Hypervisor live dev networking uses `tap0` (`172.16.2.54/24` on `br-chv`, gateway `172.16.2.1`).
   - **NEVER** commit `.olean` files into proof directories (build `.olean`s into private cache or `/tmp/...`).
   - **NEVER** `git push` unless explicitly requested by the user.
   - Always hold narrow Kiln claims before editing shared repo paths and release them upon completion.

---

## 6. Durable Engineering Memory (Committed Source-First Mneme Vault)

1. **Source-First Vault (`docs/vault/*.adoc` → `project:noble`):** After every completed milestone, audit round, or major architectural decision, record verified receipts, settled decisions, and postmortems in the corresponding aggregate-only AsciiDoc note under `docs/vault/` (with valid `= <Title>`, `:scope: noble` header, and **zero** host-local absolute paths such as `/home/`, `/Users/`, or `/tmp/`), commit it alongside code and receipts, and sync it into the local Mneme workspace via `scripts/sync-mneme-vault.sh` (which enforces the fail-closed hygiene gate and imports idempotently under `noble-vault:<stem>:<sha256_16>`). Use `scripts/sync-mneme-vault.sh --check-hygiene-only` or `--dry-run` in CI and pre-commit checks.
2. **Mandatory Pre-Work & Pre-Swarm Recall:** Before starting a milestone, modifying TCB code (`crates/noble-ssa`, `crates/noble-pcc`, `verification/gpu-lower/proofs/`), or spawning swarm workers, query `project:noble` via `mneme_recall` (or read `docs/vault/02-audit-postmortems-and-tcb-invariants.adoc`) and inject all relevant "Never-Regress" TCB invariants directly into worker briefs.
3. **Adversarial Audit Continuity:** Attach the recalled invariant checklist from `docs/vault/02-audit-postmortems-and-tcb-invariants.adoc` to every adversarial Fable/Astra audit prompt so audits systematically test cross-module consistency and new regressions rather than rehashing already-settled architectural boundaries.
4. **Direction & Proposal Discipline:** Track active milestone direction and honest capability boundaries in `docs/vault/05-nssa2b-direction-and-open-boundaries.adoc` alongside Mneme's `direction`/`proposal` lifecycle. Never call `mneme_accept` on unverified claims — acceptance requires passing dual-kernel verification (`nanoda_bin` under 8 MiB stack + `leanchecker-paranoid --fresh`) and required hardware/fuzzing gates first.
5. **MCP Scope Note:** MCP-level `mneme_recall` requires `"project:noble"` to be listed in the principal's `mneme-session.json` scopes. Local vault ingestion via `scripts/sync-mneme-vault.sh` invokes the local `mneme` CLI directly (`--scope project:noble`) and does not require an active MCP session token.

---

## 7. Engineering & Code-Quality Invariants (Rust Crates)

- **Move bug classes to compile-time errors**: Whenever fixing a runtime bug caused by a silent fallback (`sentinel_fallback`), wildcard catch-all (`_ =>`), implicit placeholder default (`explicit_defaults`), ignored `Result` / `#[must_use]` return value (`ignored_result`), unbounded buffer/collection growth (`unbounded_collection_growth`), stringly-typed dispatch, or swapped primitive arguments (`ambiguous_params`, `numeric_units`), encode the invariant in the type system so the bug class cannot compile again (exhaustive `match` over typed enums without silent wildcards, `const` invariant assertions, `#[must_use]` on fallible APIs, domain newtypes, explicit constructors, and bounded capacities).
- **Never paper over safety lints with suppressions**: Do not add new `#[allow(...)]` suppressions for bug-class lints (`catch_all_on_enum`, `foreign_enum_catch_all`, `state_machine_exhaustiveness`, `sentinel_fallback`, `ignored_result`, `unbounded_collection_growth`, `explicit_defaults`, `no_unwrap`, `no_panic`, `unchecked_narrowing`, `raw_arithmetic_overflow`). When touching a file with legacy suppressions, burn them down by fixing the root cause; once a lint reaches zero across a workspace, add it to the repo's CI / Octet forbidden-suppression ban list with a negative self-test.
- **Extract toward hexagonal / FCIS & share pure cores**: Whenever fixing a bug or editing a file, look for pure domain logic, state transitions, wire/data facts, or policies that can be extracted into a framework-free Functional Core behind explicit hexagonal ports/adapters (checked with Vein structural seams and Octet `core_source_scopes`). Share pure cores across components (e.g., server & client) instead of duplicating wire constants or rules, and keep the base runtime a composable engine with domain features built as plugins over engine ports.
- **Ratchet structural & concurrency bounds downward**: Treat schedule/concurrency ceilings (exclusive systems, sync barriers), structural seam ceilings (Vein), and file-size god-module boundaries as one-way ratchets — never raise a ceiling to work around a feature; instead convert to typed/parallel boundaries or decompose into cohesive submodules and tighten the ceiling constant when lowered.
- **Determinism at the core, effects at the shell**: Keep wall-clock time (`ambient_clock`), randomness (`ambient_random`), environment variables (`ambient_env`), and I/O at the imperative shell behind explicit ports/resources so pure cores remain deterministic and unit-testable without mocks, sockets, or GPUs.

## Cross-Repo Rising-Tide Mandate

- **Never work around upstream bugs locally — fix them upstream:** Whenever an experiment, workflow, or integration uncovers a bug, missing primitive, performance bottleneck, or ergonomic gap in any of our repositories (`OnixResearch/*`, `onixcomputer/*`, `brittonr/*` — including `lattice`, `kiln`, `mneme`, `cairn`, `vein`, `octet`, `noble-lang`, `onix-core`, `OnixOS`, `rsi-lab`, and all `*-lab` repos), spawn a dedicated swarm worker (with a narrow Kiln claim) to fix it upstream in that repository with regression tests and merge to `main`, then immediately update the consuming repository and verify end-to-end.
- **No silent local workarounds:** Do not leave permanent monkey-patches or copy-pasted fallbacks in one repo for defects that belong in another owned repo; every improvement compounds across the entire ecosystem (*rising tides raise all ships*).

## Lattice-First Orchestration Mandate

- **Orchestrate multi-step & multi-lab workflows in Lattice (`*.ncl`), not Python or Bash glue:** Whenever a workflow chains two or more stages, invokes multiple `OnixResearch/*-lab` or fleet binaries, fans out parallel checks/arms, or branches on pass/fail/promotion gates, author and run it as a typed **Lattice Nickel DAG (`*.ncl`)** via `lattice` (calling compiled Rust CLIs directly from Lattice nodes, using native `Condition`, `Merge(All)`, and `Merge(First)` edges) rather than writing sequential Python or Bash orchestrator scripts.
- **Keep leaf helpers thin and atomic:** Python or shell scripts are strictly for single-node atomic compute/adapters (e.g., thin JSON formatting, GPU worker kernels, or single-stage unit logic), never for multi-stage pipeline orchestration, ad-hoc retry loops, or stringing together multiple lab tools.
- **Fix Lattice upstream when orchestration hits a gap:** If a workflow cannot be expressed cleanly in Lattice (e.g., missing node policy, timeout/resume behavior, or conditional merge edge case), apply the **Cross-Repo Rising-Tide Mandate** — fix it upstream in `OnixResearch/lattice` with regression tests and merge to `main` instead of falling back to Python/Bash orchestration.
