# Noble (`OnixResearch/noble-lang`) — Agent Operating Rules & Architecture Outline

## 1. Core Architectural Direction
Noble is a **total, UB-free, content-addressed SSA systems language (`Noble SSA`)** with **Proof-Carrying Code (PCC)** down to exact machine bytes, targeting **HFT FPGA/SmartNIC-style bare-metal Ring-0 unikernels** (Cloud Hypervisor / QEMU KVM, zero Linux/BIOS/libc) plus reusable **WebAssembly (`wasm32`)** browser deployment.

- **One Language, One Proof Pipeline:**
  - **Unison-Style BLAKE3 Content-Addressed Codebase:** Every Noble SSA function, module, exported contract, and verified binary artifact is identified by its canonical alpha-normalized BLAKE3 Merkle hash (`nssa_merkle` + `refinement_store`). Renaming variables, reformatting, or moving files invalidates zero proofs; compositional calls (`NSSA-1`) bind callees by BLAKE3 hash; and the same hash chain extends all the way down to in-guest Ring-0 RX and browser WASM boot verification.
  - **Hot path & verified core:** Written in **Noble SSA**, compiled by an **untrusted** compiler (`noble-lower`), and independently verified down to exact machine bytes in **pure Lean 4.35 kernel** (`["propext", "Classical.choice", "Quot.sound"]` ONLY — `0 sorryAx`, `0` native `bv_decide` axioms), re-checked by the independent Rust Lean kernel **`nanoda_bin` (strict 8 MB stack)** and **`leanchecker-paranoid --fresh`**.
  - **Cold-path glue (boot, PCI setup, OS/host integration):** Stays behind an **explicit FFI boundary** with explicit call-contract preconditions rather than adding a second verification toolchain (do **not** introduce Charon/Aeneas dual-toolchain complexity for cold-path glue). Shrink the FFI shell monotonically as Noble SSA expands (**absolute unverified `.text` bytes must decrease** monotonically over time — never a `verified_bytes / total_text_bytes` ratio that could be gamed by codegen bloat).
  - **Pure Ring-0 Bare-Metal Model:** Do **not** add Ring 3↔0 `syscall` OS isolation overhead to the bare-metal PVH unikernel; protect memory via 4 KB hardware W^X (`CR0.WP=1`, `EFER.NXE=1`), unmapped `P=0` guard pages, in-guest RX BLAKE3 verification before opening VirtIO networking, and replacing C hot-path code with PCC-verified Noble SSA.
- **Legacy Concatenative Noble v0 (`crates/noble-*`):**
  - **Frozen / deprecated.** Do **not** add features to the concatenative stack frontend, do **not** put concatenative Noble on the critical path, and do **not** self-host v0 in Noble SSA (self-hosting is dogfooding, not TCB reduction).
  - Preserve v0 history via a `v0-final` git tag before cutover. Keep `proofs/foundation/` and `proofs/inets/` out of the SSA checker's dependencies; import individual lemmas (e.g. `PackedLayout`, `RegionProtocol`, `Binary32`) strictly on merit.

---

## 2. Type-Theory & Language Design Principles
Under PCC, **Lean is the type theory** and the source language exists to make byte-level refinement proofs cheap and compositional — **not** to duplicate a massive soundness metatheory for a trusted frontend.

- **Admission Rule:** Add a feature to Noble SSA **only** if it eliminates per-function proof burden or unlocks real bare-metal hot-path code.
- **What Bare-Metal Noble SSA Needs (Priority Order):**
  1. **Compositional `call` & linking:** Separate certification of callers and callees via exported contracts (values, owned spans, frame preservation, ABI resources, static stack bound) without reopening callee instruction traces.
  2. **Narrow integers, packed big-endian wire views (`PackedLayout`), and tagged enums** for protocol state (explicitly distinguishing partial/truncated stream input from invalid frames).
  3. **Length-indexed slices & extents as proof obligations** (ghost lengths/offsets checked in mathematical integers via `omega` *before* wrapping machine pointer arithmetic — never post-wrap bounds checks).
  4. **Disjointness by construction:** Linear/affine `buf` ownership with `split_at`/`join`, path-sensitive linearity across `if`/loop joins, and indices rather than aliasing mutable pointers.
  5. **Volatile & DMA device regions:** Explicit CPU-owned vs device-owned buffer states, adversarial fresh-read semantics, ordered observable MMIO/DMA writes, and mandatory copy-out → validate → use (zero double-fetch).
  6. **Bounded step execution:** Verify `poll_step` / `process_batch` against explicit iteration/probe/stack budgets (instruction-count bounds, never fake out-of-order x86 cycle-WCET claims).
  7. **Single linear `World` state** threaded through per-event handlers (no hidden mutable globals; poll-mode single-core `IF=0` hypothesis stated explicitly).
- **Non-Features to Refuse on the Systems Path:**
  - Stack polymorphism (`forall-stack`), quotations/closures, generics, unbounded recursion, hot-path heap allocation, async runtimes, and `bv_decide` native axioms in canonical PCC proofs.

---

## 3. Trusted Computing Base (TCB) & Target Crate Layout
Planned 3-crate split replacing `tools/noble-gpu-lower`:

| Crate / Path | Trust Role | Responsibility |
|---|---|---|
| `crates/noble-ssa` | **Mixed (Untrusted frontend; minimal parser/AST subset transitively in TCB)** | Canonical SSA syntax, Unison-style alpha-normalized BLAKE3 Merkle function/module hashing (`nssa_merkle`), linearity & bounds checks, target profiles. **TCB Disclosure:** Because `noble-pcc` imports the minimal `noble-ssa` parser/AST subset (`pcc_ssa`, `nssa_call_ir`) to independently parse `.nssa` source and bind consumer-owned Lean theorem statements, that imported parser/AST subset is **transitively part of the statement-binding TCB** (and must remain minimal, `#![forbid(unsafe_code)]`, and free of codegen/ELF/Lean emission). |
| `crates/noble-lower` | Untrusted | x86_64/AVX2/AVX-512, direct WebAssembly 1.0, GPU/PTX emitters, PVH unikernel builder, data-only proof/link witnesses (NEVER emits authoritative Lean source or proof tactics) |
| `crates/noble-pcc` | **Trusted Rust (minimal)** | Loader-view ELF parser, content-addressed BLAKE3 proof/artifact store (`refinement_store`), consumer-owned Lean theorem/statement binder (pinned by hash; **never** calls `noble-lower` to ask what bytes meant; **never** accepts producer tactics), SHA-256-pinned Lean 4.35 + `nanoda_bin` + `leanchecker-paranoid` runner |
| `lean/Noble/` *(currently `verification/gpu-lower/proofs/`)* | **Trusted Semantics (minimal)** | Formal semantics of `NobleMemSem`, x86_64/AVX-512 subset, System V ABI, compositional call/link rules |
| `tools/noble-wasm-unikernel/` | Second-tier portable target | Reusable `unkernel`-style browser WASM unikernel (`noble-vm.mjs`, direct `nssa-to-wasm.mjs` compiler); browser JIT is in its TCB, so do **not** spend machine-code proof effort on WASM JIT internals |

- **Rust Safety & Dependency Discipline:** `#![forbid(unsafe_code)]` across all Noble-owned Rust crates; zero gratuitous external Cargo/Nix/Lake dependencies.
- **Statement Binding Rule:** The top-level PCC theorem statement schema is owned and generated solely by `noble-pcc` (pinned by hash) — never supplied by an untrusted compiler or agent.

---

## 4. Binding Roadmap (Post-`GPU-HW-54`)
> **Gate Rule:** Until **`NSSA-1`** passes, do **not** add new unverified shell/deployment milestones or additional bespoke leaf-kernel scripts.

1. **`NSSA-0` — Clean Cutover & 3-Crate Split:**
   - Tag `v0-final` before removing deprecated v0 crates from the default workspace.
   - Replace `tools/noble-gpu-lower` with `crates/noble-ssa` (owning `nssa_merkle` Unison-style BLAKE3 hashing), `crates/noble-lower`, and `crates/noble-pcc` (owning `refinement_store`); remove the host-local Wasmtime `/nix/store/26a8...` pin; retire the `GPU-HW-` prefix.
   - Wire all 4 already-proved Noble kernels (`resp_index_lf_avx512`, `bytes_eq_avx512`, `rfc1071_cksum_u8`, `fnv1a_hash_u8`) cleanly into the new layout.
2. **`NSSA-1` — Generic Compositional `call` & Hash-Bound Linking (Make-or-Break Scaling Gate):**
   - Any well-typed scalar Noble SSA function containing `call` (resolving callees by canonical BLAKE3 identity from `refinement_store`, zero re-verification of immutable callees!) compiles to x86_64 bytes plus a checked refinement proof with **zero bespoke per-function Lean** (one reusable Lean validator + linking theorem + static stack-bound theorem).
   - **Litmus Demo:** Hand `noble-lower` an unseen `>= 2 KB` caller (e.g., bounded KV lookup calling separately certified `fnv1a_hash_u8` + `bytes_eq_avx512`, or Ethernet/IPv4/TCP header validation calling `rfc1071_cksum_u8`) and certify the linked caller's result, frame, stack bound, and ABI **solely from exported callee contracts** — without unfolding callee instruction proofs.
   - **Kill Criterion:** Superlinear `nanoda_bin` check-time growth across 3 caller sizes, OR any hand-written per-function Lean proof.
3. **`NSSA-2` — Packed Wire Views, Enums, Bounded Slices, Linear `World` State & Pure-Noble Browser WASM Unikernel MVP:**
   - Add packed big-endian views, tagged enums, length-indexed slices, and fixed-capacity mutable tables/state.
   - Prove bounded wire decode + stateful KV/packet transition agreement against an executable reference spec (handling collisions, truncation, full table, and rejected-frame invariance) across x86_64 and portable WASM.
   - **Browser WASM Unikernel MVP:** Compile a **100% pure Noble SSA** guest (Ethernet/ARP/IPv4/ICMP/TCP-or-UDP + protocol handler + stateful table — **0 lines of C, 0 Clang/LLVM**) directly to a standalone `.wasm` image running live in `tools/noble-wasm-unikernel/index.html`.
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
