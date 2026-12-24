# Noble (`OnixResearch/noble-lang`) — Agent Operating Rules

> **Single Canonical Source of Truth (`M6`):** [`README.md`](README.md), [`AGENTS.md`](AGENTS.md), and [`docs/vault/`](docs/vault/) are the sole canonical docs for active Noble (`Noble SSA` / `.nssa`). [`specs/README.md`](specs/README.md), [`REVIEW.md`](REVIEW.md), and legacy `proofs/m2..mc2` (historical `native_decide`) are archived pre-NSSA v0 history excluded from the canonical NSSA proof set. Detailed architecture background lives in [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md).

## 1. Core Architectural Direction
- **4-Layer Content-Addressed Identity:** Every spec, portable contract, target ABI, and verified artifact is identified across four decoupled BLAKE3 layers (`nssa_merkle` + `refinement_store` + `tools/noble-spec-dossier/`):
  1. `spec_id` = `BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})` (target/ISA-agnostic)
  2. `contract_id` = `BLAKE3("noble-contract/v1", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})` (sparse-grade invariant)
  3. `abi_id` = `BLAKE3("noble-abi/v1", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})`
  4. `impl_cert` = `{ abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }`
- **Honest Verification Tiers (`T1`/`T2`/`T3`):** Every `impl_cert` MUST declare its tier (`T1_NATIVE_BYTES`, `T1_RTL_HARDWARE`, `T2_PORTABLE_BYTECODE`, `T3_ACCEL_IR`) and residual TCB assumptions (e.g., OoO step bounds only — never fake x86 cycle-WCET; browser WASM JIT / GPU driver disclosed outside Lean TCB).
- **Spec/Impl Author Separation:** Freeze `spec_id` via a signed Dual-Spec Dossier (`tools/noble-spec-dossier/`, 100% mutation kill rate, `E_SPEC_MUTANT_SURVIVED`) before implementation agents run. Implementation agents MUST NEVER modify a frozen `spec_id`, `pure_spec_ast`, or dossier (`E_SPEC_WRITE_FORBIDDEN`).
- **Pure `Noble SSA` (`.nssa`) Waist Only:** Author verified hot paths strictly in `.nssa` (`.ncore` / `Noble Core` surface syntax is **deprecated/retired** — do NOT add `.ncore` crates or surface frontends). Compile with untrusted `noble-lower`; verify down to exact target bytes in **pure Lean 4.35** (`["propext", "Classical.choice", "Quot.sound"]` ONLY — `0 sorryAx`, `0` native `bv_decide` axioms), re-checked by **`nanoda_bin` (strict 8 MiB stack)**, **`con-ron --verified --jobs=1`**, and **`leanchecker-paranoid --fresh`**.
- **Cold-Path Glue & Pure Ring-0 Model:** Keep cold-path boot/PCI/host glue behind an explicit FFI boundary (do NOT introduce Charon/Aeneas dual-toolchain complexity for cold glue) and shrink **absolute `unverified_text_bytes` / `unverified_rx_bytes` monotonically** (never a ratio gameable by codegen bloat). Do NOT add Ring 3↔0 `syscall` overhead to PVH unikernels; rely on 4 KiB hardware W^X (`CR0.WP=1`, `EFER.NXE=1`), unmapped `P=0` guard pages, Verus boot/PT auditing, and PCC-verified `.nssa`.
- **Legacy Concatenative Noble v0 (`crates/noble-*`):** Frozen/deprecated. Do NOT add features or self-host v0 in Noble SSA; keep `proofs/foundation/` and `proofs/inets/` out of the SSA checker's dependencies.

## 2. Type-Theory & Waist Invariants
Under PCC, **Lean is the type theory**; `.nssa` exists to make refinement proofs cheap and compositional.
- **Admission Rule:** Add a feature to `Noble SSA` only if it eliminates per-function proof burden or unlocks real verified systems code while preserving the minimal first-order waist.
- **Waist Invariants:** Keep `Noble SSA` / `NobleMemSem` strictly free of stack polymorphism (`forall-stack`), higher-order closures, unmonomorphized generics, unbounded recursion, and hot-path heap allocation. Use POD-only index/handle-addressed arenas (zero raw pointers stored in memory), pre-wrap mathematical bounds checks, linear/affine ownership, explicit volatile/DMA typestate (copy-out → validate → use, zero double-fetch), and explicit linear `World` state.
- **Hard Refusals:** **Zero tracing GC**, **zero async/await task runtimes**, **zero shared-memory multithreading**, **zero coinductive ITrees or e-graphs inside `noble-pcc`**, and **zero `bv_decide` / native axioms** in canonical PCC proofs.

## 3. Trusted Computing Base (TCB) & Crate Layout
| Crate / Path | Trust Role | Responsibility |
|---|---|---|
| `crates/noble-pcc-core` | **Verus-Verified `#![no_std]` TCB Core** | Pure zero-I/O ELF64 loader, interval/extent math, static PVH 4-level page-table audit, capability arena (`cargo xtask verify-verus`: `--no-cheating`, `0` errors). |
| `crates/noble-pcc` | **Trusted Rust (Option-B-only TCB)** | Loader-view ELF/PVH authority (`LoaderImage`), `ExportDag` exact AST verifier + value-binding closure (`C1`), consumer-owned Option B statement builder (`C2`, `certify_option_b_from_ssa`), live OS-sandboxed Option B certification (`bwrap`+`prlimit`+`cBPF seccomp`, SP 800-208 1/2-level HSS/LMS), parallel triple-kernel Lean 4.35 + `nanoda_bin` + `con-ron` + `leanchecker-paranoid` runner + `VerifiedBaseOleanStage` (`17,659` prod LOC; full receipt-dependency TCB audited via `noble-ci-gates tcb-footprint-report`). Zero dep on `noble-lower`/`noble-pcc-legacy`. |
| `crates/noble-witness-check` | **Trusted Rust (Standalone Option B CLI)** | Zero-compiler-dep standalone verifier (`verify-option-b-export`, `verify-lms-manifest`, `verify-receipt`, `verify-package-so`). |
| `crates/noble-pcc-legacy` | **Legacy Option A Reflective CLIs** | Outside the Option B admission path; retains legacy Option A reflective verifiers, linkset checker, and Alive2 refinement store. |
| `crates/noble-ssa` | **Mixed (minimal parser/AST subset transitively in TCB)** | Canonical `.nssa` syntax, alpha-normalized BLAKE3 Merkle hashing (`nssa_merkle`), `os_roles` / v2 `SwImportId`, linearity & definite-assignment checks. Imported parser/AST subset MUST remain minimal, `#![forbid(unsafe_code)]`, and free of `Command::new`/codegen/Lean emission. |
| `crates/noble-lower` | Untrusted | x86_64/AVX2/AVX-512, `StoreWorld`/regalloc, PVH builders, `noble-synth-check`, data-only witnesses. NEVER emits authoritative Lean source, proof tactics, or `independent_kernel_verified: true`. |
| `verification/gpu-lower/proofs/` | **Trusted Semantics (minimal)** | Formal semantics (`NobleMemSem`, `X86_64StoreWorldSem`, `X86_64RegAllocLinkedSem`, `NobleAuthorityInterfaceSem`, `NobleComposedNvmeAuthE2E`, `NobleNvmeQueueReflectiveSem`, etc.). |
| `tools/noble-spec-dossier/` | Spec Front-Gate | 4-layer BLAKE3 identity, dual-spec differential & 100% mutation kill-rate dossiers, detached approval verification. |
| `tools/noble-wasm-unikernel/` | `T2_PORTABLE_BYTECODE` | Direct `nssa-to-wasm.mjs` browser WASM unikernel (host/browser JIT outside Lean TCB). |

- **Rust Safety & Dependency Discipline:** `#![forbid(unsafe_code)]` across all Noble-owned Rust crates; zero gratuitous Cargo/Nix/Lake dependencies.
- **Statement Binding Rule:** Top-level PCC theorem statements and `ReleaseReceipt`s are owned and generated solely by `noble-pcc` (pinned by hash) — never supplied by an untrusted compiler, JS harness, or agent.
- **Typed `.npkg` v3 Admission (Gate 17):** Admit only via `verify_npkg_v3_and_admit` with an `NpkgV3AdmissionPolicy` (consumer statements + `DeltaCodeBinding`s are required fields); seal RX only from `NpkgV3Admitted` (`NpkgV3CodeBound` in the spec market/foundry), never raw bytes, and map only the host ISA's image (`native_exec_image`). Register any new admission, statement-only replay, `seal_rx_and_flush`, `wx_seal_rx_after_verify` or `wx_mark_tlb_flushed` site, and any non-Rust file naming `PROT_EXEC`, in `xtask/src/admission_gate.rs` with a reason, or `cargo xtask check-tcb-hygiene` fails. Never enable `unadmitted-raw-images` or `audited-os-exec-port` on a dependency; name any loader that maps unadmitted code `*_unadmitted`.
- **Make Invalid States Unrepresentable (Types, Proofs & Compile-Time Errors Over Tests):**
  - **Rust TCB:** Wrap validated/authenticated values in private-constructor **newtypes** and closed **enums** (`VerifiedOleanBytes`, `CanonicalCalleeIdentifiers`, `LoaderImage`, `ReleaseEvidence`, `ReleaseReceipt`, `CheckedDefInit`, `StoreWorldExtractionMode`; zero `Deserialize` on proof witnesses). **FORBID `..` struct wildcards** inside TCB digest, binding, serialization-check, and admission functions so adding any field is an immediate compile error. Share build/compiler invariants via compile-time `const`s and `#ifdef` exclusion (never mode-conditional flags or retained C fallback arms).
  - **Lean Proofs:** Encode hardware assumptions (`(stackMem0 : Mem)`, concrete `LinkedCallee.peakStackFn`, instruction-derived `execX86MemLogged`) as required non-default parameters/fields — never zero-filled defaults, unconstrained `∃ peakFn` existentials, or self-reported logs.

## 4. Verification, Toolchain & Host Hygiene (`aspen3`)

### Pinned Local Toolchain Paths
- **Lean 4.35.0 + Independent Kernels:** `/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/{lean,leanexport,nanoda_bin,con-ron,leanchecker-paranoid}`
- **Verus (`noble-pcc-core`):** `/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/bin` (`cargo xtask verify-verus`)
- **LLVM / Clang / `wasm-ld` 21.1.8:** `/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin`, `/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang`, `/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang`, `/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/wasm-ld`
- **Bun 1.3.10:** `/nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun`
- **VMMs:** `/run/current-system/sw/bin/cloud-hypervisor` (54.0), `/run/current-system/sw/bin/qemu-system-x86_64` (11.1.2 KVM)

### Mandatory Verification & Build Invariants
1. **Triple-Kernel + Strict 8 MiB `nanoda_bin` Stack:** Every canonical Lean module MUST pass `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`), `con-ron --verified --jobs=1`, AND `leanchecker-paranoid --fresh`. Factor per-instruction decode lemmas into top-level `private theorem`s to prevent deep-recursion stack overflows.
2. **Zero Native Axioms:** `#print axioms` on every exported theorem MUST be `⊆ ["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0 Lean.ofReduceBool` / `bv_decide`).
3. **Live AMD Zen 5 `PROT_NONE` Silicon Fuzzing:** Every new x86_64/AVX-512 codegen path requires `>= 5,000` live hardware checks with `PROT_NONE` guard pages + poisoned stack frames (`0` mismatches, `0` SIGSEGV, `0` callee-saved clobbers) plus well-formed fail-closed negative controls.
4. **Nix Compiler Pitfalls:** Set `NIX_ENFORCE_NO_NATIVE=0` for `-march=native` benchmarks; set `NIX_HARDENING_ENABLE=""` and `-fno-stack-protector` for freestanding `-nostdlib` C objects.
5. **Host & Git Discipline:**
   - **NEVER** disturb running host VMs on `aspen3` (`molten-vm-a3-1`, `tap-mvm-a3-1`, `172.16.2.21`). Dev CHV networking uses `tap0` (`172.16.2.54/24` on `br-chv`, gw `172.16.2.1`).
   - **NEVER** commit `.olean` files into proof directories (`cargo xtask check-tcb-hygiene` enforces zero stray `.olean`s).
   - **NEVER** `git push` unless explicitly requested by the user.
   - Always hold narrow Kiln claims before editing shared repo paths and release them upon completion.

## 5. Durable Engineering Memory (Source-First Mneme Vault)
1. **Source-First Vault (`docs/vault/*.adoc` → `project:noble`):** After every milestone, audit round, or major decision, record verified receipts and postmortems in aggregate-only AsciiDoc under `docs/vault/` (`= <Title>`, `:scope: noble`, **zero** host-local paths `/home/`, `/Users/`, `/tmp/`), commit alongside code, and sync into Mneme via `cargo xtask sync-mneme-vault` (or `mneme document import --from-file`).
2. **Mandatory Pre-Work & Pre-Swarm Recall:** Before modifying TCB code (`crates/noble-pcc-core`, `crates/noble-ssa`, `crates/noble-pcc`, `verification/gpu-lower/proofs/`) or spawning swarm workers, read `docs/vault/02-audit-postmortems-and-tcb-invariants.adoc §7` (or `mneme_recall`) and inject all 19 "Never-Regress" TCB invariants verbatim into worker briefs.
3. **Adversarial Audit Continuity:** Attach the 19-point invariant checklist from `docs/vault/02-audit-postmortems-and-tcb-invariants.adoc §7` to every Fable/Astra audit prompt so audits hunt cross-module regressions rather than rehashing settled boundaries.
4. **Direction & Proposal Discipline:** Track active direction and honest boundaries in `docs/vault/05-nssa2b-direction-and-open-boundaries.adoc`. Never call `mneme_accept` on unverified claims — require passing triple-kernel verification and hardware/fuzzing gates first.

## 6. Rust Code-Quality & Structural Invariants
- **Compile-Time Bug Elimination:** Encode fixes for silent fallbacks, wildcard `_ =>` catch-alls, implicit placeholder defaults, ignored `#[must_use]`/`Result`, unbounded growth, stringly-typed dispatch, or swapped primitive args directly in types (exhaustive enums, `const` assertions, domain newtypes, explicit constructors, bounded capacities).
- **Zero Safety-Lint Suppressions:** Never add `#[allow(...)]` for safety/bug-class lints (`catch_all_on_enum`, `sentinel_fallback`, `ignored_result`, `unbounded_collection_growth`, `explicit_defaults`, `no_unwrap`, `no_panic`, `unchecked_narrowing`, `raw_arithmetic_overflow`); burn down legacy suppressions and ban them in `cargo xtask check-tcb-hygiene`.
- **Hexagonal / FCIS Pure Cores & Downward Ratchets:** Extract framework-free deterministic cores behind explicit hexagonal ports (no ambient wall-clock/RNG/env/I/O inside pure cores); treat concurrency, structural seam, and file-size ceilings as one-way downward ratchets.

## 7. Cross-Repo Rising-Tide, Lattice-First & Rule-Size Ratchet
- **Fix Upstream — Zero Local Workarounds:** When an experiment or integration hits a bug or missing primitive in any owned repo (`OnixResearch/*`, `onixcomputer/*`, `brittonr/*`: `lattice`, `kiln`, `mneme`, `cairn`, `vein`, `octet`, `noble-lang`, `onix-core`, `OnixOS`, `*-lab`), fix it upstream under a narrow Kiln claim with regression tests and update the consumer end-to-end (if held by another agent's Kiln claim, log the exact blocker and fence ID instead of colliding).
- **Lattice-First Orchestration:** Orchestrate multi-step (`>= 2` stages) and multi-lab pipelines as typed **Lattice Nickel DAGs (`workflows/*.ncl`)** via `lattice` (`--init`, `import`, `authority inspect`, `run --allow-local-effects`) with native `Condition` and `Merge` nodes — keep shell/Python helpers thin and single-stage only.
- **Rule-Size Ratchet & Friction Audit:** Keep `AGENTS.md` strictly `<= 22,000` bytes (below Antigravity's `24,000`-byte truncation cliff), enforced by `cargo xtask check-tcb-hygiene`. Include a 1-line `Upstream Friction: none | <repo>: <gap> -> <commit/worker/Kiln blocker>` audit in every PR, Vault note, and milestone report.

## 8. Core Tenet: Subtractive TCB Hardening & Monotonic Ratcheting
Hardening by subtraction and correctness-by-construction are first-class engineering laws across Noble (full playbook: `skills/noble-subtractive-hardening/SKILL.md`; machine-checked ledger: `docs/ratchet-ledger.json`, Gate 22).
- **Five Forbidden Moves:**
  1. **No additive band-aids:** Never add runtime `if`/boolean guards where a type or module privacy boundary can enforce the invariant at compile time.
  2. **No compatibility shims:** Never keep deprecated wrappers, legacy format fallbacks, or dual-path feature flags — migrate callers and delete the old path.
  3. **No forgeable proofs:** Every `*Admitted`, `*Permit`, and `*Witness` type MUST keep private fields and be constructible ONLY inside its single reference-monitor module (zero `pub fn new()`, `Default`, `Deserialize`, `Clone`/`Copy` for linear permits, or `#[cfg(test)]` bypasses).
  4. **No lint or ratchet cheating:** Never add `#[allow(...)]`, `unsafe` exemptions, or loosen any ceiling in `docs/ratchet-ledger.json` / `xtask/src/hygiene.rs` / `.vein.toml`.
  5. **One choke-point slice per run:** Collapse and ratchet ONE choke point, bypass class, or sprawl vector completely before starting the next.
- **Four-Phase Loop & Zero Headroom:** (1) Recon via `cargo xtask ratchet-scorecard` + Vein (`--scorecard`), (2) collapse privileged sinks (`N -> 1`) and shift invariants left to witness types + delete old paths, (3) tighten `docs/ratchet-ledger.json` + Octet/Vein ceilings immediately (Gate 22 fails on unclaimed discrete headroom `E_RATCHET_HEADROOM_UNCLAIMED` and on loosened ratchets `E_RATCHET_LOOSENED`), (4) prove non-forgery via `compile_fail` doctests + `cargo xtask check-tcb-hygiene` (22/22) and report the 4-line Scorecard (`Choke point collapsed`, `Invariant shifted left`, `Ratchet locked`, `Net TCB diff`, `Next highest-leverage target`).
