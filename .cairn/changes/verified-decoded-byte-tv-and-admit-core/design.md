## Context

Following commit `cd1bc646` ("Bind `.npkg` v3 admission to exact code bytes and pinned meaning"), `noble-lang` already enforces `DeltaCodeBinding` (`crates/noble-verify-core/src/lean_kernel_nostd/code_binding.rs`), consumer-pinned `meaning_closure_blake3`, and exact `PF_X` segment slicing (`crates/noble-embed/src/loader_view.rs`). However, three architectural bottlenecks remain:

1. **Consumer Admission Duplication:** `crates/noble-verify-core`, `crates/noble-embed`, and `crates/noble-witness-check` expose lower-level building blocks rather than a single `#![no_std]` capability-typed admission facade. Downstream repositories (`OnixOS`, `mantle`, `aspen`, `tile`) consequently re-implement `.npkg` v3 header checks and raw `mmap(RX)` code, re-opening subtle security gaps (such as `self_blake3` self-hashing or skipping `NoStdLeanKernel` replay).
2. **Audit L1 (Statement-Only Fleet Proofs):** Hand-writing per-kernel `x86_64` and `aarch64` byte-level refinement proofs for all 33+ dual-ISA Fleet TCB kernels (`kernels/fleet/`, `kernels/crypto/`, `kernels/gatekeeper/`, `kernels/os/`, `kernels/sqlite/`) does not scale and leaves Fleet flows reporting `replayed_statement_bound_unadmitted`.
3. **Spec Quality, Multi-Backend Equivalence, and Fleet Contract Drift:** Without automated Lean non-degeneracy sensitivity checks, 5-way `PROT_NONE` differential fuzzing across all lowering paths, memory-tainted constant-time CI, and Kamacite `vein` domain type / Preserves evidence integration, subtle spec vacuity, lowering divergences, side-channel leaks, and cross-repo bitmask drift can slip past manual review.

## Decisions

### Decision: Extract Single Unforgeable `#![no_std]` `crates/noble-admit-core` Exporting `VerifiedKernelHandle`

**Choice:** Create `crates/noble-admit-core/` (`#![no_std]`, zero ambient POSIX I/O, zero `std::os::unix` inside core validation) exporting an opaque, unconstructible-outside-crate capability handle `VerifiedKernelHandle`. Its sole constructor (`VerifiedKernelHandle::admit`) takes `(npkg_bytes, pinned_lms_root, expected_symbol_bindings, meaning_closure_blake3, target_isa)` and unconditionally enforces in sequence:
1. Pinned root NIST SP 800-208 `LMS/HSS-SHAKE256` signature verification (rejecting `DEV_CI_LMS_PUBKEY_BLAKE3`, `.unpkg`, legacy v1/v2, and unpinned/self-hashed inputs).
2. Exact structural `ELF64` single `PF_X` `PT_LOAD` check asserting `exec_text == ELF64 PF_X` byte-for-byte with zero unverified executable gaps.
3. Live `#![no_std]` `NoStdLeanKernel` CIC replay of every requested `(isa_slice, symbol)` `NLD1` proof delta with `DeltaCodeBinding` verifying the proved byte list equals the extracted `exec_text` slice under the consumer-pinned `meaning_closure_blake3`.
4. Only after steps 1–3 succeed, allocate `PROT_NONE`-bracketed executable memory via W^X transition (`PROT_READ | PROT_WRITE` copy -> `mprotect(PROT_READ | PROT_EXEC)`, never `PROT_WRITE | PROT_EXEC`) and execute architecture-appropriate icache invalidation (`aarch64` `dc cvau` / `dsb ish` / `ic ivau` / `dsb ish` / `isb`; `x86_64` serializing barrier) before returning `VerifiedKernelHandle`.

No `unsafe` constructor, `From` impl, deserialization path, or feature flag may mint `VerifiedKernelHandle` without passing all four stages.

**Rationale:** Centralizing admission behind one unforgeable `#![no_std]` handle turns every consumer bypass (`self_blake3`, header-only parsing, skipped `NoStdLeanKernel` replay, missing icache flush, or `RWX` mapping) into a compile-time impossibility across the entire fleet, while keeping `crates/noble-lower/` strictly untrusted.

### Decision: Verified Decoded-Byte Translation Validator (`decoded_isa(text_bytes) == nssa_sem(ir)`) Closing Audit L1

**Choice:** Implement a single verified decoded-byte translation validator in pure Lean 4.35 (`verification/gpu-lower/proofs/DecodedByteTv.lean`, `DecodedByteTvX86_64.lean`, `DecodedByteTvAarch64.lean`) built atop `Aarch64PureSem.lean`, `Aarch64LowerRefinement.lean`, `IsaSailAslCorrespondence.lean`, and the `x86_64` decoder semantics. Rather than trusting `crates/noble-lower/`, the validator proves ONE reusable soundness theorem per ISA: if `tv_check_isa(ir, text_bytes) = true` over the decoded `x86_64` or `aarch64` instruction stream of `text_bytes`, then `decoded_isa(text_bytes) == nssa_sem(ir)` for all admissible StoreWorld inputs. `tools/noble-nld1-export/` instantiates this theorem for every kernel in the 33+ dual-ISA Fleet TCB corpus (`kernels/fleet/`, `kernels/crypto/`, `kernels/gatekeeper/`, `kernels/os/`, `kernels/sqlite/`), exporting compact, code-bound `NLD1` proof deltas referencing exact `exec_text` bytes under the pinned meaning closure.

**Rationale:** Verifying the translation validator once per ISA closes audit L1 across all 33+ dual-ISA Fleet TCB kernels in one structural stroke, eliminates hand-authored per-kernel byte proofs, eradicates `∀ P, P → P` vacuous placeholders, closes the AArch64 proof gap permanently, and keeps `crates/noble-lower/` completely outside the TCB.

### Decision: Mandatory Lean Non-Degeneracy Sensitivity Meta-Gates in `crates/noble-ci-gates`

**Choice:** Add a mandatory Lean meta-gate in `crates/noble-ci-gates/` (`check-non-degeneracy`) verified by triple-kernel Lean 4.35 (`nanoda_bin` + `con-ron` + `leanchecker-paranoid`) that inspects every active cryptographic, parser, and fleet policy theorem module:
- Rejects any exported `NLD1` theorem whose goal reduces to a tautology (`∀ P, P → P`, `True`, `rfl` on opaque constants) or drops its `exec_text` byte-list hypothesis.
- Requires explicit constructive non-degeneracy sensitivity theorems alongside every decryption, MAC/signature verification, and policy decision spec:
  - Decryption sensitivity: `∃ sk1 sk2 ct, Dec sk1 ct ≠ Dec sk2 ct` (banning public-key-only / secret-ignoring decryption specs).
  - Verification sensitivity: `∃ sig1 sig2, Verify pk msg sig1 ≠ Verify pk msg sig2` (banning MAC-skipping / constant-accept specs).
  - Policy gate sensitivity: `∃ req_allow req_deny, Policy req_allow = Allow ∧ Policy req_deny = Deny` (banning hardcoded-ALLOW specs).

**Rationale:** Formal proof checking ensures an implementation refines its specification, not that the specification itself is non-vacuous. Requiring constructive existential sensitivity witnesses makes degenerate specs fail CI before any `.npkg` v3 can be packed.

### Decision: 5-Way `PROT_NONE` Differential Fuzzing & Memory-Tainted Constant-Time CI on Every Commit

**Choice:** Add two commit-gated CI harnesses:
1. **5-Way Differential Guard-Page Harness:** Runs deterministic seeded + corpus fuzzing comparing five independent execution tiers on identical inputs inside `PROT_NONE`-guarded memory arenas (catching 1-byte out-of-bounds reads/writes immediately via `SIGSEGV`):
   `(1) Lean spec` ≡ `(2) NSSA interp` ≡ `(3) crates/noble-lower/src/nssa_fast_codegen.rs` ≡ `(4) crates/noble-lower/src/store_world_regalloc.rs` ≡ `(5) crates/noble-lower/src/aarch64_lower.rs` (executed natively on ARM64 or under deterministic `qemu-aarch64`).
2. **Memory-Tainted Constant-Time CI Checker:** Tracks secret-label taint across registers, stack spill slots, and `%world` memory bytes through both NSSA IR and lowered `x86_64`/`aarch64` decoded instruction traces, failing closed on any secret-tainted branch condition, secret-tainted load/store effective address, or secret-tainted variable-latency instruction (`div`/`idiv`/`udiv`/`sdiv`, non-DIT shifts/multiplies where disallowed).

**Rationale:** Even though translation validation prevents unsound admission, 5-way differential fuzzing exposes lowering/regalloc bugs in milliseconds during development, and memory-tainted CT CI ensures microarchitectural leakage through memory-spilled secrets cannot silently regress.

### Decision: Kamacite `vein` Policy Type Consumption & Canonical Preserves Evidence Emission

**Choice:** Import Kamacite `vein`-generated Lean 4 (`DomainTypesEquiv.lean`) and `#![no_std]` Rust (`domain_types.rs`) policy domain types (`RescueGuardPolicy`, `MantleSealPolicy`, `RisingTidePolicy`, `QuorumAuthPolicy`) into `verification/gpu-lower/proofs/Fleet*Proof.lean` and `crates/noble-admit-core/`, asserting matching Kamacite schema BLAKE3 digests in CI. Emit `NobleRecipeV1` and `semantic-cutoff-cert-v1` compiler/proof evidence strictly as canonical Kamacite Preserves (`kamacite-preserves-packed-canonical-v2`) envelopes carrying Vermilion zero-Z3 axiom proofs (`⊆ {propext, Classical.choice, Quot.sound}`) and explicit `non_claims` / `ResidualAssumption` disclosures.

**Rationale:** Eliminates duplicate policy bitmask constants between `noble-lang`, `OnixOS`, `mantle`, and `kamacite`, and makes `noble-lang` compiler proofs directly consumable by Kamacite's semantic cutoff verifier without JSON canonicalization drift.

## Risks / Trade-offs

- **TCB LOC Budget (`noble-pcc <= 16,396`):** Extracting `crates/noble-admit-core` must not duplicate `NoStdLeanKernel` or blow the `check-tcb-hygiene` LOC ratchet. Mitigation: make `noble-admit-core` a thin, Verus-auditable `#![no_std]` capability facade re-exporting and composing `crates/noble-verify-core` (`NoStdLeanKernel`, `DeltaCodeBinding`) and `crates/noble-pcc-elf-core` (`npkg_header_core`), counting strictly under existing TCB hygiene audits.
- **Decoded-Byte TV Coverage of Optimized Lowering Patterns:** Complex superopt/SIMD instruction sequences in `nssa_fast_codegen.rs` or `aarch64_lower.rs` may exceed the initial TV instruction subset. Mitigation: start with the complete instruction subset used by all 33+ Fleet TCB kernels (`kernels/fleet/`, `kernels/crypto/`, `kernels/gatekeeper/`, `kernels/os/`, `kernels/sqlite/`), emit explicit per-instruction TV witness hints from untrusted `noble-lower`, and fail closed on any unmodeled opcode rather than falling back to statement-only proofs.
- **5-Way Fuzz & Taint CI Runtime:** Running 5-way differential fuzzing + memory-tainted CT checks on every commit must stay fast. Mitigation: run deterministic bounded seed budgets per commit in `cargo test` / `nix flake check --offline` (`< 30 s`), with deeper continuous fuzz campaigns on nightly/release rails.
- **Residual Silicon & OS Kernel Assumptions:** Even with decoded-byte TV and `VerifiedKernelHandle`, physical CPU microarchitecture, OS `mmap`/`mprotect` enforcement, and hardware icache coherency remain outside formal proof. Mitigation: stamp explicit typed `ResidualAssumption` and `non_claims` entries on every `NobleRecipeV1` and `semantic-cutoff-cert-v1` Preserves envelope.
