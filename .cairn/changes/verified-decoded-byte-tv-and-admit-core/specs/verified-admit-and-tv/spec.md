# Verified Decoded-Byte Translation Validation, `noble-admit-core`, and Non-Degeneracy / CT Gates

## ADDED Requirements

### Requirement: NOBLE-ADMIT-01
r[NOBLE-ADMIT-01]

`noble-lang` MUST provide ONE standalone `#![no_std]` crate `crates/noble-admit-core/` exporting an opaque `VerifiedKernelHandle` whose sole constructor enforces, in strict fail-closed order before returning an executable handle: (1) pinned root NIST SP 800-208 `LMS/HSS-SHAKE256` signature verification rejecting `DEV_CI_LMS_PUBKEY_BLAKE3`, `.unpkg`, legacy v1/v2, and self-hashed inputs, (2) exact `exec_text == ELF64 PF_X` single-segment byte binding with zero unverified RX gaps, (3) live `#![no_std]` `NoStdLeanKernel` CIC replay against consumer-pinned `meaning_closure_blake3` and `DeltaCodeBinding`, and (4) W^X `mmap(PROT_READ | PROT_WRITE -> PROT_READ | PROT_EXEC)` staging bracketed by `PROT_NONE` guard pages plus architecture-correct icache invalidation (`x86_64` and `aarch64`). No public API, `From` conversion, or bypass flag in `noble-admit-core` MAY mint `VerifiedKernelHandle` without completing all four checks.

#### Scenario: NOBLE-ADMIT-CASE-01 forged bytes, unpinned root, PF_X mismatch, or stale meaning_closure fails closed
- GIVEN a `.npkg` v3 container with (a) `DEV_CI_LMS_PUBKEY_BLAKE3`, (b) 1 trailing byte outside `exec_text` inside `ELF64 PF_X`, (c) a 1-instruction edit signed by a compromised key, OR (d) a mismatched `meaning_closure_blake3`
- WHEN passed to `noble_admit_core::VerifiedKernelHandle::admit`
- THEN admission fails closed with a typed error before any `mprotect(PROT_READ | PROT_EXEC)` call occurs and zero `VerifiedKernelHandle` is constructed

#### Scenario: NOBLE-ADMIT-CASE-02 valid code-bound dual-ISA container admits via W^X and icache flush
- GIVEN a validly LMS-signed fat `.npkg` v3 container with code-bound `NLD1` proof matching consumer-pinned `meaning_closure_blake3` and `exec_text == ELF64 PF_X`
- WHEN passed to `noble_admit_core::VerifiedKernelHandle::admit` on Linux `x86_64` or `aarch64`
- THEN `NoStdLeanKernel` replays the embedded `NLD1` delta, stages W^X `PROT_READ | PROT_EXEC` memory, flushes the instruction cache, and returns an opaque `VerifiedKernelHandle`

### Requirement: NOBLE-TV-01
r[NOBLE-TV-01]

`verification/gpu-lower/proofs/` MUST provide a pure Lean 4.35 decoded-byte translation validator (`0` `sorry`/`axiom`/`native_decide`/`bv_decide`, axioms `⊆ {propext, Classical.choice, Quot.sound}`) verified by triple-kernel replay (`nanoda_bin` + `con-ron` + `leanchecker-paranoid`) proving `decoded_isa(text_bytes) == nssa_sem(ir)` once over both the `x86_64` and `aarch64` instruction decoders. `tools/noble-nld1-export/` and `tools/noble-pack/` MUST instantiate this validator to emit real code-bound `NLD1` proof deltas for ALL 33+ dual-ISA Fleet TCB kernels (`kernels/fleet/`, `kernels/crypto/`, `kernels/gatekeeper/`, `kernels/os/`, `kernels/sqlite/`), eliminating all `replayed_statement_bound_unadmitted` L1 gaps, zeroing out `∀ P, P → P` placeholders, and guaranteeing full `aarch64` proof parity.

#### Scenario: NOBLE-TV-CASE-01 all 33+ dual-ISA Fleet TCB kernels produce code-bound NLD1 proofs on x86_64 and aarch64
- GIVEN the full Fleet TCB kernel corpus across `kernels/fleet/`, `kernels/crypto/`, `kernels/gatekeeper/`, `kernels/os/`, and `kernels/sqlite/`
- WHEN compiled by untrusted `crates/noble-lower/`, checked by the Lean decoded-byte translation validator, packed into fat `.npkg` v3, and replayed via `noble-admit-core`
- THEN every `(x86_64, symbol)` and `(aarch64, symbol)` entry admits as code-bound (`DeltaCodeBinding` satisfied) with zero `replayed_statement_bound_unadmitted` verdicts and zero `∀ P, P → P` theorems

#### Scenario: NOBLE-TV-CASE-02 1-byte mutation in emitted x86_64 or aarch64 instruction fails decoded-byte TV
- GIVEN a lowered `x86_64` or `aarch64` machine-code buffer for any Fleet TCB kernel with a 1-instruction semantic mutation (e.g., flipping a branch condition or register operand)
- WHEN submitted to the Lean decoded-byte translation validator
- THEN `decoded_isa(text_bytes) == nssa_sem(ir)` fails to typecheck and `tools/noble-pack/` refuses to emit a `.npkg` v3 proof delta

### Requirement: NOBLE-NONDEG-01
r[NOBLE-NONDEG-01]

`crates/noble-ci-gates/` MUST enforce mandatory Lean 4.35 non-degeneracy sensitivity meta-gates across all cryptographic, parser, and Fleet TCB policy proof modules: every decryption specification MUST carry a machine-checked secret-sensitivity theorem `∃ sk1 sk2 ct, Dec sk1 ct ≠ Dec sk2 ct`, every signature/MAC verification specification MUST carry `∃ sig1 sig2, Verify pk msg sig1 ≠ Verify pk msg sig2`, every policy gate specification MUST carry constructive allow-and-deny witnesses (`∃ req_allow req_deny, Policy req_allow ≠ Policy req_deny`), and tautological `∀ P, P → P` or dropped-code-byte proof goals MUST fail CI closed.

#### Scenario: NOBLE-NONDEG-CASE-01 public-key-only decryption or MAC-skipping verifier spec fails CI meta-gate
- GIVEN a candidate Lean specification defining decryption independent of the secret key `sk` OR a verifier that ignores the MAC/signature argument and returns `true`
- WHEN checked by `crates/noble-ci-gates/` `check-non-degeneracy`
- THEN the sensitivity proof obligation fails to close and CI rejects the change fail-closed

### Requirement: NOBLE-DIFF5-01
r[NOBLE-DIFF5-01]

`noble-lang` CI MUST execute a 5-way `PROT_NONE` guard-page differential fuzzing rail on every commit proving observational equivalence across `(1) Lean spec` ≡ `(2) NSSA interpreter` ≡ `(3) crates/noble-lower/src/nssa_fast_codegen.rs` ≡ `(4) crates/noble-lower/src/store_world_regalloc.rs` ≡ `(5) crates/noble-lower/src/aarch64_lower.rs` over deterministic seeded corpora covering all 33+ Fleet TCB kernels, with `PROT_NONE` guard pages bracketing input, output, and `%world` buffers.

#### Scenario: NOBLE-DIFF5-CASE-01 lowering divergence or 1-byte out-of-bounds access fails 5-way differential fuzzing
- GIVEN a simulated fault causing `store_world_regalloc.rs` or `aarch64_lower.rs` to diverge from `NSSA interp` on a boundary input OR read 1 byte past a buffer end
- WHEN the 5-way `PROT_NONE` differential fuzz rail runs
- THEN the harness fails immediately with the exact failing seed, diverging tier pair, or `SIGSEGV` guard-page fault

### Requirement: NOBLE-CT-TAINT-01
r[NOBLE-CT-TAINT-01]

`noble-lang` CI MUST execute a memory-tainted constant-time verification pass on every commit over every cryptographic and secret-handling kernel (`kernels/crypto/`, `kernels/fleet/`), tracking secret taint across registers, stack spill slots, and `%world` memory bytes on both `x86_64` and `aarch64` and failing closed on any secret-tainted branch target/condition, secret-tainted memory address, or secret-tainted variable-latency instruction.

#### Scenario: NOBLE-CT-TAINT-CASE-01 secret spilled to memory then used in branch or load address fails CT CI
- GIVEN a cryptographic kernel variant that stores a secret byte to a `%world`/stack slot, reloads it, and indexes a table or takes a conditional branch on it
- WHEN analyzed by the memory-tainted constant-time CI checker
- THEN the checker propagates taint through the memory store/load and rejects the commit with a constant-time violation diagnostic

### Requirement: NOBLE-KAMACITE-01
r[NOBLE-KAMACITE-01]

`noble-lang` MUST consume Kamacite `vein`-generated Lean 4 (`DomainTypesEquiv.lean`) and `#![no_std]` Rust (`domain_types.rs`) domain types (`RescueGuardPolicy`, `MantleSealPolicy`, `RisingTidePolicy`, `QuorumAuthPolicy`) with verified schema BLAKE3 pins across `verification/gpu-lower/proofs/Fleet*Proof.lean` and `crates/noble-admit-core/`, and MUST emit canonical Kamacite Preserves (`kamacite-preserves-packed-canonical-v2`) `NobleRecipeV1` and `semantic-cutoff-cert-v1` compiler evidence envelopes carrying Vermilion zero-Z3 axiom proofs (`⊆ {propext, Classical.choice, Quot.sound}`) and explicit non-empty `non_claims` / `ResidualAssumption` disclosures.

#### Scenario: NOBLE-KAMACITE-CASE-01 bitmask drift or missing non_claims fails build and evidence emission
- GIVEN a Kamacite schema BLAKE3 mismatch between generated `DomainTypesEquiv.lean` and `domain_types.rs` OR a `semantic-cutoff-cert-v1` envelope with empty `non_claims`
- WHEN `noble-lang` CI builds and validates Fleet TCB evidence envelopes
- THEN validation fails closed before packing `.npkg` v3 artifacts, while aligned schemas emit canonical `kamacite-preserves-packed-canonical-v2` envelopes accepted by Kamacite
