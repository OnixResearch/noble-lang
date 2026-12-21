## Phase 1: Unforgeable `#![no_std]` `noble-admit-core` Crate

- [ ] [serial] Create `#![no_std]` crate `crates/noble-admit-core/` exporting opaque `VerifiedKernelHandle` whose sole constructor enforces pinned root NIST SP 800-208 LMS/HSS verification, exact `exec_text == ELF64 PF_X` byte binding, live `NoStdLeanKernel` CIC replay against consumer-pinned `meaning_closure_blake3` (`DeltaCodeBinding`), and W^X `mmap(PROT_READ | PROT_WRITE -> PROT_READ | PROT_EXEC)` + architecture-specific icache flush (`x86_64` and `aarch64`). r[NOBLE-ADMIT-01]
- [ ] [serial] Rewire `crates/noble-embed/src/npkg_v3.rs`, `crates/noble-witness-check/src/npkg_v3.rs`, and `tools/noble-verify-abi/` to delegate admission exclusively through `noble-admit-core::VerifiedKernelHandle`, adding negative tests for forged code bytes, `DEV_CI_LMS_PUBKEY_BLAKE3`, `self_blake3` bypass attempts, `PF_X` trailing bytes, and stale `meaning_closure_blake3`. r[NOBLE-ADMIT-01]

## Phase 2: Verified Decoded-Byte Translation Validator (L1 Closure, Dual-ISA)

- [ ] [serial] Implement and triple-kernel verify in pure Lean 4.35 (`0` `sorry`/`axiom`/`native_decide`/`bv_decide`, axioms `⊆ {propext, Classical.choice, Quot.sound}`) the decoded-byte translation validator (`decoded_isa(text_bytes) == nssa_sem(ir)`) over both `x86_64` and `aarch64` decoders under `verification/gpu-lower/proofs/` (`DecodedByteTv.lean`, `DecodedByteTvX86_64.lean`, `DecodedByteTvAarch64.lean`). r[NOBLE-TV-01]
- [ ] [serial] Wire `tools/noble-nld1-export/` and `tools/noble-pack/` to instantiate the verified decoded-byte TV theorem across ALL 33+ dual-ISA Fleet TCB kernels (`kernels/fleet/`, `kernels/crypto/`, `kernels/gatekeeper/`, `kernels/os/`, `kernels/sqlite/`), replacing all statement-only (`replayed_statement_bound_unadmitted`) and `∀ P, P → P` placeholders with real code-bound `NLD1` proofs on both `x86_64` and `aarch64`. r[NOBLE-TV-01]

## Phase 3: Mandatory Lean Non-Degeneracy Sensitivity Meta-Gates

- [ ] [parallel] Implement the `check-non-degeneracy` meta-gate in `crates/noble-ci-gates/` requiring constructive sensitivity witnesses (`∃ sk1 sk2 ct, Dec sk1 ct ≠ Dec sk2 ct`; `∃ sig1 sig2, Verify pk msg sig1 ≠ Verify pk msg sig2`; `∃ req_allow req_deny, Policy req_allow ≠ Policy req_deny`) and rejecting tautological `∀ P, P → P` or dropped-byte-hypothesis goals across all active proof modules. r[NOBLE-NONDEG-01]
- [ ] [parallel] Add non-degeneracy sensitivity theorems to `verification/gpu-lower/proofs/` for all cryptographic and Fleet TCB policy specs (`FleetAntiLockoutProof.lean`, `FleetMantleSealProof.lean`, `FleetOnixMeshFsmProof.lean`, `FleetQuorumAuthProof.lean`, `FleetRisingTideProof.lean`, and crypto modules) plus negative CI fixtures proving public-key-only decrypt and MAC-skipping specs fail closed. r[NOBLE-NONDEG-01]

## Phase 4: 5-Way `PROT_NONE` Differential Fuzzing & Memory-Tainted Constant-Time CI

- [ ] [parallel] Build the 5-way `PROT_NONE` guard-page differential fuzz harness comparing `Lean spec` ≡ `NSSA interp` ≡ `crates/noble-lower/src/nssa_fast_codegen.rs` ≡ `crates/noble-lower/src/store_world_regalloc.rs` ≡ `crates/noble-lower/src/aarch64_lower.rs` across all 33+ Fleet TCB kernels with deterministic commit-gated seed corpora and fault-injection negative tests. r[NOBLE-DIFF5-01]
- [ ] [parallel] Implement the commit-gated memory-tainted constant-time CI verifier tracking secret taint across registers, stack spills, and `%world` memory bytes for `x86_64` and `aarch64`, failing closed on secret-dependent branches, secret-tainted memory addresses, or secret-tainted variable-latency instructions. r[NOBLE-CT-TAINT-01]

## Phase 5: Kamacite `vein` Consumption, Preserves Evidence Emission & Hygiene Gates

- [ ] [serial] Replace hand-maintained policy bitmasks in `verification/gpu-lower/proofs/Fleet*Proof.lean` and `crates/noble-admit-core/` with Kamacite `vein`-generated Lean 4 (`DomainTypesEquiv.lean`) and `#![no_std]` Rust (`domain_types.rs`) domain types (`RescueGuardPolicy`, `MantleSealPolicy`, `RisingTidePolicy`, `QuorumAuthPolicy`), verifying schema BLAKE3 pins in CI. r[NOBLE-KAMACITE-01]
- [ ] [serial] Emit canonical Kamacite Preserves (`kamacite-preserves-packed-canonical-v2`) `NobleRecipeV1` and `semantic-cutoff-cert-v1` evidence envelopes with Vermilion zero-Z3 axiom proofs and mandatory `non_claims` / `ResidualAssumption` disclosures from `tools/noble-pack/` and `crates/noble-ci-gates/`. r[NOBLE-KAMACITE-01]
- [ ] [serial] Register all new Lean 4.35 proof modules in `flake.nix` and `ACTIVE_CORE_PROOF_FILES`, and pass triple-kernel Lean replay (`nanoda_bin` + `con-ron` + `leanchecker-paranoid`), `cargo xtask verify-verus`, `cargo xtask check-tcb-hygiene` (`16/16`), `cargo xtask check-zero-posix` (`7/7`), `lap-constructor-audit`, and `nix flake check --offline`. r[NOBLE-ADMIT-01] r[NOBLE-TV-01] r[NOBLE-NONDEG-01] r[NOBLE-DIFF5-01] r[NOBLE-CT-TAINT-01] r[NOBLE-KAMACITE-01]
