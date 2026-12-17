# Design: Closing the Unverified Rust TCB via Verus `#![no_std]` Cores

## 1. Grounded Baseline (`2f4e2dbd`, 2026-12-16)

- **Currently Verus-verified (`cargo xtask verify-verus`):** `949` verified items, `0` errors, `288` named production obligations, `288` reviewed-property pins + `333` `spec_fns` + `184` `pub const`s across `crates/noble-pcc-elf-core` (`12` modules) and `crates/noble-pcc-core` (`10` modules), audited by `noble-ci-gates verus-ast-audit --strict-pin-tokens`.
- **Currently `verus_verified: false` in `docs/tcb.lock`:**
  - `crates/noble-ssa-ast/src/` (`4,082` prod LOC): `ast.rs`, `builtins.rs`, `merkle.rs`, `parser.rs`, `pcc_types.rs`, `roles.rs`, `vcgen_annotations.rs`.
  - `crates/noble-verify-core/src/` (`~35k` prod LOC): `pqc_lms.rs`, `option_b_dag.rs`, `vcgen_refine_pipeline.rs`, `binary_delta_export.rs`, `npkg_core.rs`, `npkg_recipe.rs`, `linked_admission.rs`, `evidence.rs`, `proof_commit.rs`, `witness_envelope.rs`, `lean_kernel_nostd.rs` (tracked separately in `nostd-lean-kernel-soundness-proof`).
  - `crates/noble-pcc/src/` (`16,417 <= 16,463` prod LOC): `release/{option_b_stmt_builder,option_b_sandbox,receipt,check,boundary_ledger,base_olean_stage,spec_manifest}.rs`, `claim_registry.rs`, `loader_image.rs`.
  - `crates/noble-witness-check/src/` (`8,612` prod LOC): `live_replay_so.rs`, `npkg.rs`, `multisym_so.rs`, `package_so.rs`, `option_b.rs`.
  - External crate `blake3` (pure Rust hash in TCB).

## 2. Hexagonal FCIS Extraction Architecture

Every remaining unverified TCB decision boundary is split along a strict **Functional Core / Imperative Shell** seam:

```text
  Imperative Shell (std I/O, bwrap/seccomp, fs, CLI — thin & zero decision logic)
    crates/noble-pcc, crates/noble-witness-check
                         │
                         ▼ calls single-source Verus-verified functions directly
  Verus-Verified #![no_std] Pure Cores (0 external deps, 0 unsafe, 0 #[allow])
    1. blake3_core.rs        — BLAKE3-256 compress/CV/tree + domain framing
    2. pqc_lms_core.rs       — Keccak-f[1600], SHAKE256, LMOTS-W8, LMS H5/H10, 2-level HSS
    3. nssa_merkle_core.rs   — .nssa lex/parse subset, definite-assignment, alpha-canonical framing
    4. optb_stmt_core.rs     — Consumer statement builder AST + transitive value-binding closure
    5. receipt_admit_core.rs — ClaimRegistry join, ReleaseReceipt/BoundaryAuditLedger state machine
```

### 2.1 Module Specifications & Proved Properties

1. **`blake3_core.rs`:**
   - Proves exact BLAKE3-256 block compression, IV/flags, parent CV chaining, and absence of integer/index panic over bounded byte slices; proves correspondence with a pure `spec fn` matching `NobleBlake3FastByteProof.lean` on standard test vectors and domain-separated prefix framing (`canonical_encode_core`).
   - Replaces unverified external `blake3` calls inside the `#![no_std]` TCB crates (or cross-checks a Verus-verified pure implementation with zero external crate dependencies).
2. **`pqc_lms_core.rs`:**
   - Proves FIPS 202 `keccak_f1600` permutation, `shake256` absorb/squeeze bounds, SP 800-208 `LMOTS_SHAKE_N32_W8` checksum & chain iteration bounds (`p = 34`, `w = 8`), `LMS_SHAKE_M32_H5`/`H10` Merkle path authentication, 2-level HSS signature verification, and constant-time root comparison (`ct_root_eq` with no secret-dependent early return).
   - Wired directly into `crates/noble-verify-core/src/pqc_lms.rs` and `crates/noble-pcc/src/pqc_lms.rs`.
3. **`nssa_merkle_core.rs`:**
   - Proves total, panic-free `.nssa` tokenization/parsing for the trusted `StoreWorld` / `SWBreak` subset with whole-input exhaustion (`E_CALL_TRAILING_SOURCE`), nesting depth cap (`<= 64`), strict terminal `ret`, definite-assignment monotonicity (`if`/`else` intersection, `0`-trip loop preservation), and injective canonical serialization for `ssa_blake3` (`E_SW_UNINIT_VAR`).
   - Wired directly into `crates/noble-ssa-ast/src/{parser,merkle,roles}.rs`.
4. **`optb_stmt_core.rs` & `optb_dag_closure_core.rs`:**
   - Proves that consumer-owned Option B statement construction binds exact parsed `.nssa` AST, exact `artifact_blake3`, exact signed `stack_bound_bytes`, and linked callee tables (forbidding `CompanionProgEq` when `linked.is_some()`), and proves transitive DAG reachability, cycle absence, permitted-axiom subset (`⊆ [propext, Classical.choice, Quot.sound]`), and pinned prelude digest verification (`OPTB_BASE_DECL_DIGEST_DOMAIN`).
   - Wired directly into `crates/noble-verify-core/src/{option_b_dag,vcgen_refine_pipeline}.rs` and `crates/noble-pcc/src/release/{option_b_stmt_builder,option_b_sandbox}.rs`.
5. **`receipt_admit_core.rs`:**
   - Proves that no admission transition can promote `authenticated_unreplayed` or `statement_checked_unadmitted` to `admitted = true` or `spec_verified`, that `spec_verified` strictly requires joined `(translation + non-vacuity entry witness at signed stack bound + pinned spec equality)` on identical `(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3, assumptions)`, and that `ProvenBound` / `BoundaryAuditLedger` fields cannot be forged or weakened across revalidation.
   - Wired directly into `crates/noble-pcc/src/{claim_registry.rs,release/{receipt,check,boundary_ledger}.rs}` and `crates/noble-witness-check/src/{npkg,package_so,multisym_so,option_b}.rs`.

## 3. Meta-Verification & Zero-Regression Gates

- **Single-source Verus compilation:** Every verified function compiles both under Verus (`verus_keep_ghost`) and `rustc` (`not(verus_keep_ghost)`) with zero divergent bodies, enforced by `noble-ci-gates verus-ast-audit --strict-pin-tokens`.
- **Reviewed-property pin ratchet:** Every new `pub fn`, `spec fn`, and `pub const` is added to `verus-reviewed-properties.json` and `cargo xtask verify-verus`, with `VERIFIED_COUNT` ratcheted monotonically upward from `949`.
- **Vermilion zero-Z3 expansion:** Extend `cargo xtask verify-vermilion-core` from the initial 7 userland modules to all new userland Verus TCB modules, recording exact per-module status and measured provenance (never aggregate masking).
- **TCB footprint & Zero-POSIX ratchet:** `crates/noble-pcc/src/` MUST remain `<= 16,463` prod LOC (and shrink as decision logic moves into Verus cores); `cargo xtask check-zero-posix` MUST remain `7/7` PASS across `x86_64`, `aarch64`, and `riscv64gc`.

## 4. Explicit Non-Goals & Boundaries

- OS syscalls (`bwrap`, `prlimit`, `seccomp`, `openat`, `fsync`, `rename`) inside `crates/noble-pcc/src/release/option_b_sandbox.rs` remain in the thin imperative shell and are verified via Linux negative tests rather than Verus.
- Mechanized CIC typechecker soundness for `lean_kernel_nostd.rs` is tracked in its own dedicated change (`nostd-lean-kernel-soundness-proof`).
