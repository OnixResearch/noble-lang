## Why

Wave 1 and Wave 2 Verus-verified all 4 individual subsystems of Noble's `#![no_std]` Lean 4.35 CIC verifier (`lean_kernel_level_core`, `lean_kernel_arena_core`, `lean_kernel_whnf_core`, `lean_kernel_ind_core`) and formalized the abstract Lean 4.35 export CIC spec (`LeanExportCicSpec.lean`). However, the `~7,673` prod LOC outer Rust driver loop in `crates/noble-verify-core/src/lean_kernel_nostd.rs` and `delta_verify.rs` is still checked only by unit tests, negative exploit regressions (`p0_1..p2_5`), and differential replay against external kernels — not formally proven end-to-end sound against `LeanExportCicSpec`.

## What Changes

- Refactor and Verus-verify the full `#![no_std]` CIC kernel driver loop (`verify_export_delta`, `check_decl`, `infer_type`, `whnf`, `is_def_eq`, `BaseEnvCheckpoint` delta overlay) in `crates/noble-pcc-elf-core/src/lean_kernel_driver_core.rs` proving end-to-end soundness: if the executable driver returns `Ok(VerifiedDecl)`, the target declaration is derivable under the mechanized `LeanExportCicSpec` typing judgment with axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`. r[KDRV-E2E-01]
- Prove end-to-end fuel-bounded termination, hash-consed arena invariant preservation across recursive `whnf`/`is_def_eq`/`infer_type` calls, and zero panic / zero integer-overflow freedom across the entire driver without any `assume`/`admit`/`external_body`. r[KDRV-INV-01]
- Expand `cargo xtask verify-vermilion-core` to cover the complete userland Verus TCB module set (including all `lean_kernel_*` and `optb_stmt_core` modules) with exact per-module membership and measured solver provenance. r[KDRV-VERM-01]

## Impact

Closes the last proof gap inside the `#![no_std]` Lean CIC verifier: transforms standalone `< 5 ms` `NLD1` proof replay from "verified subsystems + tested glue" into a single end-to-end formally verified kernel.
