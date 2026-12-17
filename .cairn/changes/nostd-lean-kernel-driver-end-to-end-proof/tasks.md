## Phase 1: Ghost Spec Alignment (`LeanExportCicSpec` -> Verus)

- [x] [serial] Encode the complete `LeanExportCicSpec` typing, `def_eq`, inductive positivity, `Quot`, and `NLD1` delta-overlay ghost relations in `crates/noble-pcc-elf-core/src/lean_kernel_driver_core.rs` with 1-to-1 correspondence to `LeanExportCicSpec.lean`. r[KDRV-E2E-01]

## Phase 2: Verus-Verified End-to-End Driver Loop

- [x] [serial] Verus-verify the full `#![no_std]` worklist/fuel-bounded driver (`infer_type`, `whnf`, `is_def_eq`, `check_decl`, `verify_export_delta`), proving arena/memo invariant preservation, panic-freedom, and end-to-end soundness (`0` errors, `0` `assume`/`admit`/`external_body`). r[KDRV-E2E-01] r[KDRV-INV-01]
- [x] [serial] Wire `crates/noble-verify-core/src/lean_kernel_nostd.rs` and `delta_verify.rs` directly onto `lean_kernel_driver_core`, maintaining `< 5 ms` `NLD1` replay on `binary_delta_bench` and `check-zero-posix` (`7/7`). r[KDRV-E2E-01]

## Phase 3: Pins, Vermilion Expansion & Gates

- [x] [serial] Pin all new obligations in `cargo xtask verify-verus` + `verus-reviewed-properties.json`, expand `cargo xtask verify-vermilion-core` to 100% of userland Verus modules, and verify `check-tcb-hygiene` (`14/14`) and `check-tcb-rule-ledger` (`0` errors). r[KDRV-VERM-01]
