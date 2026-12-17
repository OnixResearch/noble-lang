# End-to-end Verus soundness proof of the `#![no_std]` Lean 4.35 CIC kernel driver

## ADDED Requirements

### Requirement: KDRV-E2E-01
r[KDRV-E2E-01]

The complete `#![no_std]` CIC kernel driver (`verify_export_delta` and all declaration/WHNF/def-eq/inductive dispatch loops) MUST be Verus-verified end-to-end (`0` errors, `0` `assume`/`admit`/`external_body`) proving that acceptance implies derivability under the mechanized `LeanExportCicSpec` judgment using only permitted axioms `⊆ [propext, Classical.choice, Quot.sound]`.

#### Scenario: KDRV-CASE-01 end-to-end driver verifies clean NLD1 delta and rejects all forged proof classes

- GIVEN a live Lean 4.35 `NLD1` proof delta and all forged CIC exploit fixtures (`p0_1..p2_5`, shadowed `Nat.add`, leading-zero `NatVal`, negative inductive occurrence)
- WHEN checked by the Verus-verified `lean_kernel_driver_core` wired into `lean_kernel_nostd.rs`
- THEN valid deltas pass in `< 5 ms` with `verify-verus` 0 errors, and 100% of forged exploits fail closed

### Requirement: KDRV-INV-01
r[KDRV-INV-01]

Verus MUST prove arena hash-consing injectivity, closed-term memo soundness, fuel termination, and panic/overflow freedom across the entire driver call graph without relying on runtime test coverage.

#### Scenario: KDRV-CASE-02 fuel exhaustion and arena capacity overflow fail closed by proof

- GIVEN a syntactically valid but fuel-exhausting or arena-saturating `NLD1` stream
- WHEN passed to `lean_kernel_driver_core::verify_export_delta`
- THEN the driver terminates cleanly with an explicit `Err` and zero panics, guaranteed by Verus postconditions

### Requirement: KDRV-VERM-01
r[KDRV-VERM-01]

`cargo xtask verify-vermilion-core` MUST cover 100% of userland Verus TCB modules (including all `lean_kernel_*` and `optb_stmt_core` modules) with exact per-module membership and honest measured solver provenance.

#### Scenario: KDRV-CASE-03 verify-vermilion-core audits full userland Verus module roster

- GIVEN the complete `noble-pcc-elf-core` and `noble-pcc-core` Verus module roster
- WHEN `cargo xtask verify-vermilion-core` executes
- THEN every userland TCB module is accounted for with zero missing modules and exact measured solver provenance
