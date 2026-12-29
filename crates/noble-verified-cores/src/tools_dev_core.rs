//! Verus-verified `#![no_std]` Developer, Fuzzing, Stepper, E-Graph, and Benchmark Tools Core:
//! `noble-rust-to-nssa`, `noble-chaoscontrol-dst`, `noble-stepper`, `egglog-worker`,
//! `noble-codebase`, `noble-goose-bench`, `noble-compiler-lab-bench`, `noble-sqlite`,
//! and `noble-sqlite-kernels`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for standalone Noble developer, simulation, and benchmark tool crates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolsDevCoreError {
    RustToNssaViolation,
    ChaosDstInvariantFailed,
    StepperBudgetExceeded,
    EgglogOrCodebaseInvalid,
    BenchOrSqliteKernelInvalid,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_rust_to_nssa_ok(
    subset_pure: bool,
    zero_unsafe: bool,
    diff_mismatches: u64,
) -> bool {
    subset_pure && zero_unsafe && diff_mismatches == 0u64
}

pub open spec fn spec_chaos_dst_ok(
    steps: u64,
    max_steps: u64,
    slot_consistent: bool,
    cafs_intact: bool,
) -> bool {
    steps <= max_steps && slot_consistent && cafs_intact
}

} // verus!

/// Enforce `noble-rust-to-nssa` pure subset lowering, zero unsafe, and zero differential mismatches.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_rust_to_nssa_ok(subset_pure, zero_unsafe, diff_mismatches),
            res == Ok::<(), ToolsDevCoreError>(()) <==> spec_rust_to_nssa_ok(subset_pure, zero_unsafe, diff_mismatches),
            res == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::RustToNssaViolation) <==> !spec_rust_to_nssa_ok(subset_pure, zero_unsafe, diff_mismatches),
    )
)]
pub fn check_rust_to_nssa_lowering_gate(
    subset_pure: bool,
    zero_unsafe: bool,
    diff_mismatches: u64,
) -> Result<(), ToolsDevCoreError> {
    if subset_pure && zero_unsafe && diff_mismatches == 0 {
        Ok(())
    } else {
        Err(ToolsDevCoreError::RustToNssaViolation)
    }
}

/// Enforce `noble-chaoscontrol-dst` bounded deterministic simulation, slot table, and CAFS integrity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_chaos_dst_ok(steps, max_steps, slot_consistent, cafs_intact),
            res == Ok::<(), ToolsDevCoreError>(()) <==> spec_chaos_dst_ok(steps, max_steps, slot_consistent, cafs_intact),
            res == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::ChaosDstInvariantFailed)
                <==> !spec_chaos_dst_ok(steps, max_steps, slot_consistent, cafs_intact),
    )
)]
pub fn check_chaos_dst_seed_and_slot_gate(
    steps: u64,
    max_steps: u64,
    slot_consistent: bool,
    cafs_intact: bool,
) -> Result<(), ToolsDevCoreError> {
    if steps <= max_steps && slot_consistent && cafs_intact {
        Ok(())
    } else {
        Err(ToolsDevCoreError::ChaosDstInvariantFailed)
    }
}

/// Enforce `noble-stepper` bounded evaluation pool worker cap and RWKV step limit.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (workers > 0u32 && workers <= max_workers && step_idx <= max_steps),
            res == Ok::<(), ToolsDevCoreError>(()) <==> (workers > 0u32 && workers <= max_workers && step_idx <= max_steps),
            res == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::StepperBudgetExceeded)
                <==> !(workers > 0u32 && workers <= max_workers && step_idx <= max_steps),
    )
)]
pub fn check_stepper_eval_and_rwkv_gate(
    workers: u32,
    max_workers: u32,
    step_idx: u64,
    max_steps: u64,
) -> Result<(), ToolsDevCoreError> {
    if workers > 0 && workers <= max_workers && step_idx <= max_steps {
        Ok(())
    } else {
        Err(ToolsDevCoreError::StepperBudgetExceeded)
    }
}

/// Enforce `egglog-worker` e-graph node ceiling and `noble-codebase` content-addressed recipe hash parity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (nodes <= max_nodes && recipe_hash_ok),
            res == Ok::<(), ToolsDevCoreError>(()) <==> (nodes <= max_nodes && recipe_hash_ok),
            res == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::EgglogOrCodebaseInvalid) <==> !(nodes <= max_nodes && recipe_hash_ok),
    )
)]
pub fn check_egglog_and_codebase_gate(
    nodes: u64,
    max_nodes: u64,
    recipe_hash_ok: bool,
) -> Result<(), ToolsDevCoreError> {
    if nodes <= max_nodes && recipe_hash_ok {
        Ok(())
    } else {
        Err(ToolsDevCoreError::EgglogOrCodebaseInvalid)
    }
}

/// Enforce benchmark non-empty sample counts and SQLite kernel ABI / compatibility report parity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (samples > 0u32 && abi_ok && compat_ok),
            res == Ok::<(), ToolsDevCoreError>(()) <==> (samples > 0u32 && abi_ok && compat_ok),
            res == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::BenchOrSqliteKernelInvalid) <==> !(samples > 0u32 && abi_ok && compat_ok),
    )
)]
pub fn check_bench_and_sqlite_kernel_gate(
    samples: u32,
    abi_ok: bool,
    compat_ok: bool,
) -> Result<(), ToolsDevCoreError> {
    if samples > 0 && abi_ok && compat_ok {
        Ok(())
    } else {
        Err(ToolsDevCoreError::BenchOrSqliteKernelInvalid)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_tools_dev_core_all_invariants() {
    let r1 = check_rust_to_nssa_lowering_gate(true, true, 0u64);
    assert(r1 == Ok::<(), ToolsDevCoreError>(()));
    let r2 = check_rust_to_nssa_lowering_gate(true, false, 0u64);
    assert(r2 == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::RustToNssaViolation));
    let r3 = check_rust_to_nssa_lowering_gate(true, true, 1u64);
    assert(r3 == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::RustToNssaViolation));

    let r4 = check_chaos_dst_seed_and_slot_gate(100u64, 1000u64, true, true);
    assert(r4 == Ok::<(), ToolsDevCoreError>(()));
    let r5 = check_chaos_dst_seed_and_slot_gate(1001u64, 1000u64, true, true);
    assert(r5 == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::ChaosDstInvariantFailed));

    let r6 = check_stepper_eval_and_rwkv_gate(4u32, 16u32, 10u64, 64u64);
    assert(r6 == Ok::<(), ToolsDevCoreError>(()));
    let r7 = check_stepper_eval_and_rwkv_gate(0u32, 16u32, 10u64, 64u64);
    assert(r7 == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::StepperBudgetExceeded));

    let r8 = check_egglog_and_codebase_gate(500u64, 10000u64, true);
    assert(r8 == Ok::<(), ToolsDevCoreError>(()));
    let r9 = check_egglog_and_codebase_gate(500u64, 10000u64, false);
    assert(r9 == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::EgglogOrCodebaseInvalid));

    let r10 = check_bench_and_sqlite_kernel_gate(10u32, true, true);
    assert(r10 == Ok::<(), ToolsDevCoreError>(()));
    let r11 = check_bench_and_sqlite_kernel_gate(0u32, true, true);
    assert(r11 == Err::<(), ToolsDevCoreError>(ToolsDevCoreError::BenchOrSqliteKernelInvalid));
}

} // verus!
