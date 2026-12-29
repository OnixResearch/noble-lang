//! Verus-verified `#![no_std]` ISA / LAP Typing, Flag-Liveness, Constant-Time,
//! and Peephole Rewrite Invariant Core (`noble-isa-lap`).
//!
//! Single-source design: every executable function has one body verified by
//! Verus (`--no-cheating`) and called directly in production by `noble-isa-lap`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum register-passed integer arguments in the AAPCS64 kernel ABI (`x0..=x7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const A64_MAX_REG_ARGS: u8 = 8;

/// Hardware register index 31 on AArch64 (either `SP` or `XZR` depending on opcode position).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const A64_REG31_INDEX: u8 = 31;

/// Role of AArch64 register encoding `31` in a given instruction operand slot.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum A64Reg31Role {
    StackPointer,
    ZeroRegister,
}

/// Fail-closed error codes for ISA/LAP typing, rewrite, and CT verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IsaLapCoreError {
    TooManyArguments,
    RetSlotOutOfBounds,
    InvalidLoopBounds,
    CtSecretBranch,
    CtSecretMemAddr,
    CtSecretTableLookup,
    CtFixpointNonConvergence,
    RewriteBranchTargetClobbered,
    RewriteNoShrinkage,
    PcRelativeOffsetDrift,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_a64_argc_valid(argc: u8) -> bool {
    argc <= A64_MAX_REG_ARGS
}

pub open spec fn spec_a64_ret_and_loop_valid(
    ret_slot: u16,
    num_slots: u16,
    loop_step: i64,
    loop_bound: i64,
) -> bool {
    ret_slot < num_slots && loop_step > 0i64 && loop_bound >= 0i64
}

pub open spec fn spec_ct_step_safe(
    is_secret_branch: bool,
    is_secret_mem_addr: bool,
    is_secret_table_load: bool,
) -> bool {
    !is_secret_branch && !is_secret_mem_addr && !is_secret_table_load
}

pub open spec fn spec_ct_fixpoint_ok(iterations: u32, max_iterations: u32, changed: bool) -> bool {
    !changed && iterations <= max_iterations
}

pub open spec fn spec_rewrite_valid(
    before_len: u32,
    after_len: u32,
    touches_branch_target: bool,
) -> bool {
    !touches_branch_target && after_len <= before_len
}

} // verus!

/// Enforce AAPCS64 8-register argument ceiling (`x0..=x7`), rejecting `>= 9` args fail-closed.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_a64_argc_valid(argc),
            res == Ok::<(), IsaLapCoreError>(()) <==> argc <= A64_MAX_REG_ARGS,
            res == Err::<(), IsaLapCoreError>(IsaLapCoreError::TooManyArguments)
                <==> argc > A64_MAX_REG_ARGS,
    )
)]
pub fn validate_a64_arg_count(argc: u8) -> Result<(), IsaLapCoreError> {
    if argc <= A64_MAX_REG_ARGS {
        Ok(())
    } else {
        Err(IsaLapCoreError::TooManyArguments)
    }
}

/// Validate AArch64 return-slot bounds and strictly positive, non-negative loop parameters.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_a64_ret_and_loop_valid(ret_slot, num_slots, loop_step, loop_bound),
            res.is_ok() ==> res == Ok::<(), IsaLapCoreError>(()),
            match res {
                Ok(()) => ret_slot < num_slots && loop_step > 0i64 && loop_bound >= 0i64,
                Err(IsaLapCoreError::RetSlotOutOfBounds) => ret_slot >= num_slots,
                Err(IsaLapCoreError::InvalidLoopBounds) => ret_slot < num_slots && (loop_step <= 0i64 || loop_bound < 0i64),
                Err(_) => false,
            },
    )
)]
pub fn validate_a64_ret_slot_and_loop(
    ret_slot: u16,
    num_slots: u16,
    loop_step: i64,
    loop_bound: i64,
) -> Result<(), IsaLapCoreError> {
    if ret_slot >= num_slots {
        return Err(IsaLapCoreError::RetSlotOutOfBounds);
    }
    if loop_step <= 0 || loop_bound < 0 {
        return Err(IsaLapCoreError::InvalidLoopBounds);
    }
    Ok(())
}

/// Distinguish AArch64 register 31 as `SP` (memory base / `ADD`/`SUB` immediate) vs `XZR`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (res == A64Reg31Role::StackPointer) <==> is_sp_position,
            (res == A64Reg31Role::ZeroRegister) <==> !is_sp_position,
    )
)]
pub fn classify_a64_reg31_role(is_sp_position: bool) -> A64Reg31Role {
    if is_sp_position {
        A64Reg31Role::StackPointer
    } else {
        A64Reg31Role::ZeroRegister
    }
}

/// Decide whether x86-64 `mov r, 0 -> xor r32, r32` canonicalization is flag-safe:
/// allowed strictly when flags are dead (neither partial-flag consumers nor `Jcc` observe EFLAGS).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (!has_live_partial_flag_user && !has_live_jcc_user),
    )
)]
pub fn x86_flags_dead_for_mov_zero(
    has_live_partial_flag_user: bool,
    has_live_jcc_user: bool,
) -> bool {
    !has_live_partial_flag_user && !has_live_jcc_user
}

/// Fail-closed constant-time instruction step gate: forbids secret branches,
/// secret memory addresses, and secret-indexed table lookups.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ct_step_safe(is_secret_branch, is_secret_mem_addr, is_secret_table_load),
            res.is_ok() ==> res == Ok::<(), IsaLapCoreError>(()),
            match res {
                Ok(()) => !is_secret_branch && !is_secret_mem_addr && !is_secret_table_load,
                Err(IsaLapCoreError::CtSecretBranch) => is_secret_branch,
                Err(IsaLapCoreError::CtSecretMemAddr) => !is_secret_branch && is_secret_mem_addr,
                Err(IsaLapCoreError::CtSecretTableLookup) => !is_secret_branch && !is_secret_mem_addr && is_secret_table_load,
                Err(_) => false,
            },
    )
)]
pub fn check_ct_step_safe(
    is_secret_branch: bool,
    is_secret_mem_addr: bool,
    is_secret_table_load: bool,
) -> Result<(), IsaLapCoreError> {
    if is_secret_branch {
        return Err(IsaLapCoreError::CtSecretBranch);
    }
    if is_secret_mem_addr {
        return Err(IsaLapCoreError::CtSecretMemAddr);
    }
    if is_secret_table_load {
        return Err(IsaLapCoreError::CtSecretTableLookup);
    }
    Ok(())
}

/// Fail-closed constant-time fixpoint convergence gate.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ct_fixpoint_ok(iterations, max_iterations, changed),
            res == Ok::<(), IsaLapCoreError>(()) <==> (!changed && iterations <= max_iterations),
            res == Err::<(), IsaLapCoreError>(IsaLapCoreError::CtFixpointNonConvergence)
                <==> (changed || iterations > max_iterations),
    )
)]
pub fn check_ct_fixpoint_converged(
    iterations: u32,
    max_iterations: u32,
    changed: bool,
) -> Result<(), IsaLapCoreError> {
    if !changed && iterations <= max_iterations {
        Ok(())
    } else {
        Err(IsaLapCoreError::CtFixpointNonConvergence)
    }
}

/// Verify peephole rewrite preserves branch-target boundaries and never inflates stream length.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_rewrite_valid(before_len, after_len, touches_branch_target),
            res.is_ok() ==> res == Ok::<(), IsaLapCoreError>(()),
            match res {
                Ok(()) => !touches_branch_target && after_len <= before_len,
                Err(IsaLapCoreError::RewriteBranchTargetClobbered) => touches_branch_target,
                Err(IsaLapCoreError::RewriteNoShrinkage) => !touches_branch_target && after_len > before_len,
                Err(_) => false,
            },
    )
)]
pub fn check_rewrite_preserves_target_and_shrinks(
    before_len: u32,
    after_len: u32,
    touches_branch_target: bool,
) -> Result<(), IsaLapCoreError> {
    if touches_branch_target {
        return Err(IsaLapCoreError::RewriteBranchTargetClobbered);
    }
    if after_len > before_len {
        return Err(IsaLapCoreError::RewriteNoShrinkage);
    }
    Ok(())
}

/// Verify PC-relative `ADR`/`ADRP` target offset preservation across stream compaction.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> ((old_pc as int) + (old_imm as int) == (new_pc as int) + (new_imm as int)),
            res == Ok::<(), IsaLapCoreError>(()) <==> ((old_pc as int) + (old_imm as int) == (new_pc as int) + (new_imm as int)),
            res == Err::<(), IsaLapCoreError>(IsaLapCoreError::PcRelativeOffsetDrift)
                <==> ((old_pc as int) + (old_imm as int) != (new_pc as int) + (new_imm as int)),
    )
)]
pub fn check_pc_rel_target_preserved(
    old_pc: i64,
    old_imm: i64,
    new_pc: i64,
    new_imm: i64,
) -> Result<(), IsaLapCoreError> {
    let old_target = (old_pc as i128) + (old_imm as i128);
    let new_target = (new_pc as i128) + (new_imm as i128);
    if old_target == new_target {
        Ok(())
    } else {
        Err(IsaLapCoreError::PcRelativeOffsetDrift)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_isa_lap_a64_args_and_slots() {
    let r1 = validate_a64_arg_count(7u8);
    assert(r1 == Ok::<(), IsaLapCoreError>(()));
    let r2 = validate_a64_arg_count(8u8);
    assert(r2 == Ok::<(), IsaLapCoreError>(()));
    let r3 = validate_a64_arg_count(9u8);
    assert(r3 == Err::<(), IsaLapCoreError>(IsaLapCoreError::TooManyArguments));

    let r4 = validate_a64_ret_slot_and_loop(0u16, 4u16, 1i64, 16i64);
    assert(r4 == Ok::<(), IsaLapCoreError>(()));
    let r5 = validate_a64_ret_slot_and_loop(4u16, 4u16, 1i64, 16i64);
    assert(r5 == Err::<(), IsaLapCoreError>(IsaLapCoreError::RetSlotOutOfBounds));
    let r6 = validate_a64_ret_slot_and_loop(0u16, 4u16, 0i64, 16i64);
    assert(r6 == Err::<(), IsaLapCoreError>(IsaLapCoreError::InvalidLoopBounds));
    let r7 = validate_a64_ret_slot_and_loop(0u16, 4u16, 1i64, -1i64);
    assert(r7 == Err::<(), IsaLapCoreError>(IsaLapCoreError::InvalidLoopBounds));
}

pub fn witness_isa_lap_reg31_and_x86_flags() {
    let r1 = classify_a64_reg31_role(true);
    assert(r1 == A64Reg31Role::StackPointer);
    let r2 = classify_a64_reg31_role(false);
    assert(r2 == A64Reg31Role::ZeroRegister);
    let r3 = x86_flags_dead_for_mov_zero(false, false);
    assert(r3);
    let r4 = x86_flags_dead_for_mov_zero(true, false);
    assert(!r4);
    let r5 = x86_flags_dead_for_mov_zero(false, true);
    assert(!r5);
}

pub fn witness_isa_lap_ct_and_rewrite_invariants() {
    let r1 = check_ct_step_safe(false, false, false);
    assert(r1 == Ok::<(), IsaLapCoreError>(()));
    let r2 = check_ct_step_safe(true, false, false);
    assert(r2 == Err::<(), IsaLapCoreError>(IsaLapCoreError::CtSecretBranch));
    let r3 = check_ct_step_safe(false, true, false);
    assert(r3 == Err::<(), IsaLapCoreError>(IsaLapCoreError::CtSecretMemAddr));
    let r4 = check_ct_step_safe(false, false, true);
    assert(r4 == Err::<(), IsaLapCoreError>(IsaLapCoreError::CtSecretTableLookup));

    let r5 = check_ct_fixpoint_converged(3u32, 64u32, false);
    assert(r5 == Ok::<(), IsaLapCoreError>(()));
    let r6 = check_ct_fixpoint_converged(64u32, 64u32, true);
    assert(r6 == Err::<(), IsaLapCoreError>(IsaLapCoreError::CtFixpointNonConvergence));
    let r7 = check_ct_fixpoint_converged(65u32, 64u32, false);
    assert(r7 == Err::<(), IsaLapCoreError>(IsaLapCoreError::CtFixpointNonConvergence));

    let r8 = check_rewrite_preserves_target_and_shrinks(10u32, 7u32, false);
    assert(r8 == Ok::<(), IsaLapCoreError>(()));
    let r9 = check_rewrite_preserves_target_and_shrinks(10u32, 7u32, true);
    assert(r9 == Err::<(), IsaLapCoreError>(IsaLapCoreError::RewriteBranchTargetClobbered));
    let r10 = check_rewrite_preserves_target_and_shrinks(10u32, 12u32, false);
    assert(r10 == Err::<(), IsaLapCoreError>(IsaLapCoreError::RewriteNoShrinkage));

    let r11 = check_pc_rel_target_preserved(16i64, 64i64, 12i64, 68i64);
    assert(r11 == Ok::<(), IsaLapCoreError>(()));
    let r12 = check_pc_rel_target_preserved(16i64, 64i64, 12i64, 64i64);
    assert(r12 == Err::<(), IsaLapCoreError>(IsaLapCoreError::PcRelativeOffsetDrift));
}

} // verus!
