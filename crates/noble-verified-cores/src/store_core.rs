//! Verus-verified `#![no_std]` Store, NSTO DAG Linker, Subtype Variance,
//! Triple-Kernel Publication, and Slot Hot-Swap Core (`noble-store-core`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for content-addressed store, DAG linking, and publication gates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreCoreError {
    TamperedDigest,
    InvalidIdentityVersionOrPrefix,
    TrailingBytes,
    DagCycleDetected,
    StackBoundOverflow,
    StackBoundWidened,
    CtPolicyDowngrade,
    SubtypeVarianceViolation,
    TripleKernelIncomplete,
    ManifestOomDosRejected,
    BlobOversizeOrTampered,
    ContractFreezeConflict,
    InvalidHotswapGeneration,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_dag_stack_ok(
    caller_frame: u64,
    max_callee_peak: u64,
    declared_inclusive_cap: u64,
    has_cycle: bool,
) -> bool {
    !has_cycle
        && (caller_frame as int) + (max_callee_peak as int) <= u64::MAX as int
        && (caller_frame as int) + (max_callee_peak as int) <= (declared_inclusive_cap as int)
}

pub open spec fn spec_ct_non_widening(caller_ct: u8, callee_ct: u8) -> bool {
    callee_ct >= caller_ct
}

pub open spec fn spec_subtype_variance_ok(
    parent_in_max: u64,
    child_in_max: u64,
    parent_out_min: u64,
    child_out_min: u64,
) -> bool {
    child_in_max >= parent_in_max && child_out_min >= parent_out_min
}

pub open spec fn spec_triple_kernel_ready(
    lean_ok: bool,
    nanoda_ok: bool,
    con_ron_ok: bool,
    paranoid_ok: bool,
    has_sorry: bool,
) -> bool {
    lean_ok && nanoda_ok && con_ron_ok && paranoid_ok && !has_sorry
}

} // verus!

/// Enforce slot layout and receipt digest integrity on recovery.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (layout_digest_ok && receipt_digest_ok),
            res == Ok::<(), StoreCoreError>(()) <==> (layout_digest_ok && receipt_digest_ok),
            res == Err::<(), StoreCoreError>(StoreCoreError::TamperedDigest) <==> !(layout_digest_ok && receipt_digest_ok),
    )
)]
pub fn check_slot_digest_integrity(
    layout_digest_ok: bool,
    receipt_digest_ok: bool,
) -> Result<(), StoreCoreError> {
    if layout_digest_ok && receipt_digest_ok {
        Ok(())
    } else {
        Err(StoreCoreError::TamperedDigest)
    }
}

/// Validate Mantle/Noble identity version (`v1` or `v2`) and required prefix.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> ((version == 1u8 || version == 2u8) && has_valid_prefix),
            res == Ok::<(), StoreCoreError>(()) <==> ((version == 1u8 || version == 2u8) && has_valid_prefix),
            res == Err::<(), StoreCoreError>(StoreCoreError::InvalidIdentityVersionOrPrefix) <==> !((version == 1u8 || version == 2u8) && has_valid_prefix),
    )
)]
pub fn validate_identity_version_and_prefix(
    version: u8,
    has_valid_prefix: bool,
) -> Result<(), StoreCoreError> {
    if (version == 1 || version == 2) && has_valid_prefix {
        Ok(())
    } else {
        Err(StoreCoreError::InvalidIdentityVersionOrPrefix)
    }
}

/// Enforce whole-input consumption on CAStore node decoding (zero trailing bytes).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (consumed_bytes == total_bytes),
            res == Ok::<(), StoreCoreError>(()) <==> (consumed_bytes == total_bytes),
            res == Err::<(), StoreCoreError>(StoreCoreError::TrailingBytes) <==> (consumed_bytes != total_bytes),
    )
)]
pub fn check_castore_no_trailing_bytes(
    consumed_bytes: u64,
    total_bytes: u64,
) -> Result<(), StoreCoreError> {
    if consumed_bytes == total_bytes {
        Ok(())
    } else {
        Err(StoreCoreError::TrailingBytes)
    }
}

/// Compositional DAG inclusive peak-stack checker: rejects cycles, u64 overflow,
/// and any transitive inclusive bound widening above `declared_inclusive_cap`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_dag_stack_ok(caller_frame, max_callee_peak, declared_inclusive_cap, has_cycle),
            match res {
                Ok(total) => !has_cycle
                    && (total as int) == (caller_frame as int) + (max_callee_peak as int)
                    && total <= declared_inclusive_cap,
                Err(StoreCoreError::DagCycleDetected) => has_cycle,
                Err(StoreCoreError::StackBoundOverflow) => !has_cycle
                    && (caller_frame as int) + (max_callee_peak as int) > u64::MAX as int,
                Err(StoreCoreError::StackBoundWidened) => !has_cycle
                    && (caller_frame as int) + (max_callee_peak as int) <= u64::MAX as int
                    && (caller_frame as int) + (max_callee_peak as int) > (declared_inclusive_cap as int),
                Err(_) => false,
            },
    )
)]
pub fn check_dag_inclusive_stack_composition(
    caller_frame: u64,
    max_callee_peak: u64,
    declared_inclusive_cap: u64,
    has_cycle: bool,
) -> Result<u64, StoreCoreError> {
    if has_cycle {
        return Err(StoreCoreError::DagCycleDetected);
    }
    let Some(total) = caller_frame.checked_add(max_callee_peak) else {
        return Err(StoreCoreError::StackBoundOverflow);
    };
    if total > declared_inclusive_cap {
        return Err(StoreCoreError::StackBoundWidened);
    }
    Ok(total)
}

/// Compositional DAG CT policy non-widening gate: callee must be at least as strict as caller.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ct_non_widening(caller_ct_level, callee_ct_level),
            match res {
                Ok(eff) => eff == callee_ct_level && callee_ct_level >= caller_ct_level,
                Err(StoreCoreError::CtPolicyDowngrade) => callee_ct_level < caller_ct_level,
                Err(_) => false,
            },
    )
)]
pub fn check_dag_ct_non_widening(
    caller_ct_level: u8,
    callee_ct_level: u8,
) -> Result<u8, StoreCoreError> {
    if callee_ct_level < caller_ct_level {
        Err(StoreCoreError::CtPolicyDowngrade)
    } else {
        Ok(callee_ct_level)
    }
}

/// Subtype edge variance gate: contravariant input domain (`child_in_max >= parent_in_max`)
/// and covariant output guarantee (`child_out_min >= parent_out_min`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_subtype_variance_ok(parent_in_max, child_in_max, parent_out_min, child_out_min),
            res == Ok::<(), StoreCoreError>(()) <==> (spec_subtype_variance_ok(parent_in_max, child_in_max, parent_out_min, child_out_min)),
            res == Err::<(), StoreCoreError>(StoreCoreError::SubtypeVarianceViolation) <==> !(spec_subtype_variance_ok(parent_in_max, child_in_max, parent_out_min, child_out_min)),
    )
)]
pub fn check_subtype_variance(
    parent_in_max: u64,
    child_in_max: u64,
    parent_out_min: u64,
    child_out_min: u64,
) -> Result<(), StoreCoreError> {
    if child_in_max >= parent_in_max && child_out_min >= parent_out_min {
        Ok(())
    } else {
        Err(StoreCoreError::SubtypeVarianceViolation)
    }
}

/// Fail-closed triple-kernel publication gate: requires Lean 4.35 + `nanoda_bin` + `con-ron`
/// + `leanchecker-paranoid` AND zero `sorry`, rejecting 2-of-3 quorum bypasses.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_triple_kernel_ready(lean_ok, nanoda_ok, con_ron_ok, paranoid_ok, has_sorry),
            res == Ok::<(), StoreCoreError>(()) <==> spec_triple_kernel_ready(lean_ok, nanoda_ok, con_ron_ok, paranoid_ok, has_sorry),
            res == Err::<(), StoreCoreError>(StoreCoreError::TripleKernelIncomplete) <==> !spec_triple_kernel_ready(lean_ok, nanoda_ok, con_ron_ok, paranoid_ok, has_sorry),
    )
)]
pub fn check_triple_kernel_publication_ready(
    lean_ok: bool,
    nanoda_ok: bool,
    con_ron_ok: bool,
    paranoid_ok: bool,
    has_sorry: bool,
) -> Result<(), StoreCoreError> {
    if lean_ok && nanoda_ok && con_ron_ok && paranoid_ok && !has_sorry {
        Ok(())
    } else {
        Err(StoreCoreError::TripleKernelIncomplete)
    }
}

/// Pre-allocation manifest size ceiling gate (prevents 100 GiB OOM DoS before allocation).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (declared_bytes <= max_allowed_bytes),
            res == Ok::<(), StoreCoreError>(()) <==> (declared_bytes <= max_allowed_bytes),
            res == Err::<(), StoreCoreError>(StoreCoreError::ManifestOomDosRejected) <==> (declared_bytes > max_allowed_bytes),
    )
)]
pub fn check_manifest_allocation_cap(
    declared_bytes: u64,
    max_allowed_bytes: u64,
) -> Result<(), StoreCoreError> {
    if declared_bytes <= max_allowed_bytes {
        Ok(())
    } else {
        Err(StoreCoreError::ManifestOomDosRejected)
    }
}

/// Zero-POSIX storage port blob integrity, size cap, and contract immutability gate.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (blob_bytes <= max_bytes && digest_match && !freeze_conflict),
            res == Ok::<(), StoreCoreError>(()) <==> (blob_bytes <= max_bytes && digest_match && !freeze_conflict),
            res == Err::<(), StoreCoreError>(StoreCoreError::ContractFreezeConflict) <==> freeze_conflict,
            res == Err::<(), StoreCoreError>(StoreCoreError::BlobOversizeOrTampered) <==> (!freeze_conflict && (blob_bytes > max_bytes || !digest_match)),
    )
)]
pub fn check_blob_size_and_freeze(
    blob_bytes: u64,
    max_bytes: u64,
    digest_match: bool,
    freeze_conflict: bool,
) -> Result<(), StoreCoreError> {
    if freeze_conflict {
        return Err(StoreCoreError::ContractFreezeConflict);
    }
    if blob_bytes > max_bytes || !digest_match {
        return Err(StoreCoreError::BlobOversizeOrTampered);
    }
    Ok(())
}

/// Strict monotone slot hot-swap generation gate (`next_gen == active_gen + 1` and verified).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (verified && (active_gen as int) + 1 <= u64::MAX as int && next_gen == active_gen + 1),
            res == Ok::<(), StoreCoreError>(()) <==> (verified && (active_gen as int) + 1 <= u64::MAX as int && next_gen == active_gen + 1),
            res == Err::<(), StoreCoreError>(StoreCoreError::InvalidHotswapGeneration) <==> !(verified && (active_gen as int) + 1 <= u64::MAX as int && next_gen == active_gen + 1),
    )
)]
pub fn check_slot_hotswap_generation(
    active_gen: u64,
    next_gen: u64,
    verified: bool,
) -> Result<(), StoreCoreError> {
    if !verified {
        return Err(StoreCoreError::InvalidHotswapGeneration);
    }
    let Some(expected) = active_gen.checked_add(1) else {
        return Err(StoreCoreError::InvalidHotswapGeneration);
    };
    if next_gen == expected {
        Ok(())
    } else {
        Err(StoreCoreError::InvalidHotswapGeneration)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_store_core_digest_identity_and_castore() {
    let r1 = check_slot_digest_integrity(true, true);
    assert(r1 == Ok::<(), StoreCoreError>(()));
    let r2 = check_slot_digest_integrity(false, true);
    assert(r2 == Err::<(), StoreCoreError>(StoreCoreError::TamperedDigest));
    let r3 = check_slot_digest_integrity(true, false);
    assert(r3 == Err::<(), StoreCoreError>(StoreCoreError::TamperedDigest));

    let r4 = validate_identity_version_and_prefix(1u8, true);
    assert(r4 == Ok::<(), StoreCoreError>(()));
    let r5 = validate_identity_version_and_prefix(2u8, true);
    assert(r5 == Ok::<(), StoreCoreError>(()));
    let r6 = validate_identity_version_and_prefix(3u8, true);
    assert(r6 == Err::<(), StoreCoreError>(StoreCoreError::InvalidIdentityVersionOrPrefix));
    let r7 = validate_identity_version_and_prefix(2u8, false);
    assert(r7 == Err::<(), StoreCoreError>(StoreCoreError::InvalidIdentityVersionOrPrefix));

    let r8 = check_castore_no_trailing_bytes(128u64, 128u64);
    assert(r8 == Ok::<(), StoreCoreError>(()));
    let r9 = check_castore_no_trailing_bytes(127u64, 128u64);
    assert(r9 == Err::<(), StoreCoreError>(StoreCoreError::TrailingBytes));
}

pub fn witness_store_core_dag_stack_ct_and_subtype() {
    let r1 = check_dag_inclusive_stack_composition(64u64, 128u64, 256u64, false);
    assert(r1 == Ok::<u64, StoreCoreError>(192u64));
    let r2 = check_dag_inclusive_stack_composition(64u64, 128u64, 160u64, false);
    assert(r2 == Err::<u64, StoreCoreError>(StoreCoreError::StackBoundWidened));
    let r3 = check_dag_inclusive_stack_composition(64u64, 128u64, 256u64, true);
    assert(r3 == Err::<u64, StoreCoreError>(StoreCoreError::DagCycleDetected));
    let r4 = check_dag_inclusive_stack_composition(u64::MAX, 1u64, u64::MAX, false);
    assert(r4 == Err::<u64, StoreCoreError>(StoreCoreError::StackBoundOverflow));

    let r5 = check_dag_ct_non_widening(2u8, 2u8);
    assert(r5 == Ok::<u8, StoreCoreError>(2u8));
    let r6 = check_dag_ct_non_widening(1u8, 2u8);
    assert(r6 == Ok::<u8, StoreCoreError>(2u8));
    let r7 = check_dag_ct_non_widening(2u8, 1u8);
    assert(r7 == Err::<u8, StoreCoreError>(StoreCoreError::CtPolicyDowngrade));

    let r8 = check_subtype_variance(100u64, 200u64, 50u64, 60u64);
    assert(r8 == Ok::<(), StoreCoreError>(()));
    let r9 = check_subtype_variance(100u64, 90u64, 50u64, 60u64);
    assert(r9 == Err::<(), StoreCoreError>(StoreCoreError::SubtypeVarianceViolation));
    let r10 = check_subtype_variance(100u64, 200u64, 50u64, 40u64);
    assert(r10 == Err::<(), StoreCoreError>(StoreCoreError::SubtypeVarianceViolation));
}

pub fn witness_store_core_publication_oom_and_hotswap() {
    let r1 = check_triple_kernel_publication_ready(true, true, true, true, false);
    assert(r1 == Ok::<(), StoreCoreError>(()));
    let r2 = check_triple_kernel_publication_ready(true, true, true, false, false);
    assert(r2 == Err::<(), StoreCoreError>(StoreCoreError::TripleKernelIncomplete));
    let r3 = check_triple_kernel_publication_ready(true, true, true, true, true);
    assert(r3 == Err::<(), StoreCoreError>(StoreCoreError::TripleKernelIncomplete));

    let r4 = check_manifest_allocation_cap(4096u64, 67_108_864u64);
    assert(r4 == Ok::<(), StoreCoreError>(()));
    let r5 = check_manifest_allocation_cap(107_374_182_400u64, 67_108_864u64);
    assert(r5 == Err::<(), StoreCoreError>(StoreCoreError::ManifestOomDosRejected));

    let r6 = check_blob_size_and_freeze(1024u64, 4096u64, true, false);
    assert(r6 == Ok::<(), StoreCoreError>(()));
    let r7 = check_blob_size_and_freeze(1024u64, 4096u64, true, true);
    assert(r7 == Err::<(), StoreCoreError>(StoreCoreError::ContractFreezeConflict));
    let r8 = check_blob_size_and_freeze(8192u64, 4096u64, true, false);
    assert(r8 == Err::<(), StoreCoreError>(StoreCoreError::BlobOversizeOrTampered));
    let r9 = check_blob_size_and_freeze(1024u64, 4096u64, false, false);
    assert(r9 == Err::<(), StoreCoreError>(StoreCoreError::BlobOversizeOrTampered));

    let r10 = check_slot_hotswap_generation(1u64, 2u64, true);
    assert(r10 == Ok::<(), StoreCoreError>(()));
    let r11 = check_slot_hotswap_generation(1u64, 1u64, true);
    assert(r11 == Err::<(), StoreCoreError>(StoreCoreError::InvalidHotswapGeneration));
    let r12 = check_slot_hotswap_generation(1u64, 3u64, true);
    assert(r12 == Err::<(), StoreCoreError>(StoreCoreError::InvalidHotswapGeneration));
    let r13 = check_slot_hotswap_generation(1u64, 2u64, false);
    assert(r13 == Err::<(), StoreCoreError>(StoreCoreError::InvalidHotswapGeneration));
}

} // verus!
