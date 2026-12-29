//! Verus-verified `#![no_std]` Store, Store-Native `.npkg` v3 CAS DAG Linker, Subtype Variance,
//! Single-Container Wire Uniqueness, Triple-Kernel Publication, and Slot Hot-Swap Core (`noble-store-core`).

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
    StoreBypassOrUnlinked,
    ArtifactRevoked,
    LeafContractIdentityMismatch,
    LeafDepEvicted,
    BaoChunkBoundsInvalid,
    SecondaryContainerForbidden,
    RepackedCodeBytesMismatch,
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

pub open spec fn spec_store_first_admitted(
    store_present: bool,
    artifact_digest_match: bool,
    dag_linked: bool,
    revoked: bool,
) -> bool {
    store_present && artifact_digest_match && dag_linked && !revoked
}

pub open spec fn spec_zero_reproof_leaf_hotswap_ok(
    same_spec_id: bool,
    same_abi_id: bool,
    old_leaf_stack: u64,
    new_leaf_stack: u64,
    old_leaf_ct: u8,
    new_leaf_ct: u8,
    active_gen: u64,
    next_gen: u64,
    dep_evicted: bool,
) -> bool {
    same_spec_id
        && same_abi_id
        && !dep_evicted
        && new_leaf_stack <= old_leaf_stack
        && new_leaf_ct >= old_leaf_ct
        && (active_gen as int) + 1 <= u64::MAX as int
        && next_gen == active_gen + 1
}

pub open spec fn spec_bao_chunk_bounds_ok(
    chunk_index: u64,
    total_chunks: u64,
    chunk_len: u64,
    total_len: u64,
    chunk_group_bytes: u64,
) -> bool {
    chunk_group_bytes > 0
        && total_chunks > 0
        && chunk_index < total_chunks
        && chunk_len <= chunk_group_bytes
        && (if total_len == 0 {
            total_chunks == 1 && chunk_index == 0 && chunk_len == 0
        } else if chunk_index + 1 < total_chunks {
            chunk_len == chunk_group_bytes
        } else {
            chunk_len > 0 && chunk_len <= chunk_group_bytes
        })
}

/// Single-container, zero-repack Store-Native CAS DAG node admission predicate:
/// a DAG node is admissible iff its wire container is `.npkg` v3 (`!secondary`), its
/// `NoStdLeanKernel` proof was replayed & admitted, its executed bytes equal the admitted
/// `.npkg` `exec_text` bytes verbatim (zero repacking), it passed Bao CA store verification,
/// the DAG is acyclic, and it is unrevoked.
pub open spec fn spec_single_container_cas_node_admitted(
    container_is_npkg_v3: bool,
    npkg_v3_proof_admitted: bool,
    exec_bytes_match_npkg: bool,
    store_bao_verified: bool,
    dag_acyclic: bool,
    revoked: bool,
) -> bool {
    container_is_npkg_v3
        && npkg_v3_proof_admitted
        && exec_bytes_match_npkg
        && store_bao_verified
        && dag_acyclic
        && !revoked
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
            res == Err::<(), StoreCoreError>(StoreCoreError::SubtypeVarianceViolation)
                <==> !(spec_subtype_variance_ok(parent_in_max, child_in_max, parent_out_min, child_out_min)),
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
            res == Err::<(), StoreCoreError>(StoreCoreError::TripleKernelIncomplete)
                <==> !spec_triple_kernel_ready(lean_ok, nanoda_ok, con_ron_ok, paranoid_ok, has_sorry),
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
            res == Err::<(), StoreCoreError>(StoreCoreError::InvalidHotswapGeneration)
                <==> !(verified && (active_gen as int) + 1 <= u64::MAX as int && next_gen == active_gen + 1),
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

/// Formally proved Store-First execution gate: rejects store bypass, tampered digests,
/// unlinked execution, or revoked artifacts fail-closed.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_store_first_admitted(store_present, artifact_digest_match, dag_linked, revoked),
            res == Ok::<(), StoreCoreError>(()) <==> spec_store_first_admitted(store_present, artifact_digest_match, dag_linked, revoked),
            match res {
                Ok(()) => store_present && artifact_digest_match && dag_linked && !revoked,
                Err(StoreCoreError::ArtifactRevoked) => revoked,
                Err(StoreCoreError::TamperedDigest) => !revoked && !artifact_digest_match,
                Err(StoreCoreError::StoreBypassOrUnlinked) => !revoked && artifact_digest_match && (!store_present || !dag_linked),
                Err(_) => false,
            },
    )
)]
pub fn check_store_first_execution_admitted(
    store_present: bool,
    artifact_digest_match: bool,
    dag_linked: bool,
    revoked: bool,
) -> Result<(), StoreCoreError> {
    if revoked {
        return Err(StoreCoreError::ArtifactRevoked);
    }
    if !artifact_digest_match {
        return Err(StoreCoreError::TamperedDigest);
    }
    if !store_present || !dag_linked {
        return Err(StoreCoreError::StoreBypassOrUnlinked);
    }
    Ok(())
}

/// Formally proved Zero-Reproof Leaf Hot-Swap gate: guarantees `spec_id` & `abi_id` invariance,
/// non-eviction of live dependencies, non-widening stack, non-weakening CT policy, and strict `+1` generation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_zero_reproof_leaf_hotswap_ok(
                same_spec_id,
                same_abi_id,
                old_leaf_stack,
                new_leaf_stack,
                old_leaf_ct,
                new_leaf_ct,
                active_gen,
                next_gen,
                dep_evicted,
            ),
            res == Ok::<(), StoreCoreError>(()) <==> spec_zero_reproof_leaf_hotswap_ok(
                same_spec_id,
                same_abi_id,
                old_leaf_stack,
                new_leaf_stack,
                old_leaf_ct,
                new_leaf_ct,
                active_gen,
                next_gen,
                dep_evicted,
            ),
            match res {
                Ok(()) => spec_zero_reproof_leaf_hotswap_ok(
                    same_spec_id,
                    same_abi_id,
                    old_leaf_stack,
                    new_leaf_stack,
                    old_leaf_ct,
                    new_leaf_ct,
                    active_gen,
                    next_gen,
                    dep_evicted,
                ),
                Err(StoreCoreError::LeafContractIdentityMismatch) => !same_spec_id || !same_abi_id,
                Err(StoreCoreError::LeafDepEvicted) => same_spec_id && same_abi_id && dep_evicted,
                Err(StoreCoreError::StackBoundWidened) => same_spec_id && same_abi_id && !dep_evicted && new_leaf_stack > old_leaf_stack,
                Err(StoreCoreError::CtPolicyDowngrade) => same_spec_id && same_abi_id && !dep_evicted
                    && new_leaf_stack <= old_leaf_stack && new_leaf_ct < old_leaf_ct,
                Err(StoreCoreError::InvalidHotswapGeneration) => same_spec_id && same_abi_id && !dep_evicted
                    && new_leaf_stack <= old_leaf_stack && new_leaf_ct >= old_leaf_ct
                    && !((active_gen as int) + 1 <= u64::MAX as int && next_gen == active_gen + 1),
                Err(_) => false,
            },
    )
)]
pub fn check_zero_reproof_leaf_hotswap(
    same_spec_id: bool,
    same_abi_id: bool,
    old_leaf_stack: u64,
    new_leaf_stack: u64,
    old_leaf_ct: u8,
    new_leaf_ct: u8,
    active_gen: u64,
    next_gen: u64,
    dep_evicted: bool,
) -> Result<(), StoreCoreError> {
    if !same_spec_id || !same_abi_id {
        return Err(StoreCoreError::LeafContractIdentityMismatch);
    }
    if dep_evicted {
        return Err(StoreCoreError::LeafDepEvicted);
    }
    if new_leaf_stack > old_leaf_stack {
        return Err(StoreCoreError::StackBoundWidened);
    }
    if new_leaf_ct < old_leaf_ct {
        return Err(StoreCoreError::CtPolicyDowngrade);
    }
    let Some(expected) = active_gen.checked_add(1) else {
        return Err(StoreCoreError::InvalidHotswapGeneration);
    };
    if next_gen != expected {
        return Err(StoreCoreError::InvalidHotswapGeneration);
    }
    Ok(())
}

/// Formally proved canonical 4 KiB Bao chunk-group bounds check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_bao_chunk_bounds_ok(chunk_index, total_chunks, chunk_len, total_len, chunk_group_bytes),
            res == Ok::<(), StoreCoreError>(()) <==> spec_bao_chunk_bounds_ok(chunk_index, total_chunks, chunk_len, total_len, chunk_group_bytes),
            res == Err::<(), StoreCoreError>(StoreCoreError::BaoChunkBoundsInvalid)
                <==> !spec_bao_chunk_bounds_ok(chunk_index, total_chunks, chunk_len, total_len, chunk_group_bytes),
    )
)]
pub fn check_bao_chunk_bounds(
    chunk_index: u64,
    total_chunks: u64,
    chunk_len: u64,
    total_len: u64,
    chunk_group_bytes: u64,
) -> Result<(), StoreCoreError> {
    if chunk_group_bytes == 0 || total_chunks == 0 || chunk_index >= total_chunks || chunk_len > chunk_group_bytes {
        return Err(StoreCoreError::BaoChunkBoundsInvalid);
    }
    if total_len == 0 {
        if total_chunks == 1 && chunk_index == 0 && chunk_len == 0 {
            Ok(())
        } else {
            Err(StoreCoreError::BaoChunkBoundsInvalid)
        }
    } else if chunk_index < total_chunks - 1 {
        if chunk_len == chunk_group_bytes {
            Ok(())
        } else {
            Err(StoreCoreError::BaoChunkBoundsInvalid)
        }
    } else if chunk_len > 0 {
        Ok(())
    } else {
        Err(StoreCoreError::BaoChunkBoundsInvalid)
    }
}

/// Verus-verified single-container Store-Native CAS DAG node admission gate:
/// mathematically rejects any secondary executable container (`.nsto`, `.unpkg`, legacy v1/v2),
/// any unproved/pin-only node, any repacked code bytes drifting from `.npkg` v3 `exec_text`,
/// any Bao-unverified store node, any cyclic DAG, and any revoked artifact.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_single_container_cas_node_admitted(
                container_is_npkg_v3,
                npkg_v3_proof_admitted,
                exec_bytes_match_npkg,
                store_bao_verified,
                dag_acyclic,
                revoked,
            ),
            res == Ok::<(), StoreCoreError>(()) <==> spec_single_container_cas_node_admitted(
                container_is_npkg_v3,
                npkg_v3_proof_admitted,
                exec_bytes_match_npkg,
                store_bao_verified,
                dag_acyclic,
                revoked,
            ),
            match res {
                Ok(()) => spec_single_container_cas_node_admitted(
                    container_is_npkg_v3,
                    npkg_v3_proof_admitted,
                    exec_bytes_match_npkg,
                    store_bao_verified,
                    dag_acyclic,
                    revoked,
                ),
                Err(StoreCoreError::SecondaryContainerForbidden) => !container_is_npkg_v3,
                Err(StoreCoreError::StoreBypassOrUnlinked) =>
                    container_is_npkg_v3 && (!npkg_v3_proof_admitted || !store_bao_verified),
                Err(StoreCoreError::RepackedCodeBytesMismatch) =>
                    container_is_npkg_v3
                    && npkg_v3_proof_admitted
                    && store_bao_verified
                    && !exec_bytes_match_npkg,
                Err(StoreCoreError::DagCycleDetected) =>
                    container_is_npkg_v3
                    && npkg_v3_proof_admitted
                    && store_bao_verified
                    && exec_bytes_match_npkg
                    && !dag_acyclic,
                Err(StoreCoreError::ArtifactRevoked) =>
                    container_is_npkg_v3
                    && npkg_v3_proof_admitted
                    && store_bao_verified
                    && exec_bytes_match_npkg
                    && dag_acyclic
                    && revoked,
                Err(_) => false,
            },
    )
)]
pub fn check_single_container_cas_node_admitted(
    container_is_npkg_v3: bool,
    npkg_v3_proof_admitted: bool,
    exec_bytes_match_npkg: bool,
    store_bao_verified: bool,
    dag_acyclic: bool,
    revoked: bool,
) -> Result<(), StoreCoreError> {
    if !container_is_npkg_v3 {
        return Err(StoreCoreError::SecondaryContainerForbidden);
    }
    if !npkg_v3_proof_admitted || !store_bao_verified {
        return Err(StoreCoreError::StoreBypassOrUnlinked);
    }
    if !exec_bytes_match_npkg {
        return Err(StoreCoreError::RepackedCodeBytesMismatch);
    }
    if !dag_acyclic {
        return Err(StoreCoreError::DagCycleDetected);
    }
    if revoked {
        return Err(StoreCoreError::ArtifactRevoked);
    }
    Ok(())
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

pub fn witness_store_first_hotswap_and_bao_bounds() {
    let s1 = check_store_first_execution_admitted(true, true, true, false);
    assert(s1 == Ok::<(), StoreCoreError>(()));
    let s2 = check_store_first_execution_admitted(false, true, true, false);
    assert(s2 == Err::<(), StoreCoreError>(StoreCoreError::StoreBypassOrUnlinked));
    let s3 = check_store_first_execution_admitted(true, true, false, false);
    assert(s3 == Err::<(), StoreCoreError>(StoreCoreError::StoreBypassOrUnlinked));
    let s4 = check_store_first_execution_admitted(true, false, true, false);
    assert(s4 == Err::<(), StoreCoreError>(StoreCoreError::TamperedDigest));
    let s5 = check_store_first_execution_admitted(true, true, true, true);
    assert(s5 == Err::<(), StoreCoreError>(StoreCoreError::ArtifactRevoked));

    let h1 = check_zero_reproof_leaf_hotswap(true, true, 8u64, 8u64, 2u8, 2u8, 1u64, 2u64, false);
    assert(h1 == Ok::<(), StoreCoreError>(()));
    let h2 = check_zero_reproof_leaf_hotswap(false, true, 8u64, 8u64, 2u8, 2u8, 1u64, 2u64, false);
    assert(h2 == Err::<(), StoreCoreError>(StoreCoreError::LeafContractIdentityMismatch));
    let h3 = check_zero_reproof_leaf_hotswap(true, true, 8u64, 8u64, 2u8, 2u8, 1u64, 2u64, true);
    assert(h3 == Err::<(), StoreCoreError>(StoreCoreError::LeafDepEvicted));
    let h4 = check_zero_reproof_leaf_hotswap(true, true, 8u64, 16u64, 2u8, 2u8, 1u64, 2u64, false);
    assert(h4 == Err::<(), StoreCoreError>(StoreCoreError::StackBoundWidened));
    let h5 = check_zero_reproof_leaf_hotswap(true, true, 8u64, 8u64, 2u8, 1u8, 1u64, 2u64, false);
    assert(h5 == Err::<(), StoreCoreError>(StoreCoreError::CtPolicyDowngrade));
    let h6 = check_zero_reproof_leaf_hotswap(true, true, 8u64, 8u64, 2u8, 2u8, 1u64, 1u64, false);
    assert(h6 == Err::<(), StoreCoreError>(StoreCoreError::InvalidHotswapGeneration));

    let b1 = check_bao_chunk_bounds(0u64, 1u64, 0u64, 0u64, 4096u64);
    assert(b1 == Ok::<(), StoreCoreError>(()));
    let b2 = check_bao_chunk_bounds(0u64, 2u64, 4096u64, 5000u64, 4096u64);
    assert(b2 == Ok::<(), StoreCoreError>(()));
    let b3 = check_bao_chunk_bounds(1u64, 2u64, 904u64, 5000u64, 4096u64);
    assert(b3 == Ok::<(), StoreCoreError>(()));
    let b4 = check_bao_chunk_bounds(0u64, 2u64, 100u64, 5000u64, 4096u64);
    assert(b4 == Err::<(), StoreCoreError>(StoreCoreError::BaoChunkBoundsInvalid));
    let b5 = check_bao_chunk_bounds(2u64, 2u64, 100u64, 5000u64, 4096u64);
    assert(b5 == Err::<(), StoreCoreError>(StoreCoreError::BaoChunkBoundsInvalid));

    let c1 = check_single_container_cas_node_admitted(true, true, true, true, true, false);
    assert(c1 == Ok::<(), StoreCoreError>(()));
    let c2 = check_single_container_cas_node_admitted(false, true, true, true, true, false);
    assert(c2 == Err::<(), StoreCoreError>(StoreCoreError::SecondaryContainerForbidden));
    let c3 = check_single_container_cas_node_admitted(true, false, true, true, true, false);
    assert(c3 == Err::<(), StoreCoreError>(StoreCoreError::StoreBypassOrUnlinked));
    let c4 = check_single_container_cas_node_admitted(true, true, false, true, true, false);
    assert(c4 == Err::<(), StoreCoreError>(StoreCoreError::RepackedCodeBytesMismatch));
    let c5 = check_single_container_cas_node_admitted(true, true, true, false, true, false);
    assert(c5 == Err::<(), StoreCoreError>(StoreCoreError::StoreBypassOrUnlinked));
    let c6 = check_single_container_cas_node_admitted(true, true, true, true, false, false);
    assert(c6 == Err::<(), StoreCoreError>(StoreCoreError::DagCycleDetected));
    let c7 = check_single_container_cas_node_admitted(true, true, true, true, true, true);
    assert(c7 == Err::<(), StoreCoreError>(StoreCoreError::ArtifactRevoked));
}

} // verus!
