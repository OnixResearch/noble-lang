//! Verus-verified `#![no_std]` Noble SSA Linearity, Block-Param Typing,
//! 4-Layer Identity, Call-IR Builtin Origin, StoreWorld Def-Init, and OS-Role Core (`noble-ssa`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for Noble SSA IR, linearity, call-IR, Merkle, and OS-role gates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SsaCoreError {
    AffineUseExceeded,
    BlockParamMismatch,
    IdentityLayerMissing,
    InvalidIrOpArity,
    ForgedBuiltinOrEscape,
    MerkleFramingViolation,
    ModuleDuplicateOrCycle,
    StoreWorldDefInitOrDepth,
    OsRoleCapabilityDenied,
    SurfaceOrBridgeInvalid,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_affine_ok(uses: u32) -> bool {
    uses <= 1u32
}

pub open spec fn spec_block_params_ok(expected: u32, actual: u32, types_match: bool) -> bool {
    expected == actual && types_match
}

pub open spec fn spec_call_builtin_ok(
    is_declared_builtin: bool,
    hash_match: bool,
    writes_escape: bool,
) -> bool {
    is_declared_builtin && hash_match && !writes_escape
}

pub open spec fn spec_store_world_ok(depth: u32, max_depth: u32, all_reads_def_init: bool) -> bool {
    depth <= max_depth && all_reads_def_init
}

pub open spec fn spec_os_role_rights_ok(required_mask: u64, granted_mask: u64, no_raw_ptr: bool) -> bool {
    no_raw_ptr && ((granted_mask & required_mask) == required_mask)
}

} // verus!

/// Enforce affine single-use linearity (`uses <= 1`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_affine_ok(uses),
            res == Ok::<(), SsaCoreError>(()) <==> (uses <= 1u32),
            res == Err::<(), SsaCoreError>(SsaCoreError::AffineUseExceeded) <==> (uses > 1u32),
    )
)]
pub fn check_affine_use_count(uses: u32) -> Result<(), SsaCoreError> {
    if uses <= 1 {
        Ok(())
    } else {
        Err(SsaCoreError::AffineUseExceeded)
    }
}

/// Enforce block-parameter arity and type parity across branch edges.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_block_params_ok(expected, actual, types_match),
            res == Ok::<(), SsaCoreError>(()) <==> (expected == actual && types_match),
            res == Err::<(), SsaCoreError>(SsaCoreError::BlockParamMismatch) <==> !(expected == actual && types_match),
    )
)]
pub fn check_block_param_arity_and_types(
    expected: u32,
    actual: u32,
    types_match: bool,
) -> Result<(), SsaCoreError> {
    if expected == actual && types_match {
        Ok(())
    } else {
        Err(SsaCoreError::BlockParamMismatch)
    }
}

/// Enforce 4-layer identity completeness (`spec_id`, `contract_id`, `abi_id`, digest integrity).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (has_spec && has_contract && has_abi && digest_ok),
            res == Ok::<(), SsaCoreError>(()) <==> (has_spec && has_contract && has_abi && digest_ok),
            res == Err::<(), SsaCoreError>(SsaCoreError::IdentityLayerMissing) <==> !(has_spec && has_contract && has_abi && digest_ok),
    )
)]
pub fn check_ssa_identity_layer_binding(
    has_spec: bool,
    has_contract: bool,
    has_abi: bool,
    digest_ok: bool,
) -> Result<(), SsaCoreError> {
    if has_spec && has_contract && has_abi && digest_ok {
        Ok(())
    } else {
        Err(SsaCoreError::IdentityLayerMissing)
    }
}

/// Enforce bounded first-order SSA IR operation arity and return presence.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (arity <= max_arity && has_ret),
            res == Ok::<(), SsaCoreError>(()) <==> (arity <= max_arity && has_ret),
            res == Err::<(), SsaCoreError>(SsaCoreError::InvalidIrOpArity) <==> !(arity <= max_arity && has_ret),
    )
)]
pub fn check_ssa_ir_op_valid(arity: u16, max_arity: u16, has_ret: bool) -> Result<(), SsaCoreError> {
    if arity <= max_arity && has_ret {
        Ok(())
    } else {
        Err(SsaCoreError::InvalidIrOpArity)
    }
}

/// Enforce call-IR builtin origin authenticity (`SwImportId` hash match) and zero writable escape.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_call_builtin_ok(is_declared_builtin, hash_match, writes_escape),
            res == Ok::<(), SsaCoreError>(()) <==> spec_call_builtin_ok(is_declared_builtin, hash_match, writes_escape),
            res == Err::<(), SsaCoreError>(SsaCoreError::ForgedBuiltinOrEscape) <==> !spec_call_builtin_ok(is_declared_builtin, hash_match, writes_escape),
    )
)]
pub fn check_call_ir_builtin_origin(
    is_declared_builtin: bool,
    hash_match: bool,
    writes_escape: bool,
) -> Result<(), SsaCoreError> {
    if is_declared_builtin && hash_match && !writes_escape {
        Ok(())
    } else {
        Err(SsaCoreError::ForgedBuiltinOrEscape)
    }
}

/// Enforce bounded alpha-normalized Merkle v2 DAG framing.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (node_count <= max_nodes && digest_ok),
            res == Ok::<(), SsaCoreError>(()) <==> (node_count <= max_nodes && digest_ok),
            res == Err::<(), SsaCoreError>(SsaCoreError::MerkleFramingViolation) <==> !(node_count <= max_nodes && digest_ok),
    )
)]
pub fn check_merkle_v2_domain_framing(
    node_count: u32,
    max_nodes: u32,
    digest_ok: bool,
) -> Result<(), SsaCoreError> {
    if node_count <= max_nodes && digest_ok {
        Ok(())
    } else {
        Err(SsaCoreError::MerkleFramingViolation)
    }
}

/// Enforce unique module exports and acyclic call-graph topology.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (export_count > 0u32 && !has_duplicate && !has_cycle),
            res == Ok::<(), SsaCoreError>(()) <==> (export_count > 0u32 && !has_duplicate && !has_cycle),
            res == Err::<(), SsaCoreError>(SsaCoreError::ModuleDuplicateOrCycle) <==> !(export_count > 0u32 && !has_duplicate && !has_cycle),
    )
)]
pub fn check_nssa_module_exports_unique(
    export_count: u32,
    has_duplicate: bool,
    has_cycle: bool,
) -> Result<(), SsaCoreError> {
    if export_count > 0 && !has_duplicate && !has_cycle {
        Ok(())
    } else {
        Err(SsaCoreError::ModuleDuplicateOrCycle)
    }
}

/// Enforce StoreWorld nesting-depth ceiling and definite-assignment before every slot read.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_store_world_ok(depth, max_depth, all_reads_def_init),
            res == Ok::<(), SsaCoreError>(()) <==> spec_store_world_ok(depth, max_depth, all_reads_def_init),
            res == Err::<(), SsaCoreError>(SsaCoreError::StoreWorldDefInitOrDepth) <==> !spec_store_world_ok(depth, max_depth, all_reads_def_init),
    )
)]
pub fn check_store_world_def_init_and_nesting(
    depth: u32,
    max_depth: u32,
    all_reads_def_init: bool,
) -> Result<(), SsaCoreError> {
    if depth <= max_depth && all_reads_def_init {
        Ok(())
    } else {
        Err(SsaCoreError::StoreWorldDefInitOrDepth)
    }
}

/// Enforce OS-role capability mask subsumption and POD-only (zero raw pointer) arena discipline.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_os_role_rights_ok(required_mask, granted_mask, no_raw_ptr),
            res == Ok::<(), SsaCoreError>(()) <==> spec_os_role_rights_ok(required_mask, granted_mask, no_raw_ptr),
            res == Err::<(), SsaCoreError>(SsaCoreError::OsRoleCapabilityDenied) <==> !spec_os_role_rights_ok(required_mask, granted_mask, no_raw_ptr),
    )
)]
pub fn check_os_role_capability_rights(
    required_mask: u64,
    granted_mask: u64,
    no_raw_ptr: bool,
) -> Result<(), SsaCoreError> {
    if no_raw_ptr && (granted_mask & required_mask) == required_mask {
        Ok(())
    } else {
        Err(SsaCoreError::OsRoleCapabilityDenied)
    }
}

/// Enforce canonical `.nssa` surface parsing, PCC SSA header integrity, and Merkle bridge parity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (has_valid_header && canonical_ok && merkle_ok),
            res == Ok::<(), SsaCoreError>(()) <==> (has_valid_header && canonical_ok && merkle_ok),
            res == Err::<(), SsaCoreError>(SsaCoreError::SurfaceOrBridgeInvalid) <==> !(has_valid_header && canonical_ok && merkle_ok),
    )
)]
pub fn check_pcc_ssa_surface_and_bridge(
    has_valid_header: bool,
    canonical_ok: bool,
    merkle_ok: bool,
) -> Result<(), SsaCoreError> {
    if has_valid_header && canonical_ok && merkle_ok {
        Ok(())
    } else {
        Err(SsaCoreError::SurfaceOrBridgeInvalid)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_ssa_core_affine_params_identity_and_ir() {
    let r1 = check_affine_use_count(0u32);
    assert(r1 == Ok::<(), SsaCoreError>(()));
    let r2 = check_affine_use_count(1u32);
    assert(r2 == Ok::<(), SsaCoreError>(()));
    let r3 = check_affine_use_count(2u32);
    assert(r3 == Err::<(), SsaCoreError>(SsaCoreError::AffineUseExceeded));

    let r4 = check_block_param_arity_and_types(3u32, 3u32, true);
    assert(r4 == Ok::<(), SsaCoreError>(()));
    let r5 = check_block_param_arity_and_types(3u32, 2u32, true);
    assert(r5 == Err::<(), SsaCoreError>(SsaCoreError::BlockParamMismatch));
    let r6 = check_block_param_arity_and_types(3u32, 3u32, false);
    assert(r6 == Err::<(), SsaCoreError>(SsaCoreError::BlockParamMismatch));

    let r7 = check_ssa_identity_layer_binding(true, true, true, true);
    assert(r7 == Ok::<(), SsaCoreError>(()));
    let r8 = check_ssa_identity_layer_binding(true, false, true, true);
    assert(r8 == Err::<(), SsaCoreError>(SsaCoreError::IdentityLayerMissing));

    let r9 = check_ssa_ir_op_valid(4u16, 8u16, true);
    assert(r9 == Ok::<(), SsaCoreError>(()));
    let r10 = check_ssa_ir_op_valid(9u16, 8u16, true);
    assert(r10 == Err::<(), SsaCoreError>(SsaCoreError::InvalidIrOpArity));
    let r11 = check_ssa_ir_op_valid(4u16, 8u16, false);
    assert(r11 == Err::<(), SsaCoreError>(SsaCoreError::InvalidIrOpArity));
}

pub fn witness_ssa_core_call_merkle_module_and_os_roles() {
    let r1 = check_call_ir_builtin_origin(true, true, false);
    assert(r1 == Ok::<(), SsaCoreError>(()));
    let r2 = check_call_ir_builtin_origin(false, true, false);
    assert(r2 == Err::<(), SsaCoreError>(SsaCoreError::ForgedBuiltinOrEscape));
    let r3 = check_call_ir_builtin_origin(true, false, false);
    assert(r3 == Err::<(), SsaCoreError>(SsaCoreError::ForgedBuiltinOrEscape));
    let r4 = check_call_ir_builtin_origin(true, true, true);
    assert(r4 == Err::<(), SsaCoreError>(SsaCoreError::ForgedBuiltinOrEscape));

    let r5 = check_merkle_v2_domain_framing(16u32, 1024u32, true);
    assert(r5 == Ok::<(), SsaCoreError>(()));
    let r6 = check_merkle_v2_domain_framing(2048u32, 1024u32, true);
    assert(r6 == Err::<(), SsaCoreError>(SsaCoreError::MerkleFramingViolation));

    let r7 = check_nssa_module_exports_unique(3u32, false, false);
    assert(r7 == Ok::<(), SsaCoreError>(()));
    let r8 = check_nssa_module_exports_unique(3u32, true, false);
    assert(r8 == Err::<(), SsaCoreError>(SsaCoreError::ModuleDuplicateOrCycle));
    let r9 = check_nssa_module_exports_unique(3u32, false, true);
    assert(r9 == Err::<(), SsaCoreError>(SsaCoreError::ModuleDuplicateOrCycle));

    assert((7u64 & 3u64) == 3u64) by (bit_vector);
    assert((5u64 & 3u64) != 3u64) by (bit_vector);
    let r10 = check_os_role_capability_rights(3u64, 7u64, true);
    assert(r10 == Ok::<(), SsaCoreError>(()));
    let r11 = check_os_role_capability_rights(3u64, 5u64, true);
    assert(r11 == Err::<(), SsaCoreError>(SsaCoreError::OsRoleCapabilityDenied));
    let r12 = check_os_role_capability_rights(3u64, 7u64, false);
    assert(r12 == Err::<(), SsaCoreError>(SsaCoreError::OsRoleCapabilityDenied));
}

pub fn witness_ssa_core_store_world_and_surface() {
    let r1 = check_store_world_def_init_and_nesting(4u32, 16u32, true);
    assert(r1 == Ok::<(), SsaCoreError>(()));
    let r2 = check_store_world_def_init_and_nesting(17u32, 16u32, true);
    assert(r2 == Err::<(), SsaCoreError>(SsaCoreError::StoreWorldDefInitOrDepth));
    let r3 = check_store_world_def_init_and_nesting(4u32, 16u32, false);
    assert(r3 == Err::<(), SsaCoreError>(SsaCoreError::StoreWorldDefInitOrDepth));

    let r4 = check_pcc_ssa_surface_and_bridge(true, true, true);
    assert(r4 == Ok::<(), SsaCoreError>(()));
    let r5 = check_pcc_ssa_surface_and_bridge(false, true, true);
    assert(r5 == Err::<(), SsaCoreError>(SsaCoreError::SurfaceOrBridgeInvalid));
    let r6 = check_pcc_ssa_surface_and_bridge(true, true, false);
    assert(r6 == Err::<(), SsaCoreError>(SsaCoreError::SurfaceOrBridgeInvalid));
}

} // verus!
