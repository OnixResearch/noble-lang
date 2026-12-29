//! Verus-verified `#![no_std]` Runtime Tools Core: `noble-execd`, `noble-iroh-store`,
//! `noble-pack`, `noble-verify-abi`, `noble-agent-firewall`, and `noble-human-signer`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for standalone Noble runtime tool crates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolsRuntimeCoreError {
    ExecdSandboxOrRpcDenied,
    IrohBaoOrMeshViolation,
    PackBundleInvalid,
    CabiOrOsExecMemDenied,
    FirewallEgressBlocked,
    HumanSignerLeafReuseOrJournalError,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_execd_ok(
    admitted: bool,
    sandbox_active: bool,
    frame_bytes: u64,
    max_frame_bytes: u64,
) -> bool {
    admitted && sandbox_active && frame_bytes <= max_frame_bytes
}

pub open spec fn spec_iroh_ok(
    bao_root_ok: bool,
    peer_quota_ok: bool,
    chunk_bytes: u64,
    max_chunk_bytes: u64,
) -> bool {
    bao_root_ok && peer_quota_ok && chunk_bytes <= max_chunk_bytes
}

pub open spec fn spec_human_signer_ok(
    next_leaf: u32,
    max_leaves: u32,
    journal_synced: bool,
    leaf_unused: bool,
) -> bool {
    next_leaf < max_leaves && journal_synced && leaf_unused
}

} // verus!

/// Enforce `noble-execd` admission, PKU/SIP sandbox isolation, and bounded RPC frame size.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_execd_ok(admitted, sandbox_active, frame_bytes, max_frame_bytes),
            res == Ok::<(), ToolsRuntimeCoreError>(()) <==> spec_execd_ok(admitted, sandbox_active, frame_bytes, max_frame_bytes),
            res == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::ExecdSandboxOrRpcDenied)
                <==> !spec_execd_ok(admitted, sandbox_active, frame_bytes, max_frame_bytes),
    )
)]
pub fn check_execd_sandbox_and_rpc_gate(
    admitted: bool,
    sandbox_active: bool,
    frame_bytes: u64,
    max_frame_bytes: u64,
) -> Result<(), ToolsRuntimeCoreError> {
    if admitted && sandbox_active && frame_bytes <= max_frame_bytes {
        Ok(())
    } else {
        Err(ToolsRuntimeCoreError::ExecdSandboxOrRpcDenied)
    }
}

/// Enforce `noble-iroh-store` 4 KiB Bao root authentication, gossip peer quota, and chunk cap.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_iroh_ok(bao_root_ok, peer_quota_ok, chunk_bytes, max_chunk_bytes),
            res == Ok::<(), ToolsRuntimeCoreError>(()) <==> spec_iroh_ok(bao_root_ok, peer_quota_ok, chunk_bytes, max_chunk_bytes),
            res == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::IrohBaoOrMeshViolation)
                <==> !spec_iroh_ok(bao_root_ok, peer_quota_ok, chunk_bytes, max_chunk_bytes),
    )
)]
pub fn check_iroh_bao_and_gossip_gate(
    bao_root_ok: bool,
    peer_quota_ok: bool,
    chunk_bytes: u64,
    max_chunk_bytes: u64,
) -> Result<(), ToolsRuntimeCoreError> {
    if bao_root_ok && peer_quota_ok && chunk_bytes <= max_chunk_bytes {
        Ok(())
    } else {
        Err(ToolsRuntimeCoreError::IrohBaoOrMeshViolation)
    }
}

/// Enforce `noble-pack` v3 fleet bundle magic, zero-gap section layout, and symbol proof binding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (has_v3_magic && zero_gaps && symbols_bound),
            res == Ok::<(), ToolsRuntimeCoreError>(()) <==> (has_v3_magic && zero_gaps && symbols_bound),
            res == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::PackBundleInvalid) <==> !(has_v3_magic && zero_gaps && symbols_bound),
    )
)]
pub fn check_pack_bundle_v3_gate(
    has_v3_magic: bool,
    zero_gaps: bool,
    symbols_bound: bool,
) -> Result<(), ToolsRuntimeCoreError> {
    if has_v3_magic && zero_gaps && symbols_bound {
        Ok(())
    } else {
        Err(ToolsRuntimeCoreError::PackBundleInvalid)
    }
}

/// Enforce `noble-verify-abi` non-null C-ABI buffer bounds and W^X OS exec-memory sealing before jump.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (buf_len > 0u64 && buf_len <= max_buf_len && sealed_rx && !writable),
            res == Ok::<(), ToolsRuntimeCoreError>(()) <==> (buf_len > 0u64 && buf_len <= max_buf_len && sealed_rx && !writable),
            res == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::CabiOrOsExecMemDenied)
                <==> !(buf_len > 0u64 && buf_len <= max_buf_len && sealed_rx && !writable),
    )
)]
pub fn check_cabi_and_os_exec_mem_gate(
    buf_len: u64,
    max_buf_len: u64,
    sealed_rx: bool,
    writable: bool,
) -> Result<(), ToolsRuntimeCoreError> {
    if buf_len > 0 && buf_len <= max_buf_len && sealed_rx && !writable {
        Ok(())
    } else {
        Err(ToolsRuntimeCoreError::CabiOrOsExecMemDenied)
    }
}

/// Enforce `noble-agent-firewall` egress allowlist, policy signature, and transport authentication.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (egress_allowed && policy_verified && transport_authed),
            res == Ok::<(), ToolsRuntimeCoreError>(()) <==> (egress_allowed && policy_verified && transport_authed),
            res == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::FirewallEgressBlocked) <==> !(egress_allowed && policy_verified && transport_authed),
    )
)]
pub fn check_firewall_egress_and_policy_gate(
    egress_allowed: bool,
    policy_verified: bool,
    transport_authed: bool,
) -> Result<(), ToolsRuntimeCoreError> {
    if egress_allowed && policy_verified && transport_authed {
        Ok(())
    } else {
        Err(ToolsRuntimeCoreError::FirewallEgressBlocked)
    }
}

/// Enforce `noble-human-signer` strict single-use LMS leaf index (`next_leaf < max_leaves`, synced journal).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_human_signer_ok(next_leaf, max_leaves, journal_synced, leaf_unused),
            res == Ok::<(), ToolsRuntimeCoreError>(()) <==> spec_human_signer_ok(next_leaf, max_leaves, journal_synced, leaf_unused),
            res == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::HumanSignerLeafReuseOrJournalError)
                <==> !spec_human_signer_ok(next_leaf, max_leaves, journal_synced, leaf_unused),
    )
)]
pub fn check_human_signer_ceremony_gate(
    next_leaf: u32,
    max_leaves: u32,
    journal_synced: bool,
    leaf_unused: bool,
) -> Result<(), ToolsRuntimeCoreError> {
    if next_leaf < max_leaves && journal_synced && leaf_unused {
        Ok(())
    } else {
        Err(ToolsRuntimeCoreError::HumanSignerLeafReuseOrJournalError)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_tools_runtime_core_all_invariants() {
    let r1 = check_execd_sandbox_and_rpc_gate(true, true, 4096u64, 65536u64);
    assert(r1 == Ok::<(), ToolsRuntimeCoreError>(()));
    let r2 = check_execd_sandbox_and_rpc_gate(false, true, 4096u64, 65536u64);
    assert(r2 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::ExecdSandboxOrRpcDenied));
    let r3 = check_execd_sandbox_and_rpc_gate(true, true, 131072u64, 65536u64);
    assert(r3 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::ExecdSandboxOrRpcDenied));

    let r4 = check_iroh_bao_and_gossip_gate(true, true, 4096u64, 4096u64);
    assert(r4 == Ok::<(), ToolsRuntimeCoreError>(()));
    let r5 = check_iroh_bao_and_gossip_gate(false, true, 4096u64, 4096u64);
    assert(r5 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::IrohBaoOrMeshViolation));

    let r6 = check_pack_bundle_v3_gate(true, true, true);
    assert(r6 == Ok::<(), ToolsRuntimeCoreError>(()));
    let r7 = check_pack_bundle_v3_gate(true, false, true);
    assert(r7 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::PackBundleInvalid));

    let r8 = check_cabi_and_os_exec_mem_gate(64u64, 4096u64, true, false);
    assert(r8 == Ok::<(), ToolsRuntimeCoreError>(()));
    let r9 = check_cabi_and_os_exec_mem_gate(64u64, 4096u64, true, true);
    assert(r9 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::CabiOrOsExecMemDenied));
    let r10 = check_cabi_and_os_exec_mem_gate(0u64, 4096u64, true, false);
    assert(r10 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::CabiOrOsExecMemDenied));

    let r11 = check_firewall_egress_and_policy_gate(true, true, true);
    assert(r11 == Ok::<(), ToolsRuntimeCoreError>(()));
    let r12 = check_firewall_egress_and_policy_gate(false, true, true);
    assert(r12 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::FirewallEgressBlocked));

    let r13 = check_human_signer_ceremony_gate(0u32, 32u32, true, true);
    assert(r13 == Ok::<(), ToolsRuntimeCoreError>(()));
    let r14 = check_human_signer_ceremony_gate(32u32, 32u32, true, true);
    assert(r14 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::HumanSignerLeafReuseOrJournalError));
    let r15 = check_human_signer_ceremony_gate(0u32, 32u32, true, false);
    assert(r15 == Err::<(), ToolsRuntimeCoreError>(ToolsRuntimeCoreError::HumanSignerLeafReuseOrJournalError));
}

} // verus!
