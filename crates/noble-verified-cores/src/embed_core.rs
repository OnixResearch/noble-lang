//! Verus-verified `#![no_std]` Bare-Metal W^X Hot-Swap, I-Cache Flush Witness,
//! Fat Multi-ISA Host Selection, NPKG v3 Replay Gate, and Shared-Ring I/O Core (`noble-embed`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for `noble-embed` admission, hot-swap, and ring policies.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmbedCoreError {
    UnverifiedAdmission,
    ByteHashMismatch,
    MissingTlbFlush,
    OverlappingPages,
    InvalidGenerationStep,
    RevokedGuardRangeReused,
    IcacheWitnessMismatch,
    WrongHostIsaSlice,
    ReplayRequiredBeforeRx,
    TailPaddingOrContractViolation,
    InvalidRingOrDoorbell,
    MissingPtDynamicSymbols,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_embed_wx_hotswap_ok(
    verified: bool,
    hash_match: bool,
    tlb_flushed: bool,
    pages_disjoint: bool,
    active_gen: u64,
    next_gen: u64,
    guard_reused: bool,
) -> bool {
    verified
        && hash_match
        && tlb_flushed
        && pages_disjoint
        && !guard_reused
        && (active_gen as int) + 1 <= u64::MAX as int
        && next_gen == active_gen + 1
}

pub open spec fn spec_icache_witness_ok(
    sealed: bool,
    seal_digest_match: bool,
    seal_len: u64,
    flush_len: u64,
) -> bool {
    sealed && seal_digest_match && seal_len > 0u64 && seal_len == flush_len
}

pub open spec fn spec_ring_policy_ok(
    capacity: u32,
    doorbell_stride: u32,
    frame_len: u32,
    max_frame_len: u32,
) -> bool {
    capacity >= 2u32
        && (capacity & sub(capacity, 1u32)) == 0u32
        && doorbell_stride > 0u32
        && frame_len <= max_frame_len
}

} // verus!

/// Complete bare-metal W^X hot-swap transition gate.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_embed_wx_hotswap_ok(
                verified, hash_match, tlb_flushed, pages_disjoint, active_gen, next_gen, guard_reused
            ),
            res.is_ok() ==> res == Ok::<(), EmbedCoreError>(()),
            match res {
                Ok(()) => spec_embed_wx_hotswap_ok(
                    verified, hash_match, tlb_flushed, pages_disjoint, active_gen, next_gen, guard_reused
                ),
                Err(EmbedCoreError::UnverifiedAdmission) => !verified,
                Err(EmbedCoreError::ByteHashMismatch) => verified && !hash_match,
                Err(EmbedCoreError::MissingTlbFlush) => verified && hash_match && !tlb_flushed,
                Err(EmbedCoreError::OverlappingPages) => verified && hash_match && tlb_flushed && !pages_disjoint,
                Err(EmbedCoreError::RevokedGuardRangeReused) => verified && hash_match && tlb_flushed && pages_disjoint && guard_reused,
                Err(EmbedCoreError::InvalidGenerationStep) => verified && hash_match && tlb_flushed && pages_disjoint && !guard_reused
                    && ((active_gen as int) + 1 > u64::MAX as int || next_gen != active_gen + 1),
                Err(_) => false,
            },
    )
)]
pub fn check_embed_wx_hotswap_transition(
    verified: bool,
    hash_match: bool,
    tlb_flushed: bool,
    pages_disjoint: bool,
    active_gen: u64,
    next_gen: u64,
    guard_reused: bool,
) -> Result<(), EmbedCoreError> {
    if !verified {
        return Err(EmbedCoreError::UnverifiedAdmission);
    }
    if !hash_match {
        return Err(EmbedCoreError::ByteHashMismatch);
    }
    if !tlb_flushed {
        return Err(EmbedCoreError::MissingTlbFlush);
    }
    if !pages_disjoint {
        return Err(EmbedCoreError::OverlappingPages);
    }
    if guard_reused {
        return Err(EmbedCoreError::RevokedGuardRangeReused);
    }
    let Some(expected) = active_gen.checked_add(1) else {
        return Err(EmbedCoreError::InvalidGenerationStep);
    };
    if next_gen != expected {
        return Err(EmbedCoreError::InvalidGenerationStep);
    }
    Ok(())
}

/// Enforce I-cache/TLB flush witness binding to the exact sealed RX digest and length.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_icache_witness_ok(sealed, seal_digest_match, seal_len, flush_len),
            res == Ok::<(), EmbedCoreError>(()) <==> spec_icache_witness_ok(sealed, seal_digest_match, seal_len, flush_len),
            res == Err::<(), EmbedCoreError>(EmbedCoreError::IcacheWitnessMismatch)
                <==> !spec_icache_witness_ok(sealed, seal_digest_match, seal_len, flush_len),
    )
)]
pub fn check_icache_witness_matches_seal(
    sealed: bool,
    seal_digest_match: bool,
    seal_len: u64,
    flush_len: u64,
) -> Result<(), EmbedCoreError> {
    if sealed && seal_digest_match && seal_len > 0 && seal_len == flush_len {
        Ok(())
    } else {
        Err(EmbedCoreError::IcacheWitnessMismatch)
    }
}

/// Enforce fat multi-ISA `.npkg` host-architecture-only sealing (`slice_isa == host_isa`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (slice_isa == host_isa),
            res == Ok::<(), EmbedCoreError>(()) <==> (slice_isa == host_isa),
            res == Err::<(), EmbedCoreError>(EmbedCoreError::WrongHostIsaSlice) <==> (slice_isa != host_isa),
    )
)]
pub fn check_fat_host_isa_selected(slice_isa: u8, host_isa: u8) -> Result<(), EmbedCoreError> {
    if slice_isa == host_isa {
        Ok(())
    } else {
        Err(EmbedCoreError::WrongHostIsaSlice)
    }
}

/// Enforce `.npkg` v3 code-bound replay + spec verification strictly before RX sealing.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (replay_complete && code_bound && spec_verified),
            res == Ok::<(), EmbedCoreError>(()) <==> (replay_complete && code_bound && spec_verified),
            res == Err::<(), EmbedCoreError>(EmbedCoreError::ReplayRequiredBeforeRx) <==> !(replay_complete && code_bound && spec_verified),
    )
)]
pub fn check_npkg_v3_replay_before_rx(
    replay_complete: bool,
    code_bound: bool,
    spec_verified: bool,
) -> Result<(), EmbedCoreError> {
    if replay_complete && code_bound && spec_verified {
        Ok(())
    } else {
        Err(EmbedCoreError::ReplayRequiredBeforeRx)
    }
}

/// Enforce PVH NSTO zero tail padding, non-widened inclusive stack, and unpoisoned contract.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (tail_nonzero_bytes == 0u64 && !stack_widened && !contract_poisoned),
            res == Ok::<(), EmbedCoreError>(()) <==> (tail_nonzero_bytes == 0u64 && !stack_widened && !contract_poisoned),
            res == Err::<(), EmbedCoreError>(EmbedCoreError::TailPaddingOrContractViolation)
                <==> !(tail_nonzero_bytes == 0u64 && !stack_widened && !contract_poisoned),
    )
)]
pub fn check_pvh_nsto_tail_padding_zero(
    tail_nonzero_bytes: u64,
    stack_widened: bool,
    contract_poisoned: bool,
) -> Result<(), EmbedCoreError> {
    if tail_nonzero_bytes == 0 && !stack_widened && !contract_poisoned {
        Ok(())
    } else {
        Err(EmbedCoreError::TailPaddingOrContractViolation)
    }
}

/// Enforce power-of-two shared-ring capacity (`>= 2`), positive doorbell stride, and frame cap.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ring_policy_ok(capacity, doorbell_stride, frame_len, max_frame_len),
            res == Ok::<(), EmbedCoreError>(()) <==> spec_ring_policy_ok(capacity, doorbell_stride, frame_len, max_frame_len),
            res == Err::<(), EmbedCoreError>(EmbedCoreError::InvalidRingOrDoorbell)
                <==> !spec_ring_policy_ok(capacity, doorbell_stride, frame_len, max_frame_len),
    )
)]
pub fn check_shared_ring_capacity_and_doorbell(
    capacity: u32,
    doorbell_stride: u32,
    frame_len: u32,
    max_frame_len: u32,
) -> Result<(), EmbedCoreError> {
    if capacity < 2 || (capacity & (capacity - 1)) != 0 || doorbell_stride == 0 || frame_len > max_frame_len {
        Err(EmbedCoreError::InvalidRingOrDoorbell)
    } else {
        Ok(())
    }
}

/// Enforce `PT_DYNAMIC`-only symbol resolution (no `.dynsym` section header required).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (has_pt_dynamic && symtab_vaddr != 0u64 && strtab_vaddr != 0u64),
            res == Ok::<(), EmbedCoreError>(()) <==> (has_pt_dynamic && symtab_vaddr != 0u64 && strtab_vaddr != 0u64),
            res == Err::<(), EmbedCoreError>(EmbedCoreError::MissingPtDynamicSymbols) <==> !(has_pt_dynamic && symtab_vaddr != 0u64 && strtab_vaddr != 0u64),
    )
)]
pub fn check_boundary_dynsym_resolved(
    has_pt_dynamic: bool,
    symtab_vaddr: u64,
    strtab_vaddr: u64,
) -> Result<(), EmbedCoreError> {
    if has_pt_dynamic && symtab_vaddr != 0 && strtab_vaddr != 0 {
        Ok(())
    } else {
        Err(EmbedCoreError::MissingPtDynamicSymbols)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_embed_wx_hotswap_and_controls() {
    let r1 = check_embed_wx_hotswap_transition(true, true, true, true, 1u64, 2u64, false);
    assert(r1 == Ok::<(), EmbedCoreError>(()));
    let r2 = check_embed_wx_hotswap_transition(false, true, true, true, 1u64, 2u64, false);
    assert(r2 == Err::<(), EmbedCoreError>(EmbedCoreError::UnverifiedAdmission));
    let r3 = check_embed_wx_hotswap_transition(true, false, true, true, 1u64, 2u64, false);
    assert(r3 == Err::<(), EmbedCoreError>(EmbedCoreError::ByteHashMismatch));
    let r4 = check_embed_wx_hotswap_transition(true, true, false, true, 1u64, 2u64, false);
    assert(r4 == Err::<(), EmbedCoreError>(EmbedCoreError::MissingTlbFlush));
    let r5 = check_embed_wx_hotswap_transition(true, true, true, false, 1u64, 2u64, false);
    assert(r5 == Err::<(), EmbedCoreError>(EmbedCoreError::OverlappingPages));
    let r6 = check_embed_wx_hotswap_transition(true, true, true, true, 1u64, 2u64, true);
    assert(r6 == Err::<(), EmbedCoreError>(EmbedCoreError::RevokedGuardRangeReused));
    let r7 = check_embed_wx_hotswap_transition(true, true, true, true, 2u64, 1u64, false);
    assert(r7 == Err::<(), EmbedCoreError>(EmbedCoreError::InvalidGenerationStep));
    let r8 = check_embed_wx_hotswap_transition(true, true, true, true, 1u64, 3u64, false);
    assert(r8 == Err::<(), EmbedCoreError>(EmbedCoreError::InvalidGenerationStep));
}

pub fn witness_embed_icache_isa_replay_pvh_ring_and_dynsym() {
    let r1 = check_icache_witness_matches_seal(true, true, 4096u64, 4096u64);
    assert(r1 == Ok::<(), EmbedCoreError>(()));
    let r2 = check_icache_witness_matches_seal(false, true, 4096u64, 4096u64);
    assert(r2 == Err::<(), EmbedCoreError>(EmbedCoreError::IcacheWitnessMismatch));
    let r3 = check_icache_witness_matches_seal(true, false, 4096u64, 4096u64);
    assert(r3 == Err::<(), EmbedCoreError>(EmbedCoreError::IcacheWitnessMismatch));
    let r4 = check_icache_witness_matches_seal(true, true, 4096u64, 2048u64);
    assert(r4 == Err::<(), EmbedCoreError>(EmbedCoreError::IcacheWitnessMismatch));

    let r5 = check_fat_host_isa_selected(1u8, 1u8);
    assert(r5 == Ok::<(), EmbedCoreError>(()));
    let r6 = check_fat_host_isa_selected(2u8, 1u8);
    assert(r6 == Err::<(), EmbedCoreError>(EmbedCoreError::WrongHostIsaSlice));

    let r7 = check_npkg_v3_replay_before_rx(true, true, true);
    assert(r7 == Ok::<(), EmbedCoreError>(()));
    let r8 = check_npkg_v3_replay_before_rx(false, true, true);
    assert(r8 == Err::<(), EmbedCoreError>(EmbedCoreError::ReplayRequiredBeforeRx));
    let r9 = check_npkg_v3_replay_before_rx(true, false, true);
    assert(r9 == Err::<(), EmbedCoreError>(EmbedCoreError::ReplayRequiredBeforeRx));

    let r10 = check_pvh_nsto_tail_padding_zero(0u64, false, false);
    assert(r10 == Ok::<(), EmbedCoreError>(()));
    let r11 = check_pvh_nsto_tail_padding_zero(1u64, false, false);
    assert(r11 == Err::<(), EmbedCoreError>(EmbedCoreError::TailPaddingOrContractViolation));
    let r12 = check_pvh_nsto_tail_padding_zero(0u64, true, false);
    assert(r12 == Err::<(), EmbedCoreError>(EmbedCoreError::TailPaddingOrContractViolation));

    assert((16u32 & sub(16u32, 1u32)) == 0u32) by (bit_vector);
    assert((15u32 & sub(15u32, 1u32)) != 0u32) by (bit_vector);
    let r13 = check_shared_ring_capacity_and_doorbell(16u32, 64u32, 256u32, 4096u32);
    assert(r13 == Ok::<(), EmbedCoreError>(()));
    let r14 = check_shared_ring_capacity_and_doorbell(15u32, 64u32, 256u32, 4096u32);
    assert(r14 == Err::<(), EmbedCoreError>(EmbedCoreError::InvalidRingOrDoorbell));
    let r15 = check_shared_ring_capacity_and_doorbell(16u32, 0u32, 256u32, 4096u32);
    assert(r15 == Err::<(), EmbedCoreError>(EmbedCoreError::InvalidRingOrDoorbell));
    let r16 = check_shared_ring_capacity_and_doorbell(16u32, 64u32, 8192u32, 4096u32);
    assert(r16 == Err::<(), EmbedCoreError>(EmbedCoreError::InvalidRingOrDoorbell));

    let r17 = check_boundary_dynsym_resolved(true, 0x1000u64, 0x2000u64);
    assert(r17 == Ok::<(), EmbedCoreError>(()));
    let r18 = check_boundary_dynsym_resolved(false, 0x1000u64, 0x2000u64);
    assert(r18 == Err::<(), EmbedCoreError>(EmbedCoreError::MissingPtDynamicSymbols));
    let r19 = check_boundary_dynsym_resolved(true, 0u64, 0x2000u64);
    assert(r19 == Err::<(), EmbedCoreError>(EmbedCoreError::MissingPtDynamicSymbols));
}

} // verus!
