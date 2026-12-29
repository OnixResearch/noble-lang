//! Verus-verified `#![no_std]` Lowering Frame/ISA-Align, RegAlloc/Superopt Budget,
//! PVH Unikernel W^X, `.npkg`/`.so`/Accel Container, Dispatch, and WASM/VCGen Core (`noble-lower`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for `noble-lower` codegen, regalloc, PVH, and container invariants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LowerCoreError {
    FrameOrIsaAlignViolation,
    RegAllocOrSuperoptViolation,
    PvhWxOrNoteViolation,
    ContainerLayoutInvalid,
    DispatchOrHashCycle,
    WasmOrVcgenBoundExceeded,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_frame_and_align_ok(
    stack_bytes: u64,
    max_stack_bytes: u64,
    code_len: u64,
    align: u64,
) -> bool {
    stack_bytes <= max_stack_bytes
        && (stack_bytes % 16u64) == 0u64
        && align > 0u64
        && (code_len % align) == 0u64
}

pub open spec fn spec_regalloc_superopt_ok(
    spills: u32,
    max_spills: u32,
    after_insns: u32,
    before_insns: u32,
    ct_ok: bool,
) -> bool {
    spills <= max_spills && after_insns <= before_insns && ct_ok
}

pub open spec fn spec_pvh_wx_ok(
    has_pvh_note: bool,
    has_wx_segment: bool,
    image_bytes: u64,
    max_bytes: u64,
) -> bool {
    has_pvh_note && !has_wx_segment && image_bytes > 0u64 && image_bytes <= max_bytes
}

} // verus!

/// Enforce 16-byte stack alignment, stack ceiling, and ISA instruction-width alignment.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_frame_and_align_ok(stack_bytes, max_stack_bytes, code_len, align),
            res == Ok::<(), LowerCoreError>(()) <==> spec_frame_and_align_ok(stack_bytes, max_stack_bytes, code_len, align),
            res == Err::<(), LowerCoreError>(LowerCoreError::FrameOrIsaAlignViolation)
                <==> !spec_frame_and_align_ok(stack_bytes, max_stack_bytes, code_len, align),
    )
)]
pub fn check_codegen_frame_and_isa_align(
    stack_bytes: u64,
    max_stack_bytes: u64,
    code_len: u64,
    align: u64,
) -> Result<(), LowerCoreError> {
    if stack_bytes <= max_stack_bytes && stack_bytes % 16 == 0 && align > 0 && code_len % align == 0 {
        Ok(())
    } else {
        Err(LowerCoreError::FrameOrIsaAlignViolation)
    }
}

/// Enforce regalloc spill budget, superopt non-inflation, and constant-time preservation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_regalloc_superopt_ok(spills, max_spills, after_insns, before_insns, ct_ok),
            res == Ok::<(), LowerCoreError>(()) <==> spec_regalloc_superopt_ok(spills, max_spills, after_insns, before_insns, ct_ok),
            res == Err::<(), LowerCoreError>(LowerCoreError::RegAllocOrSuperoptViolation)
                <==> !spec_regalloc_superopt_ok(spills, max_spills, after_insns, before_insns, ct_ok),
    )
)]
pub fn check_regalloc_and_superopt_budget(
    spills: u32,
    max_spills: u32,
    after_insns: u32,
    before_insns: u32,
    ct_ok: bool,
) -> Result<(), LowerCoreError> {
    if spills <= max_spills && after_insns <= before_insns && ct_ok {
        Ok(())
    } else {
        Err(LowerCoreError::RegAllocOrSuperoptViolation)
    }
}

/// Enforce PVH unikernel ELF W^X cleanliness, presence of `XEN_ELFNOTE_PHYS32_ENTRY`, and size cap.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_pvh_wx_ok(has_pvh_note, has_wx_segment, image_bytes, max_bytes),
            res == Ok::<(), LowerCoreError>(()) <==> spec_pvh_wx_ok(has_pvh_note, has_wx_segment, image_bytes, max_bytes),
            res == Err::<(), LowerCoreError>(LowerCoreError::PvhWxOrNoteViolation) <==> !spec_pvh_wx_ok(has_pvh_note, has_wx_segment, image_bytes, max_bytes),
    )
)]
pub fn check_pvh_unikernel_wx_and_note(
    has_pvh_note: bool,
    has_wx_segment: bool,
    image_bytes: u64,
    max_bytes: u64,
) -> Result<(), LowerCoreError> {
    if has_pvh_note && !has_wx_segment && image_bytes > 0 && image_bytes <= max_bytes {
        Ok(())
    } else {
        Err(LowerCoreError::PvhWxOrNoteViolation)
    }
}

/// Enforce `.npkg` / `.so` / AMX / SPIR-V accelerator container magic, zero gaps, symbol binding, and stack cap.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (has_valid_magic && zero_gaps && symbols_bound && stack_ok),
            res == Ok::<(), LowerCoreError>(()) <==> (has_valid_magic && zero_gaps && symbols_bound && stack_ok),
            res == Err::<(), LowerCoreError>(LowerCoreError::ContainerLayoutInvalid) <==> !(has_valid_magic && zero_gaps && symbols_bound && stack_ok),
    )
)]
pub fn check_npkg_so_and_accel_container(
    has_valid_magic: bool,
    zero_gaps: bool,
    symbols_bound: bool,
    stack_ok: bool,
) -> Result<(), LowerCoreError> {
    if has_valid_magic && zero_gaps && symbols_bound && stack_ok {
        Ok(())
    } else {
        Err(LowerCoreError::ContainerLayoutInvalid)
    }
}

/// Enforce bounded O(1) dispatch table capacity, digest consistency, and acyclic hash propagation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (slot_count <= max_slots && digest_ok && acyclic),
            res == Ok::<(), LowerCoreError>(()) <==> (slot_count <= max_slots && digest_ok && acyclic),
            res == Err::<(), LowerCoreError>(LowerCoreError::DispatchOrHashCycle) <==> !(slot_count <= max_slots && digest_ok && acyclic),
    )
)]
pub fn check_dispatch_and_propagate_hash(
    slot_count: u32,
    max_slots: u32,
    digest_ok: bool,
    acyclic: bool,
) -> Result<(), LowerCoreError> {
    if slot_count <= max_slots && digest_ok && acyclic {
        Ok(())
    } else {
        Err(LowerCoreError::DispatchOrHashCycle)
    }
}

/// Enforce WASM linear-memory page ceiling and bounded VCGen loop iteration cap.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (mem_pages <= max_pages && loop_bound <= max_loop_bound),
            res == Ok::<(), LowerCoreError>(()) <==> (mem_pages <= max_pages && loop_bound <= max_loop_bound),
            res == Err::<(), LowerCoreError>(LowerCoreError::WasmOrVcgenBoundExceeded) <==> !(mem_pages <= max_pages && loop_bound <= max_loop_bound),
    )
)]
pub fn check_wasm_and_vcgen_bounds(
    mem_pages: u32,
    max_pages: u32,
    loop_bound: u64,
    max_loop_bound: u64,
) -> Result<(), LowerCoreError> {
    if mem_pages <= max_pages && loop_bound <= max_loop_bound {
        Ok(())
    } else {
        Err(LowerCoreError::WasmOrVcgenBoundExceeded)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_lower_core_codegen_and_regalloc() {
    let r1 = check_codegen_frame_and_isa_align(64u64, 4096u64, 128u64, 4u64);
    assert(r1 == Ok::<(), LowerCoreError>(()));
    let r2 = check_codegen_frame_and_isa_align(72u64, 4096u64, 128u64, 4u64);
    assert(r2 == Err::<(), LowerCoreError>(LowerCoreError::FrameOrIsaAlignViolation));
    let r3 = check_codegen_frame_and_isa_align(64u64, 4096u64, 130u64, 4u64);
    assert(r3 == Err::<(), LowerCoreError>(LowerCoreError::FrameOrIsaAlignViolation));

    let r4 = check_regalloc_and_superopt_budget(2u32, 8u32, 12u32, 16u32, true);
    assert(r4 == Ok::<(), LowerCoreError>(()));
    let r5 = check_regalloc_and_superopt_budget(9u32, 8u32, 12u32, 16u32, true);
    assert(r5 == Err::<(), LowerCoreError>(LowerCoreError::RegAllocOrSuperoptViolation));
    let r6 = check_regalloc_and_superopt_budget(2u32, 8u32, 18u32, 16u32, true);
    assert(r6 == Err::<(), LowerCoreError>(LowerCoreError::RegAllocOrSuperoptViolation));
    let r7 = check_regalloc_and_superopt_budget(2u32, 8u32, 12u32, 16u32, false);
    assert(r7 == Err::<(), LowerCoreError>(LowerCoreError::RegAllocOrSuperoptViolation));
}

pub fn witness_lower_core_pvh_packaging_and_dispatch() {
    let r1 = check_pvh_unikernel_wx_and_note(true, false, 65536u64, 4_194_304u64);
    assert(r1 == Ok::<(), LowerCoreError>(()));
    let r2 = check_pvh_unikernel_wx_and_note(false, false, 65536u64, 4_194_304u64);
    assert(r2 == Err::<(), LowerCoreError>(LowerCoreError::PvhWxOrNoteViolation));
    let r3 = check_pvh_unikernel_wx_and_note(true, true, 65536u64, 4_194_304u64);
    assert(r3 == Err::<(), LowerCoreError>(LowerCoreError::PvhWxOrNoteViolation));
    let r4 = check_pvh_unikernel_wx_and_note(true, false, 8_388_608u64, 4_194_304u64);
    assert(r4 == Err::<(), LowerCoreError>(LowerCoreError::PvhWxOrNoteViolation));

    let r5 = check_npkg_so_and_accel_container(true, true, true, true);
    assert(r5 == Ok::<(), LowerCoreError>(()));
    let r6 = check_npkg_so_and_accel_container(true, false, true, true);
    assert(r6 == Err::<(), LowerCoreError>(LowerCoreError::ContainerLayoutInvalid));

    let r7 = check_dispatch_and_propagate_hash(32u32, 256u32, true, true);
    assert(r7 == Ok::<(), LowerCoreError>(()));
    let r8 = check_dispatch_and_propagate_hash(32u32, 256u32, true, false);
    assert(r8 == Err::<(), LowerCoreError>(LowerCoreError::DispatchOrHashCycle));

    let r9 = check_wasm_and_vcgen_bounds(16u32, 256u32, 1024u64, 65536u64);
    assert(r9 == Ok::<(), LowerCoreError>(()));
    let r10 = check_wasm_and_vcgen_bounds(512u32, 256u32, 1024u64, 65536u64);
    assert(r10 == Err::<(), LowerCoreError>(LowerCoreError::WasmOrVcgenBoundExceeded));
}

} // verus!
