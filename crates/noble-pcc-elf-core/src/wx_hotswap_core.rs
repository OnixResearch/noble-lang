//! Verus-verified `#![no_std]` Zero-POSIX W^X Code-Page Hot-Swap State Machine Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by BOTH Verus (`--no-cheating`)
//! AND Vermilion -> Lean 4, and compiled by `rustc` for bare-metal targets
//! (`x86_64-unknown-none`, `aarch64-unknown-none`) with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Hardware 4 KiB page granularity (`4096` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WX_PAGE_SIZE_4K: u64 = 4096u64;

/// Maximum number of 4 KiB pages representable without overflowing `u64` bytes:
/// `u64::MAX / 4096 = 4_503_599_627_370_495`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WX_MAX_PAGES: u64 = 4_503_599_627_370_495u64;

/// Closed hardware page-permission state machine explicitly forbidding `W+X` by type.
///
/// Permitted lifecycle:
/// `Unmapped -> RwNx (staging) -> RxClean (verified & sealed, then TLB-flushed) -> Revoked (P=0 guard page)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PagePermState {
    Unmapped,
    RwNx,
    RxClean,
    Revoked,
}

/// POD descriptor of a single bare-metal W^X code-page slot.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WxPageSlot {
    pub base_vaddr: u64,
    pub num_pages: u64,
    pub code_len: u64,
    pub generation: u64,
    pub perm: PagePermState,
    pub admission_verified: bool,
    pub bytes_hash_matched: bool,
    pub tlb_flushed: bool,
}

/// Fail-closed error codes returned by the W^X code-page hot-swap state machine.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WxHotswapError {
    NullBaseVaddr,
    UnalignedBaseVaddr,
    ZeroPages,
    EmptyCode,
    RangeSizeOverflow,
    RangeEndOverflow,
    CodeExceedsPages,
    InvalidPermissionState,
    AdmissionNotVerified,
    BytesHashMismatch,
    TlbNotFlushed,
    GenerationOverflow,
    GenerationNotMonotone,
    SlotsNotDisjoint,
    SlotRevoked,
}

#[cfg(verus_keep_ghost)]
verus! {

/// True iff `perm` grants write access (`RwNx` only).
pub open spec fn spec_perm_writable(perm: PagePermState) -> bool {
    match perm {
        PagePermState::RwNx => true,
        PagePermState::Unmapped => false,
        PagePermState::RxClean => false,
        PagePermState::Revoked => false,
    }
}

/// True iff `perm` grants execute access (`RxClean` only).
pub open spec fn spec_perm_executable(perm: PagePermState) -> bool {
    match perm {
        PagePermState::RxClean => true,
        PagePermState::Unmapped => false,
        PagePermState::RwNx => false,
        PagePermState::Revoked => false,
    }
}

/// Strict hardware W^X invariant: a page permission state is NEVER simultaneously
/// writable and executable.
pub open spec fn spec_wx_safe(perm: PagePermState) -> bool {
    !(spec_perm_writable(perm) && spec_perm_executable(perm))
}

/// Exact mapped byte size of `num_pages` 4 KiB pages in mathematical integers.
pub open spec fn spec_wx_mapped_bytes(num_pages: u64) -> int {
    (num_pages as int) * (WX_PAGE_SIZE_4K as int)
}

/// Exact exclusive end address `base_vaddr + num_pages * 4096` in mathematical integers.
pub open spec fn spec_wx_slot_end(slot: WxPageSlot) -> int {
    (slot.base_vaddr as int) + spec_wx_mapped_bytes(slot.num_pages)
}

/// Half-open physical/virtual byte range membership for a [`WxPageSlot`].
pub open spec fn spec_in_wx_slot_range(addr: int, slot: WxPageSlot) -> bool {
    (slot.base_vaddr as int) <= addr && addr < spec_wx_slot_end(slot)
}

/// Exact 4 KiB-aligned, non-null, non-empty, non-overflowing slot geometry predicate.
pub open spec fn spec_wx_slot_geometry_valid(
    base_vaddr: u64,
    num_pages: u64,
    code_len: u64,
) -> bool {
    base_vaddr > 0u64
        && (base_vaddr as int) % (WX_PAGE_SIZE_4K as int) == 0
        && num_pages > 0u64
        && code_len > 0u64
        && spec_wx_mapped_bytes(num_pages) <= u64::MAX as int
        && (base_vaddr as int) + spec_wx_mapped_bytes(num_pages) <= u64::MAX as int
        && (code_len as int) <= spec_wx_mapped_bytes(num_pages)
}

/// Exact non-aliasing disjointness predicate over two [`WxPageSlot`] page ranges.
pub open spec fn spec_wx_ranges_disjoint(a: WxPageSlot, b: WxPageSlot) -> bool {
    spec_wx_slot_end(a) <= (b.base_vaddr as int)
        || spec_wx_slot_end(b) <= (a.base_vaddr as int)
}

/// Exact precondition predicate for [`wx_seal_rx_after_verify`].
pub open spec fn spec_wx_seal_ok(
    slot: WxPageSlot,
    admission_ok: bool,
    bytes_hash_matched: bool,
) -> bool {
    slot.perm == PagePermState::RwNx
        && spec_wx_slot_geometry_valid(slot.base_vaddr, slot.num_pages, slot.code_len)
        && admission_ok
        && bytes_hash_matched
}

/// Exact execution eligibility predicate for [`wx_can_execute`].
pub open spec fn spec_wx_can_execute(slot: WxPageSlot) -> bool {
    slot.perm == PagePermState::RxClean
        && spec_wx_slot_geometry_valid(slot.base_vaddr, slot.num_pages, slot.code_len)
        && slot.admission_verified
        && slot.bytes_hash_matched
        && slot.tlb_flushed
}

/// Complete atomic hot-swap commit authorization predicate for [`wx_commit_hotswap`].
pub open spec fn spec_wx_hotswap_commit_ok(active: WxPageSlot, staged: WxPageSlot) -> bool {
    spec_wx_slot_geometry_valid(active.base_vaddr, active.num_pages, active.code_len)
        && spec_wx_slot_geometry_valid(staged.base_vaddr, staged.num_pages, staged.code_len)
        && active.perm == PagePermState::RxClean
        && staged.perm == PagePermState::RxClean
        && staged.admission_verified
        && staged.bytes_hash_matched
        && staged.tlb_flushed
        && active.generation < u64::MAX
        && staged.generation == active.generation + 1u64
        && spec_wx_ranges_disjoint(active, staged)
}

/// Proves that EVERY [`PagePermState`] satisfies strict W^X (`!(writable && executable)`).
pub proof fn lemma_wx_never_writable_and_executable(perm: PagePermState)
    ensures
        spec_wx_safe(perm),
        !(spec_perm_writable(perm) && spec_perm_executable(perm)),
{
    match perm {
        PagePermState::Unmapped => {},
        PagePermState::RwNx => {},
        PagePermState::RxClean => {},
        PagePermState::Revoked => {},
    }
}

/// Proves that any [`WxPageSlot`] in `PagePermState::Revoked` (`P=0` guard page)
/// can NEVER execute, is neither writable nor executable, and satisfies `spec_wx_safe`.
pub proof fn lemma_wx_revoked_cannot_execute(slot: WxPageSlot)
    requires
        slot.perm == PagePermState::Revoked,
    ensures
        !spec_wx_can_execute(slot),
        !spec_perm_executable(slot.perm),
        !spec_perm_writable(slot.perm),
        spec_wx_safe(slot.perm),
{
}

/// Transfers pointwise physical range disjointness from `(active, staged)` to
/// `(staged, revoked_old)` when `revoked_old` preserves `active`'s page geometry.
proof fn lemma_wx_disjoint_range_transfer(
    active: WxPageSlot,
    staged: WxPageSlot,
    revoked_old: WxPageSlot,
)
    requires
        spec_wx_ranges_disjoint(active, staged),
        revoked_old.base_vaddr == active.base_vaddr,
        revoked_old.num_pages == active.num_pages,
    ensures
        forall|addr: int|
            !(spec_in_wx_slot_range(addr, staged) && spec_in_wx_slot_range(addr, revoked_old)),
{
}

/// Proves that every authorized hot-swap commit strictly advances generation by `+1`
/// without wraparound and preserves pointwise physical disjointness between `active`
/// and `staged` (zero aliasing during atomic swap).
pub proof fn lemma_wx_hotswap_monotone_generation(active: WxPageSlot, staged: WxPageSlot)
    requires
        spec_wx_hotswap_commit_ok(active, staged),
    ensures
        staged.generation > active.generation,
        staged.generation as int == (active.generation as int) + 1,
        spec_wx_can_execute(staged),
        forall|addr: int|
            !(spec_in_wx_slot_range(addr, active) && spec_in_wx_slot_range(addr, staged)),
{
}

} // verus!

/// Internal verified geometry checker returning the exact exclusive end address
/// `base_vaddr + num_pages * 4096`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wx_slot_geometry_valid(base_vaddr, num_pages, code_len),
            match res {
                Ok(end_vaddr) => {
                    spec_wx_slot_geometry_valid(base_vaddr, num_pages, code_len)
                        && end_vaddr as int
                            == (base_vaddr as int) + spec_wx_mapped_bytes(num_pages)
                },
                Err(WxHotswapError::NullBaseVaddr) => base_vaddr == 0u64,
                Err(WxHotswapError::UnalignedBaseVaddr) => {
                    base_vaddr > 0u64 && (base_vaddr as int) % (WX_PAGE_SIZE_4K as int) != 0
                },
                Err(WxHotswapError::ZeroPages) => num_pages == 0u64,
                Err(WxHotswapError::EmptyCode) => code_len == 0u64,
                Err(WxHotswapError::RangeSizeOverflow) => {
                    spec_wx_mapped_bytes(num_pages) > u64::MAX as int
                },
                Err(WxHotswapError::RangeEndOverflow) => {
                    spec_wx_mapped_bytes(num_pages) <= u64::MAX as int
                        && (base_vaddr as int) + spec_wx_mapped_bytes(num_pages) > u64::MAX as int
                },
                Err(WxHotswapError::CodeExceedsPages) => {
                    (code_len as int) > spec_wx_mapped_bytes(num_pages)
                },
                Err(_) => false,
            },
    )
)]
fn validate_wx_slot_geometry(
    base_vaddr: u64,
    num_pages: u64,
    code_len: u64,
) -> Result<u64, WxHotswapError> {
    if base_vaddr == 0u64 {
        return Err(WxHotswapError::NullBaseVaddr);
    }
    if base_vaddr % WX_PAGE_SIZE_4K != 0u64 {
        return Err(WxHotswapError::UnalignedBaseVaddr);
    }
    if num_pages == 0u64 {
        return Err(WxHotswapError::ZeroPages);
    }
    if code_len == 0u64 {
        return Err(WxHotswapError::EmptyCode);
    }
    if num_pages > WX_MAX_PAGES {
        return Err(WxHotswapError::RangeSizeOverflow);
    }
    let mapped_bytes = num_pages * WX_PAGE_SIZE_4K;
    let end_vaddr = match base_vaddr.checked_add(mapped_bytes) {
        Some(end) => end,
        None => return Err(WxHotswapError::RangeEndOverflow),
    };
    if code_len > mapped_bytes {
        return Err(WxHotswapError::CodeExceedsPages);
    }
    Ok(end_vaddr)
}

/// Begins staging a new code image into `num_pages` 4 KiB-aligned `RwNx` pages.
///
/// Proves in exact mathematical integer arithmetic:
/// - `base_vaddr > 0` and `base_vaddr % 4096 == 0`
/// - `num_pages > 0` and `code_len > 0`
/// - `base_vaddr + num_pages * 4096 <= u64::MAX` and `code_len <= num_pages * 4096`
/// - Returned slot starts strictly in `PagePermState::RwNx` (writable, NON-executable)
///   with `admission_verified == false`, `bytes_hash_matched == false`, `tlb_flushed == false`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wx_slot_geometry_valid(base_vaddr, num_pages, code_len),
            match res {
                Ok(slot) => {
                    spec_wx_slot_geometry_valid(base_vaddr, num_pages, code_len)
                        && slot.base_vaddr == base_vaddr
                        && slot.num_pages == num_pages
                        && slot.code_len == code_len
                        && slot.generation == next_gen
                        && slot.perm == PagePermState::RwNx
                        && spec_wx_safe(slot.perm)
                        && !slot.admission_verified
                        && !slot.bytes_hash_matched
                        && !slot.tlb_flushed
                        && !spec_wx_can_execute(slot)
                },
                Err(_) => !spec_wx_slot_geometry_valid(base_vaddr, num_pages, code_len),
            },
    )
)]
pub fn wx_begin_stage(
    base_vaddr: u64,
    num_pages: u64,
    code_len: u64,
    next_gen: u64,
) -> Result<WxPageSlot, WxHotswapError> {
    match validate_wx_slot_geometry(base_vaddr, num_pages, code_len) {
        Ok(_end_vaddr) => {},
        Err(e) => return Err(e),
    }
    Ok(WxPageSlot {
        base_vaddr,
        num_pages,
        code_len,
        generation: next_gen,
        perm: PagePermState::RwNx,
        admission_verified: false,
        bytes_hash_matched: false,
        tlb_flushed: false,
    })
}

/// Internal verified permission check asserting `perm == PagePermState::RwNx`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (perm == PagePermState::RwNx),
            match res {
                Ok(()) => perm == PagePermState::RwNx,
                Err(WxHotswapError::SlotRevoked) => perm == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    perm == PagePermState::Unmapped || perm == PagePermState::RxClean
                },
                Err(_) => false,
            },
    )
)]
fn check_perm_is_rw_nx(perm: PagePermState) -> Result<(), WxHotswapError> {
    match perm {
        PagePermState::RwNx => Ok(()),
        PagePermState::Revoked => Err(WxHotswapError::SlotRevoked),
        PagePermState::Unmapped => Err(WxHotswapError::InvalidPermissionState),
        PagePermState::RxClean => Err(WxHotswapError::InvalidPermissionState),
    }
}

/// Internal verified permission check asserting `perm == PagePermState::RxClean`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (perm == PagePermState::RxClean),
            match res {
                Ok(()) => perm == PagePermState::RxClean,
                Err(WxHotswapError::SlotRevoked) => perm == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    perm == PagePermState::Unmapped || perm == PagePermState::RwNx
                },
                Err(_) => false,
            },
    )
)]
fn check_perm_is_rx_clean(perm: PagePermState) -> Result<(), WxHotswapError> {
    match perm {
        PagePermState::RxClean => Ok(()),
        PagePermState::Revoked => Err(WxHotswapError::SlotRevoked),
        PagePermState::Unmapped => Err(WxHotswapError::InvalidPermissionState),
        PagePermState::RwNx => Err(WxHotswapError::InvalidPermissionState),
    }
}

/// Seals a staged `RwNx` page slot to read+execute (`RxClean`) strictly AFTER
/// both formal admission verification AND exact byte-digest verification succeed.
///
/// Proves `Ok(sealed)` IFF `slot.perm == PagePermState::RwNx && admission_ok && bytes_hash_matched`,
/// returning `RxClean` with `admission_verified == true`, `bytes_hash_matched == true`,
/// and `tlb_flushed == false` (requiring an explicit post-seal TLB/icache flush before execution).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wx_seal_ok(slot, admission_ok, bytes_hash_matched),
            match res {
                Ok(sealed) => {
                    spec_wx_seal_ok(slot, admission_ok, bytes_hash_matched)
                        && sealed.base_vaddr == slot.base_vaddr
                        && sealed.num_pages == slot.num_pages
                        && sealed.code_len == slot.code_len
                        && sealed.generation == slot.generation
                        && sealed.perm == PagePermState::RxClean
                        && spec_wx_safe(sealed.perm)
                        && sealed.admission_verified
                        && sealed.bytes_hash_matched
                        && !sealed.tlb_flushed
                },
                Err(WxHotswapError::SlotRevoked) => slot.perm == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    slot.perm == PagePermState::Unmapped || slot.perm == PagePermState::RxClean
                },
                Err(WxHotswapError::NullBaseVaddr)
                | Err(WxHotswapError::UnalignedBaseVaddr)
                | Err(WxHotswapError::ZeroPages)
                | Err(WxHotswapError::EmptyCode)
                | Err(WxHotswapError::RangeSizeOverflow)
                | Err(WxHotswapError::RangeEndOverflow)
                | Err(WxHotswapError::CodeExceedsPages) => {
                    slot.perm == PagePermState::RwNx
                        && !spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                },
                Err(WxHotswapError::AdmissionNotVerified) => {
                    slot.perm == PagePermState::RwNx
                        && spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                        && !admission_ok
                },
                Err(WxHotswapError::BytesHashMismatch) => {
                    slot.perm == PagePermState::RwNx
                        && spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                        && admission_ok
                        && !bytes_hash_matched
                },
                Err(_) => false,
            },
    )
)]
pub fn wx_seal_rx_after_verify(
    slot: WxPageSlot,
    admission_ok: bool,
    bytes_hash_matched: bool,
) -> Result<WxPageSlot, WxHotswapError> {
    let WxPageSlot {
        base_vaddr: _,
        num_pages: _,
        code_len: _,
        generation: _,
        perm: _,
        admission_verified: _,
        bytes_hash_matched: _,
        tlb_flushed: _,
    } = slot;
    match check_perm_is_rw_nx(slot.perm) {
        Ok(()) => {},
        Err(e) => return Err(e),
    }
    match validate_wx_slot_geometry(slot.base_vaddr, slot.num_pages, slot.code_len) {
        Ok(_end_vaddr) => {},
        Err(e) => return Err(e),
    }
    if !admission_ok {
        return Err(WxHotswapError::AdmissionNotVerified);
    }
    if !bytes_hash_matched {
        return Err(WxHotswapError::BytesHashMismatch);
    }
    Ok(WxPageSlot {
        base_vaddr: slot.base_vaddr,
        num_pages: slot.num_pages,
        code_len: slot.code_len,
        generation: slot.generation,
        perm: PagePermState::RxClean,
        admission_verified: true,
        bytes_hash_matched: true,
        tlb_flushed: false,
    })
}

/// Records hardware TLB / instruction-cache synchronization (`invlpg`/CR3/`ISB`/`FENCE.I`)
/// after sealing a slot to `RxClean`.
///
/// Proves `Ok(flushed)` IFF `slot.perm == PagePermState::RxClean` and slot geometry is valid,
/// setting `tlb_flushed = true` while preserving all geometry, generation, and verification fields.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                slot.perm == PagePermState::RxClean
                    && spec_wx_slot_geometry_valid(slot.base_vaddr, slot.num_pages, slot.code_len)
            ),
            match res {
                Ok(flushed) => {
                    slot.perm == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                        && flushed.base_vaddr == slot.base_vaddr
                        && flushed.num_pages == slot.num_pages
                        && flushed.code_len == slot.code_len
                        && flushed.generation == slot.generation
                        && flushed.perm == PagePermState::RxClean
                        && spec_wx_safe(flushed.perm)
                        && flushed.admission_verified == slot.admission_verified
                        && flushed.bytes_hash_matched == slot.bytes_hash_matched
                        && flushed.tlb_flushed
                },
                Err(WxHotswapError::SlotRevoked) => slot.perm == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    slot.perm == PagePermState::Unmapped || slot.perm == PagePermState::RwNx
                },
                Err(WxHotswapError::NullBaseVaddr)
                | Err(WxHotswapError::UnalignedBaseVaddr)
                | Err(WxHotswapError::ZeroPages)
                | Err(WxHotswapError::EmptyCode)
                | Err(WxHotswapError::RangeSizeOverflow)
                | Err(WxHotswapError::RangeEndOverflow)
                | Err(WxHotswapError::CodeExceedsPages) => {
                    slot.perm == PagePermState::RxClean
                        && !spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                },
                Err(_) => false,
            },
    )
)]
pub fn wx_mark_tlb_flushed(slot: WxPageSlot) -> Result<WxPageSlot, WxHotswapError> {
    let WxPageSlot {
        base_vaddr: _,
        num_pages: _,
        code_len: _,
        generation: _,
        perm: _,
        admission_verified: _,
        bytes_hash_matched: _,
        tlb_flushed: _,
    } = slot;
    match check_perm_is_rx_clean(slot.perm) {
        Ok(()) => {},
        Err(e) => return Err(e),
    }
    match validate_wx_slot_geometry(slot.base_vaddr, slot.num_pages, slot.code_len) {
        Ok(_end_vaddr) => {},
        Err(e) => return Err(e),
    }
    Ok(WxPageSlot {
        base_vaddr: slot.base_vaddr,
        num_pages: slot.num_pages,
        code_len: slot.code_len,
        generation: slot.generation,
        perm: PagePermState::RxClean,
        admission_verified: slot.admission_verified,
        bytes_hash_matched: slot.bytes_hash_matched,
        tlb_flushed: true,
    })
}

/// Atomically commits a hot-swap from `active` to `staged`, revoking `active` into a
/// `PagePermState::Revoked` (`P=0` guard page) slot.
///
/// Proves `Ok((new_active, revoked_old))` IFF:
/// - Both `active` and `staged` have valid non-overflowing 4 KiB-aligned geometry,
/// - `active.perm == RxClean` and `staged.perm == RxClean`,
/// - `staged.admission_verified && staged.bytes_hash_matched && staged.tlb_flushed`,
/// - `active.generation < u64::MAX && staged.generation == active.generation + 1`,
/// - Physical/virtual page ranges of `active` and `staged` are strictly disjoint (zero aliasing!).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wx_hotswap_commit_ok(active, staged),
            match res {
                Ok((new_active, revoked_old)) => {
                    new_active == staged
                        && spec_wx_can_execute(new_active)
                        && spec_wx_safe(new_active.perm)
                        && new_active.generation as int == (revoked_old.generation as int) + 1
                },
                Err(_) => !spec_wx_hotswap_commit_ok(active, staged),
            },
            match res {
                Ok((_new_active, revoked_old)) => {
                    revoked_old.base_vaddr == active.base_vaddr
                        && revoked_old.num_pages == active.num_pages
                        && revoked_old.code_len == active.code_len
                        && revoked_old.generation == active.generation
                        && revoked_old.perm == PagePermState::Revoked
                        && !revoked_old.admission_verified
                        && !revoked_old.bytes_hash_matched
                        && !revoked_old.tlb_flushed
                        && !spec_wx_can_execute(revoked_old)
                        && spec_wx_safe(revoked_old.perm)
                },
                Err(_) => true,
            },
            match res {
                Ok((new_active, revoked_old)) => {
                    forall|addr: int|
                        !(spec_in_wx_slot_range(addr, new_active)
                            && spec_in_wx_slot_range(addr, revoked_old))
                },
                Err(_) => true,
            },
    )
)]
pub fn wx_commit_hotswap(
    active: WxPageSlot,
    staged: WxPageSlot,
) -> Result<(WxPageSlot, WxPageSlot), WxHotswapError> {
    let WxPageSlot {
        base_vaddr: _,
        num_pages: _,
        code_len: _,
        generation: _,
        perm: _,
        admission_verified: _,
        bytes_hash_matched: _,
        tlb_flushed: _,
    } = active;
    let WxPageSlot {
        base_vaddr: _,
        num_pages: _,
        code_len: _,
        generation: _,
        perm: _,
        admission_verified: _,
        bytes_hash_matched: _,
        tlb_flushed: _,
    } = staged;

    let active_end =
        match validate_wx_slot_geometry(active.base_vaddr, active.num_pages, active.code_len) {
            Ok(end) => end,
            Err(e) => return Err(e),
        };
    let staged_end =
        match validate_wx_slot_geometry(staged.base_vaddr, staged.num_pages, staged.code_len) {
            Ok(end) => end,
            Err(e) => return Err(e),
        };

    match check_perm_is_rx_clean(active.perm) {
        Ok(()) => {},
        Err(e) => return Err(e),
    }
    match check_perm_is_rx_clean(staged.perm) {
        Ok(()) => {},
        Err(e) => return Err(e),
    }
    if !staged.admission_verified {
        return Err(WxHotswapError::AdmissionNotVerified);
    }
    if !staged.bytes_hash_matched {
        return Err(WxHotswapError::BytesHashMismatch);
    }
    if !staged.tlb_flushed {
        return Err(WxHotswapError::TlbNotFlushed);
    }
    if active.generation == u64::MAX {
        return Err(WxHotswapError::GenerationOverflow);
    }
    let expected_gen = active.generation + 1u64;
    if staged.generation != expected_gen {
        return Err(WxHotswapError::GenerationNotMonotone);
    }
    if active_end > staged.base_vaddr && staged_end > active.base_vaddr {
        return Err(WxHotswapError::SlotsNotDisjoint);
    }

    let revoked_old = WxPageSlot {
        base_vaddr: active.base_vaddr,
        num_pages: active.num_pages,
        code_len: active.code_len,
        generation: active.generation,
        perm: PagePermState::Revoked,
        admission_verified: false,
        bytes_hash_matched: false,
        tlb_flushed: false,
    };

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_wx_hotswap_monotone_generation(active, staged);
        lemma_wx_revoked_cannot_execute(revoked_old);
        lemma_wx_disjoint_range_transfer(active, staged, revoked_old);
    }

    Ok((staged, revoked_old))
}

/// Verifies whether `slot` is eligible for bare-metal execution dispatch.
///
/// Proves `Ok(())` IFF `slot.perm == PagePermState::RxClean && slot.admission_verified
/// && slot.bytes_hash_matched && slot.tlb_flushed`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_wx_can_execute(slot),
            match res {
                Ok(()) => spec_wx_can_execute(slot) && spec_wx_safe(slot.perm),
                Err(WxHotswapError::SlotRevoked) => slot.perm == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    slot.perm == PagePermState::Unmapped || slot.perm == PagePermState::RwNx
                },
                Err(WxHotswapError::NullBaseVaddr)
                | Err(WxHotswapError::UnalignedBaseVaddr)
                | Err(WxHotswapError::ZeroPages)
                | Err(WxHotswapError::EmptyCode)
                | Err(WxHotswapError::RangeSizeOverflow)
                | Err(WxHotswapError::RangeEndOverflow)
                | Err(WxHotswapError::CodeExceedsPages) => {
                    slot.perm == PagePermState::RxClean
                        && !spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                },
                Err(WxHotswapError::AdmissionNotVerified) => {
                    slot.perm == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                        && !slot.admission_verified
                },
                Err(WxHotswapError::BytesHashMismatch) => {
                    slot.perm == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                        && slot.admission_verified
                        && !slot.bytes_hash_matched
                },
                Err(WxHotswapError::TlbNotFlushed) => {
                    slot.perm == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            slot.base_vaddr,
                            slot.num_pages,
                            slot.code_len,
                        )
                        && slot.admission_verified
                        && slot.bytes_hash_matched
                        && !slot.tlb_flushed
                },
                Err(_) => false,
            },
    )
)]
pub fn wx_can_execute(slot: WxPageSlot) -> Result<(), WxHotswapError> {
    let WxPageSlot {
        base_vaddr: _,
        num_pages: _,
        code_len: _,
        generation: _,
        perm: _,
        admission_verified: _,
        bytes_hash_matched: _,
        tlb_flushed: _,
    } = slot;
    match check_perm_is_rx_clean(slot.perm) {
        Ok(()) => {},
        Err(e) => return Err(e),
    }
    match validate_wx_slot_geometry(slot.base_vaddr, slot.num_pages, slot.code_len) {
        Ok(_end_vaddr) => {},
        Err(e) => return Err(e),
    }
    if !slot.admission_verified {
        return Err(WxHotswapError::AdmissionNotVerified);
    }
    if !slot.bytes_hash_matched {
        return Err(WxHotswapError::BytesHashMismatch);
    }
    if !slot.tlb_flushed {
        return Err(WxHotswapError::TlbNotFlushed);
    }
    Ok(())
}
