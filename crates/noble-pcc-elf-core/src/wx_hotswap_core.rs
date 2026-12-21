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

/// Sealed POD descriptor of a single bare-metal W^X code-page slot.
///
/// All fields are private so external crates CANNOT forge arbitrary [`WxPageSlot`]
/// values via raw struct literals; slots may ONLY be minted via [`wx_begin_stage`]
/// and transitioned via [`wx_seal_rx_after_verify`], [`wx_mark_tlb_flushed`], and
/// [`wx_commit_hotswap`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WxPageSlot {
    base_vaddr: u64,
    num_pages: u64,
    code_len: u64,
    generation: u64,
    perm: PagePermState,
    admission_verified: bool,
    bytes_hash_matched: bool,
    tlb_flushed: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WxPageSlot {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_base_vaddr(*self)))]
    pub const fn base_vaddr(&self) -> u64 {
        self.base_vaddr
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_num_pages(*self)))]
    pub const fn num_pages(&self) -> u64 {
        self.num_pages
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_code_len(*self)))]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_generation(*self)))]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_perm(*self)))]
    pub const fn perm(&self) -> PagePermState {
        self.perm
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_admission_verified(*self)))]
    pub const fn admission_verified(&self) -> bool {
        self.admission_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_bytes_hash_matched(*self)))]
    pub const fn bytes_hash_matched(&self) -> bool {
        self.bytes_hash_matched
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_wx_tlb_flushed(*self)))]
    pub const fn tlb_flushed(&self) -> bool {
        self.tlb_flushed
    }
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

/// Sealed spec accessor for `WxPageSlot.base_vaddr`.
pub closed spec fn spec_wx_base_vaddr(slot: WxPageSlot) -> u64 {
    slot.base_vaddr
}

/// Sealed spec accessor for `WxPageSlot.num_pages`.
pub closed spec fn spec_wx_num_pages(slot: WxPageSlot) -> u64 {
    slot.num_pages
}

/// Sealed spec accessor for `WxPageSlot.code_len`.
pub closed spec fn spec_wx_code_len(slot: WxPageSlot) -> u64 {
    slot.code_len
}

/// Sealed spec accessor for `WxPageSlot.generation`.
pub closed spec fn spec_wx_generation(slot: WxPageSlot) -> u64 {
    slot.generation
}

/// Sealed spec accessor for `WxPageSlot.perm`.
pub closed spec fn spec_wx_perm(slot: WxPageSlot) -> PagePermState {
    slot.perm
}

/// Sealed spec accessor for `WxPageSlot.admission_verified`.
pub closed spec fn spec_wx_admission_verified(slot: WxPageSlot) -> bool {
    slot.admission_verified
}

/// Sealed spec accessor for `WxPageSlot.bytes_hash_matched`.
pub closed spec fn spec_wx_bytes_hash_matched(slot: WxPageSlot) -> bool {
    slot.bytes_hash_matched
}

/// Sealed spec accessor for `WxPageSlot.tlb_flushed`.
pub closed spec fn spec_wx_tlb_flushed(slot: WxPageSlot) -> bool {
    slot.tlb_flushed
}

/// Exact exclusive end address `base_vaddr + num_pages * 4096` in mathematical integers.
pub open spec fn spec_wx_slot_end(slot: WxPageSlot) -> int {
    (spec_wx_base_vaddr(slot) as int) + spec_wx_mapped_bytes(spec_wx_num_pages(slot))
}

/// Half-open physical/virtual byte range membership for a [`WxPageSlot`].
pub open spec fn spec_in_wx_slot_range(addr: int, slot: WxPageSlot) -> bool {
    (spec_wx_base_vaddr(slot) as int) <= addr && addr < spec_wx_slot_end(slot)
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
    spec_wx_slot_end(a) <= (spec_wx_base_vaddr(b) as int)
        || spec_wx_slot_end(b) <= (spec_wx_base_vaddr(a) as int)
}

/// Exact precondition predicate for [`wx_seal_rx_after_verify`].
pub open spec fn spec_wx_seal_ok(
    slot: WxPageSlot,
    admission_ok: bool,
    bytes_hash_matched: bool,
) -> bool {
    spec_wx_perm(slot) == PagePermState::RwNx
        && spec_wx_slot_geometry_valid(
            spec_wx_base_vaddr(slot),
            spec_wx_num_pages(slot),
            spec_wx_code_len(slot),
        )
        && admission_ok
        && bytes_hash_matched
}

/// Exact execution eligibility predicate for [`wx_can_execute`].
pub open spec fn spec_wx_can_execute(slot: WxPageSlot) -> bool {
    spec_wx_perm(slot) == PagePermState::RxClean
        && spec_wx_slot_geometry_valid(
            spec_wx_base_vaddr(slot),
            spec_wx_num_pages(slot),
            spec_wx_code_len(slot),
        )
        && spec_wx_admission_verified(slot)
        && spec_wx_bytes_hash_matched(slot)
        && spec_wx_tlb_flushed(slot)
}

/// Complete atomic hot-swap commit authorization predicate for [`wx_commit_hotswap`].
pub open spec fn spec_wx_hotswap_commit_ok(active: WxPageSlot, staged: WxPageSlot) -> bool {
    spec_wx_slot_geometry_valid(
        spec_wx_base_vaddr(active),
        spec_wx_num_pages(active),
        spec_wx_code_len(active),
    )
        && spec_wx_slot_geometry_valid(
            spec_wx_base_vaddr(staged),
            spec_wx_num_pages(staged),
            spec_wx_code_len(staged),
        )
        && spec_wx_perm(active) == PagePermState::RxClean
        && spec_wx_perm(staged) == PagePermState::RxClean
        && spec_wx_admission_verified(staged)
        && spec_wx_bytes_hash_matched(staged)
        && spec_wx_tlb_flushed(staged)
        && spec_wx_generation(active) < u64::MAX
        && spec_wx_generation(staged) == spec_wx_generation(active) + 1u64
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
        spec_wx_perm(slot) == PagePermState::Revoked,
    ensures
        !spec_wx_can_execute(slot),
        !spec_perm_executable(spec_wx_perm(slot)),
        !spec_perm_writable(spec_wx_perm(slot)),
        spec_wx_safe(spec_wx_perm(slot)),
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
        spec_wx_base_vaddr(revoked_old) == spec_wx_base_vaddr(active),
        spec_wx_num_pages(revoked_old) == spec_wx_num_pages(active),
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
        spec_wx_generation(staged) > spec_wx_generation(active),
        spec_wx_generation(staged) as int == (spec_wx_generation(active) as int) + 1,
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
                        && spec_wx_base_vaddr(slot) == base_vaddr
                        && spec_wx_num_pages(slot) == num_pages
                        && spec_wx_code_len(slot) == code_len
                        && spec_wx_generation(slot) == next_gen
                        && spec_wx_perm(slot) == PagePermState::RwNx
                        && spec_wx_safe(spec_wx_perm(slot))
                        && !spec_wx_admission_verified(slot)
                        && !spec_wx_bytes_hash_matched(slot)
                        && !spec_wx_tlb_flushed(slot)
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
                        && spec_wx_base_vaddr(sealed) == spec_wx_base_vaddr(slot)
                        && spec_wx_num_pages(sealed) == spec_wx_num_pages(slot)
                        && spec_wx_code_len(sealed) == spec_wx_code_len(slot)
                        && spec_wx_generation(sealed) == spec_wx_generation(slot)
                        && spec_wx_perm(sealed) == PagePermState::RxClean
                        && spec_wx_safe(spec_wx_perm(sealed))
                        && spec_wx_admission_verified(sealed)
                        && spec_wx_bytes_hash_matched(sealed)
                        && !spec_wx_tlb_flushed(sealed)
                },
                Err(WxHotswapError::SlotRevoked) => spec_wx_perm(slot) == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    spec_wx_perm(slot) == PagePermState::Unmapped
                        || spec_wx_perm(slot) == PagePermState::RxClean
                },
                Err(WxHotswapError::NullBaseVaddr)
                | Err(WxHotswapError::UnalignedBaseVaddr)
                | Err(WxHotswapError::ZeroPages)
                | Err(WxHotswapError::EmptyCode)
                | Err(WxHotswapError::RangeSizeOverflow)
                | Err(WxHotswapError::RangeEndOverflow)
                | Err(WxHotswapError::CodeExceedsPages) => {
                    spec_wx_perm(slot) == PagePermState::RwNx
                        && !spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                },
                Err(WxHotswapError::AdmissionNotVerified) => {
                    spec_wx_perm(slot) == PagePermState::RwNx
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                        && !admission_ok
                },
                Err(WxHotswapError::BytesHashMismatch) => {
                    spec_wx_perm(slot) == PagePermState::RwNx
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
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
                spec_wx_perm(slot) == PagePermState::RxClean
                    && spec_wx_slot_geometry_valid(
                        spec_wx_base_vaddr(slot),
                        spec_wx_num_pages(slot),
                        spec_wx_code_len(slot),
                    )
            ),
            match res {
                Ok(flushed) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                        && spec_wx_base_vaddr(flushed) == spec_wx_base_vaddr(slot)
                        && spec_wx_num_pages(flushed) == spec_wx_num_pages(slot)
                        && spec_wx_code_len(flushed) == spec_wx_code_len(slot)
                        && spec_wx_generation(flushed) == spec_wx_generation(slot)
                        && spec_wx_perm(flushed) == PagePermState::RxClean
                        && spec_wx_safe(spec_wx_perm(flushed))
                        && spec_wx_admission_verified(flushed) == spec_wx_admission_verified(slot)
                        && spec_wx_bytes_hash_matched(flushed) == spec_wx_bytes_hash_matched(slot)
                        && spec_wx_tlb_flushed(flushed)
                },
                Err(WxHotswapError::SlotRevoked) => spec_wx_perm(slot) == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    spec_wx_perm(slot) == PagePermState::Unmapped
                        || spec_wx_perm(slot) == PagePermState::RwNx
                },
                Err(WxHotswapError::NullBaseVaddr)
                | Err(WxHotswapError::UnalignedBaseVaddr)
                | Err(WxHotswapError::ZeroPages)
                | Err(WxHotswapError::EmptyCode)
                | Err(WxHotswapError::RangeSizeOverflow)
                | Err(WxHotswapError::RangeEndOverflow)
                | Err(WxHotswapError::CodeExceedsPages) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && !spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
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

/// Witness-checked hardware TLB / instruction-cache synchronization transition (`RxClean -> RxClean`
/// with `tlb_flushed = true`).
///
/// Proves `Ok(flushed)` IFF `spec_wx_flush_checked_ok(slot, witness_len, witness_hash_matched)`:
/// - `slot.perm == PagePermState::RxClean` and valid 4 KiB-aligned geometry,
/// - `slot.admission_verified && slot.bytes_hash_matched`,
/// - `witness_len == slot.code_len` and `witness_hash_matched == true`,
///   yielding a slot proven to satisfy `spec_wx_can_execute(flushed)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_wx_perm(slot) == PagePermState::RxClean
                    && spec_wx_slot_geometry_valid(
                        spec_wx_base_vaddr(slot),
                        spec_wx_num_pages(slot),
                        spec_wx_code_len(slot),
                    )
                    && spec_wx_admission_verified(slot)
                    && spec_wx_bytes_hash_matched(slot)
                    && witness_len == spec_wx_code_len(slot)
                    && witness_hash_matched
            ),
            match res {
                Ok(flushed) => {
                    witness_hash_matched
                        && witness_len == spec_wx_code_len(slot)
                        && spec_wx_base_vaddr(flushed) == spec_wx_base_vaddr(slot)
                        && spec_wx_num_pages(flushed) == spec_wx_num_pages(slot)
                        && spec_wx_code_len(flushed) == spec_wx_code_len(slot)
                        && spec_wx_generation(flushed) == spec_wx_generation(slot)
                        && spec_wx_perm(flushed) == PagePermState::RxClean
                        && spec_wx_safe(spec_wx_perm(flushed))
                        && spec_wx_admission_verified(flushed)
                        && spec_wx_bytes_hash_matched(flushed)
                        && spec_wx_tlb_flushed(flushed)
                        && spec_wx_can_execute(flushed)
                },
                Err(WxHotswapError::SlotRevoked) => spec_wx_perm(slot) == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    spec_wx_perm(slot) == PagePermState::Unmapped
                        || spec_wx_perm(slot) == PagePermState::RwNx
                },
                Err(WxHotswapError::NullBaseVaddr)
                | Err(WxHotswapError::UnalignedBaseVaddr)
                | Err(WxHotswapError::ZeroPages)
                | Err(WxHotswapError::EmptyCode)
                | Err(WxHotswapError::RangeSizeOverflow)
                | Err(WxHotswapError::RangeEndOverflow)
                | Err(WxHotswapError::CodeExceedsPages) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && !spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                },
                Err(WxHotswapError::AdmissionNotVerified) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                        && !spec_wx_admission_verified(slot)
                },
                Err(WxHotswapError::BytesHashMismatch) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                        && spec_wx_admission_verified(slot)
                        && (
                            !spec_wx_bytes_hash_matched(slot)
                                || witness_len != spec_wx_code_len(slot)
                                || !witness_hash_matched
                        )
                },
                Err(_) => false,
            },
    )
)]
pub fn wx_mark_tlb_flushed_checked(
    slot: WxPageSlot,
    witness_len: u64,
    witness_hash_matched: bool,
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
    if witness_len != slot.code_len {
        return Err(WxHotswapError::BytesHashMismatch);
    }
    if !witness_hash_matched {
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
                        && spec_wx_safe(spec_wx_perm(new_active))
                        && spec_wx_generation(new_active) as int
                            == (spec_wx_generation(revoked_old) as int) + 1
                },
                Err(_) => !spec_wx_hotswap_commit_ok(active, staged),
            },
            match res {
                Ok((_new_active, revoked_old)) => {
                    spec_wx_base_vaddr(revoked_old) == spec_wx_base_vaddr(active)
                        && spec_wx_num_pages(revoked_old) == spec_wx_num_pages(active)
                        && spec_wx_code_len(revoked_old) == spec_wx_code_len(active)
                        && spec_wx_generation(revoked_old) == spec_wx_generation(active)
                        && spec_wx_perm(revoked_old) == PagePermState::Revoked
                        && !spec_wx_admission_verified(revoked_old)
                        && !spec_wx_bytes_hash_matched(revoked_old)
                        && !spec_wx_tlb_flushed(revoked_old)
                        && !spec_wx_can_execute(revoked_old)
                        && spec_wx_safe(spec_wx_perm(revoked_old))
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
                Ok(()) => spec_wx_can_execute(slot) && spec_wx_safe(spec_wx_perm(slot)),
                Err(WxHotswapError::SlotRevoked) => spec_wx_perm(slot) == PagePermState::Revoked,
                Err(WxHotswapError::InvalidPermissionState) => {
                    spec_wx_perm(slot) == PagePermState::Unmapped
                        || spec_wx_perm(slot) == PagePermState::RwNx
                },
                Err(WxHotswapError::NullBaseVaddr)
                | Err(WxHotswapError::UnalignedBaseVaddr)
                | Err(WxHotswapError::ZeroPages)
                | Err(WxHotswapError::EmptyCode)
                | Err(WxHotswapError::RangeSizeOverflow)
                | Err(WxHotswapError::RangeEndOverflow)
                | Err(WxHotswapError::CodeExceedsPages) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && !spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                },
                Err(WxHotswapError::AdmissionNotVerified) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                        && !spec_wx_admission_verified(slot)
                },
                Err(WxHotswapError::BytesHashMismatch) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                        && spec_wx_admission_verified(slot)
                        && !spec_wx_bytes_hash_matched(slot)
                },
                Err(WxHotswapError::TlbNotFlushed) => {
                    spec_wx_perm(slot) == PagePermState::RxClean
                        && spec_wx_slot_geometry_valid(
                            spec_wx_base_vaddr(slot),
                            spec_wx_num_pages(slot),
                            spec_wx_code_len(slot),
                        )
                        && spec_wx_admission_verified(slot)
                        && spec_wx_bytes_hash_matched(slot)
                        && !spec_wx_tlb_flushed(slot)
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

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn defense_in_depth_internal_invalid_slot_rejected() {
        let forged_unaligned = WxPageSlot {
            base_vaddr: 0x10_0001,
            num_pages: 1,
            code_len: 64,
            generation: 1,
            perm: PagePermState::RxClean,
            admission_verified: true,
            bytes_hash_matched: true,
            tlb_flushed: true,
        };
        assert_eq!(wx_can_execute(forged_unaligned), Err(WxHotswapError::UnalignedBaseVaddr));
        let forged_rw_unaligned = WxPageSlot {
            base_vaddr: forged_unaligned.base_vaddr(),
            num_pages: forged_unaligned.num_pages(),
            code_len: forged_unaligned.code_len(),
            generation: forged_unaligned.generation(),
            perm: PagePermState::RwNx,
            admission_verified: forged_unaligned.admission_verified(),
            bytes_hash_matched: forged_unaligned.bytes_hash_matched(),
            tlb_flushed: forged_unaligned.tlb_flushed(),
        };
        assert_eq!(
            wx_seal_rx_after_verify(forged_rw_unaligned, true, true),
            Err(WxHotswapError::UnalignedBaseVaddr)
        );
        let forged_zero_pages = WxPageSlot {
            base_vaddr: 0x10_0000,
            num_pages: 0,
            code_len: 64,
            generation: 1,
            perm: PagePermState::RxClean,
            admission_verified: true,
            bytes_hash_matched: true,
            tlb_flushed: true,
        };
        assert_eq!(wx_can_execute(forged_zero_pages), Err(WxHotswapError::ZeroPages));
    }

    #[test]
    fn wx_mark_tlb_flushed_checked_enforces_witness_len_and_hash_parity() {
        let staged = wx_begin_stage(0x10_0000, 1, 64, 1).expect("stage");
        assert_eq!(
            wx_mark_tlb_flushed_checked(staged, 64, true),
            Err(WxHotswapError::InvalidPermissionState)
        );
        let rx = wx_seal_rx_after_verify(staged, true, true).expect("seal");
        assert_eq!(
            wx_mark_tlb_flushed_checked(rx, 63, true),
            Err(WxHotswapError::BytesHashMismatch)
        );
        assert_eq!(
            wx_mark_tlb_flushed_checked(rx, 64, false),
            Err(WxHotswapError::BytesHashMismatch)
        );
        let flushed = wx_mark_tlb_flushed_checked(rx, 64, true).expect("checked flush");
        assert!(flushed.tlb_flushed());
        wx_can_execute(flushed).expect("executable after checked flush");
    }
}
