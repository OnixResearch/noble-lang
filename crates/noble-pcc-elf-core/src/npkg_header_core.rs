//! Verus-verified `#![no_std]` `.npkg` v1/v2/v3 Header, Mandatory Embedded NLD1
//! Proof-Table, and Fat Multi-ISA Slice Geometry Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[path = "npkg_header_core/v3.rs"] pub mod v3; pub use v3::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes returned by `.npkg` header and v2 slice geometry checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgHeaderCoreError {
    InvalidHeaderLen,
    HeaderExceedsFile,
    EmptyPayload,
    PayloadOverlapsHeader,
    PayloadOverflow,
    PayloadExceedsFile,
    TextOverflow,
    TextExceedsPayload,
    EmptyExecText,
    ExecTextOverlapsHeader,
    ExecTextOverflow,
    ExecTextExceedsFile,
    PayloadExecTextOverlap,
    EmptySlice,
    SliceOverflow,
    SliceExceedsPayload,
    EntryOverflow,
    EntryExceedsSlice,
}

/// Validated non-overflowing endpoints returned by [`validate_npkg_header_geometry`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNpkgHeaderGeometry {
    pub payload_end: u64,
    pub text_abs_start: u64,
    pub text_abs_end: u64,
}

/// Validated non-overflowing endpoints returned by [`validate_npkg_v2_slice_entry`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNpkgSliceEntry {
    pub slice_end: u64,
    pub entry_abs_start: u64,
    pub entry_abs_end: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact half-open byte interval membership `lo <= addr < hi` in mathematical integers.
pub open spec fn spec_in_byte_span(addr: int, lo: int, hi: int) -> bool {
    lo <= addr && addr < hi
}

/// Exact file-backed `.npkg` header / payload / text geometry validity predicate:
/// - `0 < header_len <= total_len`
/// - `header_len <= payload_off` (non-overlapping with `[0, header_len)`)
/// - `payload_len > 0` and `payload_off + payload_len <= total_len` (zero `u64` overflow)
/// - `text_off + text_len <= payload_len` (zero `u64` overflow)
pub open spec fn spec_npkg_header_geometry_valid(
    total_len: u64,
    header_len: u64,
    payload_off: u64,
    payload_len: u64,
    text_off: u64,
    text_len: u64,
) -> bool {
    header_len > 0u64
        && header_len <= total_len
        && payload_len > 0u64
        && header_len <= payload_off
        && (payload_off as int) + (payload_len as int) <= u64::MAX as int
        && (payload_off as int) + (payload_len as int) <= total_len as int
        && (text_off as int) + (text_len as int) <= u64::MAX as int
        && (text_off as int) + (text_len as int) <= payload_len as int
}

/// Exact `.npkg` v2 fat-ISA slice & entry span validity predicate:
/// - `slice_len > 0`
/// - `slice_off + slice_len <= payload_len` (zero `u64` overflow)
/// - `entry_off + exec_len <= slice_len` (zero `u64` overflow)
pub open spec fn spec_npkg_v2_slice_entry_valid(
    slice_off: u64,
    slice_len: u64,
    payload_len: u64,
    entry_off: u64,
    exec_len: u64,
) -> bool {
    slice_len > 0u64
        && (slice_off as int) + (slice_len as int) <= u64::MAX as int
        && (slice_off as int) + (slice_len as int) <= payload_len as int
        && (entry_off as int) + (exec_len as int) <= u64::MAX as int
        && (entry_off as int) + (exec_len as int) <= slice_len as int
}

/// Exact file-backed non-overlap predicate for the `.npkg` header `[0, header_len)`,
/// payload `[payload_off, payload_off + payload_len)`, and executable text section
/// `[exec_text_off, exec_text_off + exec_text_len)` inside `[0, total_len)`.
pub open spec fn spec_npkg_file_sections_disjoint(
    total_len: u64,
    header_len: u64,
    payload_off: u64,
    payload_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
) -> bool {
    header_len > 0u64
        && header_len <= total_len
        && payload_len > 0u64
        && (payload_off as int) + (payload_len as int) <= u64::MAX as int
        && (payload_off as int) + (payload_len as int) <= total_len as int
        && exec_text_len > 0u64
        && (exec_text_off as int) + (exec_text_len as int) <= u64::MAX as int
        && (exec_text_off as int) + (exec_text_len as int) <= total_len as int
        && header_len <= payload_off
        && header_len <= exec_text_off
        && (
            (payload_off as int) + (payload_len as int) <= exec_text_off as int
                || (exec_text_off as int) + (exec_text_len as int) <= payload_off as int
        )
}

/// Pointwise containment & disjointness theorem for [`spec_npkg_header_geometry_valid`].
pub proof fn lemma_npkg_header_geometry_contained(
    total_len: u64,
    header_len: u64,
    payload_off: u64,
    payload_len: u64,
    text_off: u64,
    text_len: u64,
)
    requires
        spec_npkg_header_geometry_valid(
            total_len,
            header_len,
            payload_off,
            payload_len,
            text_off,
            text_len,
        ),
    ensures
        (payload_off as int) + (text_off as int) + (text_len as int) <= total_len as int,
        forall|addr: int|
            spec_in_byte_span(
                addr,
                payload_off as int,
                (payload_off as int) + (payload_len as int),
            ) ==> (
                !spec_in_byte_span(addr, 0, header_len as int)
                    && spec_in_byte_span(addr, header_len as int, total_len as int)
            ),
        forall|addr: int|
            spec_in_byte_span(
                addr,
                (payload_off as int) + (text_off as int),
                (payload_off as int) + (text_off as int) + (text_len as int),
            ) ==> (
                spec_in_byte_span(
                    addr,
                    payload_off as int,
                    (payload_off as int) + (payload_len as int),
                )
                    && !spec_in_byte_span(addr, 0, header_len as int)
                    && spec_in_byte_span(addr, 0, total_len as int)
            ),
{
}

/// Pointwise containment theorem for [`spec_npkg_v2_slice_entry_valid`]:
/// both the fat-ISA slice `[slice_off, slice_off + slice_len)` and the entry span
/// `[slice_off + entry_off, slice_off + entry_off + exec_len)` lie strictly within
/// `[0, payload_len)` with zero overflow.
pub proof fn lemma_npkg_v2_slice_entry_contained(
    slice_off: u64,
    slice_len: u64,
    payload_len: u64,
    entry_off: u64,
    exec_len: u64,
)
    requires
        spec_npkg_v2_slice_entry_valid(slice_off, slice_len, payload_len, entry_off, exec_len),
    ensures
        (slice_off as int) + (entry_off as int) + (exec_len as int) <= payload_len as int,
        forall|addr: int|
            spec_in_byte_span(
                addr,
                slice_off as int,
                (slice_off as int) + (slice_len as int),
            ) ==> spec_in_byte_span(addr, 0, payload_len as int),
        forall|addr: int|
            spec_in_byte_span(
                addr,
                (slice_off as int) + (entry_off as int),
                (slice_off as int) + (entry_off as int) + (exec_len as int),
            ) ==> (
                spec_in_byte_span(
                    addr,
                    slice_off as int,
                    (slice_off as int) + (slice_len as int),
                )
                    && spec_in_byte_span(addr, 0, payload_len as int)
            ),
{
}

} // verus!

/// Verus-verified `.npkg` header, payload, and text-span file geometry validator.
///
/// Proves non-overlapping file-backed bounds in exact `int` arithmetic with zero overflow:
/// - `header_len <= payload_off`
/// - `payload_off + payload_len <= total_len`
/// - `text_off + text_len <= payload_len`
/// - `[payload_off + text_off, payload_off + text_off + text_len) ⊆ [payload_off, payload_off + payload_len) ⊆ [header_len, total_len)`
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_npkg_header_geometry_valid(
                total_len,
                header_len,
                payload_off,
                payload_len,
                text_off,
                text_len,
            ),
            match res {
                Ok(geom) => {
                    spec_npkg_header_geometry_valid(
                        total_len,
                        header_len,
                        payload_off,
                        payload_len,
                        text_off,
                        text_len,
                    )
                        && geom.payload_end as int == (payload_off as int) + (payload_len as int)
                        && geom.text_abs_start as int == (payload_off as int) + (text_off as int)
                        && geom.text_abs_end as int
                            == (payload_off as int) + (text_off as int) + (text_len as int)
                        && geom.payload_end <= total_len
                        && geom.text_abs_end <= geom.payload_end
                },
                Err(NpkgHeaderCoreError::InvalidHeaderLen) => header_len == 0u64,
                Err(NpkgHeaderCoreError::HeaderExceedsFile) => {
                    header_len > 0u64 && header_len > total_len
                },
                Err(NpkgHeaderCoreError::EmptyPayload) => payload_len == 0u64,
                Err(NpkgHeaderCoreError::PayloadOverlapsHeader) => payload_off < header_len,
                Err(NpkgHeaderCoreError::PayloadOverflow) => {
                    (payload_off as int) + (payload_len as int) > u64::MAX as int
                },
                Err(NpkgHeaderCoreError::PayloadExceedsFile) => {
                    (payload_off as int) + (payload_len as int) > total_len as int
                },
                Err(NpkgHeaderCoreError::TextOverflow) => {
                    (text_off as int) + (text_len as int) > u64::MAX as int
                },
                Err(NpkgHeaderCoreError::TextExceedsPayload) => {
                    (text_off as int) + (text_len as int) > payload_len as int
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_npkg_header_geometry(
    total_len: u64,
    header_len: u64,
    payload_off: u64,
    payload_len: u64,
    text_off: u64,
    text_len: u64,
) -> Result<ValidatedNpkgHeaderGeometry, NpkgHeaderCoreError> {
    if header_len == 0u64 {
        return Err(NpkgHeaderCoreError::InvalidHeaderLen);
    }
    if header_len > total_len {
        return Err(NpkgHeaderCoreError::HeaderExceedsFile);
    }
    if payload_len == 0u64 {
        return Err(NpkgHeaderCoreError::EmptyPayload);
    }
    if payload_off < header_len {
        return Err(NpkgHeaderCoreError::PayloadOverlapsHeader);
    }
    let payload_end = match payload_off.checked_add(payload_len) {
        Some(end) => end,
        None => return Err(NpkgHeaderCoreError::PayloadOverflow),
    };
    if payload_end > total_len {
        return Err(NpkgHeaderCoreError::PayloadExceedsFile);
    }
    let text_rel_end = match text_off.checked_add(text_len) {
        Some(end) => end,
        None => return Err(NpkgHeaderCoreError::TextOverflow),
    };
    if text_rel_end > payload_len {
        return Err(NpkgHeaderCoreError::TextExceedsPayload);
    }
    let text_abs_start = payload_off + text_off;
    let text_abs_end = payload_off + text_rel_end;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_npkg_header_geometry_contained(
            total_len,
            header_len,
            payload_off,
            payload_len,
            text_off,
            text_len,
        );
    }
    Ok(ValidatedNpkgHeaderGeometry {
        payload_end,
        text_abs_start,
        text_abs_end,
    })
}

/// Verus-verified `.npkg` v2 fat multi-ISA slice and entry-span geometry validator.
///
/// Proves in exact `int` arithmetic with zero overflow that:
/// - `slice_len > 0`
/// - `[slice_off, slice_off + slice_len) ⊆ [0, payload_len)`
/// - `[entry_off, entry_off + exec_len) ⊆ [0, slice_len)`
/// - `[slice_off + entry_off, slice_off + entry_off + exec_len) ⊆ [slice_off, slice_off + slice_len) ⊆ [0, payload_len)`
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_npkg_v2_slice_entry_valid(
                slice_off,
                slice_len,
                payload_len,
                entry_off,
                exec_len,
            ),
            match res {
                Ok(span) => {
                    spec_npkg_v2_slice_entry_valid(
                        slice_off,
                        slice_len,
                        payload_len,
                        entry_off,
                        exec_len,
                    )
                        && span.slice_end as int == (slice_off as int) + (slice_len as int)
                        && span.entry_abs_start as int == (slice_off as int) + (entry_off as int)
                        && span.entry_abs_end as int
                            == (slice_off as int) + (entry_off as int) + (exec_len as int)
                        && span.slice_end <= payload_len
                        && span.entry_abs_end <= span.slice_end
                        && (forall|addr: int|
                            #[trigger]
                            spec_in_byte_span(addr, span.entry_abs_start as int, span.entry_abs_end as int)
                                ==> (
                                    spec_in_byte_span(addr, slice_off as int, span.slice_end as int)
                                        && spec_in_byte_span(addr, 0, payload_len as int)
                                ))
                },
                Err(NpkgHeaderCoreError::EmptySlice) => slice_len == 0u64,
                Err(NpkgHeaderCoreError::SliceOverflow) => {
                    (slice_off as int) + (slice_len as int) > u64::MAX as int
                },
                Err(NpkgHeaderCoreError::SliceExceedsPayload) => {
                    (slice_off as int) + (slice_len as int) > payload_len as int
                },
                Err(NpkgHeaderCoreError::EntryOverflow) => {
                    (entry_off as int) + (exec_len as int) > u64::MAX as int
                },
                Err(NpkgHeaderCoreError::EntryExceedsSlice) => {
                    (entry_off as int) + (exec_len as int) > slice_len as int
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_npkg_v2_slice_entry(
    slice_off: u64,
    slice_len: u64,
    payload_len: u64,
    entry_off: u64,
    exec_len: u64,
) -> Result<ValidatedNpkgSliceEntry, NpkgHeaderCoreError> {
    if slice_len == 0u64 {
        return Err(NpkgHeaderCoreError::EmptySlice);
    }
    let slice_end = match slice_off.checked_add(slice_len) {
        Some(end) => end,
        None => return Err(NpkgHeaderCoreError::SliceOverflow),
    };
    if slice_end > payload_len {
        return Err(NpkgHeaderCoreError::SliceExceedsPayload);
    }
    let entry_rel_end = match entry_off.checked_add(exec_len) {
        Some(end) => end,
        None => return Err(NpkgHeaderCoreError::EntryOverflow),
    };
    if entry_rel_end > slice_len {
        return Err(NpkgHeaderCoreError::EntryExceedsSlice);
    }
    let entry_abs_start = slice_off + entry_off;
    let entry_abs_end = slice_off + entry_rel_end;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_npkg_v2_slice_entry_contained(
            slice_off,
            slice_len,
            payload_len,
            entry_off,
            exec_len,
        );
    }
    Ok(ValidatedNpkgSliceEntry {
        slice_end,
        entry_abs_start,
        entry_abs_end,
    })
}

/// Verus-verified pairwise disjointness & file-bounds validator for the `.npkg`
/// header, payload, and executable text sections.
///
/// Checks OOB/overflow before overlap so callers preserve exact `SectionOob` vs
/// `Overlap` error classification.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_npkg_file_sections_disjoint(
                total_len,
                header_len,
                payload_off,
                payload_len,
                exec_text_off,
                exec_text_len,
            ),
            match res {
                Ok((payload_end, exec_text_end)) => {
                    spec_npkg_file_sections_disjoint(
                        total_len,
                        header_len,
                        payload_off,
                        payload_len,
                        exec_text_off,
                        exec_text_len,
                    )
                        && payload_end as int == (payload_off as int) + (payload_len as int)
                        && exec_text_end as int == (exec_text_off as int) + (exec_text_len as int)
                        && (forall|addr: int|
                            !(spec_in_byte_span(addr, 0, header_len as int)
                                && spec_in_byte_span(addr, payload_off as int, payload_end as int))
                                && !(spec_in_byte_span(addr, 0, header_len as int)
                                    && spec_in_byte_span(
                                        addr,
                                        exec_text_off as int,
                                        exec_text_end as int,
                                    ))
                                && !(spec_in_byte_span(addr, payload_off as int, payload_end as int)
                                    && spec_in_byte_span(
                                        addr,
                                        exec_text_off as int,
                                        exec_text_end as int,
                                    )))
                },
                Err(_) => !spec_npkg_file_sections_disjoint(
                    total_len,
                    header_len,
                    payload_off,
                    payload_len,
                    exec_text_off,
                    exec_text_len,
                ),
            },
    )
)]
pub fn validate_npkg_file_sections_disjoint(
    total_len: u64,
    header_len: u64,
    payload_off: u64,
    payload_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
) -> Result<(u64, u64), NpkgHeaderCoreError> {
    if header_len == 0u64 {
        return Err(NpkgHeaderCoreError::InvalidHeaderLen);
    }
    if header_len > total_len {
        return Err(NpkgHeaderCoreError::HeaderExceedsFile);
    }
    if payload_len == 0u64 {
        return Err(NpkgHeaderCoreError::EmptyPayload);
    }
    let payload_end = match payload_off.checked_add(payload_len) {
        Some(end) => end,
        None => return Err(NpkgHeaderCoreError::PayloadOverflow),
    };
    if payload_end > total_len {
        return Err(NpkgHeaderCoreError::PayloadExceedsFile);
    }
    if exec_text_len == 0u64 {
        return Err(NpkgHeaderCoreError::EmptyExecText);
    }
    let exec_text_end = match exec_text_off.checked_add(exec_text_len) {
        Some(end) => end,
        None => return Err(NpkgHeaderCoreError::ExecTextOverflow),
    };
    if exec_text_end > total_len {
        return Err(NpkgHeaderCoreError::ExecTextExceedsFile);
    }
    if payload_off < header_len {
        return Err(NpkgHeaderCoreError::PayloadOverlapsHeader);
    }
    if exec_text_off < header_len {
        return Err(NpkgHeaderCoreError::ExecTextOverlapsHeader);
    }
    if payload_end > exec_text_off && exec_text_end > payload_off {
        return Err(NpkgHeaderCoreError::PayloadExecTextOverlap);
    }
    Ok((payload_end, exec_text_end))
}
