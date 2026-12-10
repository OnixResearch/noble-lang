//! Verus-verified `#![no_std]` checked memory-extent, `MonotoneLoopAcc`,
//! stack-arena range, alignment, and 3-region native call preflight geometry
//! arithmetic for `noble-pcc-core`.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe Rust code is verified by Verus and compiled by `rustc`
//! with zero code duplication, zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Exclusive upper bound on admissible unbounded buffer lengths (`2^62 = 1u64 << 62`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const UNBOUNDED_MAX_N_EXCLUSIVE: u64 = 4_611_686_018_427_387_904u64;

/// Maximum admissible unbounded buffer length (`2^62 - 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_ADMISSIBLE_UNBOUNDED_LEN: u64 = UNBOUNDED_MAX_N_EXCLUSIVE - 1;

/// Errors returned by checked extent, alignment, stack-arena, and 3-region
/// preflight geometry validators.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtentCoreError {
    /// Intermediate or final byte/address calculation overflowed `u64`.
    ExtentOverflow,
    /// A signed index was strictly negative (`< 0`).
    NegativeSignedIndex,
    /// Required byte extent exceeded the caller-supplied capacity bound.
    ExceedsCap,
    /// Element stride was not in the supported set `{1, 8}` bytes.
    InvalidStride,
    /// Alignment was zero or not a power of two.
    InvalidAlignment,
    /// Pointer or initial stack pointer (`rsp0`) was null (`0`).
    NullOrZeroStackFrame,
    /// Stack arena `[rsp0 - stack_bound_bytes, rsp0 + 8)` underflowed into
    /// page zero (`lo == 0`) or overflowed `u64::MAX`.
    StackArenaOverflow,
    /// Pointer was not aligned to the required power-of-two alignment.
    MisalignedPointer,
    /// Two of the three native call regions (`in`, `out`, `stack`) overlapped.
    RegionOverlap,
}

/// Complete 3-region native call preflight geometry inputs (`in`, `out`, `stack`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThreeRegionCallGeometry {
    pub rdi: u64,
    pub rdx_len: u64,
    pub rdi_align: u64,
    pub rsi: u64,
    pub out_bytes: u64,
    pub rsi_align: u64,
    pub rsp: u64,
    pub stack_bytes: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Supported element strides in Noble PCC buffers: 1 byte (`u8`) or 8 bytes (`u64`/`i64`).
pub open spec fn spec_valid_stride(stride_bytes: u64) -> bool {
    stride_bytes == 1u64 || stride_bytes == 8u64
}

/// Exact mathematical byte end for a constant-index element access:
/// `((elem_idx + base_offset_elems + 1) * stride_bytes)`.
pub open spec fn spec_const_access_end_bytes(
    elem_idx: u64,
    base_offset_elems: u64,
    stride_bytes: u64,
) -> int {
    ((elem_idx as int) + (base_offset_elems as int) + 1) * (stride_bytes as int)
}

/// Exact mathematical byte extent for a loop-indexed or `MonotoneLoopAcc` access:
/// - `0` when `trips == 0` (zero iterations perform zero memory accesses),
/// - `(trips + const_offset_elems) * stride_bytes` when `trips > 0`
///   (maximum accessed index is `(trips - 1) + const_offset_elems`, so
///   exclusive end element is `trips + const_offset_elems`, with zero `+1`
///   off-by-one slack).
pub open spec fn spec_loop_extent_bytes(
    trips: u64,
    const_offset_elems: u64,
    stride_bytes: u64,
) -> int {
    if trips == 0u64 {
        0
    } else {
        ((trips as int) + (const_offset_elems as int)) * (stride_bytes as int)
    }
}

/// Exact bit-level power-of-two alignment predicate (`align > 0 && (align & (align - 1)) == 0`).
pub open spec fn spec_is_valid_pow2_align(align: u64) -> bool {
    align > 0u64 && (align & sub(align, 1u64)) == 0u64
}

/// Half-open mathematical integer interval membership: `lo <= addr < hi`.
pub open spec fn spec_in_half_open(addr: int, lo: int, hi: int) -> bool {
    lo <= addr && addr < hi
}

/// Pointwise disjointness of two half-open intervals `[a_lo, a_hi)` and `[b_lo, b_hi)`.
pub open spec fn spec_half_open_disjoint(a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> bool {
    forall|addr: int|
        !(spec_in_half_open(addr, a_lo, a_hi) && spec_in_half_open(addr, b_lo, b_hi))
}

/// Membership in at least one of the three native call regions (`in`, `out`, `stack`).
pub open spec fn spec_in_any_three_region(addr: int, geom: ThreeRegionCallGeometry) -> bool {
    spec_in_half_open(addr, geom.rdi as int, (geom.rdi as int) + (geom.rdx_len as int))
        || spec_in_half_open(addr, geom.rsi as int, (geom.rsi as int) + (geom.out_bytes as int))
        || spec_in_half_open(
            addr,
            (geom.rsp as int) - (geom.stack_bytes as int),
            (geom.rsp as int) + 8,
        )
}

/// Counts how many of the three call regions (`in`, `out`, `stack`) contain `addr`.
pub open spec fn spec_three_region_membership_count(
    addr: int,
    geom: ThreeRegionCallGeometry,
) -> int {
    let in_hit: int = if spec_in_half_open(
        addr,
        geom.rdi as int,
        (geom.rdi as int) + (geom.rdx_len as int),
    ) {
        1
    } else {
        0
    };
    let out_hit: int = if spec_in_half_open(
        addr,
        geom.rsi as int,
        (geom.rsi as int) + (geom.out_bytes as int),
    ) {
        1
    } else {
        0
    };
    let stack_hit: int = if spec_in_half_open(
        addr,
        (geom.rsp as int) - (geom.stack_bytes as int),
        (geom.rsp as int) + 8,
    ) {
        1
    } else {
        0
    };
    in_hit + out_hit + stack_hit
}

/// Complete mathematical validity predicate for 3-region native call preflight geometry.
pub open spec fn spec_three_region_geometry_valid(geom: ThreeRegionCallGeometry) -> bool {
    geom.rdi > 0u64
        && spec_is_valid_pow2_align(geom.rdi_align)
        && (geom.rdi as int) % (geom.rdi_align as int) == 0
        && (geom.rdi as int) + (geom.rdx_len as int) <= u64::MAX as int
        && geom.rsi > 0u64
        && spec_is_valid_pow2_align(geom.rsi_align)
        && (geom.rsi as int) % (geom.rsi_align as int) == 0
        && (geom.rsi as int) + (geom.out_bytes as int) <= u64::MAX as int
        && geom.rsp > 0u64
        && geom.rsp > geom.stack_bytes
        && (geom.rsp as int) + 8 <= u64::MAX as int
        && spec_half_open_disjoint(
            geom.rdi as int,
            (geom.rdi as int) + (geom.rdx_len as int),
            geom.rsi as int,
            (geom.rsi as int) + (geom.out_bytes as int),
        )
        && spec_half_open_disjoint(
            geom.rdi as int,
            (geom.rdi as int) + (geom.rdx_len as int),
            (geom.rsp as int) - (geom.stack_bytes as int),
            (geom.rsp as int) + 8,
        )
        && spec_half_open_disjoint(
            geom.rsi as int,
            (geom.rsi as int) + (geom.out_bytes as int),
            (geom.rsp as int) - (geom.stack_bytes as int),
            (geom.rsp as int) + 8,
        )
}

/// Proves that multiplying an element count bounded by `2 * u64::MAX + 1` by
/// a valid stride (`1` or `8`) never overflows `u128`.
pub proof fn lemma_u128_stride_mul_no_overflow(end_elems: u128, stride_bytes: u64)
    requires
        spec_valid_stride(stride_bytes),
        end_elems as int <= (u64::MAX as int) + (u64::MAX as int) + 1,
    ensures
        (end_elems as int) * (stride_bytes as int) <= u128::MAX as int,
{
    if stride_bytes == 1u64 {
        assert((end_elems as int) * 1 == end_elems as int);
    } else {
        assert(stride_bytes == 8u64);
        assert((end_elems as int) * 8 <= ((u64::MAX as int) + (u64::MAX as int) + 1) * 8);
    }
}

/// Exact constant identities for `UNBOUNDED_MAX_N_EXCLUSIVE` (`2^62 = 1u64 << 62`) and
/// `MAX_ADMISSIBLE_UNBOUNDED_LEN` (`2^62 - 1`).
pub proof fn lemma_unbounded_constants_exact()
    ensures
        UNBOUNDED_MAX_N_EXCLUSIVE == (1u64 << 62u64),
        UNBOUNDED_MAX_N_EXCLUSIVE == 4_611_686_018_427_387_904u64,
        MAX_ADMISSIBLE_UNBOUNDED_LEN == 4_611_686_018_427_387_903u64,
        MAX_ADMISSIBLE_UNBOUNDED_LEN < UNBOUNDED_MAX_N_EXCLUSIVE,
        (UNBOUNDED_MAX_N_EXCLUSIVE as int) == (MAX_ADMISSIBLE_UNBOUNDED_LEN as int) + 1,
{
    assert((1u64 << 62u64) == 4_611_686_018_427_387_904u64) by (bit_vector);
}

/// Proves that standard power-of-two alignments `{1, 2, 4, 8, 16, 32, 64}` satisfy
/// `spec_is_valid_pow2_align`.
pub proof fn lemma_standard_pow2_aligns_valid(align: u64)
    ensures
        (align == 1u64 || align == 2u64 || align == 4u64 || align == 8u64 || align == 16u64
            || align == 32u64 || align == 64u64) ==> spec_is_valid_pow2_align(align),
{
    assert((1u64 & sub(1u64, 1u64)) == 0u64) by (bit_vector);
    assert((2u64 & sub(2u64, 1u64)) == 0u64) by (bit_vector);
    assert((4u64 & sub(4u64, 1u64)) == 0u64) by (bit_vector);
    assert((8u64 & sub(8u64, 1u64)) == 0u64) by (bit_vector);
    assert((16u64 & sub(16u64, 1u64)) == 0u64) by (bit_vector);
    assert((32u64 & sub(32u64, 1u64)) == 0u64) by (bit_vector);
    assert((64u64 & sub(64u64, 1u64)) == 0u64) by (bit_vector);
}

/// Loop induction-variable exact-extent soundness and tightness theorem:
/// - For any iteration `0 <= iv < trip_count`, every byte of the accessed element
///   `iv + const_offset_elems` lies inside `[0, (trip_count + const_offset_elems) * stride_bytes)`.
/// - When `trip_count > 0`, the final iteration `iv = trip_count - 1` hits the exact
///   exclusive upper bound `(trip_count + const_offset_elems) * stride_bytes`.
pub proof fn lemma_loop_iter_exact_bound(
    trip_count: u64,
    const_offset_elems: u64,
    stride_bytes: u64,
    iv: nat,
)
    requires
        spec_valid_stride(stride_bytes),
        iv < trip_count as nat,
    ensures
        trip_count > 0u64,
        ((iv as int) + (const_offset_elems as int) + 1) * (stride_bytes as int)
            <= spec_loop_extent_bytes(trip_count, const_offset_elems, stride_bytes),
        (((trip_count as int) - 1) + (const_offset_elems as int) + 1) * (stride_bytes as int)
            == spec_loop_extent_bytes(trip_count, const_offset_elems, stride_bytes),
{
    assert((iv as int) + 1 <= trip_count as int);
}

/// Induction lemma for `MonotoneLoopAcc`: an accumulator starting at `0` and
/// increasing by at most `1` per iteration satisfies `acc(step) <= step` for all `step`.
pub proof fn lemma_monotone_acc_le_step(acc: spec_fn(nat) -> nat, step: nat)
    requires
        acc(0) == 0,
        forall|k: nat| acc(k + 1) <= #[trigger] acc(k) + 1,
    ensures
        acc(step) <= step,
    decreases step,
{
    if step > 0 {
        let prev = (step - 1) as nat;
        lemma_monotone_acc_le_step(acc, prev);
        assert(acc(prev + 1) <= acc(prev) + 1);
    }
}

/// Round-40 `MonotoneLoopAcc` exact-extent soundness and tightness theorem:
/// - When `bound == 0`, no iteration `0 <= step < bound` executes and the required extent is `0`.
/// - When `bound > 0`, for every iteration `0 <= step < bound`, every byte of the accessed
///   element at `acc(step) + const_offset_elems` lies strictly inside
///   `[0, (bound + const_offset_elems) * stride_bytes)` with ZERO `+1` off-by-one slack.
pub proof fn lemma_monotone_loop_acc_exact_bound(
    acc: spec_fn(nat) -> nat,
    bound: u64,
    const_offset_elems: u64,
    stride_bytes: u64,
    step: nat,
)
    requires
        spec_valid_stride(stride_bytes),
        acc(0) == 0,
        forall|k: nat| acc(k + 1) <= #[trigger] acc(k) + 1,
        step < bound as nat,
    ensures
        bound > 0u64,
        ((acc(step) as int) + (const_offset_elems as int) + 1) * (stride_bytes as int)
            <= spec_loop_extent_bytes(bound, const_offset_elems, stride_bytes),
{
    lemma_monotone_acc_le_step(acc, step);
    assert(acc(step) <= step);
    assert((acc(step) as int) + 1 <= bound as int);
    assert((acc(step) as int) + (const_offset_elems as int) + 1
        <= (bound as int) + (const_offset_elems as int));
}

/// Exact biconditional between the computable half-open disjointness test and
/// pointwise non-overlap over all mathematical integer addresses.
pub proof fn lemma_half_open_disjoint_iff(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64)
    requires
        a_lo <= a_hi,
        b_lo <= b_hi,
    ensures
        (a_lo == a_hi || b_lo == b_hi || a_hi <= b_lo || b_hi <= a_lo)
            <==> spec_half_open_disjoint(a_lo as int, a_hi as int, b_lo as int, b_hi as int),
{
    if !(a_lo == a_hi || b_lo == b_hi || a_hi <= b_lo || b_hi <= a_lo) {
        let witness: int = if a_lo >= b_lo {
            a_lo as int
        } else {
            b_lo as int
        };
        assert(spec_in_half_open(witness, a_lo as int, a_hi as int));
        assert(spec_in_half_open(witness, b_lo as int, b_hi as int));
    }
}

/// Proves that valid 3-region geometry guarantees every address belongs to AT MOST ONE
/// region, and every address belonging to any of the 3 regions is non-null (`> 0`) and
/// does not wrap past `u64::MAX`.
pub proof fn lemma_three_region_valid_implies_pointwise_safety(geom: ThreeRegionCallGeometry)
    requires
        spec_three_region_geometry_valid(geom),
    ensures
        forall|addr: int| spec_three_region_membership_count(addr, geom) <= 1,
        forall|addr: int|
            #[trigger] spec_in_any_three_region(addr, geom)
                ==> (0 < addr && addr <= u64::MAX as int),
{
}

} // verus!

/// Checked conversion of a signed `i64` index to an unsigned `u64` index,
/// rejecting strictly negative indices with [`ExtentCoreError::NegativeSignedIndex`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => idx >= 0i64 && v as int == idx as int,
                Err(ExtentCoreError::NegativeSignedIndex) => idx < 0i64,
                Err(_) => false,
            },
            res.is_ok() <==> idx >= 0i64,
    )
)]
pub fn checked_nonnegative_i64(idx: i64) -> Result<u64, ExtentCoreError> {
    if idx < 0 {
        Err(ExtentCoreError::NegativeSignedIndex)
    } else {
        Ok(idx as u64)
    }
}

/// Checked element-to-byte extent for a constant-indexed access at
/// `elem_idx + base_offset_elems` with element stride `stride_bytes in {1, 8}`.
///
/// Computes exact `((elem_idx + base_offset_elems + 1) * stride_bytes)` in
/// overflow-free `u128` arithmetic and verifies it fits in `u64` and `<= cap_bytes`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(end) => {
                    spec_valid_stride(stride_bytes)
                        && end as int
                            == spec_const_access_end_bytes(
                                elem_idx,
                                base_offset_elems,
                                stride_bytes,
                            )
                        && end <= cap_bytes
                },
                Err(ExtentCoreError::InvalidStride) => !spec_valid_stride(stride_bytes),
                Err(ExtentCoreError::ExtentOverflow) => {
                    spec_valid_stride(stride_bytes)
                        && spec_const_access_end_bytes(
                            elem_idx,
                            base_offset_elems,
                            stride_bytes,
                        ) > u64::MAX as int
                },
                Err(ExtentCoreError::ExceedsCap) => {
                    spec_valid_stride(stride_bytes)
                        && spec_const_access_end_bytes(
                            elem_idx,
                            base_offset_elems,
                            stride_bytes,
                        ) <= u64::MAX as int
                        && spec_const_access_end_bytes(
                            elem_idx,
                            base_offset_elems,
                            stride_bytes,
                        ) > cap_bytes as int
                },
                Err(_) => false,
            },
            res.is_ok() <==> (
                spec_valid_stride(stride_bytes)
                    && spec_const_access_end_bytes(
                        elem_idx,
                        base_offset_elems,
                        stride_bytes,
                    ) <= cap_bytes as int
            ),
    )
)]
pub fn checked_const_access_end_bytes(
    elem_idx: u64,
    base_offset_elems: u64,
    stride_bytes: u64,
    cap_bytes: u64,
) -> Result<u64, ExtentCoreError> {
    if stride_bytes != 1 && stride_bytes != 8 {
        return Err(ExtentCoreError::InvalidStride);
    }
    let end_elems: u128 = (elem_idx as u128).saturating_add(base_offset_elems as u128).saturating_add(1u128);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u128_stride_mul_no_overflow(end_elems, stride_bytes);
    }
    let end_bytes_u128: u128 = match end_elems.checked_mul(stride_bytes as u128) { Some(v) => v, None => return Err(ExtentCoreError::ExtentOverflow) };
    let end_bytes: u64 = if end_bytes_u128 <= u64::MAX as u128 { end_bytes_u128 as u64 } else { return Err(ExtentCoreError::ExtentOverflow); };
    if end_bytes > cap_bytes {
        return Err(ExtentCoreError::ExceedsCap);
    }
    Ok(end_bytes)
}

/// Checked byte extent for a loop induction-variable access (`0 <= iv < trip_count`)
/// at index `iv + const_offset_elems`.
///
/// - When `trip_count == 0`, returns `Ok(0)` (zero memory accesses on zero trips).
/// - When `trip_count > 0`, computes exact `((trip_count + const_offset_elems) * stride_bytes)`
///   (since the maximum accessed element index is `(trip_count - 1) + const_offset_elems`,
///   so the exclusive end element is `trip_count + const_offset_elems`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(end) => {
                    spec_valid_stride(stride_bytes)
                        && end as int
                            == spec_loop_extent_bytes(
                                trip_count,
                                const_offset_elems,
                                stride_bytes,
                            )
                        && end <= cap_bytes
                },
                Err(ExtentCoreError::InvalidStride) => !spec_valid_stride(stride_bytes),
                Err(ExtentCoreError::ExtentOverflow) => {
                    spec_valid_stride(stride_bytes)
                        && trip_count > 0u64
                        && spec_loop_extent_bytes(
                            trip_count,
                            const_offset_elems,
                            stride_bytes,
                        ) > u64::MAX as int
                },
                Err(ExtentCoreError::ExceedsCap) => {
                    spec_valid_stride(stride_bytes)
                        && trip_count > 0u64
                        && spec_loop_extent_bytes(
                            trip_count,
                            const_offset_elems,
                            stride_bytes,
                        ) <= u64::MAX as int
                        && spec_loop_extent_bytes(
                            trip_count,
                            const_offset_elems,
                            stride_bytes,
                        ) > cap_bytes as int
                },
                Err(_) => false,
            },
            res.is_ok() <==> (
                spec_valid_stride(stride_bytes)
                    && spec_loop_extent_bytes(
                        trip_count,
                        const_offset_elems,
                        stride_bytes,
                    ) <= cap_bytes as int
            ),
            (spec_valid_stride(stride_bytes) && trip_count == 0u64) ==> res == Ok(0u64),
    )
)]
pub fn checked_loop_iter_extent_bytes(
    trip_count: u64,
    const_offset_elems: u64,
    stride_bytes: u64,
    cap_bytes: u64,
) -> Result<u64, ExtentCoreError> {
    if stride_bytes != 1 && stride_bytes != 8 {
        return Err(ExtentCoreError::InvalidStride);
    }
    if trip_count == 0 {
        return Ok(0);
    }
    let end_elems: u128 = (trip_count as u128).saturating_add(const_offset_elems as u128);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u128_stride_mul_no_overflow(end_elems, stride_bytes);
    }
    let end_bytes_u128: u128 = match end_elems.checked_mul(stride_bytes as u128) { Some(v) => v, None => return Err(ExtentCoreError::ExtentOverflow) };
    let end_bytes: u64 = if end_bytes_u128 <= u64::MAX as u128 { end_bytes_u128 as u64 } else { return Err(ExtentCoreError::ExtentOverflow); };
    if end_bytes > cap_bytes {
        return Err(ExtentCoreError::ExceedsCap);
    }
    Ok(end_bytes)
}

/// Checked byte extent for a Round-40 `MonotoneLoopAcc` access governed by loop trip
/// bound `bound` with constant element offset `const_offset_elems`.
///
/// - When `bound == 0`, returns `Ok(0)` (zero trips perform zero accesses).
/// - When `bound > 0`, returns exact `((bound + const_offset_elems) * stride_bytes)`
///   with zero `+1` off-by-one slack (verified against `lemma_monotone_loop_acc_exact_bound`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(end) => {
                    spec_valid_stride(stride_bytes)
                        && end as int
                            == spec_loop_extent_bytes(
                                bound,
                                const_offset_elems,
                                stride_bytes,
                            )
                        && end <= cap_bytes
                },
                Err(ExtentCoreError::InvalidStride) => !spec_valid_stride(stride_bytes),
                Err(ExtentCoreError::ExtentOverflow) => {
                    spec_valid_stride(stride_bytes)
                        && bound > 0u64
                        && spec_loop_extent_bytes(
                            bound,
                            const_offset_elems,
                            stride_bytes,
                        ) > u64::MAX as int
                },
                Err(ExtentCoreError::ExceedsCap) => {
                    spec_valid_stride(stride_bytes)
                        && bound > 0u64
                        && spec_loop_extent_bytes(
                            bound,
                            const_offset_elems,
                            stride_bytes,
                        ) <= u64::MAX as int
                        && spec_loop_extent_bytes(
                            bound,
                            const_offset_elems,
                            stride_bytes,
                        ) > cap_bytes as int
                },
                Err(_) => false,
            },
            res.is_ok() <==> (
                spec_valid_stride(stride_bytes)
                    && spec_loop_extent_bytes(
                        bound,
                        const_offset_elems,
                        stride_bytes,
                    ) <= cap_bytes as int
            ),
            (spec_valid_stride(stride_bytes) && bound == 0u64) ==> res == Ok(0u64),
            (spec_valid_stride(stride_bytes) && bound > 0u64) ==> (
                res.is_ok() <==> (
                    ((bound as int) + (const_offset_elems as int)) * (stride_bytes as int)
                        <= cap_bytes as int
                )
            ),
    )
)]
pub fn checked_monotone_loop_acc_extent_bytes(
    bound: u64,
    const_offset_elems: u64,
    stride_bytes: u64,
    cap_bytes: u64,
) -> Result<u64, ExtentCoreError> {
    checked_loop_iter_extent_bytes(bound, const_offset_elems, stride_bytes, cap_bytes)
}

/// Computes the checked half-open stack arena `[stack_lo, stack_lo + arena_len)` where
/// `stack_lo = rsp0 - stack_bound_bytes` and `arena_len = stack_bound_bytes + 8`
/// (covering the 8-byte return address slot at `[rsp0, rsp0 + 8)` plus the callee's
/// `stack_bound_bytes` frame below `rsp0`).
///
/// Rejects null `rsp0 == 0`, underflow into page zero (`rsp0 <= stack_bound_bytes`),
/// overflow on `stack_bound_bytes + 8`, and wrap on `stack_lo + arena_len > u64::MAX`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((lo, len)) => {
                    rsp0 > 0u64
                        && lo > 0u64
                        && lo as int == (rsp0 as int) - (stack_bound_bytes as int)
                        && len as int == (stack_bound_bytes as int) + 8
                        && (lo as int) + (len as int) == (rsp0 as int) + 8
                        && (lo as int) + (len as int) <= u64::MAX as int
                },
                Err(ExtentCoreError::NullOrZeroStackFrame) => rsp0 == 0u64,
                Err(ExtentCoreError::StackArenaOverflow) => {
                    rsp0 > 0u64
                        && (rsp0 <= stack_bound_bytes || (rsp0 as int) + 8 > u64::MAX as int)
                },
                Err(_) => false,
            },
            res.is_ok() <==> (
                rsp0 > 0u64
                    && rsp0 > stack_bound_bytes
                    && (rsp0 as int) + 8 <= u64::MAX as int
            ),
    )
)]
pub fn checked_stack_arena_range(
    rsp0: u64,
    stack_bound_bytes: u64,
) -> Result<(u64, u64), ExtentCoreError> {
    if rsp0 == 0 {
        return Err(ExtentCoreError::NullOrZeroStackFrame);
    }
    if rsp0 <= stack_bound_bytes {
        return Err(ExtentCoreError::StackArenaOverflow);
    }
    let arena_len = match stack_bound_bytes.checked_add(8) {
        Some(v) => v,
        None => return Err(ExtentCoreError::StackArenaOverflow),
    };
    let stack_lo = rsp0.saturating_sub(stack_bound_bytes);
    if stack_lo.checked_add(arena_len).is_none() {
        return Err(ExtentCoreError::StackArenaOverflow);
    }
    Ok((stack_lo, arena_len))
}

/// Checks whether `align` is a valid non-zero power of two (`align > 0 && (align & (align - 1)) == 0`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_is_valid_pow2_align(align),
            res ==> align >= 1u64,
            (align == 1u64 || align == 2u64 || align == 4u64 || align == 8u64 || align == 16u64
                || align == 32u64 || align == 64u64) ==> res,
    )
)]
pub fn is_valid_pow2_align(align: u64) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_standard_pow2_aligns_valid(align);
    }
    align > 0 && (align & align.saturating_sub(1)) == 0
}

/// Validates that pointer `ptr` is non-null, `align` is a valid power of two,
/// `ptr` is aligned to `align`, and `[ptr, ptr + len)` does not wrap past `u64::MAX`.
/// Returns the exclusive end address `ptr + len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(end) => {
                    ptr > 0u64
                        && spec_is_valid_pow2_align(align)
                        && (ptr as int) % (align as int) == 0
                        && end as int == (ptr as int) + (len as int)
                        && (end as int) <= u64::MAX as int
                },
                Err(ExtentCoreError::NullOrZeroStackFrame) => ptr == 0u64,
                Err(ExtentCoreError::InvalidAlignment) => {
                    ptr > 0u64 && !spec_is_valid_pow2_align(align)
                },
                Err(ExtentCoreError::MisalignedPointer) => {
                    ptr > 0u64
                        && spec_is_valid_pow2_align(align)
                        && (ptr as int) % (align as int) != 0
                },
                Err(ExtentCoreError::ExtentOverflow) => {
                    ptr > 0u64
                        && spec_is_valid_pow2_align(align)
                        && (ptr as int) % (align as int) == 0
                        && (ptr as int) + (len as int) > u64::MAX as int
                },
                Err(_) => false,
            },
            res.is_ok() <==> (
                ptr > 0u64
                    && spec_is_valid_pow2_align(align)
                    && (ptr as int) % (align as int) == 0
                    && (ptr as int) + (len as int) <= u64::MAX as int
            ),
    )
)]
pub fn check_ptr_nonnull_aligned_nowrap(
    ptr: u64,
    len: u64,
    align: u64,
) -> Result<u64, ExtentCoreError> {
    if ptr == 0 {
        return Err(ExtentCoreError::NullOrZeroStackFrame);
    }
    if align == 0 || !is_valid_pow2_align(align) {
        return Err(ExtentCoreError::InvalidAlignment);
    }
    let rem = ptr % align;
    if rem != 0 {
        return Err(ExtentCoreError::MisalignedPointer);
    }
    match ptr.checked_add(len) {
        Some(end) => Ok(end),
        None => Err(ExtentCoreError::ExtentOverflow),
    }
}

/// Exact half-open interval disjointness check for non-inverted ranges
/// `[a_lo, a_hi)` and `[b_lo, b_hi)` (empty intervals are disjoint from every interval).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            a_lo <= a_hi,
            b_lo <= b_hi,
        ensures
            res <==> spec_half_open_disjoint(a_lo as int, a_hi as int, b_lo as int, b_hi as int),
    )
)]
pub fn half_open_ranges_disjoint(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_half_open_disjoint_iff(a_lo, a_hi, b_lo, b_hi);
    }
    a_lo == a_hi || b_lo == b_hi || a_hi <= b_lo || b_hi <= a_lo
}

/// Validates complete 3-region native call preflight geometry for:
/// - input region `[geom.rdi, geom.rdi + geom.rdx_len)` aligned to `geom.rdi_align`,
/// - output region `[geom.rsi, geom.rsi + geom.out_bytes)` aligned to `geom.rsi_align`,
/// - stack arena `[geom.rsp - geom.stack_bytes, geom.rsp + 8)`.
///
/// Proves that `Ok(())` implies all three regions are non-null, properly aligned,
/// non-wrapping within `u64`, and pairwise strictly disjoint across all three pairs
/// (`in ⊥ out`, `in ⊥ stack`, `out ⊥ stack`), so every integer address belongs to
/// at most one region and no address in any region is `0` or wraps `u64::MAX`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_three_region_geometry_valid(geom),
            res.is_ok() ==> (
                forall|addr: int| spec_three_region_membership_count(addr, geom) <= 1
            ),
            res.is_ok() ==> (
                forall|addr: int|
                    #[trigger] spec_in_any_three_region(addr, geom)
                        ==> (0 < addr && addr <= u64::MAX as int)
            ),
    )
)]
pub fn check_three_region_call_geometry(
    geom: ThreeRegionCallGeometry,
) -> Result<(), ExtentCoreError> {
    match check_ptr_nonnull_aligned_nowrap(geom.rdi, geom.rdx_len, geom.rdi_align) {
        Err(e) => Err(e),
        Ok(in_end) => match check_ptr_nonnull_aligned_nowrap(geom.rsi, geom.out_bytes, geom.rsi_align) {
            Err(e) => Err(e),
            Ok(out_end) => match checked_stack_arena_range(geom.rsp, geom.stack_bytes) {
                Err(e) => Err(e),
                Ok((stack_lo, stack_len)) => {
                    let stack_end = stack_lo.saturating_add(stack_len);

                    if !half_open_ranges_disjoint(geom.rdi, in_end, geom.rsi, out_end) {
                        return Err(ExtentCoreError::RegionOverlap);
                    }
                    if !half_open_ranges_disjoint(geom.rdi, in_end, stack_lo, stack_end) {
                        return Err(ExtentCoreError::RegionOverlap);
                    }
                    if !half_open_ranges_disjoint(geom.rsi, out_end, stack_lo, stack_end) {
                        return Err(ExtentCoreError::RegionOverlap);
                    }

                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_three_region_valid_implies_pointwise_safety(geom);
                    }

                    Ok(())
                }
            },
        },
    }
}
