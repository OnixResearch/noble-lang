//! Verus-verified `#![no_std]` Option B Export DAG Inductive-Block Membership,
//! `Quot.lift` `Eq` Constructor-Slice, `SEG_STR`/`SEG_NUM` Disjointness, and
//! Structure-Projection Eligibility Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// ASCII `#` prefix byte (`0x23`) used by canonical `SEG_NUM` display formatting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DELTA_NUM_PREFIX_BYTE: u8 = 0x23u8;

/// ASCII `.` separator byte (`0x2E`) forbidden inside any single name segment.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DELTA_DOT_BYTE: u8 = 0x2eu8;

/// Minimum printable ASCII byte (`0x20`, space).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DELTA_MIN_PRINTABLE_BYTE: u8 = 0x20u8;

/// ASCII DEL control byte (`0x7F`) forbidden inside name segments.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DELTA_DEL_BYTE: u8 = 0x7fu8;

/// ASCII `'0'` byte (`0x30`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASCII_DIGIT_ZERO: u8 = 0x30u8;

/// ASCII `'9'` byte (`0x39`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASCII_DIGIT_NINE: u8 = 0x39u8;

/// Closed enum classifying a declaration member inside an Option B JSON inductive block.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndBlockMemberKind {
    Ind,
    Ctor,
    Rec,
    NonInductive,
}

/// POD descriptor for a single member declaration in an Option B inductive block.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndBlockMemberDesc {
    pub kind: IndBlockMemberKind,
    pub name: u32,
    pub induct: u32,
    pub all_start: usize,
    pub all_len: usize,
    pub listed_in_parent_ctors: bool,
}

/// Fail-closed error codes returned by [`validate_ind_block_membership`] and
/// [`validate_quot_eq_single_ctor`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagSccCoreError {
    EmptyBlockTypes,
    MissingBlockTypeMember,
    IndNameNotInBlockTypes,
    IndAllMismatch,
    CtorInductNotInBlockTypes,
    CtorNotListedInParent,
    RecAllMismatch,
    AllSliceOutOfBounds,
    NonInductiveMember,
    InvalidEqCtorCount,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact slice membership predicate for `u32` name IDs.
pub open spec fn spec_contains_u32(haystack: Seq<u32>, needle: u32) -> bool {
    exists|k: int| #![trigger haystack[k]] 0 <= k < haystack.len() && haystack[k] == needle
}

/// Exact slice equality between `pool[start .. start + len]` and `expected`.
pub open spec fn spec_slice_eq_at(
    pool: Seq<u32>,
    start: int,
    len: int,
    expected: Seq<u32>,
) -> bool {
    0 <= start
        && len == expected.len()
        && start + len <= pool.len()
        && forall|k: int| #![trigger expected[k]] 0 <= k < len ==> pool[start + k] == expected[k]
}

/// Exact per-member inductive block agreement predicate (`[P0-1]`).
pub open spec fn spec_ind_block_member_valid(
    block_types: Seq<u32>,
    member: IndBlockMemberDesc,
    all_pool: Seq<u32>,
) -> bool {
    match member.kind {
        IndBlockMemberKind::Ind => {
            spec_contains_u32(block_types, member.name)
                && spec_slice_eq_at(
                    all_pool,
                    member.all_start as int,
                    member.all_len as int,
                    block_types,
                )
        },
        IndBlockMemberKind::Ctor => {
            spec_contains_u32(block_types, member.induct) && member.listed_in_parent_ctors
        },
        IndBlockMemberKind::Rec => {
            spec_slice_eq_at(
                all_pool,
                member.all_start as int,
                member.all_len as int,
                block_types,
            )
        },
        IndBlockMemberKind::NonInductive => false,
    }
}

/// Exact predicate that `ty_name` appears as an `Ind` member in `members`.
pub open spec fn spec_has_ind_member_with_name(
    members: Seq<IndBlockMemberDesc>,
    ty_name: u32,
) -> bool {
    exists|m: int| #![trigger members[m]]
        0 <= m < members.len()
        && members[m].kind == IndBlockMemberKind::Ind
        && members[m].name == ty_name
}

/// Complete inductive block membership & agreement predicate (`[P0-1]`):
/// - `block_types` is non-empty,
/// - every type in `block_types` has a matching `Ind` member in `members`,
/// - every `Ind` member has `name ∈ block_types` and `Ind.all == block_types`,
/// - every `Ctor` member has `Ctor.induct ∈ block_types` and is listed in its parent's `ctors`,
/// - every `Rec` member has `Rec.all == block_types`,
/// - zero `NonInductive` members are permitted.
pub open spec fn spec_ind_block_membership_valid(
    block_types: Seq<u32>,
    members: Seq<IndBlockMemberDesc>,
    all_pool: Seq<u32>,
) -> bool {
    block_types.len() > 0
        && (forall|t: int| #![trigger block_types[t]]
            0 <= t < block_types.len() ==>
                spec_has_ind_member_with_name(members, block_types[t]))
        && (forall|i: int| #![trigger members[i]]
            0 <= i < members.len() ==>
                spec_ind_block_member_valid(block_types, members[i], all_pool))
}

/// Exact ASCII digit predicate `'0'..='9'`.
pub open spec fn spec_is_ascii_digit(b: u8) -> bool {
    ASCII_DIGIT_ZERO <= b && b <= ASCII_DIGIT_NINE
}

/// Exact `#<ascii-digits>` pattern predicate matching canonical `SEG_NUM` formatting (`[P2-6]`).
pub open spec fn spec_is_hash_ascii_digits(seg: Seq<u8>) -> bool {
    seg.len() >= 2
        && seg[0] == DELTA_NUM_PREFIX_BYTE
        && forall|i: int| #![trigger seg[i]] 1 <= i < seg.len() ==> spec_is_ascii_digit(seg[i])
}

/// Exact `SEG_STR` validity predicate guaranteeing syntactic well-formedness and
/// strict disjointness from `SEG_NUM` (`#<ascii-digits>`) (`[P2-6]`).
pub open spec fn spec_is_valid_delta_str_segment(seg: Seq<u8>) -> bool {
    seg.len() > 0
        && (forall|i: int| #![trigger seg[i]]
            0 <= i < seg.len() ==>
                seg[i] != DELTA_DOT_BYTE
                    && seg[i] >= DELTA_MIN_PRINTABLE_BYTE
                    && seg[i] != DELTA_DEL_BYTE)
        && !spec_is_hash_ascii_digits(seg)
}

/// Proves that no accepted `SEG_STR` segment can ever match `#<ascii-digits>`,
/// guaranteeing injective `SEG_STR`/`SEG_NUM` canonical display and serialization (`[P2-6]`).
pub proof fn lemma_valid_str_seg_never_hash_digits(seg: Seq<u8>)
    requires
        spec_is_valid_delta_str_segment(seg),
    ensures
        !spec_is_hash_ascii_digits(seg),
        (seg.len() >= 2 && seg[0] == DELTA_NUM_PREFIX_BYTE) ==>
            exists|i: int| #![trigger seg[i]] 1 <= i < seg.len() && !spec_is_ascii_digit(seg[i]),
{
    if seg.len() >= 2 && seg[0] == DELTA_NUM_PREFIX_BYTE {
        assert(!spec_is_hash_ascii_digits(seg));
        if forall|i: int| #![trigger seg[i]] 1 <= i < seg.len() ==> spec_is_ascii_digit(seg[i]) {
            assert(spec_is_hash_ascii_digits(seg));
        }
    }
}

/// Exact structure-projection eligibility predicate (`[P2-5]`):
/// non-recursive, non-indexed, 1-constructor, non-mutual (`all_len == 1`),
/// non-nested (`num_nested == 0`) structure.
pub open spec fn spec_is_valid_struct_proj_target(
    is_rec: bool,
    num_indices: u64,
    ctors_len: usize,
    all_len: usize,
    num_nested: u64,
) -> bool {
    !is_rec
        && num_indices == 0u64
        && ctors_len == 1usize
        && all_len == 1usize
        && num_nested == 0u64
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_contains_u32(haystack@, needle),
))]
fn contains_u32(haystack: &[u32], needle: u32) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= haystack@.len(),
            forall|k: int| #![trigger haystack@[k]] 0 <= k < i ==> haystack@[k] != needle,
        decreases haystack@.len() - i,
    ))]
    while i < haystack.len() {
        if haystack[i] == needle {
            return true;
        }
        i = i.saturating_add(1);
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_slice_eq_at(pool@, start as int, len as int, expected@),
        match res {
            Ok(()) => spec_slice_eq_at(pool@, start as int, len as int, expected@),
            Err(DagSccCoreError::AllSliceOutOfBounds) =>
                (start as int) + (len as int) > pool@.len(),
            Err(DagSccCoreError::IndAllMismatch) =>
                (start as int) + (len as int) <= pool@.len()
                && !spec_slice_eq_at(pool@, start as int, len as int, expected@),
            Err(_) => false,
        },
))]
fn check_slice_eq_at(
    pool: &[u32],
    start: usize,
    len: usize,
    expected: &[u32],
) -> Result<(), DagSccCoreError> {
    let pool_len = pool.len();
    if len > pool_len || start > pool_len - len {
        return Err(DagSccCoreError::AllSliceOutOfBounds);
    }
    if len != expected.len() {
        return Err(DagSccCoreError::IndAllMismatch);
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= len,
            pool_len == pool@.len(),
            len == expected@.len(),
            (start as int) + (len as int) <= pool_len as int,
            forall|j: int| #![trigger expected@[j]]
                0 <= j < k ==> pool@[(start as int) + j] == expected@[j],
        decreases len - k,
    ))]
    while k < len {
        let pool_idx = start + k;
        if pool[pool_idx] != expected[k] {
            return Err(DagSccCoreError::IndAllMismatch);
        }
        k = k + 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_has_ind_member_with_name(members@, ty_name),
))]
fn has_ind_member_with_name(members: &[IndBlockMemberDesc], ty_name: u32) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= members@.len(),
            forall|m: int| #![trigger members@[m]]
                0 <= m < i ==> !(members@[m].kind == IndBlockMemberKind::Ind && members@[m].name == ty_name),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let m = &members[i];
        if matches!(m.kind, IndBlockMemberKind::Ind) && m.name == ty_name {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Validates Option B inductive block membership & SCC agreement (`[P0-1]`):
/// - `block_types` is non-empty,
/// - every type in `block_types` is present as an `Ind` member in `members`,
/// - every `Ind` member satisfies `name ∈ block_types` and `Ind.all == block_types`,
/// - every `Ctor` member satisfies `Ctor.induct ∈ block_types` and is listed in parent `ctors`,
/// - every `Rec` member satisfies `Rec.all == block_types`,
/// - zero non-inductive declarations appear in the block.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_ind_block_membership_valid(block_types@, members@, all_pool@),
))]
pub fn validate_ind_block_membership(
    block_types: &[u32],
    members: &[IndBlockMemberDesc],
    all_pool: &[u32],
) -> Result<(), DagSccCoreError> {
    if block_types.is_empty() {
        return Err(DagSccCoreError::EmptyBlockTypes);
    }

    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            block_types@.len() > 0,
            0 <= t <= block_types@.len(),
            forall|k: int| #![trigger block_types@[k]]
                0 <= k < t ==> spec_has_ind_member_with_name(members@, block_types@[k]),
        decreases block_types@.len() - t,
    ))]
    while t < block_types.len() {
        if !has_ind_member_with_name(members, block_types[t]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let k = t as int;
                assert(0 <= k < block_types@.len());
                assert(!spec_has_ind_member_with_name(members@, block_types@[k]));
            }
            return Err(DagSccCoreError::MissingBlockTypeMember);
        }
        t = t + 1;
    }

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            block_types@.len() > 0,
            0 <= i <= members@.len(),
            forall|k: int| #![trigger block_types@[k]]
                0 <= k < block_types@.len() ==>
                    spec_has_ind_member_with_name(members@, block_types@[k]),
            forall|j: int| #![trigger members@[j]]
                0 <= j < i ==>
                    spec_ind_block_member_valid(block_types@, members@[j], all_pool@),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let IndBlockMemberDesc {
            kind,
            name,
            induct,
            all_start,
            all_len,
            listed_in_parent_ctors,
        } = members[i];
        match kind {
            IndBlockMemberKind::Ind => {
                if !contains_u32(block_types, name) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!spec_ind_block_member_valid(block_types@, members@[i as int], all_pool@));
                    }
                    return Err(DagSccCoreError::IndNameNotInBlockTypes);
                }
                match check_slice_eq_at(all_pool, all_start, all_len, block_types) {
                    Ok(()) => {}
                    Err(e) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(!spec_ind_block_member_valid(block_types@, members@[i as int], all_pool@));
                        }
                        return Err(e);
                    }
                }
            }
            IndBlockMemberKind::Ctor => {
                if !contains_u32(block_types, induct) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!spec_ind_block_member_valid(block_types@, members@[i as int], all_pool@));
                    }
                    return Err(DagSccCoreError::CtorInductNotInBlockTypes);
                }
                if !listed_in_parent_ctors {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!spec_ind_block_member_valid(block_types@, members@[i as int], all_pool@));
                    }
                    return Err(DagSccCoreError::CtorNotListedInParent);
                }
            }
            IndBlockMemberKind::Rec => {
                match check_slice_eq_at(all_pool, all_start, all_len, block_types) {
                    Ok(()) => {}
                    Err(DagSccCoreError::AllSliceOutOfBounds) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(!spec_ind_block_member_valid(block_types@, members@[i as int], all_pool@));
                        }
                        return Err(DagSccCoreError::AllSliceOutOfBounds);
                    }
                    Err(_) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(!spec_ind_block_member_valid(block_types@, members@[i as int], all_pool@));
                        }
                        return Err(DagSccCoreError::RecAllMismatch);
                    }
                }
            }
            IndBlockMemberKind::NonInductive => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(!spec_ind_block_member_valid(block_types@, members@[i as int], all_pool@));
                }
                return Err(DagSccCoreError::NonInductiveMember);
            }
        }
        i = i.saturating_add(1);
    }

    Ok(())
}

/// Validates that `Eq` in `Quot.lift` has exactly one constructor and returns it
/// with total panic-freedom (`[P1-4]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> eq_ctors@.len() == 1,
        match res {
            Ok(ctor) => eq_ctors@.len() == 1 && ctor == eq_ctors@[0],
            Err(DagSccCoreError::InvalidEqCtorCount) => eq_ctors@.len() != 1,
            Err(_) => false,
        },
))]
pub fn validate_quot_eq_single_ctor(eq_ctors: &[u32]) -> Result<u32, DagSccCoreError> {
    if eq_ctors.len() != 1 {
        return Err(DagSccCoreError::InvalidEqCtorCount);
    }
    Ok(eq_ctors[0])
}

/// Validates a `SEG_STR` name segment in Option B / `NLD1` exports, proving
/// well-formedness and strict disjointness from `SEG_NUM` (`#<ascii-digits>`) (`[P2-6]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_valid_delta_str_segment(seg@),
        res ==> !spec_is_hash_ascii_digits(seg@),
))]
pub fn is_valid_delta_str_segment(seg: &[u8]) -> bool {
    if seg.is_empty() {
        return false;
    }
    let starts_with_hash = seg[0] == DELTA_NUM_PREFIX_BYTE;
    let mut all_rest_ascii_digits = seg.len() >= 2 && starts_with_hash;

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            seg@.len() > 0,
            0 <= i <= seg@.len(),
            starts_with_hash == (seg@[0] == DELTA_NUM_PREFIX_BYTE),
            forall|k: int| #![trigger seg@[k]]
                0 <= k < i ==>
                    seg@[k] != DELTA_DOT_BYTE
                        && seg@[k] >= DELTA_MIN_PRINTABLE_BYTE
                        && seg@[k] != DELTA_DEL_BYTE,
            all_rest_ascii_digits <==> (
                seg@.len() >= 2
                && seg@[0] == DELTA_NUM_PREFIX_BYTE
                && forall|k: int| #![trigger seg@[k]] 1 <= k < i ==> spec_is_ascii_digit(seg@[k])
            ),
        decreases seg@.len() - i,
    ))]
    while i < seg.len() {
        let b = seg[i];
        if b == DELTA_DOT_BYTE || b < DELTA_MIN_PRINTABLE_BYTE || b == DELTA_DEL_BYTE {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!(seg@[i as int] != DELTA_DOT_BYTE
                    && seg@[i as int] >= DELTA_MIN_PRINTABLE_BYTE
                    && seg@[i as int] != DELTA_DEL_BYTE));
            }
            return false;
        }
        if i >= 1 && (b < ASCII_DIGIT_ZERO || b > ASCII_DIGIT_NINE) {
            all_rest_ascii_digits = false;
        }
        i = i.saturating_add(1);
    }

    if all_rest_ascii_digits {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_is_hash_ascii_digits(seg@));
        }
        return false;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_valid_str_seg_never_hash_digits(seg@);
    }
    true
}

/// Validates structure-projection (`KExpr::Proj` & structure eta/reduction) eligibility (`[P2-5]`):
/// non-recursive (`!is_rec`), non-indexed (`num_indices == 0`), 1-constructor (`ctors_len == 1`),
/// non-mutual (`all_len == 1`), and non-nested (`num_nested == 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_valid_struct_proj_target(
            is_rec,
            num_indices,
            ctors_len,
            all_len,
            num_nested,
        ),
        res ==> (!is_rec && all_len == 1usize && num_nested == 0u64),
))]
pub fn is_valid_struct_proj_target(
    is_rec: bool,
    num_indices: u64,
    ctors_len: usize,
    all_len: usize,
    num_nested: u64,
) -> bool {
    !is_rec && num_indices == 0u64 && ctors_len == 1usize && all_len == 1usize && num_nested == 0u64
}
