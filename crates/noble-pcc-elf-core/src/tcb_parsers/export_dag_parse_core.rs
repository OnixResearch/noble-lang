//! Verus-verified Pure `#![no_std]` Zero-Dependency `ExportDag` / `leanexport` NDJSON
//! Record Validator & Canonical Structural Core (`r[TCBGLUE-PARSE-01]`).
//!
//! Guarantees proven by Verus (`--no-cheating`):
//! - Canonical `NatVal` decimal validation (rejects empty, non-digit, and leading-zero literals).
//! - Exact `SEG_STR` vs `SEG_NUM` disjointness: rejects empty segments, `.`, control chars,
//!   and `#<digits>` strings that could collide with rendered `SEG_NUM` identifiers.
//! - Duplicate export-ID rejection and strict prior-definition ordering for parent references
//!   (eliminates forward/cyclic references in `ExportNameArena`, level tables, and expr DAGs).
//! - Bounded NDJSON line length (`<= 16 MiB`), bounded JSON nesting depth (`<= 64`), strict
//!   64-char hex digest decoding, and zero-trailing-token line validation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::strict_json_core::spec_is_json_ws;
use super::strict_json_core::{
    check_json_depth, check_json_eof, decode_hex_nibble, skip_json_ws,
    StrictJsonCoreError,
};

/// Hard upper bound on NDJSON object/array nesting depth (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPORT_DAG_MAX_JSON_DEPTH: usize = 64;

/// Hard upper bound on any single NDJSON record line (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPORT_DAG_MAX_LINE_BYTES: usize = 16 * 1024 * 1024;

/// Canonical Lean name segment kind tags (parity with `option_b_dag.rs`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPORT_SEG_ANON: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPORT_SEG_STR: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPORT_SEG_NUM: u8 = 2;

/// Closed fail-closed error enum for `ExportDag` NDJSON parsing and structural validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportDagParseCoreError {
    LineTooLong,
    JsonDepthExceeded,
    DuplicateId,
    OutOfOrderParentRef,
    InvalidNatVal,
    InvalidStrSegment,
    TrailingTokens,
    InvalidHexDigest,
    InvalidRecordEnvelope,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for canonical `NatVal` decimal bytes: non-empty ASCII digits,
/// zero leading `'0'` when length > 1.
pub open spec fn spec_is_canonical_nat_val(bytes: Seq<u8>) -> bool {
    bytes.len() > 0
        && (forall|i: int| 0 <= i < bytes.len() ==> (0x30u8 <= #[trigger] bytes[i] && bytes[i] <= 0x39u8))
        && !(bytes.len() > 1 && bytes[0] == 0x30u8)
}

/// Pure spec predicate for a `#<digits>` string that would collide with `SEG_NUM` rendering.
pub open spec fn spec_is_hash_digits_collision(bytes: Seq<u8>) -> bool {
    bytes.len() >= 2
        && bytes[0] == 0x23u8
        && (forall|i: int| 1 <= i < bytes.len() ==> (0x30u8 <= #[trigger] bytes[i] && bytes[i] <= 0x39u8))
}

/// Pure spec predicate for a valid `SEG_STR` Lean name segment.
pub open spec fn spec_is_valid_export_str_segment(bytes: Seq<u8>) -> bool {
    bytes.len() > 0
        && (forall|i: int| 0 <= i < bytes.len() ==> {
            let b = #[trigger] bytes[i];
            b >= 0x20u8 && b != 0x7fu8 && b != 0x2eu8
        })
        && !spec_is_hash_digits_collision(bytes)
}

/// Pure spec predicate that every export ID in `ids` is unique and every non-zero
/// `parent_ids[i]` appeared at some strictly earlier index `k < i`.
pub open spec fn spec_valid_export_id_order(ids: Seq<u64>, parent_ids: Seq<u64>) -> bool {
    ids.len() == parent_ids.len()
        && (forall|a: int, b: int| 0 <= a < b && b < ids.len() ==> ids[a] != ids[b])
        && (forall|i: int| 0 <= i < ids.len() ==>
            parent_ids[i] == 0u64
                || (exists|k: int| 0 <= k < i && ids[k] == parent_ids[i]))
}

/// Proves `SEG_STR` vs `SEG_NUM` disjointness: no valid `SEG_STR` segment can ever
/// collide with a rendered `SEG_NUM` token (`#<digits>`).
pub proof fn lemma_export_seg_str_disjoint_from_seg_num(bytes: Seq<u8>)
    requires
        spec_is_valid_export_str_segment(bytes),
    ensures
        !spec_is_hash_digits_collision(bytes),
{
}

/// Proves that canonical `NatVal` rejects empty strings and multi-digit leading-zero strings.
pub proof fn lemma_nat_val_rejects_empty_and_leading_zero(bytes: Seq<u8>)
    requires
        bytes.len() == 0 || (bytes.len() > 1 && bytes[0] == 0x30u8),
    ensures
        !spec_is_canonical_nat_val(bytes),
{
}

} // verus!

/// Return `true` iff `bytes` is a canonical decimal `NatVal` (non-empty, ASCII digits only,
/// no leading `'0'` when length > 1).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_canonical_nat_val(bytes@),
))]
pub fn is_canonical_nat_val_bytes(bytes: &[u8]) -> bool {
    if bytes.len() == 0 {
        return false;
    }
    if bytes.len() > 1 && bytes[0] == 0x30u8 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
            bytes@.len() > 0,
            !(bytes@.len() > 1 && bytes@[0] == 0x30u8),
            forall|k: int| 0 <= k < i as int ==> (0x30u8 <= #[trigger] bytes@[k] && bytes@[k] <= 0x39u8),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b < 0x30u8 || b > 0x39u8 {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Validate a `NatVal` byte slice, failing closed with `InvalidNatVal`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_canonical_nat_val(bytes@),
        res.is_err() ==> res == Err(ExportDagParseCoreError::InvalidNatVal),
))]
pub fn validate_nat_val_bytes(bytes: &[u8]) -> Result<(), ExportDagParseCoreError> {
    if !is_canonical_nat_val_bytes(bytes) {
        return Err(ExportDagParseCoreError::InvalidNatVal);
    }
    Ok(())
}

/// Validate a `SEG_STR` Lean name segment, rejecting empty, `.`, control chars,
/// DEL (`0x7f`), and `#<digits>` collisions with `SEG_NUM`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_valid_export_str_segment(bytes@),
        res.is_err() ==> res == Err(ExportDagParseCoreError::InvalidStrSegment),
))]
pub fn validate_export_str_segment(bytes: &[u8]) -> Result<(), ExportDagParseCoreError> {
    if bytes.len() == 0 {
        return Err(ExportDagParseCoreError::InvalidStrSegment);
    }
    let mut i: usize = 0;
    let mut all_tail_digits: bool = bytes.len() >= 2 && bytes[0] == 0x23u8;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
            bytes@.len() > 0,
            forall|k: int| 0 <= k < i as int ==> {
                let c = #[trigger] bytes@[k];
                c >= 0x20u8 && c != 0x7fu8 && c != 0x2eu8
            },
            all_tail_digits <==> (
                bytes@.len() >= 2
                    && bytes@[0] == 0x23u8
                    && (forall|k: int| 1 <= k < i as int ==> (0x30u8 <= #[trigger] bytes@[k] && bytes@[k] <= 0x39u8))
            ),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b < 0x20u8 || b == 0x7fu8 || b == 0x2eu8 {
            return Err(ExportDagParseCoreError::InvalidStrSegment);
        }
        if i >= 1 && (b < 0x30u8 || b > 0x39u8) {
            all_tail_digits = false;
        }
        i = i + 1;
    }
    if all_tail_digits {
        return Err(ExportDagParseCoreError::InvalidStrSegment);
    }
    Ok(())
}

/// Validate NDJSON record line length against `EXPORT_DAG_MAX_LINE_BYTES` (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> line@.len() <= EXPORT_DAG_MAX_LINE_BYTES,
        res.is_err() ==> res == Err(ExportDagParseCoreError::LineTooLong),
))]
pub fn validate_ndjson_line_len(line: &[u8]) -> Result<(), ExportDagParseCoreError> {
    if line.len() > EXPORT_DAG_MAX_LINE_BYTES {
        return Err(ExportDagParseCoreError::LineTooLong);
    }
    Ok(())
}

/// Enforce `ExportDag` JSON container nesting depth (`depth <= EXPORT_DAG_MAX_JSON_DEPTH`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => depth < EXPORT_DAG_MAX_JSON_DEPTH && next == depth + 1,
            Err(ExportDagParseCoreError::JsonDepthExceeded) => depth >= EXPORT_DAG_MAX_JSON_DEPTH,
            Err(_) => false,
        }
))]
pub fn check_export_json_depth(depth: usize) -> Result<usize, ExportDagParseCoreError> {
    match check_json_depth(depth, EXPORT_DAG_MAX_JSON_DEPTH) {
        Ok(next) => Ok(next),
        Err(StrictJsonCoreError::DepthExceeded) => Err(ExportDagParseCoreError::JsonDepthExceeded),
        Err(_) => Err(ExportDagParseCoreError::JsonDepthExceeded),
    }
}

/// Verify that an NDJSON record has zero trailing tokens past `pos` (only whitespace allowed).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= line@.len(),
    ensures
        res.is_ok() <==> (forall|k: int| pos as int <= k < line@.len() ==> spec_is_json_ws(#[trigger] line@[k])),
        res.is_err() ==> res == Err(ExportDagParseCoreError::TrailingTokens),
))]
pub fn check_ndjson_record_eof(line: &[u8], pos: usize) -> Result<(), ExportDagParseCoreError> {
    match check_json_eof(line, pos) {
        Ok(()) => Ok(()),
        Err(_) => Err(ExportDagParseCoreError::TrailingTokens),
    }
}

/// Verify an NDJSON record envelope begins with `'{'` (after whitespace) and ends cleanly.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(start) => {
                line@.len() <= EXPORT_DAG_MAX_LINE_BYTES
                    && start < line@.len()
                    && line@[start as int] == 0x7bu8
            },
            Err(_) => true,
        }
))]
pub fn validate_ndjson_record_envelope(line: &[u8]) -> Result<usize, ExportDagParseCoreError> {
    validate_ndjson_line_len(line)?;
    let start = skip_json_ws(line, 0);
    if start >= line.len() || line[start] != 0x7bu8 {
        return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
    }
    Ok(start)
}

/// Fail-closed check for binding a fresh export ID into dense/sparse tables.
/// Returns `Ok(true)` iff the ID appends contiguously to the dense vector (`export_id == dense_len && !has_sparse`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(is_dense) => !already_exists && (is_dense <==> (export_id == dense_len as u64 && !has_sparse)),
            Err(ExportDagParseCoreError::DuplicateId) => already_exists,
            Err(_) => false,
        }
))]
pub fn check_export_id_insert(
    export_id: u64,
    dense_len: usize,
    has_sparse: bool,
    already_exists: bool,
) -> Result<bool, ExportDagParseCoreError> {
    if already_exists {
        return Err(ExportDagParseCoreError::DuplicateId);
    }
    Ok(export_id == (dense_len as u64) && !has_sparse)
}

/// Enforce strict topological parent reference ordering: rejects self-loops (`parent == child`
/// for non-zero `child`) and undefined / out-of-order parents (`!parent_defined`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => parent_defined && !(child_id != 0u64 && parent_id == child_id),
            Err(ExportDagParseCoreError::OutOfOrderParentRef) => {
                !parent_defined || (child_id != 0u64 && parent_id == child_id)
            },
            Err(_) => false,
        }
))]
pub fn check_parent_ref_strictly_prior(
    child_id: u64,
    parent_id: u64,
    parent_defined: bool,
) -> Result<(), ExportDagParseCoreError> {
    if !parent_defined {
        return Err(ExportDagParseCoreError::OutOfOrderParentRef);
    }
    if child_id != 0u64 && parent_id == child_id {
        return Err(ExportDagParseCoreError::OutOfOrderParentRef);
    }
    Ok(())
}

/// Batch validator proving that a sequence of `(ids[i], parent_ids[i])` export records has
/// zero duplicate IDs and every non-zero parent ID was declared strictly earlier (`k < i`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => spec_valid_export_id_order(ids@, parent_ids@),
            Err(_) => !spec_valid_export_id_order(ids@, parent_ids@),
        }
))]
pub fn validate_export_id_table_order(
    ids: &[u64],
    parent_ids: &[u64],
) -> Result<(), ExportDagParseCoreError> {
    if ids.len() != parent_ids.len() {
        return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
    }
    let n = ids.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == ids@.len(),
            n == parent_ids@.len(),
            0 <= i <= n,
            forall|a: int, b: int| 0 <= a < b && b < i as int ==> ids@[a] != ids@[b],
            forall|m: int| 0 <= m < i as int ==>
                parent_ids@[m] == 0u64
                    || (exists|k: int| 0 <= k < m && ids@[k] == parent_ids@[m]),
        decreases n - i,
    ))]
    while i < n {
        let cur_id = ids[i];
        let par_id = parent_ids[i];
        let mut found_parent = par_id == 0u64;
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == ids@.len(),
                n == parent_ids@.len(),
                0 <= i < n,
                cur_id == ids@[i as int],
                par_id == parent_ids@[i as int],
                0 <= k <= i,
                forall|a: int| 0 <= a < k as int ==> ids@[a] != cur_id,
                found_parent <==> (par_id == 0u64 || (exists|p: int| 0 <= p < k as int && ids@[p] == par_id)),
            decreases i - k,
        ))]
        while k < i {
            if ids[k] == cur_id {
                return Err(ExportDagParseCoreError::DuplicateId);
            }
            if ids[k] == par_id {
                found_parent = true;
            }
            k = k + 1;
        }
        if !found_parent {
            return Err(ExportDagParseCoreError::OutOfOrderParentRef);
        }
        i = i + 1;
    }
    Ok(())
}

/// Strictly decode a 64-character ASCII hex digest into `[u8; 32]` in `#![no_std]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_out) => hex@.len() == 64,
            Err(ExportDagParseCoreError::InvalidHexDigest) => true,
            Err(_) => false,
        }
))]
pub fn decode_hex32_nostd(hex: &[u8]) -> Result<[u8; 32], ExportDagParseCoreError> {
    if hex.len() != 64 {
        return Err(ExportDagParseCoreError::InvalidHexDigest);
    }
    let mut out = [0u8; 32];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hex@.len() == 64,
            0 <= i <= 32,
        decreases 32 - i,
    ))]
    while i < 32 {
        let hi = match decode_hex_nibble(hex[i * 2]) {
            Ok(v) => v,
            Err(_) => return Err(ExportDagParseCoreError::InvalidHexDigest),
        };
        let lo = match decode_hex_nibble(hex[i * 2 + 1]) {
            Ok(v) => v,
            Err(_) => return Err(ExportDagParseCoreError::InvalidHexDigest),
        };
        out[i] = (hi << 4u8) | lo;
        i = i + 1;
    }
    Ok(out)
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for pairwise-distinct `u32` universe level parameter IDs.
pub open spec fn spec_level_params_unique(lps: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a < b && b < lps.len() ==> lps[a] != lps[b]
}

/// Pure spec predicate matching the exact 3 permitted Lean 4.35 axiom ASCII names and bitmasks.
pub open spec fn spec_export_axiom_bit(name: Seq<u8>) -> u8 {
    if name == seq![0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x78u8, 0x74u8] {
        1u8
    } else if name == seq![
        0x43u8, 0x6cu8, 0x61u8, 0x73u8, 0x73u8, 0x69u8, 0x63u8, 0x61u8, 0x6cu8, 0x2eu8,
        0x63u8, 0x68u8, 0x6fu8, 0x69u8, 0x63u8, 0x65u8,
    ] {
        2u8
    } else if name == seq![
        0x51u8, 0x75u8, 0x6fu8, 0x74u8, 0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8,
    ] {
        4u8
    } else {
        0u8
    }
}

/// Pure spec predicate for exact 32-byte digest equality.
pub open spec fn spec_digest32_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == 32 && b.len() == 32
        && (forall|i: int| 0 <= i < 32 ==> #[trigger] a[i] == b[i])
}

/// Pure spec predicate for valid `ExportDag` declaration kind, safety, value policy, and monomorphic binding.
///
/// `decl_kind_tag`: `0=Axiom`, `1=Def`, `2=Thm`, `3=Opaque`, `4=Quot`, `5=Ind`, `6=Ctor`, `7=Rec`.
pub open spec fn spec_export_decl_kind_binding_ok(
    decl_kind_tag: u8,
    is_unsafe: bool,
    safety_is_safe: bool,
    has_value_expr: bool,
    level_params_len: usize,
    require_monomorphic: bool,
) -> bool {
    !is_unsafe
        && decl_kind_tag <= 7u8
        && (!require_monomorphic || level_params_len == 0usize)
        && if decl_kind_tag == 1u8 {
            safety_is_safe && has_value_expr
        } else if decl_kind_tag == 2u8 || decl_kind_tag == 3u8 {
            has_value_expr
        } else {
            !has_value_expr
        }
}

/// Exact axiom name & transitive type-digest pin predicate (`r[SL1-CIC-AXIOM-PIN]`):
/// requires BOTH a permitted canonical axiom name AND exact transitive type-digest match.
pub open spec fn spec_axiom_name_and_type_pin_sound(
    is_permitted_name: bool,
    type_digest_matches_pinned_spec: bool,
) -> bool {
    is_permitted_name && type_digest_matches_pinned_spec
}

/// Universal refutation lemma proving `axiom propext : False` (permitted name with mismatched
/// type digest) and any unpermitted axiom name are ALWAYS rejected.
pub proof fn lemma_refutation_forged_permitted_axiom_type()
    ensures
        !spec_axiom_name_and_type_pin_sound(true, false),
        forall|type_digest_matches_pinned_spec: bool|
            !#[trigger] spec_axiom_name_and_type_pin_sound(false, type_digest_matches_pinned_spec),
{
}

} // verus!

/// Verus-verified acyclic child reference check for `ExportDag` level and expression DAG nodes.
///
/// Rejects dangling references (`!child_defined`) and self-cycles (`node_id != 0 && child_ref_id == node_id`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (child_defined && !(node_id != 0u64 && child_ref_id == node_id)),
        res.is_err() ==> res == Err(ExportDagParseCoreError::OutOfOrderParentRef),
))]
pub fn check_export_dag_node_acyclic_ref(
    node_id: u64,
    child_ref_id: u64,
    child_defined: bool,
) -> Result<(), ExportDagParseCoreError> {
    if !child_defined {
        return Err(ExportDagParseCoreError::OutOfOrderParentRef);
    }
    if node_id != 0u64 && child_ref_id == node_id {
        return Err(ExportDagParseCoreError::OutOfOrderParentRef);
    }
    Ok(())
}

/// Verus-verified `ExportDag` declaration kind, safety, value-presence policy, and monomorphic
/// binding validator.
///
/// `decl_kind_tag`: `0=Axiom`, `1=Def`, `2=Thm`, `3=Opaque`, `4=Quot`, `5=Ind`, `6=Ctor`, `7=Rec`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_export_decl_kind_binding_ok(
            decl_kind_tag,
            is_unsafe,
            safety_is_safe,
            has_value_expr,
            level_params_len,
            require_monomorphic,
        ),
        res.is_err() ==> res == Err(ExportDagParseCoreError::InvalidRecordEnvelope),
))]
pub fn check_export_dag_decl_kind_and_binding(
    decl_kind_tag: u8,
    is_unsafe: bool,
    safety_is_safe: bool,
    has_value_expr: bool,
    level_params_len: usize,
    require_monomorphic: bool,
) -> Result<(), ExportDagParseCoreError> {
    if is_unsafe || decl_kind_tag > 7u8 {
        return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
    }
    if require_monomorphic && level_params_len != 0usize {
        return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
    }
    if decl_kind_tag == 1u8 {
        if !safety_is_safe || !has_value_expr {
            return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
        }
    } else if decl_kind_tag == 2u8 || decl_kind_tag == 3u8 {
        if !has_value_expr {
            return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
        }
    } else if has_value_expr {
        return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
    }
    Ok(())
}

/// Verus-verified universe level parameter count bound and pairwise uniqueness check.
///
/// Guarantees `level_params.len() <= max_level_params` and zero duplicate universe parameter IDs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(count) =>
                level_params@.len() <= max_level_params
                && spec_level_params_unique(level_params@)
                && count == level_params@.len(),
            Err(ExportDagParseCoreError::JsonDepthExceeded) => level_params@.len() > max_level_params,
            Err(ExportDagParseCoreError::DuplicateId) =>
                level_params@.len() <= max_level_params && !spec_level_params_unique(level_params@),
            Err(_) => false,
        },
))]
pub fn check_export_dag_level_param_count_and_unique(
    level_params: &[u32],
    max_level_params: usize,
) -> Result<usize, ExportDagParseCoreError> {
    let n = level_params.len();
    if n > max_level_params {
        return Err(ExportDagParseCoreError::JsonDepthExceeded);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == level_params@.len(),
            n <= max_level_params,
            0 <= i <= n,
            forall|a: int, b: int| 0 <= a < b && b < i as int ==> level_params@[a] != level_params@[b],
        decreases n - i,
    ))]
    while i < n {
        let cur = level_params[i];
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == level_params@.len(),
                n <= max_level_params,
                0 <= i < n,
                cur == level_params@[i as int],
                0 <= j <= i,
                forall|a: int| 0 <= a < j as int ==> level_params@[a] != cur,
            decreases i - j,
        ))]
        while j < i {
            if level_params[j] == cur {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(0 <= j < i && i < level_params@.len());
                    assert(level_params@[j as int] == level_params@[i as int]);
                    assert(!spec_level_params_unique(level_params@));
                }
                return Err(ExportDagParseCoreError::DuplicateId);
            }
            j = j + 1;
        }
        i = i + 1;
    }
    Ok(n)
}

/// Verus-verified Option B axiom whitelist & 32-byte Merkle digest pin check.
///
/// Admits ONLY the 3 canonical Lean 4.35 axioms (`propext` -> `1`, `Classical.choice` -> `2`,
/// `Quot.sound` -> `4`) AND verifies exact 32-byte equality `actual_digest == pinned_digest`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(bit) =>
                spec_export_axiom_bit(axiom_name_bytes@) != 0u8
                && bit == spec_export_axiom_bit(axiom_name_bytes@)
                && spec_digest32_eq(actual_digest@, pinned_digest@),
            Err(ExportDagParseCoreError::InvalidRecordEnvelope) =>
                spec_export_axiom_bit(axiom_name_bytes@) == 0u8,
            Err(ExportDagParseCoreError::InvalidHexDigest) =>
                spec_export_axiom_bit(axiom_name_bytes@) != 0u8
                && !spec_digest32_eq(actual_digest@, pinned_digest@),
            Err(_) => false,
        },
))]
pub fn check_export_dag_axiom_whitelist_complete(
    axiom_name_bytes: &[u8],
    actual_digest: &[u8; 32],
    pinned_digest: &[u8; 32],
) -> Result<u8, ExportDagParseCoreError> {
    let bit: u8 = if axiom_name_bytes.len() == 7usize
        && axiom_name_bytes[0] == 0x70u8
        && axiom_name_bytes[1] == 0x72u8
        && axiom_name_bytes[2] == 0x6fu8
        && axiom_name_bytes[3] == 0x70u8
        && axiom_name_bytes[4] == 0x65u8
        && axiom_name_bytes[5] == 0x78u8
        && axiom_name_bytes[6] == 0x74u8
    {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(axiom_name_bytes@ =~= seq![0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x78u8, 0x74u8]);
        }
        1u8
    } else if axiom_name_bytes.len() == 16usize
        && axiom_name_bytes[0] == 0x43u8
        && axiom_name_bytes[1] == 0x6cu8
        && axiom_name_bytes[2] == 0x61u8
        && axiom_name_bytes[3] == 0x73u8
        && axiom_name_bytes[4] == 0x73u8
        && axiom_name_bytes[5] == 0x69u8
        && axiom_name_bytes[6] == 0x63u8
        && axiom_name_bytes[7] == 0x61u8
        && axiom_name_bytes[8] == 0x6cu8
        && axiom_name_bytes[9] == 0x2eu8
        && axiom_name_bytes[10] == 0x63u8
        && axiom_name_bytes[11] == 0x68u8
        && axiom_name_bytes[12] == 0x6fu8
        && axiom_name_bytes[13] == 0x69u8
        && axiom_name_bytes[14] == 0x63u8
        && axiom_name_bytes[15] == 0x65u8
    {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(axiom_name_bytes@ =~= seq![
                0x43u8, 0x6cu8, 0x61u8, 0x73u8, 0x73u8, 0x69u8, 0x63u8, 0x61u8, 0x6cu8, 0x2eu8,
                0x63u8, 0x68u8, 0x6fu8, 0x69u8, 0x63u8, 0x65u8,
            ]);
        }
        2u8
    } else if axiom_name_bytes.len() == 10usize
        && axiom_name_bytes[0] == 0x51u8
        && axiom_name_bytes[1] == 0x75u8
        && axiom_name_bytes[2] == 0x6fu8
        && axiom_name_bytes[3] == 0x74u8
        && axiom_name_bytes[4] == 0x2eu8
        && axiom_name_bytes[5] == 0x73u8
        && axiom_name_bytes[6] == 0x6fu8
        && axiom_name_bytes[7] == 0x75u8
        && axiom_name_bytes[8] == 0x6eu8
        && axiom_name_bytes[9] == 0x64u8
    {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(axiom_name_bytes@ =~= seq![
                0x51u8, 0x75u8, 0x6fu8, 0x74u8, 0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8,
            ]);
        }
        4u8
    } else {
        return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
    };

    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            bit != 0u8,
            bit == spec_export_axiom_bit(axiom_name_bytes@),
            forall|k: int| 0 <= k < i as int ==> #[trigger] actual_digest@[k] == pinned_digest@[k],
        decreases 32 - i,
    ))]
    while i < 32usize {
        if actual_digest[i] != pinned_digest[i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(0 <= (i as int) < 32);
                assert(actual_digest@[i as int] != pinned_digest@[i as int]);
                assert(!spec_digest32_eq(actual_digest@, pinned_digest@));
            }
            return Err(ExportDagParseCoreError::InvalidHexDigest);
        }
        i = i + 1;
    }
    Ok(bit)
}

/// Verus-verified axiom name & transitive type-digest pin guard (`r[SL1-CIC-AXIOM-PIN]`).
///
/// Proves exact biconditional `res.is_ok() <==> (is_permitted_name && type_digest_matches_pinned_spec)`,
/// universally rejecting forged permitted-name axioms such as `axiom propext : False`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_axiom_name_and_type_pin_sound(
            is_permitted_name,
            type_digest_matches_pinned_spec,
        ),
        !is_permitted_name ==> res == Err(ExportDagParseCoreError::InvalidRecordEnvelope),
        (is_permitted_name && !type_digest_matches_pinned_spec)
            ==> res == Err(ExportDagParseCoreError::InvalidHexDigest),
))]
pub const fn check_axiom_name_and_type_pin_sound(
    is_permitted_name: bool,
    type_digest_matches_pinned_spec: bool,
) -> Result<(), ExportDagParseCoreError> {
    if !is_permitted_name {
        return Err(ExportDagParseCoreError::InvalidRecordEnvelope);
    }
    if !type_digest_matches_pinned_spec {
        return Err(ExportDagParseCoreError::InvalidHexDigest);
    }
    Ok(())
}
