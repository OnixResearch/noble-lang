//! Bounded-loop and nested-loop `@inv` / `@decreases` 4-obligation VCGen & preflight
//! preservation checker (`r[VCGN2-NESTED-01]`).
//!
//! Extracted submodule of [`super`] for bedrock LOC discipline; strictly `#![no_std]` + `alloc`,
//! `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digests or
//! admission logic, private-field structs with ZERO `Deserialize` and ZERO `Default`.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use super::{
    extract_param_ident, hash_str_list, VcGenRefineError, E_VCGEN_INV_PRESERVATION_FAILED,
    E_VCGEN_MEASURE_NON_DECREASING, E_VCGEN_SPEC_MISMATCH, VCGEN_LOOP_MEASURE_DOMAIN,
    VCGEN_STAGE_STATIC_PREFLIGHT_ONLY, VCGEN_VC_BUNDLE_DOMAIN,
};

/// Denial code: nested inner loop writes outside enclosing outer loop's declared frame
/// (`inner_frame ⊄ outer_frame`), mutates a preserved/disjoint buffer, or self-aliases.
pub const E_VCGEN_FRAME_ESCAPE: &str = "E_VCGEN_FRAME_ESCAPE";

/// Denial code: nested lexicographic `@decreases` tuple is non-decreasing, reversed,
/// malformed, or mutated by a loop body (`Prod.Lex` violation).
pub const E_VCGEN_MEASURE_NONDECREASING: &str = "E_VCGEN_MEASURE_NONDECREASING";

/// Parsed scalar expression appearing in a consumer `@inv` clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvValExprAst {
    Var(String),
    Const64(u64),
    BitAndConst { var: String, mask: u64 },
    BitOrConst { var: String, mask: u64 },
    BitXor { lhs: String, rhs: String },
    ShrConst { var: String, shift: u32 },
    Add { lhs: String, rhs: String },
    Mul { lhs: String, rhs: String },
}

/// Half-open writable slice footprint `[start..end)` on buffer `buf_var`.
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopFrameSlice {
    buf_var: String,
    start: InvValExprAst,
    end: InvValExprAst,
}

impl LoopFrameSlice {
    pub fn buf_var(&self) -> &str {
        &self.buf_var
    }
    pub fn start(&self) -> &InvValExprAst {
        &self.start
    }
    pub fn end(&self) -> &InvValExprAst {
        &self.end
    }
}

/// Parsed bounded-loop / nested-loop `@inv` clause (zero silent ignores).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvClauseAst {
    IterBound {
        iter_var: String,
        bound: InvValExprAst,
    },
    ForallMemU8Eq {
        buf_var: String,
        iter_var: String,
        val: InvValExprAst,
    },
    WritesOnly {
        buf_var: String,
        iter_var: String,
    },
    WritesOnlyRange {
        buf_var: String,
        start: InvValExprAst,
        end: InvValExprAst,
    },
    Preserved {
        buf_var: String,
        bound_var: String,
    },
    DisjointSlices {
        lhs_buf: String,
        lhs_bound: InvValExprAst,
        rhs_buf: String,
        rhs_bound: InvValExprAst,
    },
    SliceEq {
        dst_buf: String,
        src_buf: String,
        bound: InvValExprAst,
    },
    BitwiseMaskEq {
        var: String,
        mask: u64,
        expected: u64,
    },
    BitwiseMaskClosed {
        var: String,
        mask: u64,
    },
    RangeBounds {
        var: String,
        lo: u64,
        hi: InvValExprAst,
    },
    SlotCmp {
        lhs_var: String,
        op: &'static str,
        rhs: InvValExprAst,
    },
}

/// Checked decreasing termination measure for a bounded `for %iter in 0..%count` loop
/// (scalar `Nat.lt` for top-level loops, lexicographic `Prod.Lex Nat.lt Nat.lt` for nested loops).
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopTerminationMeasure {
    count_var: String,
    iter_var: String,
    explicit_annotation: bool,
    canonical_expr: String,
    lex_components: Vec<String>,
    well_founded_relation: &'static str,
    step_decrease: u64,
    well_founded_nat: bool,
}

impl LoopTerminationMeasure {
    pub fn count_var(&self) -> &str {
        &self.count_var
    }
    pub fn iter_var(&self) -> &str {
        &self.iter_var
    }
    pub const fn explicit_annotation(&self) -> bool {
        self.explicit_annotation
    }
    pub fn canonical_expr(&self) -> &str {
        &self.canonical_expr
    }
    pub fn lex_components(&self) -> &[String] {
        &self.lex_components
    }
    pub fn is_lexicographic(&self) -> bool {
        self.lex_components.len() > 1
    }
    pub const fn well_founded_relation(&self) -> &'static str {
        self.well_founded_relation
    }
    pub const fn step_decrease(&self) -> u64 {
        self.step_decrease
    }
    pub const fn well_founded_nat(&self) -> bool {
        self.well_founded_nat
    }
}

/// Closed enum enumerating the 4 generated VC obligation kinds per bounded loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcObligationKind {
    LoopEntry,
    LoopPreservation,
    LoopTermination,
    LoopExit,
}

impl VcObligationKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LoopEntry => "loop_entry",
            Self::LoopPreservation => "loop_preservation",
            Self::LoopTermination => "loop_termination_decreases",
            Self::LoopExit => "loop_exit",
        }
    }
}

/// Single consumer-generated verification condition obligation for a bounded loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedVcObligation {
    kind: VcObligationKind,
    loop_idx: usize,
    lean_obligation: String,
    digest_blake3: [u8; 32],
}

impl GeneratedVcObligation {
    pub const fn kind(&self) -> VcObligationKind {
        self.kind
    }
    pub const fn loop_idx(&self) -> usize {
        self.loop_idx
    }
    pub fn lean_obligation(&self) -> &str {
        &self.lean_obligation
    }
    pub const fn digest_blake3(&self) -> [u8; 32] {
        self.digest_blake3
    }
}

/// Consumer-generated bounded-loop / nested-loop `@inv` + decreasing termination measure VC plan.
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedLoopVcPlan {
    loop_idx: usize,
    parent_loop_idx: Option<usize>,
    nesting_depth: usize,
    iter_var: String,
    count_var: String,
    iter_slot: u64,
    count_slot: u64,
    inv_clauses: Vec<InvClauseAst>,
    declared_write_frames: Vec<LoopFrameSlice>,
    inner_frame_subset_verified: bool,
    termination_measure: LoopTerminationMeasure,
    obligations: Vec<GeneratedVcObligation>,
    plan_blake3: [u8; 32],
}

impl BoundedLoopVcPlan {
    pub const fn loop_idx(&self) -> usize {
        self.loop_idx
    }
    pub const fn parent_loop_idx(&self) -> Option<usize> {
        self.parent_loop_idx
    }
    pub const fn nesting_depth(&self) -> usize {
        self.nesting_depth
    }
    pub fn iter_var(&self) -> &str {
        &self.iter_var
    }
    pub fn count_var(&self) -> &str {
        &self.count_var
    }
    pub const fn iter_slot(&self) -> u64 {
        self.iter_slot
    }
    pub const fn count_slot(&self) -> u64 {
        self.count_slot
    }
    pub fn inv_clauses(&self) -> &[InvClauseAst] {
        &self.inv_clauses
    }
    pub fn declared_write_frames(&self) -> &[LoopFrameSlice] {
        &self.declared_write_frames
    }
    pub const fn inner_frame_subset_verified(&self) -> bool {
        self.inner_frame_subset_verified
    }
    pub fn termination_measure(&self) -> &LoopTerminationMeasure {
        &self.termination_measure
    }
    pub fn obligations(&self) -> &[GeneratedVcObligation] {
        &self.obligations
    }
    pub const fn plan_blake3(&self) -> [u8; 32] {
        self.plan_blake3
    }
}

/// Deterministic static-preflight VC summary.
/// ALWAYS reports `verification_stage == "static_preflight_only"` and `execution_admitted == false`
/// — kernel admission is minted ONLY by [`super::verify_native_refine_export_nostd`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VcGenPreflightSummary {
    verification_stage: &'static str,
    execution_admitted: bool,
    bounded_loop_count: usize,
    nested_loop_count: usize,
    max_nesting_depth: usize,
    generated_vc_count: usize,
    all_measures_strictly_decreasing: bool,
    inv_preservation_preflight_ok: bool,
    inner_frame_subsets_verified: bool,
    vc_bundle_blake3: [u8; 32],
}

impl VcGenPreflightSummary {
    pub const fn verification_stage(&self) -> &'static str {
        self.verification_stage
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub const fn bounded_loop_count(&self) -> usize {
        self.bounded_loop_count
    }
    pub const fn nested_loop_count(&self) -> usize {
        self.nested_loop_count
    }
    pub const fn max_nesting_depth(&self) -> usize {
        self.max_nesting_depth
    }
    pub const fn generated_vc_count(&self) -> usize {
        self.generated_vc_count
    }
    pub const fn all_measures_strictly_decreasing(&self) -> bool {
        self.all_measures_strictly_decreasing
    }
    pub const fn inv_preservation_preflight_ok(&self) -> bool {
        self.inv_preservation_preflight_ok
    }
    pub const fn inner_frame_subsets_verified(&self) -> bool {
        self.inner_frame_subsets_verified
    }
    pub const fn vc_bundle_blake3(&self) -> [u8; 32] {
        self.vc_bundle_blake3
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SymbolicSlotExpr {
    Param(String),
    Const(u64),
    BitAndConst { var: String, mask: u64 },
    LoadU8 { buf: String, idx: String },
    CopyOf(String),
    Other,
}

#[derive(Clone, Debug)]
struct LoopStoreSite {
    width: &'static str,
    buf_var: String,
    idx_var: String,
    val_var: String,
    origin_loop_idx: usize,
}

#[derive(Clone, Debug)]
struct LoopLoadSite {
    width: &'static str,
    dst_var: String,
    buf_var: String,
    idx_var: String,
}

#[derive(Clone, Debug)]
struct LoopStructureInfo {
    parent_loop_idx: Option<usize>,
    nesting_depth: usize,
    ancestor_chain: Vec<usize>,
    all_stores: Vec<LoopStoreSite>,
    direct_loads: Vec<LoopLoadSite>,
    mutated_slots: Vec<(String, usize)>,
    in_loop_assignments: Vec<(String, String)>,
}

#[derive(Clone, Debug)]
pub(super) struct RawLoopAnnotationGroup {
    pub(super) loop_idx: usize,
    pub(super) iter_var: String,
    pub(super) count_var: String,
    pub(super) raw_invs: Vec<String>,
    pub(super) raw_decreases: Option<String>,
    pub(super) direct_u8_stores: Vec<(String, String, String)>,
}

fn parse_u64_lit_strict(raw: &str) -> Option<u64> {
    let t = raw.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        t.parse::<u64>().ok()
    }
}

fn is_valid_var_ident(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    bytes.len() > 1
        && bytes[0] == b'%'
        && bytes[1..].iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn parse_inv_val_expr(raw: &str) -> Result<InvValExprAst, VcGenRefineError> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        if let Some((lhs, rhs)) = inner.split_once(">>") {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if is_valid_var_ident(lhs) {
                if let Some(shift) = parse_u64_lit_strict(rhs) {
                    if shift < 64 {
                        return Ok(InvValExprAst::ShrConst {
                            var: lhs.to_string(),
                            shift: shift as u32,
                        });
                    }
                }
            }
        }
        if let Some((lhs, rhs)) = inner.split_once('&') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if is_valid_var_ident(lhs) {
                if let Some(mask) = parse_u64_lit_strict(rhs) {
                    return Ok(InvValExprAst::BitAndConst {
                        var: lhs.to_string(),
                        mask,
                    });
                }
            }
        }
        if let Some((lhs, rhs)) = inner.split_once('|') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if is_valid_var_ident(lhs) {
                if let Some(mask) = parse_u64_lit_strict(rhs) {
                    return Ok(InvValExprAst::BitOrConst {
                        var: lhs.to_string(),
                        mask,
                    });
                }
            }
        }
        if let Some((lhs, rhs)) = inner.split_once('^') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if is_valid_var_ident(lhs) && is_valid_var_ident(rhs) {
                return Ok(InvValExprAst::BitXor {
                    lhs: lhs.to_string(),
                    rhs: rhs.to_string(),
                });
            }
        }
        if let Some((lhs, rhs)) = inner.split_once('*') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if is_valid_var_ident(lhs) && is_valid_var_ident(rhs) {
                return Ok(InvValExprAst::Mul {
                    lhs: lhs.to_string(),
                    rhs: rhs.to_string(),
                });
            }
        }
        if let Some((lhs, rhs)) = inner.split_once('+') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if is_valid_var_ident(lhs) && is_valid_var_ident(rhs) {
                return Ok(InvValExprAst::Add {
                    lhs: lhs.to_string(),
                    rhs: rhs.to_string(),
                });
            }
        }
    }
    if is_valid_var_ident(trimmed) {
        return Ok(InvValExprAst::Var(trimmed.to_string()));
    }
    if let Some(c) = parse_u64_lit_strict(trimmed) {
        return Ok(InvValExprAst::Const64(c));
    }
    Err(VcGenRefineError::new(
        E_VCGEN_INV_PRESERVATION_FAILED,
        format!("unsupported value expression `{raw}` in `@inv` clause"),
    ))
}

fn parse_slice_spec(raw: &str) -> Result<(String, InvValExprAst, InvValExprAst), VcGenRefineError> {
    let trimmed = raw.trim();
    let Some((buf_raw, range_raw)) = trimmed.split_once('[') else {
        return Err(VcGenRefineError::new(
            E_VCGEN_INV_PRESERVATION_FAILED,
            format!("malformed slice specifier `{raw}` (expected `%buf[lo..hi)`)"),
        ));
    };
    let buf_var = buf_raw.trim();
    if !is_valid_var_ident(buf_var) {
        return Err(VcGenRefineError::new(
            E_VCGEN_INV_PRESERVATION_FAILED,
            format!("invalid buffer identifier `{buf_var}` in slice `{raw}`"),
        ));
    }
    let range_inner = range_raw.trim().strip_suffix(')').ok_or_else(|| {
        VcGenRefineError::new(
            E_VCGEN_INV_PRESERVATION_FAILED,
            format!("slice range `{raw}` must end with `)`"),
        )
    })?;
    let Some((lo_raw, hi_raw)) = range_inner.split_once("..") else {
        return Err(VcGenRefineError::new(
            E_VCGEN_INV_PRESERVATION_FAILED,
            format!("slice range `{raw}` missing `..`"),
        ));
    };
    let start = parse_inv_val_expr(lo_raw.trim())?;
    let end = parse_inv_val_expr(hi_raw.trim())?;
    Ok((buf_var.to_string(), start, end))
}

fn parse_inv_clause(
    clause: &str,
    expected_iter_var: &str,
) -> Result<InvClauseAst, VcGenRefineError> {
    let trimmed = clause.trim();
    if let Some(rest) = trimmed.strip_prefix("forall ") {
        let Some((header, body)) = rest.split_once(':') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("malformed `forall` `@inv` clause `{clause}`"),
            ));
        };
        let Some((qvar_raw, range_raw)) = header.split_once(" in ") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`forall` `@inv` missing `in`: `{clause}`"),
            ));
        };
        let qvar = qvar_raw.trim();
        let Some(hi_var) = range_raw.trim().strip_prefix("0..") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`forall` `@inv` range must start with `0..`: `{clause}`"),
            ));
        };
        let hi_var = hi_var.trim();
        if hi_var != expected_iter_var {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!(
                    "`forall` `@inv` upper bound `{hi_var}` disagrees with loop iterator `{expected_iter_var}`"
                ),
            ));
        }
        let Some((lhs_mem, rhs_val)) = body.split_once("==") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`forall` `@inv` body missing `==`: `{clause}`"),
            ));
        };
        let inner = lhs_mem
            .trim()
            .strip_prefix("mem.u8[")
            .and_then(|s| s.strip_suffix(']'))
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_INV_PRESERVATION_FAILED,
                    format!("unsupported memory predicate `{}` in `@inv`", lhs_mem.trim()),
                )
            })?;
        let Some((buf_var, idx_var)) = inner.split_once('+') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`mem.u8[...]` in `@inv` must have form `%buf + %j`: `{clause}`"),
            ));
        };
        if idx_var.trim() != qvar {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!(
                    "`mem.u8[...]` index `{}` disagrees with quantifier `{qvar}`",
                    idx_var.trim()
                ),
            ));
        }
        let val = parse_inv_val_expr(rhs_val.trim())?;
        return Ok(InvClauseAst::ForallMemU8Eq {
            buf_var: buf_var.trim().to_string(),
            iter_var: hi_var.to_string(),
            val,
        });
    }
    if let Some(rest) = trimmed
        .strip_prefix("writes_only_range ")
        .or_else(|| trimmed.strip_prefix("@writes_only_range "))
    {
        let (buf_var, start, end) = parse_slice_spec(rest)?;
        return Ok(InvClauseAst::WritesOnlyRange { buf_var, start, end });
    }
    if let Some(rest) = trimmed.strip_prefix("writes_only ") {
        let (buf_var, start, end) = parse_slice_spec(rest)?;
        if start == InvValExprAst::Const64(0) {
            if let InvValExprAst::Var(ref hi_var) = end {
                if hi_var == expected_iter_var {
                    return Ok(InvClauseAst::WritesOnly {
                        buf_var,
                        iter_var: hi_var.clone(),
                    });
                }
            }
        }
        return Ok(InvClauseAst::WritesOnlyRange { buf_var, start, end });
    }
    if let Some(rest) = trimmed
        .strip_prefix("disjoint ")
        .or_else(|| trimmed.strip_prefix("@disjoint "))
        .or_else(|| {
            trimmed
                .strip_prefix("@disjoint(")
                .and_then(|s| s.strip_suffix(')'))
        })
    {
        let Some((lhs_raw, rhs_raw)) = rest.split_once(',') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`disjoint` `@inv` requires two comma-separated slices: `{clause}`"),
            ));
        };
        let (lhs_buf, lhs_start, lhs_bound) = parse_slice_spec(lhs_raw)?;
        let (rhs_buf, rhs_start, rhs_bound) = parse_slice_spec(rhs_raw)?;
        if lhs_start != InvValExprAst::Const64(0) || rhs_start != InvValExprAst::Const64(0) {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`disjoint` `@inv` slices must start at `0..`: `{clause}`"),
            ));
        }
        return Ok(InvClauseAst::DisjointSlices {
            lhs_buf,
            lhs_bound,
            rhs_buf,
            rhs_bound,
        });
    }
    if let Some(rest) = trimmed
        .strip_prefix("slice_eq ")
        .or_else(|| trimmed.strip_prefix("@slice_eq "))
        .or_else(|| {
            trimmed
                .strip_prefix("@slice_eq(")
                .and_then(|s| s.strip_suffix(')'))
        })
    {
        let Some((lhs_raw, rhs_raw)) = rest.split_once(',') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`slice_eq` `@inv` requires two comma-separated slices: `{clause}`"),
            ));
        };
        let (dst_buf, dst_start, dst_bound) = parse_slice_spec(lhs_raw)?;
        let (src_buf, src_start, src_bound) = parse_slice_spec(rhs_raw)?;
        if dst_start != InvValExprAst::Const64(0)
            || src_start != InvValExprAst::Const64(0)
            || dst_bound != src_bound
        {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`slice_eq` `@inv` slices must share `0..bound`: `{clause}`"),
            ));
        }
        return Ok(InvClauseAst::SliceEq {
            dst_buf,
            src_buf,
            bound: dst_bound,
        });
    }
    if let Some(rest) = trimmed.strip_prefix("preserved ") {
        let Some((buf_raw, range_raw)) = rest.trim().split_once('[') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("malformed `preserved` `@inv` clause `{clause}`"),
            ));
        };
        let range_inner = range_raw.strip_suffix(')').ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`preserved` `@inv` range must end with `)`: `{clause}`"),
            )
        })?;
        let hi_var = range_inner.strip_prefix("0..").ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`preserved` `@inv` range must start with `0..`: `{clause}`"),
            )
        })?;
        return Ok(InvClauseAst::Preserved {
            buf_var: buf_raw.trim().to_string(),
            bound_var: hi_var.trim().to_string(),
        });
    }
    // Conjoined range invariant: `lo <= %x && %x <= hi`
    if let Some((left_part, right_part)) = trimmed.split_once("&&") {
        if let (Some((lo_raw, var_l)), Some((var_r, hi_raw))) = (
            left_part.trim().split_once("<="),
            right_part.trim().split_once("<="),
        ) {
            let var_l = var_l.trim();
            let var_r = var_r.trim();
            if is_valid_var_ident(var_l) && var_l == var_r {
                if let Some(lo) = parse_u64_lit_strict(lo_raw.trim()) {
                    let hi = parse_inv_val_expr(hi_raw.trim())?;
                    return Ok(InvClauseAst::RangeBounds {
                        var: var_l.to_string(),
                        lo,
                        hi,
                    });
                }
            }
        }
    }
    // Bitwise mask/alignment predicate: `(%x & mask) == const` or `(%x & mask) == %x`
    if let Some((lhs_raw, rhs_raw)) = trimmed.split_once("==") {
        let lhs_t = lhs_raw.trim();
        let rhs_t = rhs_raw.trim();
        if lhs_t.starts_with('(') && lhs_t.ends_with(')') {
            if let Ok(InvValExprAst::BitAndConst { var, mask }) = parse_inv_val_expr(lhs_t) {
                if rhs_t == var {
                    return Ok(InvClauseAst::BitwiseMaskClosed { var, mask });
                }
                if let Some(expected) = parse_u64_lit_strict(rhs_t) {
                    return Ok(InvClauseAst::BitwiseMaskEq {
                        var,
                        mask,
                        expected,
                    });
                }
            }
        }
    }
    for (sym, op_name) in [("<=", "ule"), ("==", "eq"), (">=", "uge"), ("<", "ult")] {
        if let Some((lhs_raw, rhs_raw)) = trimmed.split_once(sym) {
            let lhs = lhs_raw.trim();
            if !is_valid_var_ident(lhs) {
                return Err(VcGenRefineError::new(
                    E_VCGEN_INV_PRESERVATION_FAILED,
                    format!("`@inv` comparison LHS `{lhs}` must be a `%var`"),
                ));
            }
            let rhs = parse_inv_val_expr(rhs_raw.trim())?;
            if lhs == expected_iter_var && sym == "<=" {
                return Ok(InvClauseAst::IterBound {
                    iter_var: lhs.to_string(),
                    bound: rhs,
                });
            }
            return Ok(InvClauseAst::SlotCmp {
                lhs_var: lhs.to_string(),
                op: op_name,
                rhs,
            });
        }
    }
    Err(VcGenRefineError::new(
        E_VCGEN_INV_PRESERVATION_FAILED,
        format!("unsupported `@inv` clause `{clause}` (consumer refuses to ignore unparsed `@inv`)"),
    ))
}

fn validate_loop_termination_measure(
    raw_loops: &[RawLoopAnnotationGroup],
    loop_idx: usize,
    ancestor_chain: &[usize],
) -> Result<LoopTerminationMeasure, VcGenRefineError> {
    let grp = &raw_loops[loop_idx];
    let is_nested = !ancestor_chain.is_empty();
    let mut lex_components: Vec<String> = Vec::with_capacity(ancestor_chain.len().saturating_add(1));
    let mut expected_compact_components: Vec<String> =
        Vec::with_capacity(ancestor_chain.len().saturating_add(1));
    for &anc_idx in ancestor_chain {
        let anc = &raw_loops[anc_idx];
        lex_components.push(format!("{} - {}", anc.count_var, anc.iter_var));
        expected_compact_components.push(format!("{}-{}", anc.count_var, anc.iter_var));
    }
    let self_expr = format!("{} - {}", grp.count_var, grp.iter_var);
    let self_compact = format!("{}-{}", grp.count_var, grp.iter_var);
    lex_components.push(self_expr.clone());
    expected_compact_components.push(self_compact.clone());

    let canonical_expr = if is_nested {
        format!("({})", lex_components.join(", "))
    } else {
        self_expr
    };
    let well_founded_relation = if is_nested {
        "Prod.Lex Nat.lt Nat.lt"
    } else {
        "Nat.lt"
    };

    let explicit_annotation = match grp.raw_decreases.as_deref() {
        Some(raw) => {
            let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
            if is_nested {
                if let Some(inner_tuple) = compact.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
                {
                    let parts: Vec<&str> = inner_tuple.split(',').collect();
                    let expected_refs: Vec<&str> =
                        expected_compact_components.iter().map(String::as_str).collect();
                    if parts != expected_refs {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_MEASURE_NONDECREASING,
                            format!(
                                "`@decreases {raw}` is not a strictly decreasing lexicographic `Prod.Lex` measure for nested loop {} (expected `{canonical_expr}`)",
                                grp.loop_idx
                            ),
                        ));
                    }
                } else if compact != self_compact {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_MEASURE_NONDECREASING,
                        format!(
                            "`@decreases {raw}` is not a strictly decreasing well-founded measure for nested loop {} `for {} in 0..{}` (expected `{canonical_expr}` or `{} - {}`)",
                            grp.loop_idx, grp.iter_var, grp.count_var, grp.count_var, grp.iter_var
                        ),
                    ));
                }
            } else if compact != self_compact {
                return Err(VcGenRefineError::new(
                    E_VCGEN_MEASURE_NON_DECREASING,
                    format!(
                        "`@decreases {raw}` is not a strictly decreasing well-founded measure for `for {} in 0..{}` (expected `{canonical_expr}`)",
                        grp.iter_var, grp.count_var
                    ),
                ));
            }
            true
        }
        None => false,
    };

    Ok(LoopTerminationMeasure {
        count_var: grp.count_var.clone(),
        iter_var: grp.iter_var.clone(),
        explicit_annotation,
        canonical_expr,
        lex_components,
        well_founded_relation,
        step_decrease: 1,
        well_founded_nat: true,
    })
}

fn resolve_symbolic_var(
    var: &str,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
    depth: usize,
) -> SymbolicSlotExpr {
    if depth >= 16 {
        return SymbolicSlotExpr::Other;
    }
    match slot_defs.get(var) {
        Some(SymbolicSlotExpr::CopyOf(next)) => {
            resolve_symbolic_var(next, slot_defs, depth.saturating_add(1))
        }
        Some(other) => other.clone(),
        None => SymbolicSlotExpr::Other,
    }
}

fn resolve_inv_val_expr(
    expr: &InvValExprAst,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
) -> SymbolicSlotExpr {
    match expr {
        InvValExprAst::Var(v) => resolve_symbolic_var(v, slot_defs, 0),
        InvValExprAst::Const64(c) => SymbolicSlotExpr::Const(*c),
        InvValExprAst::BitAndConst { var, mask } => {
            let base = resolve_symbolic_var(var, slot_defs, 0);
            match base {
                SymbolicSlotExpr::Const(c) => SymbolicSlotExpr::Const(c & mask),
                SymbolicSlotExpr::Param(p) => SymbolicSlotExpr::BitAndConst { var: p, mask: *mask },
                _ => SymbolicSlotExpr::BitAndConst {
                    var: var.clone(),
                    mask: *mask,
                },
            }
        }
        InvValExprAst::BitOrConst { .. }
        | InvValExprAst::BitXor { .. }
        | InvValExprAst::ShrConst { .. }
        | InvValExprAst::Add { .. }
        | InvValExprAst::Mul { .. } => SymbolicSlotExpr::Other,
    }
}

fn symbolic_u8_exprs_agree(lhs: &SymbolicSlotExpr, rhs: &SymbolicSlotExpr) -> bool {
    match (lhs, rhs) {
        (SymbolicSlotExpr::Const(a), SymbolicSlotExpr::Const(b)) => (*a & 0xff) == (*b & 0xff),
        (SymbolicSlotExpr::Param(a), SymbolicSlotExpr::Param(b)) => a == b,
        (
            SymbolicSlotExpr::BitAndConst { var: v1, mask: m1 },
            SymbolicSlotExpr::BitAndConst { var: v2, mask: m2 },
        ) => v1 == v2 && (*m1 & 0xff) == (*m2 & 0xff),
        (SymbolicSlotExpr::Param(p), SymbolicSlotExpr::BitAndConst { var, mask })
        | (SymbolicSlotExpr::BitAndConst { var, mask }, SymbolicSlotExpr::Param(p)) => {
            p == var && (*mask & 0xff) == 0xff
        }
        _ => false,
    }
}

fn collect_slot_defs(
    params: &[String],
    body_lines: &[String],
) -> Result<BTreeMap<String, SymbolicSlotExpr>, VcGenRefineError> {
    let mut defs: BTreeMap<String, SymbolicSlotExpr> = BTreeMap::new();
    for p in params {
        let ident = extract_param_ident(p)?;
        defs.insert(ident.clone(), SymbolicSlotExpr::Param(ident));
    }
    for line in body_lines {
        let t = line.trim();
        let assign_line = t
            .strip_prefix("let mut ")
            .or_else(|| t.strip_prefix("set "))
            .unwrap_or(t);
        let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') else {
            continue;
        };
        let lhs = lhs_raw.trim();
        if !lhs.starts_with('%') {
            continue;
        }
        let rhs = rhs_raw.trim();
        let expr = if let Some(imm_raw) = rhs.strip_prefix("const ") {
            match parse_u64_lit_strict(imm_raw) {
                Some(v) => SymbolicSlotExpr::Const(v),
                None => SymbolicSlotExpr::Other,
            }
        } else if let Some(load_rest) = rhs.strip_prefix("buf.load.u8 ") {
            let ops: Vec<&str> = load_rest.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                SymbolicSlotExpr::LoadU8 {
                    buf: ops[0].to_string(),
                    idx: ops[1].to_string(),
                }
            } else {
                SymbolicSlotExpr::Other
            }
        } else if let Some(ops_raw) = rhs.strip_prefix("i64.and ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let l = resolve_symbolic_var(ops[0], &defs, 0);
                let r = resolve_symbolic_var(ops[1], &defs, 0);
                match (l, r) {
                    (SymbolicSlotExpr::Param(v), SymbolicSlotExpr::Const(mask))
                    | (SymbolicSlotExpr::Const(mask), SymbolicSlotExpr::Param(v)) => {
                        SymbolicSlotExpr::BitAndConst { var: v, mask }
                    }
                    (SymbolicSlotExpr::Const(a), SymbolicSlotExpr::Const(b)) => {
                        SymbolicSlotExpr::Const(a & b)
                    }
                    (_, SymbolicSlotExpr::Const(mask)) => SymbolicSlotExpr::BitAndConst {
                        var: ops[0].to_string(),
                        mask,
                    },
                    (SymbolicSlotExpr::Const(mask), _) => SymbolicSlotExpr::BitAndConst {
                        var: ops[1].to_string(),
                        mask,
                    },
                    _ => SymbolicSlotExpr::Other,
                }
            } else {
                SymbolicSlotExpr::Other
            }
        } else if let Some(src_raw) = rhs.strip_prefix("copy ") {
            SymbolicSlotExpr::CopyOf(src_raw.trim().to_string())
        } else if rhs.starts_with('%') {
            SymbolicSlotExpr::CopyOf(rhs.to_string())
        } else {
            SymbolicSlotExpr::Other
        };
        defs.insert(lhs.to_string(), expr);
    }
    Ok(defs)
}

fn parse_store_width_tag(width_raw: &str) -> Option<&'static str> {
    match width_raw.trim() {
        "u8" => Some("u8"),
        "u16" => Some("u16"),
        "u32" => Some("u32"),
        "u64" => Some("u64"),
        _ => None,
    }
}

fn reconstruct_loop_structure(
    body_lines: &[String],
    raw_loops: &[RawLoopAnnotationGroup],
) -> Result<Vec<LoopStructureInfo>, VcGenRefineError> {
    let mut infos: Vec<LoopStructureInfo> = Vec::with_capacity(raw_loops.len());
    let mut brace_depth: usize = 1;
    let mut active_stack: Vec<(usize, usize)> = Vec::new();
    let mut next_loop_idx: usize = 0;

    for raw_line in body_lines {
        let line = raw_line.trim();
        let is_for = line.starts_with("for ") && line.ends_with('{');
        let mut opened_loop: Option<usize> = None;
        if is_for {
            if next_loop_idx >= raw_loops.len() {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    "internal loop count mismatch while reconstructing nesting tree",
                ));
            }
            let parent_loop_idx = active_stack.last().map(|&(idx, _)| idx);
            let ancestor_chain: Vec<usize> = active_stack.iter().map(|&(idx, _)| idx).collect();
            let nesting_depth = ancestor_chain.len();
            infos.push(LoopStructureInfo {
                parent_loop_idx,
                nesting_depth,
                ancestor_chain,
                all_stores: Vec::new(),
                direct_loads: Vec::new(),
                mutated_slots: Vec::new(),
                in_loop_assignments: Vec::new(),
            });
            opened_loop = Some(next_loop_idx);
            next_loop_idx = next_loop_idx.saturating_add(1);
        }

        if !active_stack.is_empty() {
            let innermost_idx = active_stack[active_stack.len() - 1].0;
            if let Some(rest) = line.strip_prefix("buf.store.") {
                if let Some((w_raw, ops_raw)) = rest.split_once(' ') {
                    if let Some(width) = parse_store_width_tag(w_raw) {
                        let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
                        if ops.len() == 3 {
                            let site = LoopStoreSite {
                                width,
                                buf_var: ops[0].to_string(),
                                idx_var: ops[1].to_string(),
                                val_var: ops[2].to_string(),
                                origin_loop_idx: innermost_idx,
                            };
                            for &(anc_idx, _) in &active_stack {
                                infos[anc_idx].all_stores.push(site.clone());
                            }
                        }
                    }
                }
            }
            let assign_line = line
                .strip_prefix("let mut ")
                .or_else(|| line.strip_prefix("set "))
                .unwrap_or(line);
            if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
                let lhs = lhs_raw.trim();
                let rhs = rhs_raw.trim();
                if lhs.starts_with('%') {
                    for &(anc_idx, _) in &active_stack {
                        if !infos[anc_idx]
                            .mutated_slots
                            .iter()
                            .any(|(s, o)| s == lhs && *o == innermost_idx)
                        {
                            infos[anc_idx]
                                .mutated_slots
                                .push((lhs.to_string(), innermost_idx));
                        }
                        infos[anc_idx]
                            .in_loop_assignments
                            .push((lhs.to_string(), rhs.to_string()));
                    }
                    if let Some(load_rest) = rhs.strip_prefix("buf.load.") {
                        if let Some((w_raw, ops_raw)) = load_rest.split_once(' ') {
                            if let Some(width) = parse_store_width_tag(w_raw) {
                                let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
                                if ops.len() == 2 {
                                    infos[innermost_idx].direct_loads.push(LoopLoadSite {
                                        width,
                                        dst_var: lhs.to_string(),
                                        buf_var: ops[0].to_string(),
                                        idx_var: ops[1].to_string(),
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        for ch in line.chars() {
            match ch {
                '{' => {
                    brace_depth = brace_depth.saturating_add(1);
                    if let Some(lidx) = opened_loop.take() {
                        active_stack.push((lidx, brace_depth));
                    }
                }
                '}' => {
                    if let Some(&(_, loop_depth)) = active_stack.last() {
                        if loop_depth == brace_depth {
                            active_stack.pop();
                        }
                    }
                    brace_depth = brace_depth.saturating_sub(1);
                }
                _ => {}
            }
        }
    }

    if infos.len() != raw_loops.len() {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!(
                "loop nesting reconstruction found {} loops, expected {}",
                infos.len(),
                raw_loops.len()
            ),
        ));
    }
    Ok(infos)
}

fn rhs_preserves_mask_closed(
    rhs: &str,
    mask: u64,
    target_var: &str,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
) -> bool {
    let t = rhs.trim();
    if let Some(imm_raw) = t.strip_prefix("const ") {
        return parse_u64_lit_strict(imm_raw).is_some_and(|c| (c & mask) == c);
    }
    if t.starts_with("buf.load.u8 ") {
        return (0xff & mask) == 0xff;
    }
    if t.starts_with("buf.load.u16 ") {
        return (0xffff & mask) == 0xffff;
    }
    if t.starts_with("buf.load.u32 ") {
        return (0xffff_ffff & mask) == 0xffff_ffff;
    }
    if let Some(ops_raw) = t.strip_prefix("i64.and ") {
        let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
        if ops.len() == 2 {
            let l_ok = matches!(resolve_symbolic_var(ops[0], slot_defs, 0), SymbolicSlotExpr::Const(c) if (c & mask) == c)
                || ops[0] == target_var;
            let r_ok = matches!(resolve_symbolic_var(ops[1], slot_defs, 0), SymbolicSlotExpr::Const(c) if (c & mask) == c)
                || ops[1] == target_var;
            return l_ok || r_ok;
        }
        return false;
    }
    if let Some(ops_raw) = t
        .strip_prefix("i64.xor ")
        .or_else(|| t.strip_prefix("i64.or "))
    {
        let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
        if ops.len() == 2 {
            let op_closed = |op: &str| -> bool {
                if op == target_var {
                    return true;
                }
                match resolve_symbolic_var(op, slot_defs, 0) {
                    SymbolicSlotExpr::Const(c) => (c & mask) == c,
                    SymbolicSlotExpr::BitAndConst { mask: m, .. } => (m & mask) == m,
                    SymbolicSlotExpr::LoadU8 { .. } => (0xff & mask) == 0xff,
                    _ => false,
                }
            };
            return op_closed(ops[0]) && op_closed(ops[1]);
        }
        return false;
    }
    if let Some(ops_raw) = t.strip_prefix("i64.shr ") {
        let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
        if ops.len() == 2 {
            if let SymbolicSlotExpr::Const(shift) = resolve_symbolic_var(ops[1], slot_defs, 0) {
                if shift < 64 {
                    let max_bits = if shift == 0 {
                        u64::MAX
                    } else {
                        u64::MAX >> shift
                    };
                    return (max_bits & mask) == max_bits;
                }
            }
        }
        return false;
    }
    if let Some(src) = t.strip_prefix("copy ").or_else(|| t.starts_with('%').then_some(t)) {
        let s = src.trim();
        if s == target_var {
            return true;
        }
        return match resolve_symbolic_var(s, slot_defs, 0) {
            SymbolicSlotExpr::Const(c) => (c & mask) == c,
            SymbolicSlotExpr::BitAndConst { mask: m, .. } => (m & mask) == m,
            SymbolicSlotExpr::LoadU8 { .. } => (0xff & mask) == 0xff,
            _ => false,
        };
    }
    false
}

fn rhs_preserves_mask_eq(
    rhs: &str,
    mask: u64,
    expected: u64,
    target_var: &str,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
) -> bool {
    let t = rhs.trim();
    if let Some(imm_raw) = t.strip_prefix("const ") {
        return parse_u64_lit_strict(imm_raw).is_some_and(|c| (c & mask) == expected);
    }
    if expected == 0 {
        if let Some(ops_raw) = t
            .strip_prefix("i64.add ")
            .or_else(|| t.strip_prefix("i64.sub "))
        {
            // Power-of-two alignment `(a & (2^k - 1)) == 0` is preserved by add/sub of aligned operands.
            let is_pow2_mask = mask.checked_add(1).is_some_and(|m| m.is_power_of_two());
            if is_pow2_mask {
                let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
                if ops.len() == 2 {
                    let op_aligned = |op: &str| -> bool {
                        if op == target_var {
                            return true;
                        }
                        match resolve_symbolic_var(op, slot_defs, 0) {
                            SymbolicSlotExpr::Const(c) => (c & mask) == 0,
                            SymbolicSlotExpr::BitAndConst { mask: m, .. } => (m & mask) == 0,
                            _ => false,
                        }
                    };
                    return op_aligned(ops[0]) && op_aligned(ops[1]);
                }
            }
        }
        if let Some(ops_raw) = t.strip_prefix("i64.and ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let clears_mask = |op: &str| -> bool {
                    matches!(resolve_symbolic_var(op, slot_defs, 0), SymbolicSlotExpr::Const(c) if (c & mask) == 0)
                };
                return clears_mask(ops[0]) || clears_mask(ops[1]);
            }
        }
    }
    false
}

fn bound_expr_le(
    inner: &InvValExprAst,
    outer: &InvValExprAst,
    inner_grp: &RawLoopAnnotationGroup,
    outer_grp: &RawLoopAnnotationGroup,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
) -> bool {
    if inner == outer {
        return true;
    }
    // Resolve constants on both sides if possible
    let inner_const = match inner {
        InvValExprAst::Const64(c) => Some(*c),
        InvValExprAst::Var(v) => match resolve_symbolic_var(v, slot_defs, 0) {
            SymbolicSlotExpr::Const(c) => Some(c),
            _ => None,
        },
        _ => None,
    };
    let outer_const = match outer {
        InvValExprAst::Const64(c) => Some(*c),
        InvValExprAst::Var(v) => match resolve_symbolic_var(v, slot_defs, 0) {
            SymbolicSlotExpr::Const(c) => Some(c),
            _ => None,
        },
        _ => None,
    };
    if let (Some(ic), Some(oc)) = (inner_const, outer_const) {
        return ic <= oc;
    }
    // If inner bound is outer's iterator (`%i`) and outer bound is outer's count (`%len`), `%i <= %len`!
    if let (InvValExprAst::Var(iv), InvValExprAst::Var(ov)) = (inner, outer) {
        if iv == &outer_grp.iter_var && ov == &outer_grp.count_var {
            return true;
        }
        // If inner bound is inner's iterator (`%j`), inner's count equals outer's count or outer's iter
        if iv == &inner_grp.iter_var
            && (inner_grp.count_var == *ov
                || (inner_grp.count_var == outer_grp.iter_var && *ov == outer_grp.count_var))
        {
            return true;
        }
    }
    false
}

fn bound_expr_ge(
    inner_start: &InvValExprAst,
    outer_start: &InvValExprAst,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
) -> bool {
    if inner_start == outer_start {
        return true;
    }
    // `outer_start == 0` is always <= any unsigned `u64` expression.
    if *outer_start == InvValExprAst::Const64(0) {
        return true;
    }
    let inner_const = match inner_start {
        InvValExprAst::Const64(c) => Some(*c),
        InvValExprAst::Var(v) => match resolve_symbolic_var(v, slot_defs, 0) {
            SymbolicSlotExpr::Const(c) => Some(c),
            _ => None,
        },
        _ => None,
    };
    let outer_const = match outer_start {
        InvValExprAst::Const64(c) => Some(*c),
        InvValExprAst::Var(v) => match resolve_symbolic_var(v, slot_defs, 0) {
            SymbolicSlotExpr::Const(c) => Some(c),
            _ => None,
        },
        _ => None,
    };
    if let (Some(ic), Some(oc)) = (inner_const, outer_const) {
        return ic >= oc;
    }
    false
}

fn frame_slice_is_subset(
    inner: &LoopFrameSlice,
    outer: &LoopFrameSlice,
    inner_grp: &RawLoopAnnotationGroup,
    outer_grp: &RawLoopAnnotationGroup,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
) -> bool {
    if inner.buf_var != outer.buf_var {
        return false;
    }
    bound_expr_ge(&inner.start, &outer.start, slot_defs)
        && bound_expr_le(&inner.end, &outer.end, inner_grp, outer_grp, slot_defs)
}

fn make_vc_obligation(
    kind: VcObligationKind,
    loop_idx: usize,
    lean_obligation: String,
) -> GeneratedVcObligation {
    let mut h = blake3::Hasher::new();
    h.update(VCGEN_VC_BUNDLE_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(kind.as_str().as_bytes());
    h.update(&[0u8]);
    h.update(&(loop_idx as u64).to_le_bytes());
    h.update(&(lean_obligation.len() as u64).to_le_bytes());
    h.update(lean_obligation.as_bytes());
    GeneratedVcObligation {
        kind,
        loop_idx,
        lean_obligation,
        digest_blake3: *h.finalize().as_bytes(),
    }
}

pub(super) fn audit_and_build_bounded_loop_vcs(
    params: &[String],
    body_lines: &[String],
    param_gprs: &BTreeMap<String, &'static str>,
    slot_map: &BTreeMap<String, u64>,
    raw_loops: &[RawLoopAnnotationGroup],
) -> Result<(Vec<BoundedLoopVcPlan>, [u8; 32], VcGenPreflightSummary), VcGenRefineError> {
    let slot_defs = collect_slot_defs(params, body_lines)?;
    let loop_infos = reconstruct_loop_structure(body_lines, raw_loops)?;
    let mut plans: Vec<BoundedLoopVcPlan> = Vec::with_capacity(raw_loops.len());
    let mut measure_strs: Vec<String> = Vec::with_capacity(raw_loops.len());
    let mut loop_write_frames: Vec<Vec<LoopFrameSlice>> = Vec::with_capacity(raw_loops.len());
    let mut loop_preserved_bufs: Vec<Vec<String>> = Vec::with_capacity(raw_loops.len());
    let mut bundle_hasher = blake3::Hasher::new();
    bundle_hasher.update(VCGEN_VC_BUNDLE_DOMAIN.as_bytes());
    bundle_hasher.update(&[0u8]);
    bundle_hasher.update(&(raw_loops.len() as u64).to_le_bytes());

    let mut total_vcs = 0usize;
    let mut nested_loop_count = 0usize;
    let mut max_nesting_depth = 0usize;

    for (idx, grp) in raw_loops.iter().enumerate() {
        let info = &loop_infos[idx];
        let is_nested = info.nesting_depth > 0;
        if is_nested {
            nested_loop_count = nested_loop_count.saturating_add(1);
        }
        if info.nesting_depth > max_nesting_depth {
            max_nesting_depth = info.nesting_depth;
        }

        // Fail closed if nested loop shadows an enclosing loop's iterator variable
        for &anc_idx in &info.ancestor_chain {
            if raw_loops[anc_idx].iter_var == grp.iter_var {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!(
                        "nested loop {} reuses enclosing loop {} iterator `{}`",
                        grp.loop_idx, anc_idx, grp.iter_var
                    ),
                ));
            }
        }

        // Fail closed if loop body mutates its own bound/iterator or any ancestor's bound/iterator
        if let Some((_, origin_idx)) = info
            .mutated_slots
            .iter()
            .find(|(s, _)| s == &grp.count_var)
        {
            let code = if is_nested || *origin_idx != idx {
                E_VCGEN_MEASURE_NONDECREASING
            } else {
                E_VCGEN_MEASURE_NON_DECREASING
            };
            return Err(VcGenRefineError::new(
                code,
                format!(
                    "loop {} upper bound `{}` mutated inside loop {}",
                    grp.loop_idx, grp.count_var, origin_idx
                ),
            ));
        }
        if let Some((_, origin_idx)) = info.mutated_slots.iter().find(|(s, _)| s == &grp.iter_var)
        {
            let code = if is_nested || *origin_idx != idx {
                E_VCGEN_MEASURE_NONDECREASING
            } else {
                E_VCGEN_MEASURE_NON_DECREASING
            };
            return Err(VcGenRefineError::new(
                code,
                format!(
                    "loop {} iterator `{}` mutated inside loop {}",
                    grp.loop_idx, grp.iter_var, origin_idx
                ),
            ));
        }
        for &anc_idx in &info.ancestor_chain {
            let anc = &raw_loops[anc_idx];
            if info
                .mutated_slots
                .iter()
                .any(|(s, _)| s == &anc.count_var || s == &anc.iter_var)
            {
                return Err(VcGenRefineError::new(
                    E_VCGEN_MEASURE_NONDECREASING,
                    format!(
                        "nested loop {} mutates enclosing loop {} control variable (`{}` / `{}`)",
                        grp.loop_idx, anc_idx, anc.count_var, anc.iter_var
                    ),
                ));
            }
        }

        let iter_slot = *slot_map.get(&grp.iter_var).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("loop {} iterator `{}` missing from slot map", grp.loop_idx, grp.iter_var),
            )
        })?;
        let count_slot = *slot_map.get(&grp.count_var).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("loop {} bound `{}` missing from slot map", grp.loop_idx, grp.count_var),
            )
        })?;
        let termination_measure =
            validate_loop_termination_measure(raw_loops, idx, &info.ancestor_chain)?;
        measure_strs.push(format!(
            "loop#{}:{} (explicit={},step={})",
            grp.loop_idx,
            termination_measure.canonical_expr(),
            termination_measure.explicit_annotation(),
            termination_measure.step_decrease()
        ));

        let mut parsed_invs: Vec<InvClauseAst> = Vec::with_capacity(grp.raw_invs.len());
        let mut declared_write_frames: Vec<LoopFrameSlice> = Vec::new();
        let mut preserved_bufs: Vec<String> = Vec::new();

        for raw in &grp.raw_invs {
            let ast = parse_inv_clause(raw, &grp.iter_var)?;
            // Fail-closed entry, preservation, bitwise, and frame preflight checks for every `@inv`!
            match &ast {
                InvClauseAst::IterBound { iter_var, bound } => {
                    if iter_var != &grp.iter_var {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` references `{iter_var}` instead of iterator `{}`",
                                grp.loop_idx, grp.iter_var
                            ),
                        ));
                    }
                    match bound {
                        InvValExprAst::Var(v) if v == &grp.count_var => {}
                        InvValExprAst::Const64(0) => {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails loop preservation: `{} <= 0` is violated on iteration 0 -> 1 when `{}` > 0",
                                    grp.loop_idx, grp.iter_var, grp.count_var
                                ),
                            ));
                        }
                        _ => {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails preservation check against loop upper bound `{}`",
                                    grp.loop_idx, grp.count_var
                                ),
                            ));
                        }
                    }
                }
                InvClauseAst::ForallMemU8Eq {
                    buf_var,
                    iter_var: _,
                    val,
                } => {
                    let claimed_sym = resolve_inv_val_expr(val, &slot_defs);
                    let matching_store = grp
                        .direct_u8_stores
                        .iter()
                        .find(|(b, s_idx, _)| b == buf_var && s_idx == &grp.iter_var);
                    let Some((_, _, stored_var)) = matching_store else {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` fails preservation: loop body has no `buf.store.u8 {buf_var}, {}, _` establishing element `{}`",
                                grp.loop_idx, grp.iter_var, grp.iter_var
                            ),
                        ));
                    };
                    let stored_sym = resolve_symbolic_var(stored_var, &slot_defs, 0);
                    if !symbolic_u8_exprs_agree(&claimed_sym, &stored_sym) {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` violates loop preservation: claimed byte `{claimed_sym:?}` disagrees with stored value `{stored_var}` (`{stored_sym:?}`)",
                                grp.loop_idx
                            ),
                        ));
                    }
                }
                InvClauseAst::WritesOnly { buf_var, iter_var } => {
                    if param_gprs.get(buf_var.as_str()).copied() != Some("rsi") {
                        let code = if is_nested {
                            E_VCGEN_FRAME_ESCAPE
                        } else {
                            E_VCGEN_INV_PRESERVATION_FAILED
                        };
                        return Err(VcGenRefineError::new(
                            code,
                            format!(
                                "loop {} `@inv {raw}` targets `{buf_var}`, which is not the writable `rsi` buffer",
                                grp.loop_idx
                            ),
                        ));
                    }
                    for store in &info.all_stores {
                        if &store.buf_var != buf_var {
                            let code = if store.origin_loop_idx != idx || is_nested {
                                E_VCGEN_FRAME_ESCAPE
                            } else {
                                E_VCGEN_INV_PRESERVATION_FAILED
                            };
                            return Err(VcGenRefineError::new(
                                code,
                                format!(
                                    "loop {} `@inv {raw}` violated by {} store to `{}` outside `{buf_var}` (origin loop {})",
                                    grp.loop_idx, store.width, store.buf_var, store.origin_loop_idx
                                ),
                            ));
                        }
                    }
                    declared_write_frames.push(LoopFrameSlice {
                        buf_var: buf_var.clone(),
                        start: InvValExprAst::Const64(0),
                        end: InvValExprAst::Var(iter_var.clone()),
                    });
                }
                InvClauseAst::WritesOnlyRange { buf_var, start, end } => {
                    if param_gprs.get(buf_var.as_str()).copied() != Some("rsi") {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_FRAME_ESCAPE,
                            format!(
                                "loop {} `@inv {raw}` targets `{buf_var}`, which is not the writable `rsi` buffer",
                                grp.loop_idx
                            ),
                        ));
                    }
                    if let (InvValExprAst::Const64(lo), InvValExprAst::Const64(hi)) = (start, end) {
                        if lo > hi {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_FRAME_ESCAPE,
                                format!(
                                    "loop {} `@inv {raw}` has inverted slice bounds [{lo}..{hi})",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    }
                    for store in &info.all_stores {
                        if &store.buf_var != buf_var {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_FRAME_ESCAPE,
                                format!(
                                    "loop {} `@inv {raw}` escaped by {} store to `{}` outside `{buf_var}`",
                                    grp.loop_idx, store.width, store.buf_var
                                ),
                            ));
                        }
                        if let SymbolicSlotExpr::Const(c_idx) =
                            resolve_symbolic_var(&store.idx_var, &slot_defs, 0)
                        {
                            if let InvValExprAst::Const64(lo) = start {
                                if c_idx < *lo {
                                    return Err(VcGenRefineError::new(
                                        E_VCGEN_FRAME_ESCAPE,
                                        format!(
                                            "loop {} store index {c_idx} escapes below declared slice start {lo}",
                                            grp.loop_idx
                                        ),
                                    ));
                                }
                            }
                            if let InvValExprAst::Const64(hi) = end {
                                if c_idx >= *hi {
                                    return Err(VcGenRefineError::new(
                                        E_VCGEN_FRAME_ESCAPE,
                                        format!(
                                            "loop {} store index {c_idx} escapes at/above declared slice end {hi}",
                                            grp.loop_idx
                                        ),
                                    ));
                                }
                            }
                        }
                    }
                    declared_write_frames.push(LoopFrameSlice {
                        buf_var: buf_var.clone(),
                        start: start.clone(),
                        end: end.clone(),
                    });
                }
                InvClauseAst::Preserved { buf_var, .. } => {
                    for store in &info.all_stores {
                        if &store.buf_var == buf_var {
                            let code = if store.origin_loop_idx != idx || is_nested {
                                E_VCGEN_FRAME_ESCAPE
                            } else {
                                E_VCGEN_INV_PRESERVATION_FAILED
                            };
                            return Err(VcGenRefineError::new(
                                code,
                                format!(
                                    "loop {} `@inv {raw}` violated: loop {} mutates preserved buffer `{buf_var}`",
                                    grp.loop_idx, store.origin_loop_idx
                                ),
                            ));
                        }
                    }
                    preserved_bufs.push(buf_var.clone());
                }
                InvClauseAst::DisjointSlices {
                    lhs_buf,
                    lhs_bound: _,
                    rhs_buf,
                    rhs_bound: _,
                } => {
                    if !slot_map.contains_key(lhs_buf.as_str())
                        || !slot_map.contains_key(rhs_buf.as_str())
                    {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!(
                                "loop {} `@inv {raw}` references undefined buffer(s) `{lhs_buf}`, `{rhs_buf}`",
                                grp.loop_idx
                            ),
                        ));
                    }
                    if lhs_buf == rhs_buf {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_FRAME_ESCAPE,
                            format!(
                                "loop {} `@inv {raw}` asserts self-disjoint buffer `{lhs_buf}`",
                                grp.loop_idx
                            ),
                        ));
                    }
                }
                InvClauseAst::SliceEq {
                    dst_buf,
                    src_buf,
                    bound: _,
                } => {
                    if !slot_map.contains_key(dst_buf.as_str())
                        || !slot_map.contains_key(src_buf.as_str())
                    {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!(
                                "loop {} `@inv {raw}` references undefined buffer(s) `{dst_buf}`, `{src_buf}`",
                                grp.loop_idx
                            ),
                        ));
                    }
                    let writes_dst = info.all_stores.iter().any(|s| &s.buf_var == dst_buf);
                    if writes_dst {
                        let has_matching_copy = info.all_stores.iter().any(|st| {
                            &st.buf_var == dst_buf
                                && info.direct_loads.iter().any(|ld| {
                                    ld.width == st.width
                                        && &ld.buf_var == src_buf
                                        && ld.idx_var == st.idx_var
                                        && (ld.dst_var == st.val_var
                                            || matches!(
                                                resolve_symbolic_var(&st.val_var, &slot_defs, 0),
                                                SymbolicSlotExpr::LoadU8 { ref buf, ref idx }
                                                    if buf == src_buf && idx == &st.idx_var
                                            ))
                                })
                        });
                        if !has_matching_copy {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails preservation: write to `{dst_buf}` does not copy loaded element from `{src_buf}`",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    }
                }
                InvClauseAst::BitwiseMaskClosed { var, mask } => {
                    if !slot_map.contains_key(var.as_str()) {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` references undefined slot `{var}`",
                                grp.loop_idx
                            ),
                        ));
                    }
                    // Verify initial definition (if defined outside loop) satisfies mask closure
                    let in_loop_writes: Vec<&str> = info
                        .in_loop_assignments
                        .iter()
                        .filter(|(lhs, _)| lhs == var)
                        .map(|(_, rhs)| rhs.as_str())
                        .collect();
                    if in_loop_writes.is_empty() {
                        let init_ok = match resolve_symbolic_var(var, &slot_defs, 0) {
                            SymbolicSlotExpr::Const(c) => (c & *mask) == c,
                            SymbolicSlotExpr::BitAndConst { mask: m, .. } => (m & *mask) == m,
                            SymbolicSlotExpr::LoadU8 { .. } => (0xff & *mask) == 0xff,
                            _ => false,
                        };
                        if !init_ok {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails entry check: `{var}` is not provably closed under mask 0x{mask:x}",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    } else {
                        for rhs in in_loop_writes {
                            if !rhs_preserves_mask_closed(rhs, *mask, var, &slot_defs) {
                                return Err(VcGenRefineError::new(
                                    E_VCGEN_INV_PRESERVATION_FAILED,
                                    format!(
                                        "loop {} `@inv {raw}` violates bitwise preservation on `{var} = {rhs}` (mask 0x{mask:x})",
                                        grp.loop_idx
                                    ),
                                ));
                            }
                        }
                    }
                }
                InvClauseAst::BitwiseMaskEq {
                    var,
                    mask,
                    expected,
                } => {
                    if !slot_map.contains_key(var.as_str()) {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` references undefined slot `{var}`",
                                grp.loop_idx
                            ),
                        ));
                    }
                    if (*expected & !*mask) != 0 {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` unsatisfiable: expected 0x{expected:x} has bits outside mask 0x{mask:x}",
                                grp.loop_idx
                            ),
                        ));
                    }
                    let in_loop_writes: Vec<&str> = info
                        .in_loop_assignments
                        .iter()
                        .filter(|(lhs, _)| lhs == var)
                        .map(|(_, rhs)| rhs.as_str())
                        .collect();
                    if in_loop_writes.is_empty() {
                        let init_ok = match resolve_symbolic_var(var, &slot_defs, 0) {
                            SymbolicSlotExpr::Const(c) => (c & *mask) == *expected,
                            SymbolicSlotExpr::BitAndConst { mask: m, .. } => {
                                *expected == 0 && (m & *mask) == 0
                            }
                            _ => false,
                        };
                        if !init_ok {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails entry check for `{var}` under mask 0x{mask:x} == 0x{expected:x}",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    } else {
                        for rhs in in_loop_writes {
                            if !rhs_preserves_mask_eq(rhs, *mask, *expected, var, &slot_defs) {
                                return Err(VcGenRefineError::new(
                                    E_VCGEN_INV_PRESERVATION_FAILED,
                                    format!(
                                        "loop {} `@inv {raw}` violates alignment/mask preservation on `{var} = {rhs}`",
                                        grp.loop_idx
                                    ),
                                ));
                            }
                        }
                    }
                }
                InvClauseAst::RangeBounds { var, lo, hi } => {
                    if !slot_map.contains_key(var.as_str()) {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` references undefined slot `{var}`",
                                grp.loop_idx
                            ),
                        ));
                    }
                    if let InvValExprAst::Const64(hi_c) = hi {
                        if lo > hi_c {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` has empty range {lo} > {hi_c}",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    }
                    if var == &grp.iter_var {
                        if *lo != 0 || *hi != InvValExprAst::Var(grp.count_var.clone()) {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails iterator range preservation against `0..={}`",
                                    grp.loop_idx, grp.count_var
                                ),
                            ));
                        }
                    }
                }
                InvClauseAst::SlotCmp { lhs_var, op, rhs } => {
                    if lhs_var == &grp.iter_var && *op == "ult" {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` fails loop exit/preservation: strict `<` does not hold at exit `{} == {}`",
                                grp.loop_idx, grp.iter_var, grp.count_var
                            ),
                        ));
                    }
                    if lhs_var == &grp.iter_var && *op == "eq" {
                        if matches!(rhs, InvValExprAst::Const64(_)) {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails preservation: iterator `{}` advances every step",
                                    grp.loop_idx, grp.iter_var
                                ),
                            ));
                        }
                    }
                }
            }
            parsed_invs.push(ast);
        }

        // Enforce inner-frame subset composition (`inner_frame ⊆ outer_frame`) against all ancestors!
        for &anc_idx in &info.ancestor_chain {
            let anc_grp = &raw_loops[anc_idx];
            let anc_preserved = &loop_preserved_bufs[anc_idx];
            for store in &info.all_stores {
                if anc_preserved.iter().any(|p| p == &store.buf_var) {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_FRAME_ESCAPE,
                        format!(
                            "nested loop {} writes `{}` which is `@inv preserved` by enclosing loop {}",
                            grp.loop_idx, store.buf_var, anc_idx
                        ),
                    ));
                }
            }
            let anc_frames = &loop_write_frames[anc_idx];
            if !anc_frames.is_empty() {
                for store in &info.all_stores {
                    if !anc_frames.iter().any(|f| f.buf_var == store.buf_var) {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_FRAME_ESCAPE,
                            format!(
                                "nested loop {} stores to `{}` outside enclosing loop {} write frame",
                                grp.loop_idx, store.buf_var, anc_idx
                            ),
                        ));
                    }
                }
                for inner_frame in &declared_write_frames {
                    let contained = anc_frames.iter().any(|outer_frame| {
                        frame_slice_is_subset(inner_frame, outer_frame, grp, anc_grp, &slot_defs)
                    });
                    if !contained {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_FRAME_ESCAPE,
                            format!(
                                "nested loop {} declared write frame `{}[{:?}..{:?})` is not a provable subset of enclosing loop {} frame",
                                grp.loop_idx,
                                inner_frame.buf_var,
                                inner_frame.start,
                                inner_frame.end,
                                anc_idx
                            ),
                        ));
                    }
                }
            }
        }

        loop_write_frames.push(declared_write_frames.clone());
        loop_preserved_bufs.push(preserved_bufs);

        let inv_joined = grp.raw_invs.join(" ∧ ");
        let term_obligation = if termination_measure.is_lexicographic() {
            format!(
                "∀ outerRem innerRem : Nat, innerRem > 0 → Prod.Lex Nat.lt Nat.lt (outerRem, innerRem - 1) (outerRem, innerRem)  -- lexicographic `{}` (`{}`)",
                termination_measure.canonical_expr(),
                termination_measure.well_founded_relation()
            )
        } else {
            format!(
                "∀ k n : Nat, k < n → (n - (k + 1)) < (n - k)  -- decreasing measure `{}` (step = 1, well-founded Nat)",
                termination_measure.canonical_expr()
            )
        };
        let pres_obligation = if let Some(parent_idx) = info.parent_loop_idx {
            format!(
                "∀ k e mw g, k < (e {count_slot}).toNat → Inv_{} k e mw g → wpStmt a body (fun e1 m1 g1 => e1 {count_slot} = e {count_slot} ∧ Inv_{} (k + 1) (updateSlot e1 {iter_slot} (BitVec.ofNat 64 k + 1#64)) m1 g1 ∧ vcGenWritesOnlyRange_subset frame_{} frame_{parent_idx}) Q e mw g",
                grp.loop_idx, grp.loop_idx, grp.loop_idx
            )
        } else {
            format!(
                "∀ k e mw g, k < (e {count_slot}).toNat → Inv_{} k e mw g → wpStmt a body (fun e1 m1 g1 => e1 {count_slot} = e {count_slot} ∧ Inv_{} (k + 1) (updateSlot e1 {iter_slot} (BitVec.ofNat 64 k + 1#64)) m1 g1) Q e mw g",
                grp.loop_idx, grp.loop_idx
            )
        };
        let obligations = vec![
            make_vc_obligation(
                VcObligationKind::LoopEntry,
                grp.loop_idx,
                format!(
                    "∀ e mw g, pre e mw g → ({count_slot} ≠ {iter_slot}) ∧ Inv_{} 0 (updateSlot e {iter_slot} 0#64) mw g  -- [{inv_joined}]",
                    grp.loop_idx
                ),
            ),
            make_vc_obligation(
                VcObligationKind::LoopPreservation,
                grp.loop_idx,
                pres_obligation,
            ),
            make_vc_obligation(
                VcObligationKind::LoopTermination,
                grp.loop_idx,
                term_obligation,
            ),
            make_vc_obligation(
                VcObligationKind::LoopExit,
                grp.loop_idx,
                format!(
                    "∀ e mw g, Inv_{} (e {count_slot}).toNat e mw g → g.ok = true ∧ post (e retSlot) e mw g",
                    grp.loop_idx
                ),
            ),
        ];
        total_vcs = total_vcs.saturating_add(obligations.len());

        let mut plan_h = blake3::Hasher::new();
        plan_h.update(VCGEN_VC_BUNDLE_DOMAIN.as_bytes());
        plan_h.update(&[0u8]);
        plan_h.update(&(grp.loop_idx as u64).to_le_bytes());
        plan_h.update(&(info.nesting_depth as u64).to_le_bytes());
        match info.parent_loop_idx {
            Some(parent) => {
                plan_h.update(&[1u8]);
                plan_h.update(&(parent as u64).to_le_bytes());
            }
            None => {
                plan_h.update(&[0u8]);
            }
        }
        plan_h.update(&iter_slot.to_le_bytes());
        plan_h.update(&count_slot.to_le_bytes());
        plan_h.update(termination_measure.canonical_expr().as_bytes());
        plan_h.update(&[0u8]);
        for ob in &obligations {
            plan_h.update(&ob.digest_blake3);
        }
        let plan_blake3 = *plan_h.finalize().as_bytes();
        bundle_hasher.update(&plan_blake3);

        plans.push(BoundedLoopVcPlan {
            loop_idx: grp.loop_idx,
            parent_loop_idx: info.parent_loop_idx,
            nesting_depth: info.nesting_depth,
            iter_var: grp.iter_var.clone(),
            count_var: grp.count_var.clone(),
            iter_slot,
            count_slot,
            inv_clauses: parsed_invs,
            declared_write_frames,
            inner_frame_subset_verified: true,
            termination_measure,
            obligations,
            plan_blake3,
        });
    }

    let loop_measure_blake3 = hash_str_list(VCGEN_LOOP_MEASURE_DOMAIN, &measure_strs);
    bundle_hasher.update(&loop_measure_blake3);
    let vc_bundle_blake3 = *bundle_hasher.finalize().as_bytes();
    let summary = VcGenPreflightSummary {
        verification_stage: VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
        execution_admitted: false,
        bounded_loop_count: plans.len(),
        nested_loop_count,
        max_nesting_depth,
        generated_vc_count: total_vcs,
        all_measures_strictly_decreasing: plans
            .iter()
            .all(|p| p.termination_measure.well_founded_nat && p.termination_measure.step_decrease > 0),
        inv_preservation_preflight_ok: true,
        inner_frame_subsets_verified: plans.iter().all(|p| p.inner_frame_subset_verified),
        vc_bundle_blake3,
    };
    Ok((plans, loop_measure_blake3, summary))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vcgen_refine_pipeline::{
        AnnotatedNssaSpec, LinearInsnBound, CALLEE_SAVED_VALID_MASK,
    };

    fn parse_kernel(src: &str) -> Result<AnnotatedNssaSpec, VcGenRefineError> {
        let bound = LinearInsnBound::new(30, 12, 1024).expect("valid bound");
        AnnotatedNssaSpec::parse(src, bound, 0, CALLEE_SAVED_VALID_MASK)
    }

    #[test]
    fn nested_loop_lexicographic_bitwise_and_frame_subset_passes_preflight() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn nested_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 4
  %c5a = const 90
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %acc = i64.and %val, %c255
    @inv %r <= %rounds
    @inv (%acc & 255) == %acc
    @inv writes_only_range %out[0..%len)
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      %acc = i64.xor %acc, %c5a
    }
    buf.store.u8 %out, %i, %acc
  }
  ret %len
}
"#;
        let spec = parse_kernel(src).expect("nested loop with valid lex measure and frame subset");
        assert_eq!(spec.loop_vc_plans().len(), 2);
        let outer = &spec.loop_vc_plans()[0];
        let inner = &spec.loop_vc_plans()[1];
        assert_eq!(outer.parent_loop_idx(), None);
        assert_eq!(outer.nesting_depth(), 0);
        assert!(!outer.termination_measure().is_lexicographic());
        assert_eq!(inner.parent_loop_idx(), Some(0));
        assert_eq!(inner.nesting_depth(), 1);
        assert!(inner.termination_measure().is_lexicographic());
        assert_eq!(
            inner.termination_measure().well_founded_relation(),
            "Prod.Lex Nat.lt Nat.lt"
        );
        assert!(inner.inner_frame_subset_verified());
        assert_eq!(spec.preflight_summary().nested_loop_count(), 1);
        assert_eq!(spec.preflight_summary().max_nesting_depth(), 1);
        assert_eq!(spec.preflight_summary().generated_vc_count(), 8);
        assert!(!spec.preflight_summary().execution_admitted());
    }

    #[test]
    fn slice_disjoint_and_slice_eq_copy_passes_preflight() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn slice_copy(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  @inv %i <= %len
  @inv disjoint %out[0..%len), %ro[0..%len)
  @inv slice_eq %out[0..%i), %ro[0..%i)
  @inv writes_only %out[0..%i)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %b = buf.load.u8 %ro, %i
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
"#;
        let spec = parse_kernel(src).expect("slice_copy with disjoint/slice_eq passes preflight");
        assert_eq!(spec.loop_vc_plans().len(), 1);
        assert!(spec.preflight_summary().inv_preservation_preflight_ok());
    }

    #[test]
    fn neg_nested_inner_frame_escape_buffer_rejected_fail_closed() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn bad_escape(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 2
  %byte = i64.and %val, %c255
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @inv preserved %ro[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    @inv %r <= %rounds
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      buf.store.u8 %ro, %r, %byte
    }
    buf.store.u8 %out, %i, %byte
  }
  ret %len
}
"#;
        let err = parse_kernel(src).expect_err("inner write to %ro must fail closed");
        assert_eq!(err.code, E_VCGEN_FRAME_ESCAPE);
    }

    #[test]
    fn neg_nested_inner_frame_range_widening_rejected_fail_closed() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn bad_range_escape(buf.u8 %ro, buf.u8 %out, %len: i64, %extra: i64) -> i64 {
  %c255 = const 255
  %rounds = const 2
  %byte = i64.and %extra, %c255
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    @inv %r <= %rounds
    @inv writes_only_range %out[0..%extra)
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      %acc = i64.and %byte, %c255
    }
    buf.store.u8 %out, %i, %byte
  }
  ret %len
}
"#;
        let err = parse_kernel(src).expect_err("inner frame widening past outer bound must fail");
        assert_eq!(err.code, E_VCGEN_FRAME_ESCAPE);
    }

    #[test]
    fn neg_self_aliasing_disjoint_rejected_fail_closed() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn bad_alias(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %byte = i64.and %val, %c255
  @inv %i <= %len
  @inv disjoint %out[0..%len), %out[0..%len)
  @inv writes_only %out[0..%i)
  for %i in 0..%len {
    buf.store.u8 %out, %i, %byte
  }
  ret %len
}
"#;
        let err = parse_kernel(src).expect_err("self-disjoint buffer claim must fail closed");
        assert_eq!(err.code, E_VCGEN_FRAME_ESCAPE);
    }

    #[test]
    fn neg_nested_lexicographic_measure_nondecreasing_rejected_fail_closed() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn bad_lex_measure(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 4
  %byte = i64.and %val, %c255
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    @inv %r <= %rounds
    @decreases (%rounds - %r, %len - %i)
    for %r in 0..%rounds {
      %tmp = i64.and %byte, %c255
    }
    buf.store.u8 %out, %i, %byte
  }
  ret %len
}
"#;
        let err = parse_kernel(src).expect_err("reversed lexicographic tuple must fail closed");
        assert_eq!(err.code, E_VCGEN_MEASURE_NONDECREASING);
    }

    #[test]
    fn neg_nested_inner_mutating_outer_bound_rejected_fail_closed() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn bad_bound_mutation(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c1 = const 1
  %rounds = const 2
  @inv %i <= %len
  @decreases %len - %i
  for %i in 0..%len {
    @inv %r <= %rounds
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      %len = i64.add %len, %c1
    }
  }
  ret %len
}
"#;
        let err = parse_kernel(src).expect_err("inner loop mutating outer %len must fail closed");
        assert_eq!(err.code, E_VCGEN_MEASURE_NONDECREASING);
    }

    #[test]
    fn neg_poisoned_bitwise_mask_invariant_rejected_fail_closed() {
        let src = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn bad_mask_inv(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 2
  @inv %i <= %len
  @inv writes_only_range %out[0..%len)
  @decreases %len - %i
  for %i in 0..%len {
    %acc = i64.and %val, %c255
    @inv %r <= %rounds
    @inv (%acc & 255) == %acc
    @decreases (%len - %i, %rounds - %r)
    for %r in 0..%rounds {
      %acc = i64.add %acc, %val
    }
    buf.store.u8 %out, %i, %acc
  }
  ret %len
}
"#;
        let err = parse_kernel(src).expect_err("unmasked i64.add must violate (%acc & 255) == %acc");
        assert_eq!(err.code, E_VCGEN_INV_PRESERVATION_FAILED);
    }
}
