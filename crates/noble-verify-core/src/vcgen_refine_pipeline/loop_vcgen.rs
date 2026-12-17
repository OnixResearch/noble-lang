//! Bounded-loop `@inv` / `@decreases` 4-obligation VCGen & preflight preservation checker
//! (extracted submodule of [`super`] for bedrock LOC discipline; `#![no_std]` + `alloc`).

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

/// Parsed scalar expression appearing in a consumer `@inv` clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvValExprAst {
    Var(String),
    Const64(u64),
    BitAndConst { var: String, mask: u64 },
}

/// Parsed bounded-loop `@inv` clause (zero silent ignores).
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
    Preserved {
        buf_var: String,
        bound_var: String,
    },
    SlotCmp {
        lhs_var: String,
        op: &'static str,
        rhs: InvValExprAst,
    },
}

/// Checked decreasing termination measure for a bounded `for %iter in 0..%count` loop.
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopTerminationMeasure {
    count_var: String,
    iter_var: String,
    explicit_annotation: bool,
    canonical_expr: String,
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

/// Consumer-generated bounded-loop `@inv` + decreasing termination measure VC plan.
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedLoopVcPlan {
    loop_idx: usize,
    iter_var: String,
    count_var: String,
    iter_slot: u64,
    count_slot: u64,
    inv_clauses: Vec<InvClauseAst>,
    termination_measure: LoopTerminationMeasure,
    obligations: Vec<GeneratedVcObligation>,
    plan_blake3: [u8; 32],
}

impl BoundedLoopVcPlan {
    pub const fn loop_idx(&self) -> usize {
        self.loop_idx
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
/// — kernel admission is minted ONLY by [`verify_native_refine_export_nostd`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VcGenPreflightSummary {
    verification_stage: &'static str,
    execution_admitted: bool,
    bounded_loop_count: usize,
    generated_vc_count: usize,
    all_measures_strictly_decreasing: bool,
    inv_preservation_preflight_ok: bool,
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
    pub const fn generated_vc_count(&self) -> usize {
        self.generated_vc_count
    }
    pub const fn all_measures_strictly_decreasing(&self) -> bool {
        self.all_measures_strictly_decreasing
    }
    pub const fn inv_preservation_preflight_ok(&self) -> bool {
        self.inv_preservation_preflight_ok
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
    CopyOf(String),
    Other,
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
    if let Some(hex) = t.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok()
    } else {
        t.parse::<u64>().ok()
    }
}

fn parse_inv_val_expr(raw: &str) -> Result<InvValExprAst, VcGenRefineError> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        if let Some((lhs, rhs)) = inner.split_once('&') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if lhs.starts_with('%') && lhs.len() > 1 {
                if let Some(mask) = parse_u64_lit_strict(rhs) {
                    return Ok(InvValExprAst::BitAndConst {
                        var: lhs.to_string(),
                        mask,
                    });
                }
            }
        }
    }
    if trimmed.starts_with('%') && trimmed.len() > 1 {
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
                format!("`mem.u8[...]` index `{}` disagrees with quantifier `{qvar}`", idx_var.trim()),
            ));
        }
        let val = parse_inv_val_expr(rhs_val.trim())?;
        return Ok(InvClauseAst::ForallMemU8Eq {
            buf_var: buf_var.trim().to_string(),
            iter_var: hi_var.to_string(),
            val,
        });
    }
    if let Some(rest) = trimmed.strip_prefix("writes_only ") {
        let Some((buf_raw, range_raw)) = rest.trim().split_once('[') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("malformed `writes_only` `@inv` clause `{clause}`"),
            ));
        };
        let range_inner = range_raw.strip_suffix(')').ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`writes_only` `@inv` range must end with `)`: `{clause}`"),
            )
        })?;
        let hi_var = range_inner.strip_prefix("0..").ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`writes_only` `@inv` range must start with `0..`: `{clause}`"),
            )
        })?;
        let hi_var = hi_var.trim();
        if hi_var != expected_iter_var {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!(
                    "`writes_only` `@inv` bound `{hi_var}` disagrees with loop iterator `{expected_iter_var}`"
                ),
            ));
        }
        return Ok(InvClauseAst::WritesOnly {
            buf_var: buf_raw.trim().to_string(),
            iter_var: hi_var.to_string(),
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
    for (sym, op_name) in [("<=", "ule"), ("==", "eq"), (">=", "uge"), ("<", "ult")] {
        if let Some((lhs_raw, rhs_raw)) = trimmed.split_once(sym) {
            let lhs = lhs_raw.trim();
            if !lhs.starts_with('%') || lhs.len() <= 1 {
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
    count_var: &str,
    iter_var: &str,
    raw_decreases: Option<&str>,
) -> Result<LoopTerminationMeasure, VcGenRefineError> {
    let canonical_expr = format!("{count_var} - {iter_var}");
    let explicit_annotation = match raw_decreases {
        Some(raw) => {
            let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
            let expected_compact = format!("{count_var}-{iter_var}");
            if compact != expected_compact {
                return Err(VcGenRefineError::new(
                    E_VCGEN_MEASURE_NON_DECREASING,
                    format!(
                        "`@decreases {raw}` is not a strictly decreasing well-founded measure for `for {iter_var} in 0..{count_var}` (expected `{canonical_expr}`)"
                    ),
                ));
            }
            true
        }
        None => false,
    };
    Ok(LoopTerminationMeasure {
        count_var: count_var.to_string(),
        iter_var: iter_var.to_string(),
        explicit_annotation,
        canonical_expr,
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
    let mut plans: Vec<BoundedLoopVcPlan> = Vec::with_capacity(raw_loops.len());
    let mut measure_strs: Vec<String> = Vec::with_capacity(raw_loops.len());
    let mut bundle_hasher = blake3::Hasher::new();
    bundle_hasher.update(VCGEN_VC_BUNDLE_DOMAIN.as_bytes());
    bundle_hasher.update(&[0u8]);
    bundle_hasher.update(&(raw_loops.len() as u64).to_le_bytes());

    let mut total_vcs = 0usize;
    for grp in raw_loops {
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
        let termination_measure = validate_loop_termination_measure(
            &grp.count_var,
            &grp.iter_var,
            grp.raw_decreases.as_deref(),
        )?;
        measure_strs.push(format!(
            "loop#{}:{} (explicit={},step={})",
            grp.loop_idx,
            termination_measure.canonical_expr(),
            termination_measure.explicit_annotation(),
            termination_measure.step_decrease()
        ));

        let mut parsed_invs: Vec<InvClauseAst> = Vec::with_capacity(grp.raw_invs.len());
        for raw in &grp.raw_invs {
            let ast = parse_inv_clause(raw, &grp.iter_var)?;
            // Fail-closed entry & loop-preservation preflight checks for every parsed `@inv`!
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
                        .find(|(b, idx, _)| b == buf_var && idx == &grp.iter_var);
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
                InvClauseAst::WritesOnly {
                    buf_var,
                    iter_var: _,
                } => {
                    if param_gprs.get(buf_var.as_str()).copied() != Some("rsi") {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` targets `{buf_var}`, which is not the writable `rsi` buffer",
                                grp.loop_idx
                            ),
                        ));
                    }
                    for (store_buf, _, _) in &grp.direct_u8_stores {
                        if store_buf != buf_var {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` violated by store to `{store_buf}` outside `{buf_var}`",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    }
                }
                InvClauseAst::Preserved { buf_var, .. } => {
                    for (store_buf, _, _) in &grp.direct_u8_stores {
                        if store_buf == buf_var {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` violated: loop mutates preserved buffer `{buf_var}`",
                                    grp.loop_idx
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

        let inv_joined = grp.raw_invs.join(" ∧ ");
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
                format!(
                    "∀ k e mw g, k < (e {count_slot}).toNat → Inv_{} k e mw g → wpStmt a body (fun e1 m1 g1 => e1 {count_slot} = e {count_slot} ∧ Inv_{} (k + 1) (updateSlot e1 {iter_slot} (BitVec.ofNat 64 k + 1#64)) m1 g1) Q e mw g",
                    grp.loop_idx, grp.loop_idx
                ),
            ),
            make_vc_obligation(
                VcObligationKind::LoopTermination,
                grp.loop_idx,
                format!(
                    "∀ k n : Nat, k < n → (n - (k + 1)) < (n - k)  -- decreasing measure `{}` (step = 1, well-founded Nat)",
                    termination_measure.canonical_expr()
                ),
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
            iter_var: grp.iter_var.clone(),
            count_var: grp.count_var.clone(),
            iter_slot,
            count_slot,
            inv_clauses: parsed_invs,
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
        generated_vc_count: total_vcs,
        all_measures_strictly_decreasing: plans
            .iter()
            .all(|p| p.termination_measure.well_founded_nat && p.termination_measure.step_decrease > 0),
        inv_preservation_preflight_ok: true,
        vc_bundle_blake3,
    };
    Ok((plans, loop_measure_blake3, summary))
}

