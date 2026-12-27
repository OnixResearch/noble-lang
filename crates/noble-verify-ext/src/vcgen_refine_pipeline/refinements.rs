#![forbid(unsafe_code)]
//! Consumer-owned first-order `.nssa` refinement types, canonical `refine_type_id`
//! hashing, capture-avoiding desugaring into `@pre`/`@post` VC obligations, fail-closed
//! forgery rejection (`E_REFINE_INVARIANT_FORGERY`), and contravariant-input /
//! covariant-output subtyping variance verification (`check_refinement_subtyping_variance`,
//! `E_NSTO_SUBTYPE_VARIANCE_VIOLATION`).
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO POSIX, ZERO `..` struct
//! wildcards, ZERO raw `bool` parameters on public APIs. Extracted submodule of [`super`]
//! to preserve the bedrock LOC ceiling on `vcgen_refine_pipeline.rs`.

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};

use noble_pcc_elf_core::blake3_core::blake3_hash_domain_nul_payload;
use noble_ssa_ast::ast::AstError;

use crate::refinement_types::{
    canonicalize_pred_with_binder, encode_canon_pred, encode_u32_le, instantiate_canon_pred,
    normalize_pred, orient_and_fold_cmp, parse_pod_struct_block, parse_refined_fn_signature,
    parse_type_alias_decl, split_top_level_commas, validate_param_ident as validate_var_ident,
    validate_type_ident, BinderRole, RefinementTypeEnv,
};
pub use crate::refinement_types::{
    format_canon_expr, format_canon_pred, CanonCmpOp, CanonFieldBase, CanonRefineExpr,
    CanonRefinePred, CanonicalPodStruct, CanonicalRefinedType,
    FreshBinderGenerator as FreshBinderGen, PodFieldDecl, PodStructDecl, RefineArithOp,
    RefineBaseType, RefineCmpOp, RefineExpr, RefinePred, RefinePrimType, RefineTypeId,
    RefinedTypeRef, TypeAliasDecl, E_REFINE_ALIAS_CYCLE, E_REFINE_BINDER_CAPTURE,
    E_REFINE_CAPACITY_EXCEEDED, E_REFINE_DEPTH_EXCEEDED, E_REFINE_DUPLICATE_DECL, E_REFINE_PARSE,
    E_REFINE_UNKNOWN_ALIAS, E_REFINE_UNSUPPORTED_PRED, MAX_REFINE_ALIASES, MAX_REFINE_ALIAS_CHAIN,
    MAX_REFINE_CONJUNCTS, MAX_REFINE_PARAMS, MAX_REFINE_PRED_DEPTH, MAX_REFINE_STRUCTS,
    MAX_REFINE_STRUCT_FIELDS, MAX_REFINE_STRUCT_INVS, MAX_REFINE_TOKENS,
    REFINE_CANON_FORMAT_VERSION, REFINE_STRUCT_ID_DOMAIN, REFINE_TYPE_ID_DOMAIN,
};

use super::{VcGenRefineError, VCGEN_CONTRACT_ID_DOMAIN, VCGEN_SPEC_ID_DOMAIN};

fn map_refine_ast_err(e: AstError) -> VcGenRefineError {
    let code = match e.code.as_str() {
        E_REFINE_UNSUPPORTED_PRED => E_REFINE_UNSUPPORTED_PRED,
        E_REFINE_ALIAS_CYCLE => E_REFINE_ALIAS_CYCLE,
        E_REFINE_UNKNOWN_ALIAS => E_REFINE_UNKNOWN_ALIAS,
        E_REFINE_DUPLICATE_DECL => E_REFINE_DUPLICATE_DECL,
        E_REFINE_BINDER_CAPTURE => E_REFINE_BINDER_CAPTURE,
        E_REFINE_PARSE => E_REFINE_PARSE,
        E_REFINE_DEPTH_EXCEEDED => E_REFINE_DEPTH_EXCEEDED,
        E_REFINE_CAPACITY_EXCEEDED => E_REFINE_CAPACITY_EXCEEDED,
        _ => E_REFINE_PARSE,
    };
    VcGenRefineError::new(code, e.message)
}

/// Content-addressed domain separator for refinement subtyping edges (`A <: B`).
pub const REFINE_SUBTYPE_EDGE_DOMAIN: &str = "noble-refine-subtype-edge/v1";

/// Content-addressed domain separator for callee upgrade variance certificates (`C -> C'`).
pub const REFINE_UPGRADE_CERT_DOMAIN: &str = "noble-refine-upgrade-cert/v1";

/// Content-addressed domain separator for desugared refinement VC obligations.
pub const REFINE_VC_OBLIGATION_DOMAIN: &str = "noble-refine-vc-obligation/v1";

/// Machine-checkable fail-closed denial codes specific to VC desugaring & subtyping.
pub const E_REFINE_INVARIANT_FORGERY: &str = "E_REFINE_INVARIANT_FORGERY";
pub const E_NSTO_SUBTYPE_VARIANCE_VIOLATION: &str = "E_NSTO_SUBTYPE_VARIANCE_VIOLATION";

/// Deterministic structural limits specific to subtyping entailment.
pub const MAX_REFINE_SUBTYPE_SPLITS: usize = 8;
pub const MAX_REFINE_EXCLUDED_VALS: usize = 64;

/// Origin classification for each consumer-desugared refinement VC obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefinementObligationOrigin {
    ParamRefinementPre,
    ParamPodFieldPre,
    ParamPodStructInvPre,
    ExplicitPre,
    ReturnRefinementPost,
    ReturnPodFieldPost,
    ReturnPodStructInvPost,
    ExplicitPost,
    CallSiteArgCheck,
    PodConstructorFieldCheck,
    PodConstructorStructInvCheck,
    PodUpdaterFieldCheck,
    PodUpdaterStructInvCheck,
}

impl RefinementObligationOrigin {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ParamRefinementPre => "param_refinement_pre",
            Self::ParamPodFieldPre => "param_pod_field_pre",
            Self::ParamPodStructInvPre => "param_pod_struct_inv_pre",
            Self::ExplicitPre => "explicit_pre",
            Self::ReturnRefinementPost => "return_refinement_post",
            Self::ReturnPodFieldPost => "return_pod_field_post",
            Self::ReturnPodStructInvPost => "return_pod_struct_inv_post",
            Self::ExplicitPost => "explicit_post",
            Self::CallSiteArgCheck => "call_site_arg_check",
            Self::PodConstructorFieldCheck => "pod_constructor_field_check",
            Self::PodConstructorStructInvCheck => "pod_constructor_struct_inv_check",
            Self::PodUpdaterFieldCheck => "pod_updater_field_check",
            Self::PodUpdaterStructInvCheck => "pod_updater_struct_inv_check",
        }
    }
}

/// Single consumer-desugared refinement VC obligation bound by BLAKE3 digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DesugaredRefinementVc {
    origin: RefinementObligationOrigin,
    target_label: String,
    canon_pred: CanonRefinePred,
    canonical_clause: String,
    lean_obligation: String,
    digest_blake3: [u8; 32],
}

impl DesugaredRefinementVc {
    pub const fn origin(&self) -> RefinementObligationOrigin {
        self.origin
    }

    pub fn target_label(&self) -> &str {
        &self.target_label
    }

    pub fn canon_pred(&self) -> &CanonRefinePred {
        &self.canon_pred
    }

    pub fn canonical_clause(&self) -> &str {
        &self.canonical_clause
    }

    pub fn lean_obligation(&self) -> &str {
        &self.lean_obligation
    }

    pub const fn digest_blake3(&self) -> [u8; 32] {
        self.digest_blake3
    }
}

/// Resolved type of a parameter or return value (either refined scalar or POD struct).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedParamType {
    Scalar(CanonicalRefinedType),
    PodStruct(CanonicalPodStruct),
}

impl ResolvedParamType {
    pub const fn type_id(&self) -> RefineTypeId {
        match self {
            Self::Scalar(s) => s.refine_type_id(),
            Self::PodStruct(p) => p.struct_type_id(),
        }
    }
}

/// Consumer-owned desugared specification for one `.nssa` function carrying canonical
/// `refine_type_id`s, desugared `@pre`/`@post` VC obligations, checked call/struct-site
/// obligations, zero-overhead stripped executable `.nssa`, and Layer 1/2 `spec_id`/`contract_id`.
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DesugaredRefinementSpec {
    fn_name: String,
    param_names: Vec<String>,
    param_types: Vec<ResolvedParamType>,
    return_type: ResolvedParamType,
    desugared_pre_obligations: Vec<DesugaredRefinementVc>,
    desugared_post_obligations: Vec<DesugaredRefinementVc>,
    checked_site_obligations: Vec<DesugaredRefinementVc>,
    executable_nssa_lines: Vec<String>,
    runtime_checks_injected: usize,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
}

impl DesugaredRefinementSpec {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn param_names(&self) -> &[String] {
        &self.param_names
    }

    pub fn param_types(&self) -> &[ResolvedParamType] {
        &self.param_types
    }

    pub fn return_type(&self) -> &ResolvedParamType {
        &self.return_type
    }

    pub fn desugared_pre_obligations(&self) -> &[DesugaredRefinementVc] {
        &self.desugared_pre_obligations
    }

    pub fn desugared_post_obligations(&self) -> &[DesugaredRefinementVc] {
        &self.desugared_post_obligations
    }

    pub fn checked_site_obligations(&self) -> &[DesugaredRefinementVc] {
        &self.checked_site_obligations
    }

    pub fn executable_nssa_lines(&self) -> &[String] {
        &self.executable_nssa_lines
    }

    pub const fn runtime_checks_injected(&self) -> usize {
        self.runtime_checks_injected
    }

    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }
}

/// Content-addressed refinement subtyping certificate edge `sub_type_id <: sup_type_id`.
/// Private constructor — minted only after semantic entailment succeeds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefinementSubtypeEdge {
    sub_type_id: RefineTypeId,
    sup_type_id: RefineTypeId,
    edge_digest_blake3: [u8; 32],
}

impl RefinementSubtypeEdge {
    pub const fn sub_type_id(&self) -> RefineTypeId {
        self.sub_type_id
    }

    pub const fn sup_type_id(&self) -> RefineTypeId {
        self.sup_type_id
    }

    pub const fn edge_digest_blake3(&self) -> [u8; 32] {
        self.edge_digest_blake3
    }
}

/// Callee contract descriptor for contravariant-input / covariant-output upgrade checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementCalleeContract {
    pub param_types: Vec<CanonicalRefinedType>,
    pub return_type: CanonicalRefinedType,
    pub max_stack_bytes: u64,
    pub max_insn_bound: u64,
}

impl RefinementCalleeContract {
    /// Compute canonical Layer-2 contract digest over parameter & return `refine_type_id`s
    /// and resource bounds (invariant to alias names and conjunct ordering).
    pub fn canonical_contract_id(&self) -> Result<[u8; 32], VcGenRefineError> {
        let Self {
            param_types,
            return_type,
            max_stack_bytes,
            max_insn_bound,
        } = self;
        let mut payload = Vec::new();
        encode_u32_le(param_types.len(), "callee_params", &mut payload)
            .map_err(map_refine_ast_err)?;
        for pt in param_types {
            payload.extend_from_slice(pt.refine_type_id().as_bytes());
        }
        payload.extend_from_slice(return_type.refine_type_id().as_bytes());
        payload.extend_from_slice(&max_stack_bytes.to_le_bytes());
        payload.extend_from_slice(&max_insn_bound.to_le_bytes());
        Ok(blake3_hash_domain_nul_payload(
            VCGEN_CONTRACT_ID_DOMAIN.as_bytes(),
            &payload,
        ))
    }
}

/// Content-addressed zero-reproof live callee upgrade certificate (`C -> C'`) proving:
/// - contravariant input widening (`in_C[i] <: in_C'[i]` for all `i`),
/// - covariant output narrowing (`out_C' <: out_C`), and
/// - monotone resource bounds (`stack' <= stack && insn' <= insn`).
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementUpgradeCertificate {
    input_edges: Vec<RefinementSubtypeEdge>,
    output_edge: RefinementSubtypeEdge,
    old_contract_id: [u8; 32],
    new_contract_id: [u8; 32],
    certificate_blake3: [u8; 32],
}

impl RefinementUpgradeCertificate {
    pub fn input_edges(&self) -> &[RefinementSubtypeEdge] {
        &self.input_edges
    }

    pub const fn output_edge(&self) -> RefinementSubtypeEdge {
        self.output_edge
    }

    pub const fn old_contract_id(&self) -> [u8; 32] {
        self.old_contract_id
    }

    pub const fn new_contract_id(&self) -> [u8; 32] {
        self.new_contract_id
    }

    pub const fn certificate_blake3(&self) -> [u8; 32] {
        self.certificate_blake3
    }
}

// ---------------------------------------------------------------------------
// Thin Error-Adapter Wrappers Over Canonical `crate::refinement_types`
// ---------------------------------------------------------------------------

pub fn parse_refine_pred(raw: &str) -> Result<RefinePred, VcGenRefineError> {
    crate::refinement_types::parse_refine_pred(raw).map_err(map_refine_ast_err)
}

pub fn compute_refine_type_id(
    base_prim: RefinePrimType,
    canon_pred: &CanonRefinePred,
) -> Result<(Vec<u8>, RefineTypeId), VcGenRefineError> {
    crate::refinement_types::compute_refine_type_id(base_prim, canon_pred)
        .map_err(map_refine_ast_err)
}

pub fn canonicalize_refinement_type(
    base_prim: RefinePrimType,
    raw_pred: &str,
    explicit_binder: Option<&str>,
    allowed_free_vars: &BTreeSet<String>,
) -> Result<CanonicalRefinedType, VcGenRefineError> {
    let pred = parse_refine_pred(raw_pred)?;
    canonicalize_pred_with_binder(base_prim, &pred, explicit_binder, allowed_free_vars)
        .map_err(map_refine_ast_err)
}

fn format_lean_expr(expr: &CanonRefineExpr) -> String {
    match expr {
        CanonRefineExpr::DeBruijn(k) => format!("bvar_{k}"),
        CanonRefineExpr::Imm(v) => format!("({v} : Nat)"),
        CanonRefineExpr::Var(name) => name.trim_start_matches('%').to_string(),
        CanonRefineExpr::FieldRef { base, field } => match base {
            CanonFieldBase::DeBruijn(k) => format!("bvar_{k}_{field}"),
            CanonFieldBase::Var(v) => format!("{}_{field}", v.trim_start_matches('%')),
        },
        CanonRefineExpr::BinOp { op, lhs, rhs } => {
            let op_s = match op {
                RefineArithOp::Add => "+",
                RefineArithOp::Sub => "-",
                RefineArithOp::Mul => "*",
                RefineArithOp::Div => "/",
                RefineArithOp::Rem => "%",
                RefineArithOp::Band => "&&&",
                RefineArithOp::Bor => "|||",
                RefineArithOp::Bxor => "^^^",
                RefineArithOp::Shl => "<<<",
                RefineArithOp::Shr => ">>>",
            };
            format!(
                "({} {op_s} {})",
                format_lean_expr(lhs),
                format_lean_expr(rhs)
            )
        }
        CanonRefineExpr::BitNot(inner) => format!("(~~~{})", format_lean_expr(inner)),
    }
}

fn format_lean_pred(pred: &CanonRefinePred) -> String {
    match pred {
        CanonRefinePred::BoolLit(true) => "True".to_string(),
        CanonRefinePred::BoolLit(false) => "False".to_string(),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            let op_s = match op {
                CanonCmpOp::Eq => "=",
                CanonCmpOp::Ne => "≠",
                CanonCmpOp::Lt => "<",
                CanonCmpOp::Le => "≤",
            };
            format!(
                "({} {op_s} {})",
                format_lean_expr(lhs),
                format_lean_expr(rhs)
            )
        }
        CanonRefinePred::Not(inner) => format!("(¬ {})", format_lean_pred(inner)),
        CanonRefinePred::And(items) => {
            let parts: Vec<String> = items.iter().map(format_lean_pred).collect();
            format!("({})", parts.join(" ∧ "))
        }
        CanonRefinePred::Or(items) => {
            let parts: Vec<String> = items.iter().map(format_lean_pred).collect();
            format!("({})", parts.join(" ∨ "))
        }
    }
}

/// Replace struct field projections (`#0.<field>` or `Var(<field>)`) with concrete field
/// value expressions (used when checking POD struct constructors and field updaters).
fn instantiate_struct_inv_with_fields(
    inv: &CanonRefinePred,
    field_values: &BTreeMap<String, CanonRefineExpr>,
) -> CanonRefinePred {
    fn sub_e(
        expr: &CanonRefineExpr,
        fields: &BTreeMap<String, CanonRefineExpr>,
    ) -> CanonRefineExpr {
        match expr {
            CanonRefineExpr::FieldRef {
                base: CanonFieldBase::DeBruijn(0),
                field,
            } => {
                if let Some(val) = fields.get(field) {
                    val.clone()
                } else {
                    expr.clone()
                }
            }
            CanonRefineExpr::Var(name) => {
                if let Some(val) = fields.get(name) {
                    val.clone()
                } else {
                    expr.clone()
                }
            }
            CanonRefineExpr::BinOp { op, lhs, rhs } => CanonRefineExpr::BinOp {
                op: *op,
                lhs: Box::new(sub_e(lhs, fields)),
                rhs: Box::new(sub_e(rhs, fields)),
            },
            CanonRefineExpr::BitNot(inner) => {
                CanonRefineExpr::BitNot(Box::new(sub_e(inner, fields)))
            }
            other => other.clone(),
        }
    }

    match inv {
        CanonRefinePred::BoolLit(b) => CanonRefinePred::BoolLit(*b),
        CanonRefinePred::Cmp { op, lhs, rhs } => CanonRefinePred::Cmp {
            op: *op,
            lhs: sub_e(lhs, field_values),
            rhs: sub_e(rhs, field_values),
        },
        CanonRefinePred::Not(inner) => CanonRefinePred::Not(Box::new(
            instantiate_struct_inv_with_fields(inner, field_values),
        )),
        CanonRefinePred::And(items) => CanonRefinePred::And(
            items
                .iter()
                .map(|p| instantiate_struct_inv_with_fields(p, field_values))
                .collect(),
        ),
        CanonRefinePred::Or(items) => CanonRefinePred::Or(
            items
                .iter()
                .map(|p| instantiate_struct_inv_with_fields(p, field_values))
                .collect(),
        ),
    }
}

// ---------------------------------------------------------------------------
// Sound First-Order Interval + Bitmask + Predicate Entailment Checker
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct ScalarFact {
    lo: i128,
    hi: i128,
    must_be_zero: u64,
    must_be_one: u64,
    excluded: BTreeSet<i128>,
}

impl ScalarFact {
    fn from_prim(prim: RefinePrimType) -> Self {
        let (lo, hi) = prim.value_bounds();
        let must_be_zero = match prim {
            RefinePrimType::U8 => !u64::from(u8::MAX),
            RefinePrimType::U16 => !u64::from(u16::MAX),
            RefinePrimType::U32 => !u64::from(u32::MAX),
            RefinePrimType::Bool => !1u64,
            _ => 0u64,
        };
        Self {
            lo,
            hi,
            must_be_zero,
            must_be_one: 0u64,
            excluded: BTreeSet::new(),
        }
    }

    fn from_const(v: u64) -> Self {
        Self {
            lo: i128::from(v),
            hi: i128::from(v),
            must_be_zero: !v,
            must_be_one: v,
            excluded: BTreeSet::new(),
        }
    }

    fn tighten_endpoints(&mut self) {
        while self.lo <= self.hi && self.excluded.contains(&self.lo) {
            self.lo = self.lo.saturating_add(1);
        }
        while self.lo <= self.hi && self.excluded.contains(&self.hi) {
            self.hi = self.hi.saturating_sub(1);
        }
    }

    fn is_contradiction(&self) -> bool {
        if self.lo > self.hi {
            return true;
        }
        if (self.must_be_zero & self.must_be_one) != 0 {
            return true;
        }
        if self.lo == self.hi {
            if self.excluded.contains(&self.lo) {
                return true;
            }
            if self.lo >= 0 && self.lo <= i128::from(u64::MAX) {
                let v = self.lo as u64;
                if (v & self.must_be_zero) != 0 || (v & self.must_be_one) != self.must_be_one {
                    return true;
                }
            }
        }
        false
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum EntailmentVerdict {
    Proven,
    Unproved,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AbstractFactEnv {
    facts: BTreeMap<String, ScalarFact>,
    known_preds: Vec<CanonRefinePred>,
    unreachable: bool,
}

impl AbstractFactEnv {
    fn new() -> Self {
        Self {
            facts: BTreeMap::new(),
            known_preds: Vec::new(),
            unreachable: false,
        }
    }

    fn bind_prim(&mut self, name: &str, prim: RefinePrimType) {
        self.facts
            .insert(name.to_string(), ScalarFact::from_prim(prim));
    }

    fn bind_const(&mut self, name: &str, val: u64) {
        self.facts
            .insert(name.to_string(), ScalarFact::from_const(val));
    }

    fn key_of_expr(expr: &CanonRefineExpr) -> Option<String> {
        match expr {
            CanonRefineExpr::DeBruijn(k) => Some(format!("#{k}")),
            CanonRefineExpr::Var(v) => Some(v.clone()),
            CanonRefineExpr::FieldRef { base, field } => match base {
                CanonFieldBase::DeBruijn(k) => Some(format!("#{k}.{field}")),
                CanonFieldBase::Var(v) => Some(format!("{v}.{field}")),
            },
            _ => None,
        }
    }

    fn fact_mut(&mut self, key: &str) -> &mut ScalarFact {
        self.facts
            .entry(key.to_string())
            .or_insert_with(|| ScalarFact::from_prim(RefinePrimType::U64))
    }

    fn assume_pred(&mut self, pred: &CanonRefinePred) {
        if self.unreachable {
            return;
        }
        match pred {
            CanonRefinePred::BoolLit(true) => {}
            CanonRefinePred::BoolLit(false) => {
                self.unreachable = true;
            }
            CanonRefinePred::And(items) => {
                for item in items {
                    self.assume_pred(item);
                }
            }
            CanonRefinePred::Not(inner) => {
                self.assume_negated_pred(inner);
            }
            CanonRefinePred::Or(_) => {
                self.known_preds.push(pred.clone());
            }
            CanonRefinePred::Cmp { op, lhs, rhs } => {
                self.known_preds.push(pred.clone());
                self.assume_cmp(*op, lhs, rhs);
            }
        }
    }

    fn assume_negated_pred(&mut self, pred: &CanonRefinePred) {
        if self.unreachable {
            return;
        }
        match pred {
            CanonRefinePred::BoolLit(b) => {
                if *b {
                    self.unreachable = true;
                }
            }
            CanonRefinePred::Not(inner) => self.assume_pred(inner),
            CanonRefinePred::Or(items) => {
                // De Morgan: !(A || B) => !A && !B
                for item in items {
                    self.assume_negated_pred(item);
                }
            }
            CanonRefinePred::Cmp { op, lhs, rhs } => {
                let inv = match op {
                    CanonCmpOp::Eq => RefineCmpOp::Ne,
                    CanonCmpOp::Ne => RefineCmpOp::Eq,
                    CanonCmpOp::Lt => RefineCmpOp::Ge,
                    CanonCmpOp::Le => RefineCmpOp::Gt,
                };
                if let Ok(neg) = orient_and_fold_cmp(inv, lhs.clone(), rhs.clone()) {
                    self.assume_pred(&neg);
                }
            }
            CanonRefinePred::And(_) => {
                self.known_preds
                    .push(CanonRefinePred::Not(Box::new(pred.clone())));
            }
        }
    }

    fn assume_cmp(&mut self, op: CanonCmpOp, lhs: &CanonRefineExpr, rhs: &CanonRefineExpr) {
        // Pattern 1: `(x & mask) == val` (or symmetric `val == (x & mask)`).
        if op == CanonCmpOp::Eq {
            let bit_pair = match (lhs, rhs) {
                (
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                    CanonRefineExpr::Imm(val),
                )
                | (
                    CanonRefineExpr::Imm(val),
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                ) => match (bl.as_ref(), br.as_ref()) {
                    (v_expr, CanonRefineExpr::Imm(mask)) | (CanonRefineExpr::Imm(mask), v_expr) => {
                        Self::key_of_expr(v_expr).map(|k| (k, *mask, *val))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((key, mask, val)) = bit_pair {
                if (val & !mask) != 0 {
                    self.unreachable = true;
                    return;
                }
                let f = self.fact_mut(&key);
                f.must_be_one |= val;
                f.must_be_zero |= mask & !val;
                if f.is_contradiction() {
                    self.unreachable = true;
                }
                return;
            }
        }

        // Pattern 2: var <op> imm or imm <op> var.
        if let (Some(key), CanonRefineExpr::Imm(c)) = (Self::key_of_expr(lhs), rhs) {
            let ci = i128::from(*c);
            let f = self.fact_mut(&key);
            match op {
                CanonCmpOp::Eq => {
                    f.lo = f.lo.max(ci);
                    f.hi = f.hi.min(ci);
                    f.must_be_one |= *c;
                    f.must_be_zero |= !*c;
                }
                CanonCmpOp::Ne => {
                    if f.excluded.len() < MAX_REFINE_EXCLUDED_VALS {
                        f.excluded.insert(ci);
                    }
                }
                CanonCmpOp::Le => {
                    f.hi = f.hi.min(ci);
                }
                CanonCmpOp::Lt => {
                    f.hi = f.hi.min(ci.saturating_sub(1));
                }
            }
            f.tighten_endpoints();
            if f.is_contradiction() {
                self.unreachable = true;
            }
            return;
        }
        if let (CanonRefineExpr::Imm(c), Some(key)) = (lhs, Self::key_of_expr(rhs)) {
            let ci = i128::from(*c);
            let f = self.fact_mut(&key);
            match op {
                CanonCmpOp::Eq => {
                    f.lo = f.lo.max(ci);
                    f.hi = f.hi.min(ci);
                    f.must_be_one |= *c;
                    f.must_be_zero |= !*c;
                }
                CanonCmpOp::Ne => {
                    if f.excluded.len() < MAX_REFINE_EXCLUDED_VALS {
                        f.excluded.insert(ci);
                    }
                }
                CanonCmpOp::Le => {
                    f.lo = f.lo.max(ci);
                }
                CanonCmpOp::Lt => {
                    f.lo = f.lo.max(ci.saturating_add(1));
                }
            }
            f.tighten_endpoints();
            if f.is_contradiction() {
                self.unreachable = true;
            }
            return;
        }

        // Pattern 3: varA == varB (intersect bounds).
        if op == CanonCmpOp::Eq {
            if let (Some(ka), Some(kb)) = (Self::key_of_expr(lhs), Self::key_of_expr(rhs)) {
                let fa = self
                    .facts
                    .get(&ka)
                    .cloned()
                    .unwrap_or_else(|| ScalarFact::from_prim(RefinePrimType::U64));
                let fb = self
                    .facts
                    .get(&kb)
                    .cloned()
                    .unwrap_or_else(|| ScalarFact::from_prim(RefinePrimType::U64));
                let mut merged = ScalarFact {
                    lo: fa.lo.max(fb.lo),
                    hi: fa.hi.min(fb.hi),
                    must_be_zero: fa.must_be_zero | fb.must_be_zero,
                    must_be_one: fa.must_be_one | fb.must_be_one,
                    excluded: fa.excluded.union(&fb.excluded).copied().collect(),
                };
                merged.tighten_endpoints();
                let contra = merged.is_contradiction();
                self.facts.insert(ka, merged.clone());
                self.facts.insert(kb, merged);
                if contra {
                    self.unreachable = true;
                }
            }
        }
    }

    fn eval_interval(&self, expr: &CanonRefineExpr) -> Option<(i128, i128)> {
        let u64_max = i128::from(u64::MAX);
        match expr {
            CanonRefineExpr::Imm(v) => Some((i128::from(*v), i128::from(*v))),
            CanonRefineExpr::DeBruijn(_)
            | CanonRefineExpr::Var(_)
            | CanonRefineExpr::FieldRef { base: _, field: _ } => {
                let key = Self::key_of_expr(expr)?;
                self.facts.get(&key).map(|f| (f.lo, f.hi))
            }
            CanonRefineExpr::BinOp { op, lhs, rhs } => {
                let (l_lo, l_hi) = self.eval_interval(lhs)?;
                let (r_lo, r_hi) = self.eval_interval(rhs)?;
                match op {
                    // Unsigned mod-2^64 arithmetic: only propagate tight intervals when
                    // wraparound is provably impossible (`0 <= lo <= hi <= u64::MAX`).
                    RefineArithOp::Add => {
                        if l_lo >= 0 && r_lo >= 0 {
                            let lo = l_lo.checked_add(r_lo)?;
                            let hi = l_hi.checked_add(r_hi)?;
                            if hi <= u64_max {
                                Some((lo, hi))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    // Unsigned mod-2^64 subtraction: underflows whenever `l_lo < r_hi`.
                    RefineArithOp::Sub => {
                        if l_lo >= 0 && r_lo >= 0 && l_lo >= r_hi && l_hi <= u64_max {
                            let lo = l_lo.checked_sub(r_hi)?;
                            let hi = l_hi.checked_sub(r_lo)?;
                            if lo >= 0 && hi <= u64_max {
                                Some((lo, hi))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    // Unsigned mod-2^64 multiplication: wraps whenever `hi > u64::MAX`.
                    RefineArithOp::Mul => {
                        if l_lo >= 0 && r_lo >= 0 {
                            let lo = l_lo.checked_mul(r_lo)?;
                            let hi = l_hi.checked_mul(r_hi)?;
                            if hi <= u64_max {
                                Some((lo, hi))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    RefineArithOp::Band => {
                        if l_lo >= 0 && r_lo >= 0 {
                            Some((0, l_hi.min(r_hi).min(u64_max)))
                        } else {
                            None
                        }
                    }
                    RefineArithOp::Shr => {
                        if l_lo >= 0 && l_hi <= u64_max && r_lo == r_hi && (0..64).contains(&r_lo) {
                            let s = r_lo as u32;
                            Some((l_lo >> s, l_hi >> s))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            CanonRefineExpr::BitNot(_) => None,
        }
    }

    fn entails(&self, target: &CanonRefinePred) -> EntailmentVerdict {
        if self.unreachable {
            return EntailmentVerdict::Proven;
        }
        if self.known_preds.contains(target) {
            return EntailmentVerdict::Proven;
        }
        match target {
            CanonRefinePred::BoolLit(true) => EntailmentVerdict::Proven,
            CanonRefinePred::BoolLit(false) => EntailmentVerdict::Unproved,
            CanonRefinePred::And(items) => {
                if items
                    .iter()
                    .all(|p| self.entails(p) == EntailmentVerdict::Proven)
                {
                    EntailmentVerdict::Proven
                } else {
                    EntailmentVerdict::Unproved
                }
            }
            CanonRefinePred::Or(items) => {
                if items
                    .iter()
                    .any(|p| self.entails(p) == EntailmentVerdict::Proven)
                {
                    EntailmentVerdict::Proven
                } else {
                    EntailmentVerdict::Unproved
                }
            }
            CanonRefinePred::Not(inner) => match inner.as_ref() {
                CanonRefinePred::BoolLit(false) => EntailmentVerdict::Proven,
                _ => EntailmentVerdict::Unproved,
            },
            CanonRefinePred::Cmp { op, lhs, rhs } => self.entails_cmp(*op, lhs, rhs),
        }
    }

    fn entails_cmp(
        &self,
        op: CanonCmpOp,
        lhs: &CanonRefineExpr,
        rhs: &CanonRefineExpr,
    ) -> EntailmentVerdict {
        // Reflexive comparison of identical expressions (`e == e` and `e <= e`).
        if matches!(op, CanonCmpOp::Eq | CanonCmpOp::Le) && lhs == rhs {
            return EntailmentVerdict::Proven;
        }
        // Check bitmask equality `(x & mask) == val`.
        if op == CanonCmpOp::Eq {
            let bit_pair = match (lhs, rhs) {
                (
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                    CanonRefineExpr::Imm(val),
                )
                | (
                    CanonRefineExpr::Imm(val),
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                ) => match (bl.as_ref(), br.as_ref()) {
                    (v_expr, CanonRefineExpr::Imm(mask)) | (CanonRefineExpr::Imm(mask), v_expr) => {
                        Self::key_of_expr(v_expr).map(|k| (k, *mask, *val))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((key, mask, val)) = bit_pair {
                if let Some(f) = self.facts.get(&key) {
                    if (val & !mask) == 0
                        && (f.must_be_one & mask) == val
                        && (f.must_be_zero & mask) == (mask & !val)
                    {
                        return EntailmentVerdict::Proven;
                    }
                }
            }
        }
        // Check interval discharge.
        if let (Some((l_lo, l_hi)), Some((r_lo, r_hi))) =
            (self.eval_interval(lhs), self.eval_interval(rhs))
        {
            match op {
                CanonCmpOp::Le if l_hi <= r_lo => return EntailmentVerdict::Proven,
                CanonCmpOp::Lt if l_hi < r_lo => return EntailmentVerdict::Proven,
                CanonCmpOp::Eq if l_lo == l_hi && r_lo == r_hi && l_lo == r_lo => {
                    return EntailmentVerdict::Proven;
                }
                CanonCmpOp::Ne if l_hi < r_lo || r_hi < l_lo => return EntailmentVerdict::Proven,
                _ => {}
            }
        }
        // Check excluded-value and bitmask proof for `var != const_expr` (including singleton vars).
        if op == CanonCmpOp::Ne {
            let l_iv = self.eval_interval(lhs);
            let r_iv = self.eval_interval(rhs);
            let check_key_vs_singleton = |key: &str, c_i128: i128| -> bool {
                let Some(f) = self.facts.get(key) else {
                    return false;
                };
                if f.excluded.contains(&c_i128) {
                    return true;
                }
                if c_i128 >= 0 && c_i128 <= i128::from(u64::MAX) {
                    let c = c_i128 as u64;
                    if (f.must_be_one & !c) != 0 || (f.must_be_zero & c) != 0 {
                        return true;
                    }
                }
                false
            };
            if let (Some(key), Some((r_lo, r_hi))) = (Self::key_of_expr(lhs), r_iv) {
                if r_lo == r_hi && check_key_vs_singleton(&key, r_lo) {
                    return EntailmentVerdict::Proven;
                }
            }
            if let (Some((l_lo, l_hi)), Some(key)) = (l_iv, Self::key_of_expr(rhs)) {
                if l_lo == l_hi && check_key_vs_singleton(&key, l_lo) {
                    return EntailmentVerdict::Proven;
                }
            }
        }
        EntailmentVerdict::Unproved
    }
}

/// Sound subtyping entailment with bounded disjunction case-splitting (`sub_pred => sup_pred`).
fn check_pred_implies_with_splits(
    env: &AbstractFactEnv,
    assumption: &CanonRefinePred,
    goal: &CanonRefinePred,
    splits_left: usize,
) -> EntailmentVerdict {
    if env.unreachable {
        return EntailmentVerdict::Proven;
    }
    match assumption {
        CanonRefinePred::Or(branches) => {
            if splits_left == 0 || branches.len() > MAX_REFINE_CONJUNCTS {
                return EntailmentVerdict::Unproved;
            }
            for br in branches {
                if check_pred_implies_with_splits(env, br, goal, splits_left.saturating_sub(1))
                    != EntailmentVerdict::Proven
                {
                    return EntailmentVerdict::Unproved;
                }
            }
            EntailmentVerdict::Proven
        }
        CanonRefinePred::And(items) => {
            // Split on first Or inside And if any, after assuming all non-Or items.
            let mut next_env = env.clone();
            let mut deferred_ors: Vec<&CanonRefinePred> = Vec::new();
            for item in items {
                match item {
                    CanonRefinePred::Or(_) => deferred_ors.push(item),
                    other => next_env.assume_pred(other),
                }
            }
            if next_env.entails(goal) == EntailmentVerdict::Proven {
                return EntailmentVerdict::Proven;
            }
            if let Some(first_or) = deferred_ors.first() {
                check_pred_implies_with_splits(
                    &next_env,
                    first_or,
                    goal,
                    splits_left.saturating_sub(1),
                )
            } else {
                EntailmentVerdict::Unproved
            }
        }
        other => {
            let mut next_env = env.clone();
            next_env.assume_pred(other);
            next_env.entails(goal)
        }
    }
}

// ---------------------------------------------------------------------------
// Public Subtyping & Contravariant/Covariant Upgrade Variance Verification
// ---------------------------------------------------------------------------

/// Verify semantic refinement subtyping `sub <: sup` and mint a content-addressed
/// [`RefinementSubtypeEdge`]. Rejects incompatible primitives or non-entailed predicates
/// fail-closed with [`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`].
pub fn check_refinement_subtype(
    sub: &CanonicalRefinedType,
    sup: &CanonicalRefinedType,
) -> Result<RefinementSubtypeEdge, VcGenRefineError> {
    if sub.base_prim() != sup.base_prim() {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "refinement subtyping base primitive mismatch: `{}` is not a subtype of `{}`",
                sub.base_prim().as_str(),
                sup.base_prim().as_str()
            ),
        ));
    }
    let proven = if noble_pcc_elf_core::pqc_lms_core::ct_root_eq(
        sub.refine_type_id().as_bytes(),
        sup.refine_type_id().as_bytes(),
    ) {
        true
    } else {
        let mut env = AbstractFactEnv::new();
        env.bind_prim("#0", sub.base_prim());
        check_pred_implies_with_splits(
            &env,
            sub.canon_pred(),
            sup.canon_pred(),
            MAX_REFINE_SUBTYPE_SPLITS,
        ) == EntailmentVerdict::Proven
    };
    if !proven {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "refinement subtyping failed: `{}` does not imply `{}`",
                sub.canon_pred_string(),
                sup.canon_pred_string()
            ),
        ));
    }
    let mut payload = Vec::with_capacity(64);
    payload.extend_from_slice(sub.refine_type_id().as_bytes());
    payload.extend_from_slice(sup.refine_type_id().as_bytes());
    let edge_digest_blake3 =
        blake3_hash_domain_nul_payload(REFINE_SUBTYPE_EDGE_DOMAIN.as_bytes(), &payload);
    Ok(RefinementSubtypeEdge {
        sub_type_id: sub.refine_type_id(),
        sup_type_id: sup.refine_type_id(),
        edge_digest_blake3,
    })
}

/// Prove zero-reproof live callee upgrade admissibility (`old_callee -> new_callee`) via:
/// 1. Exact parameter arity equality;
/// 2. **Contravariant inputs:** `old_in[i] <: new_in[i]` (wider or equal input refinements);
/// 3. **Covariant output:** `new_out <: old_out` (narrower or equal output refinement);
/// 4. **Monotone resource bounds:** `new.max_stack_bytes <= old.max_stack_bytes` and
///    `new.max_insn_bound <= old.max_insn_bound`.
///
/// Rejects any inverted or weakened variance fail-closed with [`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`].
pub fn check_refinement_subtyping_variance(
    old_callee: &RefinementCalleeContract,
    new_callee: &RefinementCalleeContract,
) -> Result<RefinementUpgradeCertificate, VcGenRefineError> {
    if old_callee.param_types.len() != new_callee.param_types.len() {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "callee upgrade arity mismatch: old={} vs new={}",
                old_callee.param_types.len(),
                new_callee.param_types.len()
            ),
        ));
    }
    if new_callee.max_stack_bytes > old_callee.max_stack_bytes {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "callee upgrade regresses max_stack_bytes: new={} > old={}",
                new_callee.max_stack_bytes, old_callee.max_stack_bytes
            ),
        ));
    }
    if new_callee.max_insn_bound > old_callee.max_insn_bound {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "callee upgrade regresses max_insn_bound: new={} > old={}",
                new_callee.max_insn_bound, old_callee.max_insn_bound
            ),
        ));
    }

    // Contravariant inputs: in_C[i] <: in_C'[i].
    let mut input_edges = Vec::with_capacity(old_callee.param_types.len());
    for (idx, (old_in, new_in)) in old_callee
        .param_types
        .iter()
        .zip(new_callee.param_types.iter())
        .enumerate()
    {
        let edge = check_refinement_subtype(old_in, new_in).map_err(|e| {
            VcGenRefineError::new(
                E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
                format!(
                    "contravariant input parameter #{idx} weakened: {}",
                    e.message
                ),
            )
        })?;
        input_edges.push(edge);
    }

    // Covariant output: out_C' <: out_C.
    let output_edge = check_refinement_subtype(&new_callee.return_type, &old_callee.return_type)
        .map_err(|e| {
            VcGenRefineError::new(
                E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
                format!("covariant output refinement weakened: {}", e.message),
            )
        })?;

    let old_contract_id = old_callee.canonical_contract_id()?;
    let new_contract_id = new_callee.canonical_contract_id()?;
    let mut cert_payload = Vec::new();
    cert_payload.extend_from_slice(&old_contract_id);
    cert_payload.extend_from_slice(&new_contract_id);
    encode_u32_le(input_edges.len(), "upgrade_input_edges", &mut cert_payload)
        .map_err(map_refine_ast_err)?;
    for edge in &input_edges {
        cert_payload.extend_from_slice(&edge.edge_digest_blake3());
    }
    cert_payload.extend_from_slice(&output_edge.edge_digest_blake3());
    cert_payload.extend_from_slice(&new_callee.max_stack_bytes.to_le_bytes());
    cert_payload.extend_from_slice(&new_callee.max_insn_bound.to_le_bytes());
    let certificate_blake3 =
        blake3_hash_domain_nul_payload(REFINE_UPGRADE_CERT_DOMAIN.as_bytes(), &cert_payload);

    Ok(RefinementUpgradeCertificate {
        input_edges,
        output_edge,
        old_contract_id,
        new_contract_id,
        certificate_blake3,
    })
}

/// Fail-closed consumer check verifying whether a value known to satisfy `source_type`
/// can legally coerce into `target_type` (rejecting raw unvalidated values with
/// [`E_REFINE_INVARIANT_FORGERY`]).
pub fn verify_refined_value_coercion(
    source_type: &CanonicalRefinedType,
    target_type: &CanonicalRefinedType,
) -> Result<RefinementSubtypeEdge, VcGenRefineError> {
    check_refinement_subtype(source_type, target_type).map_err(|e| {
        VcGenRefineError::new(
            E_REFINE_INVARIANT_FORGERY,
            format!(
                "unvalidated coercion into refined target rejected: {}",
                e.message
            ),
        )
    })
}

// ---------------------------------------------------------------------------
// Module-Level Consumer-Owned Desugaring & Forgery Rejection Verifier
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct ParsedFnDecl {
    name: String,
    params: Vec<(String, RefinedTypeRef)>,
    return_type: RefinedTypeRef,
    explicit_pres: Vec<RefinePred>,
    explicit_posts: Vec<RefinePred>,
    body_lines: Vec<String>,
}

fn parse_fn_header(
    line: &str,
) -> Result<(String, Vec<(String, RefinedTypeRef)>, RefinedTypeRef), VcGenRefineError> {
    if !line.trim().ends_with('{') {
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("fn header `{line}` missing `{{`"),
        ));
    }
    let sig = parse_refined_fn_signature(line).map_err(map_refine_ast_err)?;
    let params = sig.params.into_iter().map(|p| (p.name, p.ty)).collect();
    Ok((sig.name, params, sig.return_type))
}

fn resolve_param_type(
    table: &RefinementTypeEnv,
    ty: &RefinedTypeRef,
    role: BinderRole<'_>,
    allowed_outer: &BTreeSet<String>,
) -> Result<ResolvedParamType, VcGenRefineError> {
    if let RefineBaseType::Alias(ref name) = ty.base {
        if table.structs().contains_key(name) {
            if ty.inline_pred.is_some() {
                return Err(VcGenRefineError::new(
                    E_REFINE_PARSE,
                    format!(
                        "inline `where` on POD struct `{name}` must be declared via struct `@inv`"
                    ),
                ));
            }
            return Ok(ResolvedParamType::PodStruct(
                table
                    .resolve_struct_canonical_validated(name)
                    .map_err(map_refine_ast_err)?,
            ));
        }
    }
    Ok(ResolvedParamType::Scalar(
        table
            .resolve_type_ref_canonical_validated(ty, role, allowed_outer)
            .map_err(map_refine_ast_err)?,
    ))
}

fn make_vc_obligation(
    origin: RefinementObligationOrigin,
    target_label: impl Into<String>,
    canon_pred: CanonRefinePred,
) -> Result<DesugaredRefinementVc, VcGenRefineError> {
    let target_label = target_label.into();
    let canonical_clause = format_canon_pred(&canon_pred);
    let lean_obligation = format_lean_pred(&canon_pred);
    let mut payload = Vec::new();
    payload.extend_from_slice(origin.as_str().as_bytes());
    payload.push(0u8);
    payload.extend_from_slice(target_label.as_bytes());
    payload.push(0u8);
    encode_canon_pred(&canon_pred, &mut payload).map_err(map_refine_ast_err)?;
    let digest_blake3 =
        blake3_hash_domain_nul_payload(REFINE_VC_OBLIGATION_DOMAIN.as_bytes(), &payload);
    Ok(DesugaredRefinementVc {
        origin,
        target_label,
        canon_pred,
        canonical_clause,
        lean_obligation,
        digest_blake3,
    })
}

fn parse_u64_lit(raw: &str) -> Option<u64> {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        s.parse::<u64>().ok()
    }
}

fn operand_to_canon_expr(raw: &str) -> Result<CanonRefineExpr, VcGenRefineError> {
    let t = raw.trim();
    if let Some(v) = parse_u64_lit(t) {
        return Ok(CanonRefineExpr::Imm(v));
    }
    if let Some((base, field)) = t.split_once('.') {
        let b = validate_var_ident(base).map_err(map_refine_ast_err)?;
        let f = validate_type_ident(field, "POD field").map_err(map_refine_ast_err)?;
        return Ok(CanonRefineExpr::FieldRef {
            base: CanonFieldBase::Var(b),
            field: f,
        });
    }
    let v = validate_var_ident(t).map_err(map_refine_ast_err)?;
    Ok(CanonRefineExpr::Var(v))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BranchExit {
    MayFallthrough,
    AlwaysReturns,
}

#[derive(Clone, Debug)]
struct FunctionSignatureSummary {
    param_types: Vec<ResolvedParamType>,
    return_type: ResolvedParamType,
}

struct BodyCheckContext<'a> {
    fn_name: &'a str,
    return_type: &'a ResolvedParamType,
    table: &'a RefinementTypeEnv,
    callees: &'a BTreeMap<String, FunctionSignatureSummary>,
    struct_vars: BTreeMap<String, String>,
    site_obligations: &'a mut Vec<DesugaredRefinementVc>,
    fresh_gen: &'a mut FreshBinderGen,
}

fn check_body_block(
    lines: &[String],
    pos: &mut usize,
    env: &mut AbstractFactEnv,
    ctx: &mut BodyCheckContext<'_>,
    depth: usize,
) -> Result<BranchExit, VcGenRefineError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(VcGenRefineError::new(
            E_REFINE_DEPTH_EXCEEDED,
            "control-flow nesting depth exceeded",
        ));
    }
    while *pos < lines.len() {
        let line = lines[*pos].trim();
        *pos = pos.saturating_add(1);
        if line.is_empty() {
            continue;
        }
        if line == "}" {
            return Ok(BranchExit::MayFallthrough);
        }

        // `if <pred> {` ... `[} else { ... }]`
        if let Some(cond_rest) = line.strip_prefix("if ") {
            let cond_str = cond_rest
                .strip_suffix('{')
                .ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("`if` missing `{{` in `{line}`"))
                })?
                .trim();
            let raw_pred = parse_refine_pred(cond_str)?;
            let mut allowed = BTreeSet::new();
            for k in env.facts.keys() {
                allowed.insert(k.clone());
                if let Some((b, _)) = k.split_once('.') {
                    allowed.insert(b.to_string());
                }
            }
            for sv in ctx.struct_vars.keys() {
                allowed.insert(sv.clone());
            }
            let empty_primary = BTreeSet::new();
            let canon_cond = normalize_pred(&raw_pred, &empty_primary, &allowed, 0)
                .map_err(map_refine_ast_err)?;

            let mut then_env = env.clone();
            then_env.assume_pred(&canon_cond);
            let saved_structs = ctx.struct_vars.clone();
            let then_exit =
                check_body_block(lines, pos, &mut then_env, ctx, depth.saturating_add(1))?;
            ctx.struct_vars = saved_structs.clone();

            // Check optional `else {` on next line.
            if *pos < lines.len() && lines[*pos].trim() == "else {" {
                *pos = pos.saturating_add(1);
                let mut else_env = env.clone();
                else_env.assume_negated_pred(&canon_cond);
                let else_exit =
                    check_body_block(lines, pos, &mut else_env, ctx, depth.saturating_add(1))?;
                ctx.struct_vars = saved_structs;
                if then_exit == BranchExit::AlwaysReturns && else_exit == BranchExit::AlwaysReturns
                {
                    return Ok(BranchExit::AlwaysReturns);
                }
            } else if then_exit == BranchExit::AlwaysReturns {
                // Early-return guard: fallthrough path satisfies `!cond`.
                env.assume_negated_pred(&canon_cond);
            }
            continue;
        }

        // Return statement: `ret <expr>`
        if let Some(ret_raw) = line.strip_prefix("ret ") {
            let ret_expr = operand_to_canon_expr(ret_raw)?;
            match ctx.return_type {
                ResolvedParamType::Scalar(ret_ty) => {
                    let goal = instantiate_canon_pred(ret_ty.canon_pred(), &ret_expr);
                    if env.entails(&goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "fn `{}` return value `{}` fails to prove return refinement `{}`",
                                ctx.fn_name,
                                ret_raw.trim(),
                                format_canon_pred(&goal)
                            ),
                        ));
                    }
                }
                ResolvedParamType::PodStruct(ret_struct) => {
                    let ret_var = ret_raw.trim();
                    let Some(var_sname) = ctx.struct_vars.get(ret_var) else {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "fn `{}` cannot forge POD struct `{}` from non-struct value `{ret_var}`",
                                ctx.fn_name,
                                ret_struct.name()
                            ),
                        ));
                    };
                    if var_sname != ret_struct.name() {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "fn `{}` POD struct return type mismatch: got `{var_sname}`, expected `{}`",
                                ctx.fn_name,
                                ret_struct.name()
                            ),
                        ));
                    }
                }
            }
            return Ok(BranchExit::AlwaysReturns);
        }

        // Assignment statement: `<lhs> = <rhs>`
        if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
            let lhs = validate_var_ident(lhs_raw).map_err(map_refine_ast_err)?;
            ctx.fresh_gen.reserve(lhs.clone());
            let rhs = rhs_raw.trim();

            // 1. Constant literal: `const.u64 <N>`
            if let Some(imm_str) = rhs.strip_prefix("const.u64 ") {
                let v = parse_u64_lit(imm_str).ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("invalid const.u64 `{imm_str}`"))
                })?;
                env.bind_const(&lhs, v);
                continue;
            }

            // 2. POD struct constructor: `struct.new <StructName> { f1: v1, ... }`
            if let Some(snew_rest) = rhs.strip_prefix("struct.new ") {
                let open = snew_rest.find('{').ok_or_else(|| {
                    VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.new missing `{{`: `{line}`"),
                    )
                })?;
                let close = snew_rest.rfind('}').ok_or_else(|| {
                    VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.new missing `}}`: `{line}`"),
                    )
                })?;
                let sname = validate_type_ident(&snew_rest[..open], "POD struct")
                    .map_err(map_refine_ast_err)?;
                let canon_struct = ctx
                    .table
                    .resolve_struct_canonical_validated(&sname)
                    .map_err(map_refine_ast_err)?;
                let body = snew_rest[open + 1..close].trim();
                let mut provided: BTreeMap<String, CanonRefineExpr> = BTreeMap::new();
                if !body.is_empty() {
                    for entry in split_top_level_commas(body).map_err(map_refine_ast_err)? {
                        let Some((fn_raw, fv_raw)) = entry.split_once(':') else {
                            return Err(VcGenRefineError::new(
                                E_REFINE_PARSE,
                                format!("struct.new field `{entry}` missing `:`"),
                            ));
                        };
                        let fname =
                            validate_type_ident(fn_raw, "POD field").map_err(map_refine_ast_err)?;
                        let fexpr = operand_to_canon_expr(fv_raw)?;
                        if provided.insert(fname.clone(), fexpr).is_some() {
                            return Err(VcGenRefineError::new(
                                E_REFINE_DUPLICATE_DECL,
                                format!("duplicate field `{fname}` in struct.new `{sname}`"),
                            ));
                        }
                    }
                }
                for (fname, fty) in canon_struct.fields() {
                    let Some(arg_expr) = provided.get(fname) else {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!("struct.new `{sname}` missing required field `{fname}`"),
                        ));
                    };
                    let goal = instantiate_canon_pred(fty.canon_pred(), arg_expr);
                    if env.entails(&goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "forged POD field `{sname}.{fname}`: argument `{}` fails refinement `{}`",
                                format_canon_expr(arg_expr),
                                format_canon_pred(&goal)
                            ),
                        ));
                    }
                    ctx.site_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::PodConstructorFieldCheck,
                        format!("{lhs}.{fname}"),
                        goal,
                    )?);
                }
                for inv in canon_struct.canon_invariants() {
                    let goal = instantiate_struct_inv_with_fields(inv, &provided);
                    if env.entails(&goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "POD constructor `{sname}` violates struct `@inv`: `{}`",
                                format_canon_pred(&goal)
                            ),
                        ));
                    }
                    ctx.site_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::PodConstructorStructInvCheck,
                        format!("{lhs}@{sname}"),
                        goal,
                    )?);
                }
                // Bind verified field facts for `lhs.<field>` into `env`.
                for (fname, fty) in canon_struct.fields() {
                    let fkey = format!("{lhs}.{fname}");
                    env.bind_prim(&fkey, fty.base_prim());
                    let fpred = instantiate_canon_pred(
                        fty.canon_pred(),
                        &CanonRefineExpr::FieldRef {
                            base: CanonFieldBase::Var(lhs.clone()),
                            field: fname.clone(),
                        },
                    );
                    env.assume_pred(&fpred);
                    if let Some(arg_expr) = provided.get(fname) {
                        let eq_pred = CanonRefinePred::Cmp {
                            op: CanonCmpOp::Eq,
                            lhs: CanonRefineExpr::FieldRef {
                                base: CanonFieldBase::Var(lhs.clone()),
                                field: fname.clone(),
                            },
                            rhs: arg_expr.clone(),
                        };
                        env.assume_pred(&eq_pred);
                    }
                }
                ctx.struct_vars.insert(lhs, sname);
                continue;
            }

            // 3. POD struct field updater: `struct.set %s.<field>, <val>`
            if let Some(sset_rest) = rhs.strip_prefix("struct.set ") {
                let parts = split_top_level_commas(sset_rest).map_err(map_refine_ast_err)?;
                if parts.len() != 2 {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.set expects `<var>.<field>, <val>` in `{line}`"),
                    ));
                }
                let Some((svar_raw, field_raw)) = parts[0].split_once('.') else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.set target `{}` missing `.field`", parts[0]),
                    ));
                };
                let svar = validate_var_ident(svar_raw).map_err(map_refine_ast_err)?;
                let field_name =
                    validate_type_ident(field_raw, "POD field").map_err(map_refine_ast_err)?;
                let new_val = operand_to_canon_expr(&parts[1])?;
                let Some(sname) = ctx.struct_vars.get(&svar).cloned() else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!("struct.set receiver `{svar}` is not a verified POD struct"),
                    ));
                };
                let canon_struct = ctx
                    .table
                    .resolve_struct_canonical_validated(&sname)
                    .map_err(map_refine_ast_err)?;
                let Some(fty) = canon_struct.field_type(&field_name) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("POD struct `{sname}` has no field `{field_name}`"),
                    ));
                };
                let field_goal = instantiate_canon_pred(fty.canon_pred(), &new_val);
                if env.entails(&field_goal) != EntailmentVerdict::Proven {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!(
                            "forged POD update `{svar}.{field_name}`: value `{}` fails refinement `{}`",
                            format_canon_expr(&new_val),
                            format_canon_pred(&field_goal)
                        ),
                    ));
                }
                ctx.site_obligations.push(make_vc_obligation(
                    RefinementObligationOrigin::PodUpdaterFieldCheck,
                    format!("{lhs}.{field_name}"),
                    field_goal,
                )?);
                let mut updated_fields = BTreeMap::new();
                for (fn_i, _) in canon_struct.fields() {
                    if fn_i == &field_name {
                        updated_fields.insert(fn_i.clone(), new_val.clone());
                    } else {
                        updated_fields.insert(
                            fn_i.clone(),
                            CanonRefineExpr::FieldRef {
                                base: CanonFieldBase::Var(svar.clone()),
                                field: fn_i.clone(),
                            },
                        );
                    }
                }
                for inv in canon_struct.canon_invariants() {
                    let inv_goal = instantiate_struct_inv_with_fields(inv, &updated_fields);
                    if env.entails(&inv_goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "POD update `{svar}.{field_name}` violates struct `@inv`: `{}`",
                                format_canon_pred(&inv_goal)
                            ),
                        ));
                    }
                    ctx.site_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::PodUpdaterStructInvCheck,
                        format!("{lhs}@{sname}"),
                        inv_goal,
                    )?);
                }
                // Bind verified fields onto `lhs`.
                for (fn_i, ft_i) in canon_struct.fields() {
                    let fkey = format!("{lhs}.{fn_i}");
                    env.bind_prim(&fkey, ft_i.base_prim());
                    let fp = instantiate_canon_pred(
                        ft_i.canon_pred(),
                        &CanonRefineExpr::FieldRef {
                            base: CanonFieldBase::Var(lhs.clone()),
                            field: fn_i.clone(),
                        },
                    );
                    env.assume_pred(&fp);
                    if let Some(expr_i) = updated_fields.get(fn_i) {
                        env.assume_pred(&CanonRefinePred::Cmp {
                            op: CanonCmpOp::Eq,
                            lhs: CanonRefineExpr::FieldRef {
                                base: CanonFieldBase::Var(lhs.clone()),
                                field: fn_i.clone(),
                            },
                            rhs: expr_i.clone(),
                        });
                    }
                }
                ctx.struct_vars.insert(lhs, sname);
                continue;
            }

            // 4. POD struct field read: `struct.get %s.<field>`
            if let Some(sget_rest) = rhs.strip_prefix("struct.get ") {
                let Some((svar_raw, field_raw)) = sget_rest.trim().split_once('.') else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.get `{sget_rest}` missing `.field`"),
                    ));
                };
                let svar = validate_var_ident(svar_raw).map_err(map_refine_ast_err)?;
                let field_name =
                    validate_type_ident(field_raw, "POD field").map_err(map_refine_ast_err)?;
                let Some(sname) = ctx.struct_vars.get(&svar) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!("struct.get receiver `{svar}` is not a verified POD struct"),
                    ));
                };
                let canon_struct = ctx
                    .table
                    .resolve_struct_canonical_validated(sname)
                    .map_err(map_refine_ast_err)?;
                let Some(fty) = canon_struct.field_type(&field_name) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("POD struct `{sname}` has no field `{field_name}`"),
                    ));
                };
                env.bind_prim(&lhs, fty.base_prim());
                let fp =
                    instantiate_canon_pred(fty.canon_pred(), &CanonRefineExpr::Var(lhs.clone()));
                env.assume_pred(&fp);
                env.assume_pred(&CanonRefinePred::Cmp {
                    op: CanonCmpOp::Eq,
                    lhs: CanonRefineExpr::Var(lhs.clone()),
                    rhs: CanonRefineExpr::FieldRef {
                        base: CanonFieldBase::Var(svar),
                        field: field_name,
                    },
                });
                continue;
            }

            // 5. Callee invocation: `call_sw <callee>(<args...>)`
            if let Some(call_rest) = rhs.strip_prefix("call_sw ") {
                let open = call_rest.find('(').ok_or_else(|| {
                    VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("call_sw missing `(` in `{line}`"),
                    )
                })?;
                let close = call_rest.rfind(')').ok_or_else(|| {
                    VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("call_sw missing `)` in `{line}`"),
                    )
                })?;
                let callee_name = validate_type_ident(&call_rest[..open], "callee")
                    .map_err(map_refine_ast_err)?;
                let Some(callee_sig) = ctx.callees.get(&callee_name) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_UNKNOWN_ALIAS,
                        format!("unknown `call_sw` callee `{callee_name}`"),
                    ));
                };
                let args_raw = call_rest[open + 1..close].trim();
                let args = if args_raw.is_empty() {
                    Vec::new()
                } else {
                    split_top_level_commas(args_raw).map_err(map_refine_ast_err)?
                };
                if args.len() != callee_sig.param_types.len() {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!(
                            "call_sw `{callee_name}` arity mismatch: got {}, expected {}",
                            args.len(),
                            callee_sig.param_types.len()
                        ),
                    ));
                }
                for (idx, (arg_raw, expected_ty)) in
                    args.iter().zip(callee_sig.param_types.iter()).enumerate()
                {
                    match expected_ty {
                        ResolvedParamType::Scalar(target_ty) => {
                            let arg_expr = operand_to_canon_expr(arg_raw)?;
                            let goal = instantiate_canon_pred(target_ty.canon_pred(), &arg_expr);
                            if env.entails(&goal) != EntailmentVerdict::Proven {
                                return Err(VcGenRefineError::new(
                                    E_REFINE_INVARIANT_FORGERY,
                                    format!(
                                        "call_sw `{callee_name}` arg #{idx} (`{arg_raw}`) fails refinement `{}`",
                                        format_canon_pred(&goal)
                                    ),
                                ));
                            }
                            ctx.site_obligations.push(make_vc_obligation(
                                RefinementObligationOrigin::CallSiteArgCheck,
                                format!("{callee_name}.arg{idx}"),
                                goal,
                            )?);
                        }
                        ResolvedParamType::PodStruct(expected_struct) => {
                            let arg_var = arg_raw.trim();
                            let Some(got_sname) = ctx.struct_vars.get(arg_var) else {
                                return Err(VcGenRefineError::new(
                                    E_REFINE_INVARIANT_FORGERY,
                                    format!(
                                        "call_sw `{callee_name}` arg #{idx} (`{arg_var}`) is not a verified POD struct `{}`",
                                        expected_struct.name()
                                    ),
                                ));
                            };
                            if got_sname != expected_struct.name() {
                                return Err(VcGenRefineError::new(
                                    E_REFINE_INVARIANT_FORGERY,
                                    format!(
                                        "call_sw `{callee_name}` arg #{idx} struct mismatch: got `{got_sname}`, expected `{}`",
                                        expected_struct.name()
                                    ),
                                ));
                            }
                        }
                    }
                }
                // Assume callee's refined return postcondition onto `lhs`.
                match &callee_sig.return_type {
                    ResolvedParamType::Scalar(ret_ty) => {
                        env.bind_prim(&lhs, ret_ty.base_prim());
                        let ret_pred = instantiate_canon_pred(
                            ret_ty.canon_pred(),
                            &CanonRefineExpr::Var(lhs.clone()),
                        );
                        env.assume_pred(&ret_pred);
                    }
                    ResolvedParamType::PodStruct(ret_struct) => {
                        for (fn_i, ft_i) in ret_struct.fields() {
                            let fkey = format!("{lhs}.{fn_i}");
                            env.bind_prim(&fkey, ft_i.base_prim());
                            let fp = instantiate_canon_pred(
                                ft_i.canon_pred(),
                                &CanonRefineExpr::FieldRef {
                                    base: CanonFieldBase::Var(lhs.clone()),
                                    field: fn_i.clone(),
                                },
                            );
                            env.assume_pred(&fp);
                        }
                        ctx.struct_vars.insert(lhs, ret_struct.name().to_string());
                    }
                }
                continue;
            }

            // 6. Simple scalar ops (`band`, `add`, `sub`, `shr`, or copy):
            if let Some((op_name, ops_rest)) = rhs.split_once(' ') {
                let op_opt = match op_name {
                    "add" => Some(RefineArithOp::Add),
                    "sub" => Some(RefineArithOp::Sub),
                    "mul" => Some(RefineArithOp::Mul),
                    "band" => Some(RefineArithOp::Band),
                    "shr" => Some(RefineArithOp::Shr),
                    _ => None,
                };
                if let Some(op) = op_opt {
                    let ops = split_top_level_commas(ops_rest).map_err(map_refine_ast_err)?;
                    if ops.len() == 2 {
                        let ea = operand_to_canon_expr(&ops[0])?;
                        let eb = operand_to_canon_expr(&ops[1])?;
                        let expr = CanonRefineExpr::BinOp {
                            op,
                            lhs: Box::new(ea),
                            rhs: Box::new(eb),
                        };
                        let mut fact = ScalarFact::from_prim(RefinePrimType::U64);
                        if let Some((lo, hi)) = env.eval_interval(&expr) {
                            // Defense-in-depth: never narrow a `u64` result outside `[0, u64::MAX]`.
                            if lo >= 0 && hi <= i128::from(u64::MAX) && lo <= hi {
                                fact.lo = lo;
                                fact.hi = hi;
                            }
                        }
                        if op == RefineArithOp::Band {
                            if let CanonRefineExpr::Imm(mask) = match &expr {
                                CanonRefineExpr::BinOp { op: _, lhs: _, rhs } => rhs.as_ref(),
                                _ => &expr,
                            } {
                                fact.must_be_zero |= !*mask;
                            }
                        }
                        env.facts.insert(lhs, fact);
                        continue;
                    }
                }
            }

            // Copy from another variable or immediate.
            let rhs_expr = operand_to_canon_expr(rhs)?;
            env.bind_prim(&lhs, RefinePrimType::U64);
            env.assume_pred(&CanonRefinePred::Cmp {
                op: CanonCmpOp::Eq,
                lhs: CanonRefineExpr::Var(lhs),
                rhs: rhs_expr,
            });
            continue;
        }

        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("unsupported statement `{line}` in refined NSSA body"),
        ));
    }
    Ok(BranchExit::MayFallthrough)
}

/// Parse a `.nssa` module carrying `@type` refinement aliases, `@struct` POD field invariants,
/// and refined function definitions; desugar all refinements on the consumer side into
/// `@pre`/`@post` VC obligations and canonical Layer-1/2 `spec_id`/`contract_id`; and verify
/// all `call_sw`, POD constructor/updater, and `ret` boundaries fail-closed against
/// [`E_REFINE_INVARIANT_FORGERY`].
pub fn desugar_and_check_refinement_module(
    source: &str,
) -> Result<Vec<DesugaredRefinementSpec>, VcGenRefineError> {
    let mut table = RefinementTypeEnv::new();
    let mut parsed_fns: Vec<ParsedFnDecl> = Vec::new();
    let lines: Vec<&str> = source.lines().collect();
    let mut idx = 0usize;
    let mut pending_pres: Vec<RefinePred> = Vec::new();
    let mut pending_posts: Vec<RefinePred> = Vec::new();

    while idx < lines.len() {
        let raw = lines[idx];
        idx = idx.saturating_add(1);
        let no_comment = match raw.split_once("//") {
            Some((before, _)) => before,
            None => raw,
        };
        let line = no_comment.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with("@type ") {
            let decl = parse_type_alias_decl(line).map_err(map_refine_ast_err)?;
            table.add_alias(decl).map_err(map_refine_ast_err)?;
            continue;
        }
        if let Some(struct_rest) = line
            .strip_prefix("@struct ")
            .or_else(|| line.strip_prefix("struct "))
            .or_else(|| line.strip_prefix("@pod "))
        {
            let decl = parse_pod_struct_block(struct_rest, line, &lines, &mut idx)
                .map_err(map_refine_ast_err)?;
            table.add_struct(decl).map_err(map_refine_ast_err)?;
            continue;
        }
        if let Some(pre_s) = line.strip_prefix("@pre ") {
            pending_pres.push(parse_refine_pred(pre_s.trim())?);
            continue;
        }
        if let Some(post_s) = line.strip_prefix("@post ") {
            pending_posts.push(parse_refine_pred(post_s.trim())?);
            continue;
        }
        if line.starts_with("fn ") {
            let (name, params, return_type) = parse_fn_header(line)?;
            let mut body_lines = Vec::new();
            let mut depth = 1usize;
            let mut closed = false;
            while idx < lines.len() {
                let braw = lines[idx];
                idx = idx.saturating_add(1);
                let bnc = match braw.split_once("//") {
                    Some((b, _)) => b,
                    None => braw,
                };
                let bl = bnc.trim();
                if bl.is_empty() {
                    continue;
                }
                // Handle `} else {` cleanly by splitting into `}` and `else {`.
                if bl == "} else {" {
                    body_lines.push("}".to_string());
                    body_lines.push("else {".to_string());
                    continue;
                }
                for ch in bl.chars() {
                    if ch == '{' {
                        depth = depth.saturating_add(1);
                    } else if ch == '}' {
                        depth = depth.saturating_sub(1);
                    }
                }
                body_lines.push(bl.to_string());
                if depth == 0 {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err(VcGenRefineError::new(
                    E_REFINE_PARSE,
                    format!("unclosed function `{name}`"),
                ));
            }
            parsed_fns.push(ParsedFnDecl {
                name,
                params,
                return_type,
                explicit_pres: core::mem::take(&mut pending_pres),
                explicit_posts: core::mem::take(&mut pending_posts),
                body_lines,
            });
            continue;
        }
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("unexpected top-level line `{line}` in refined NSSA module"),
        ));
    }

    // Fail-closed acyclicity check before resolving any function signature.
    table.validate_acyclic().map_err(map_refine_ast_err)?;

    // Pass 1: Resolve all function signatures so forward/ordered `call_sw` checks have full types.
    let mut callee_sigs: BTreeMap<String, FunctionSignatureSummary> = BTreeMap::new();
    let mut resolved_fns: Vec<(ParsedFnDecl, Vec<ResolvedParamType>, ResolvedParamType)> =
        Vec::with_capacity(parsed_fns.len());
    for fdecl in parsed_fns {
        let mut outer_vars = BTreeSet::new();
        let mut ptypes = Vec::with_capacity(fdecl.params.len());
        for (pname, pty) in &fdecl.params {
            let rty = resolve_param_type(
                &table,
                pty,
                BinderRole::Param(Some(pname.as_str())),
                &outer_vars,
            )?;
            ptypes.push(rty);
            outer_vars.insert(pname.clone());
            if let Some(st) = pname.strip_prefix('%') {
                outer_vars.insert(st.to_string());
            }
        }
        let rret = resolve_param_type(
            &table,
            &fdecl.return_type,
            BinderRole::Return(None),
            &outer_vars,
        )?;
        if callee_sigs
            .insert(
                fdecl.name.clone(),
                FunctionSignatureSummary {
                    param_types: ptypes.clone(),
                    return_type: rret.clone(),
                },
            )
            .is_some()
        {
            return Err(VcGenRefineError::new(
                E_REFINE_DUPLICATE_DECL,
                format!("duplicate function `{}`", fdecl.name),
            ));
        }
        resolved_fns.push((fdecl, ptypes, rret));
    }

    // Pass 2: Consumer-owned desugaring + fail-closed body forgery verification.
    let mut specs = Vec::with_capacity(resolved_fns.len());
    for (fdecl, ptypes, rret) in resolved_fns {
        let mut pre_obligations: Vec<DesugaredRefinementVc> = Vec::new();
        let mut post_obligations: Vec<DesugaredRefinementVc> = Vec::new();
        let mut site_obligations: Vec<DesugaredRefinementVc> = Vec::new();
        let mut env = AbstractFactEnv::new();
        let mut struct_vars: BTreeMap<String, String> = BTreeMap::new();
        let mut reserved_names = BTreeSet::new();
        let mut param_names = Vec::with_capacity(fdecl.params.len());

        // Desugar parameter refinements and POD field invariants into `@pre` obligations.
        for ((pname, _), pty) in fdecl.params.iter().zip(ptypes.iter()) {
            param_names.push(pname.clone());
            reserved_names.insert(pname.clone());
            match pty {
                ResolvedParamType::Scalar(ct) => {
                    env.bind_prim(pname, ct.base_prim());
                    let inst = instantiate_canon_pred(
                        ct.canon_pred(),
                        &CanonRefineExpr::Var(pname.clone()),
                    );
                    env.assume_pred(&inst);
                    if inst != CanonRefinePred::BoolLit(true) {
                        pre_obligations.push(make_vc_obligation(
                            RefinementObligationOrigin::ParamRefinementPre,
                            pname.clone(),
                            inst,
                        )?);
                    }
                }
                ResolvedParamType::PodStruct(ps) => {
                    struct_vars.insert(pname.clone(), ps.name().to_string());
                    let mut field_map = BTreeMap::new();
                    for (fname, fty) in ps.fields() {
                        let fkey = format!("{pname}.{fname}");
                        env.bind_prim(&fkey, fty.base_prim());
                        let fexpr = CanonRefineExpr::FieldRef {
                            base: CanonFieldBase::Var(pname.clone()),
                            field: fname.clone(),
                        };
                        field_map.insert(fname.clone(), fexpr.clone());
                        let inst = instantiate_canon_pred(fty.canon_pred(), &fexpr);
                        env.assume_pred(&inst);
                        if inst != CanonRefinePred::BoolLit(true) {
                            pre_obligations.push(make_vc_obligation(
                                RefinementObligationOrigin::ParamPodFieldPre,
                                fkey,
                                inst,
                            )?);
                        }
                    }
                    for inv in ps.canon_invariants() {
                        let inst = instantiate_struct_inv_with_fields(inv, &field_map);
                        env.assume_pred(&inst);
                        pre_obligations.push(make_vc_obligation(
                            RefinementObligationOrigin::ParamPodStructInvPre,
                            format!("{pname}@{}", ps.name()),
                            inst,
                        )?);
                    }
                }
            }
        }

        // Normalize and assume explicit `@pre` clauses.
        let mut allowed_vars = reserved_names.clone();
        for (p, _) in &fdecl.params {
            if let Some(st) = p.strip_prefix('%') {
                allowed_vars.insert(st.to_string());
            }
        }
        let empty_primary = BTreeSet::new();
        for raw_pre in &fdecl.explicit_pres {
            let cp = normalize_pred(raw_pre, &empty_primary, &allowed_vars, 0)
                .map_err(map_refine_ast_err)?;
            env.assume_pred(&cp);
            pre_obligations.push(make_vc_obligation(
                RefinementObligationOrigin::ExplicitPre,
                fdecl.name.clone(),
                cp,
            )?);
        }

        // Desugar return refinement / POD field invariants into `@post` obligations.
        let ret_var_name = if reserved_names.contains("result") {
            "__ret_val"
        } else {
            "result"
        };
        match &rret {
            ResolvedParamType::Scalar(ct) => {
                let inst = instantiate_canon_pred(
                    ct.canon_pred(),
                    &CanonRefineExpr::Var(ret_var_name.to_string()),
                );
                if inst != CanonRefinePred::BoolLit(true) {
                    post_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::ReturnRefinementPost,
                        ret_var_name,
                        inst,
                    )?);
                }
            }
            ResolvedParamType::PodStruct(ps) => {
                let mut field_map = BTreeMap::new();
                for (fname, fty) in ps.fields() {
                    let fexpr = CanonRefineExpr::FieldRef {
                        base: CanonFieldBase::Var(ret_var_name.to_string()),
                        field: fname.clone(),
                    };
                    field_map.insert(fname.clone(), fexpr.clone());
                    let inst = instantiate_canon_pred(fty.canon_pred(), &fexpr);
                    if inst != CanonRefinePred::BoolLit(true) {
                        post_obligations.push(make_vc_obligation(
                            RefinementObligationOrigin::ReturnPodFieldPost,
                            format!("{ret_var_name}.{fname}"),
                            inst,
                        )?);
                    }
                }
                for inv in ps.canon_invariants() {
                    let inst = instantiate_struct_inv_with_fields(inv, &field_map);
                    post_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::ReturnPodStructInvPost,
                        format!("{ret_var_name}@{}", ps.name()),
                        inst,
                    )?);
                }
            }
        }
        let mut post_allowed = allowed_vars.clone();
        post_allowed.insert("result".to_string());
        post_allowed.insert("ret".to_string());
        for raw_post in &fdecl.explicit_posts {
            let cp = normalize_pred(raw_post, &empty_primary, &post_allowed, 0)
                .map_err(map_refine_ast_err)?;
            post_obligations.push(make_vc_obligation(
                RefinementObligationOrigin::ExplicitPost,
                fdecl.name.clone(),
                cp,
            )?);
        }

        // Verify body fail-closed against forgery at every call_sw, struct.new, struct.set, and ret.
        let mut fresh_gen = FreshBinderGen::new(reserved_names);
        let mut ctx = BodyCheckContext {
            fn_name: &fdecl.name,
            return_type: &rret,
            table: &table,
            callees: &callee_sigs,
            struct_vars,
            site_obligations: &mut site_obligations,
            fresh_gen: &mut fresh_gen,
        };
        let mut pos = 0usize;
        let _exit = check_body_block(&fdecl.body_lines, &mut pos, &mut env, &mut ctx, 0)?;

        // Build zero-overhead executable `.nssa` lines (all refinement annotations erased).
        let erased_params: Vec<String> = fdecl
            .params
            .iter()
            .zip(ptypes.iter())
            .map(|((pn, _), pt)| match pt {
                ResolvedParamType::Scalar(ct) => format!("{pn}: {}", ct.base_prim().as_str()),
                ResolvedParamType::PodStruct(ps) => format!("{pn}: {}", ps.name()),
            })
            .collect();
        let erased_ret = match &rret {
            ResolvedParamType::Scalar(ct) => ct.base_prim().as_str().to_string(),
            ResolvedParamType::PodStruct(ps) => ps.name().to_string(),
        };
        let mut executable_nssa_lines =
            Vec::with_capacity(fdecl.body_lines.len().saturating_add(1));
        executable_nssa_lines.push(format!(
            "fn {}({}) -> {erased_ret} {{",
            fdecl.name,
            erased_params.join(", ")
        ));
        executable_nssa_lines.extend(fdecl.body_lines.iter().cloned());

        // Compute Layer 1 `spec_id` and Layer 2 `contract_id` strictly from canonical digests
        // (zero alias-name or conjunct-order dependency -> preserves text_early_cutoff!).
        let mut spec_payload = Vec::new();
        encode_u32_le(fdecl.name.len(), "fn_name", &mut spec_payload)
            .map_err(map_refine_ast_err)?;
        spec_payload.extend_from_slice(fdecl.name.as_bytes());
        encode_u32_le(pre_obligations.len(), "pre_obs", &mut spec_payload)
            .map_err(map_refine_ast_err)?;
        for ob in &pre_obligations {
            spec_payload.extend_from_slice(&ob.digest_blake3());
        }
        encode_u32_le(post_obligations.len(), "post_obs", &mut spec_payload)
            .map_err(map_refine_ast_err)?;
        for ob in &post_obligations {
            spec_payload.extend_from_slice(&ob.digest_blake3());
        }
        encode_u32_le(executable_nssa_lines.len(), "exec_lines", &mut spec_payload)
            .map_err(map_refine_ast_err)?;
        for el in &executable_nssa_lines {
            encode_u32_le(el.len(), "exec_line", &mut spec_payload).map_err(map_refine_ast_err)?;
            spec_payload.extend_from_slice(el.as_bytes());
        }
        let spec_id =
            blake3_hash_domain_nul_payload(VCGEN_SPEC_ID_DOMAIN.as_bytes(), &spec_payload);

        let mut contract_payload = Vec::new();
        contract_payload.extend_from_slice(&spec_id);
        encode_u32_le(ptypes.len(), "contract_params", &mut contract_payload)
            .map_err(map_refine_ast_err)?;
        for pt in &ptypes {
            contract_payload.extend_from_slice(pt.type_id().as_bytes());
        }
        contract_payload.extend_from_slice(rret.type_id().as_bytes());
        let contract_id =
            blake3_hash_domain_nul_payload(VCGEN_CONTRACT_ID_DOMAIN.as_bytes(), &contract_payload);

        specs.push(DesugaredRefinementSpec {
            fn_name: fdecl.name,
            param_names,
            param_types: ptypes,
            return_type: rret,
            desugared_pre_obligations: pre_obligations,
            desugared_post_obligations: post_obligations,
            checked_site_obligations: site_obligations,
            executable_nssa_lines,
            runtime_checks_injected: 0,
            spec_id,
            contract_id,
        });
    }

    Ok(specs)
}
