#![forbid(unsafe_code)]
use crate::{evidence::ExecutionModel, recipe::*, witness_envelope::mini_json::*};
use alloc::{boxed::Box, collections::BTreeMap, format, string::String, vec::Vec};
use core::fmt::Write as _;
use noble_pcc_elf_core::admission_core::{
    checked_bound_add_u64, checked_bound_eval_affine, checked_bound_mul_u64, AdmissionCoreError,
};
pub const PROVEN_BOUND_DIGEST_DOMAIN: &str = "noble-proven-bound-digest/v1";
pub const MAX_BOUND_EXPR_DEPTH: usize = 32;
pub_err_codes!(
    E_BOUND_PLACEHOLDER_FORBIDDEN,
    E_BOUND_OVERFLOW,
    E_BOUND_UNIT_MISMATCH,
    E_BOUND_ACCOUNTING_UNIT_MISMATCH,
    E_BOUND_UNKNOWN_VAR,
    E_BOUND_EMPTY_DOMAIN,
    E_BOUND_INVALID_DOMAIN,
    E_BOUND_OUT_OF_DOMAIN,
    E_BOUND_UNDECLARED_VAR,
    E_BOUND_DOMAIN_MISMATCH,
    E_BOUND_ACCOUNTING_MISMATCH,
    E_BOUND_MISSING_THEOREM_REF,
    E_BOUND_MAX_DEPTH,
    E_BOUND_JSON_INVALID
);
define_coded_error!(ResourceBoundError);
#[inline]
fn berr(code: &'static str, msg: impl Into<String>) -> ResourceBoundError {
    ResourceBoundError::new(code, msg)
}
impl JsonErrMap for ResourceBoundError {
    fn from_json(err: MiniJsonError) -> Self {
        match err {
            MiniJsonError::IntegerOverflow(m) => berr(E_BOUND_OVERFLOW, m),
            MiniJsonError::DepthExceeded => berr(E_BOUND_MAX_DEPTH, "BoundExpr depth"),
            MiniJsonError::DuplicateKey(k) => berr(E_BOUND_JSON_INVALID, format!("dup `{k}`")),
            MiniJsonError::Syntax(m) => berr(E_BOUND_JSON_INVALID, m),
        }
    }
    fn missing(k: &str, op: &str) -> Self {
        berr(E_BOUND_JSON_INVALID, format!("missing `{k}` in `{op}`"))
    }
    fn unknown(k: &str, op: &str) -> Self {
        berr(E_BOUND_JSON_INVALID, format!("unknown `{k}` in `{op}`"))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResourceUnit {
    InclusiveNativeInstructions,
    RegionFragments,
    SourceSteps,
    StackBytes,
}
impl_str_enum!(
    ResourceUnit,
    as_str,
    parse_err parse_strict : ResourceBoundError,
    E_BOUND_JSON_INVALID,
    "resource unit" {
        InclusiveNativeInstructions => "inclusive_native_instructions",
        RegionFragments => "region_fragments",
        SourceSteps => "source_steps",
        StackBytes => "stack_bytes",
    }
);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccountingRule {
    InclusiveNativeInsnCount,
    RegionFragmentExecutions,
    SourceStepFuel,
    StaticPeakStackBytes,
}
impl_str_enum!(AccountingRule, as_str {
    InclusiveNativeInsnCount => "inclusive_native_insn_count",
    RegionFragmentExecutions => "region_fragment_executions",
    SourceStepFuel => "source_step_fuel",
    StaticPeakStackBytes => "static_peak_stack_bytes",
});
impl AccountingRule {
    pub const fn expected_unit(self) -> ResourceUnit {
        match self {
            Self::InclusiveNativeInsnCount => ResourceUnit::InclusiveNativeInstructions,
            Self::RegionFragmentExecutions => ResourceUnit::RegionFragments,
            Self::SourceStepFuel => ResourceUnit::SourceSteps,
            Self::StaticPeakStackBytes => ResourceUnit::StackBytes,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InputParamRange {
    pub min: u64,
    pub max: Option<u64>,
}
impl InputParamRange {
    pub fn validate(&self, p: &str) -> Result<(), ResourceBoundError> {
        ensure!(
            is_ascii_alnum_us(p) && !(self.min == u64::MAX && self.max.is_none()),
            berr(E_BOUND_INVALID_DOMAIN, format!("bad param `{p}`"))
        );
        if let Some(max) = self.max {
            ensure!(
                max != u64::MAX,
                berr(E_BOUND_PLACEHOLDER_FORBIDDEN, "u64::MAX")
            );
            ensure!(self.min <= max, berr(E_BOUND_INVALID_DOMAIN, "min > max"));
        }
        Ok(())
    }
    pub const fn contains(&self, val: u64) -> bool {
        val >= self.min
            && match self.max {
                Some(max) => val <= max,
                None => true,
            }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputDomain {
    pub name: String,
    pub params: BTreeMap<String, InputParamRange>,
}
impl InputDomain {
    pub fn new(
        name: impl Into<String>,
        params: BTreeMap<String, InputParamRange>,
    ) -> Result<Self, ResourceBoundError> {
        let d = Self {
            name: name.into(),
            params,
        };
        d.validate()?;
        Ok(d)
    }
    pub fn validate(&self) -> Result<(), ResourceBoundError> {
        ensure!(
            !self.name.is_empty(),
            berr(E_BOUND_OUT_OF_DOMAIN, "empty domain")
        );
        self.params.iter().try_for_each(|(k, r)| r.validate(k))
    }
    pub fn check_point(&self, env: &BTreeMap<String, u64>) -> Result<(), ResourceBoundError> {
        for (p, r) in &self.params {
            let v = env
                .get(p)
                .copied()
                .ok_or_else(|| berr(E_BOUND_UNKNOWN_VAR, format!("missing `{p}`")))?;
            ensure!(r.contains(v), berr(E_BOUND_OUT_OF_DOMAIN, "OOD"));
        }
        Ok(())
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundExpr {
    Const(u64),
    Var(String),
    Linear {
        coeff: u64,
        var: String,
        offset: u64,
    },
    Affine2 {
        coeff_a: u64,
        var_a: String,
        coeff_b: u64,
        var_b: String,
        offset: u64,
    },
    Add(Box<BoundExpr>, Box<BoundExpr>),
    Sum(Vec<BoundExpr>),
    Mul(Box<BoundExpr>, Box<BoundExpr>),
    Max(Box<BoundExpr>, Box<BoundExpr>),
}
fn check_depth(d: usize) -> Result<(), ResourceBoundError> {
    ensure!(
        d <= MAX_BOUND_EXPR_DEPTH,
        berr(E_BOUND_MAX_DEPTH, "depth exceeded")
    );
    Ok(())
}
fn lookup_var(env: &BTreeMap<String, u64>, n: &str) -> Result<u64, ResourceBoundError> {
    env.get(n)
        .copied()
        .ok_or_else(|| berr(E_BOUND_UNKNOWN_VAR, format!("unbound `{n}`")))
}
fn validate_var_ident(n: &str) -> Result<(), ResourceBoundError> {
    ensure!(
        is_ascii_alnum_us(n),
        berr(E_BOUND_UNKNOWN_VAR, format!("bad var `{n}`"))
    );
    Ok(())
}
fn no_u64_max(vals: &[u64]) -> Result<(), ResourceBoundError> {
    ensure!(
        vals.iter().all(|&v| v != u64::MAX),
        berr(E_BOUND_PLACEHOLDER_FORBIDDEN, "u64::MAX")
    );
    Ok(())
}
impl BoundExpr {
    pub fn validate_no_placeholder(&self) -> Result<(), ResourceBoundError> {
        self.visit(0, &|e| match e {
            Self::Const(v) => no_u64_max(&[*v]),
            Self::Var(n) => validate_var_ident(n),
            Self::Linear { coeff, var, offset } => {
                validate_var_ident(var)?;
                no_u64_max(&[*coeff, *offset])
            }
            Self::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => {
                validate_var_ident(var_a)?;
                validate_var_ident(var_b)?;
                no_u64_max(&[*coeff_a, *coeff_b, *offset])
            }
            Self::Add(_, _) | Self::Mul(_, _) | Self::Max(_, _) | Self::Sum(_) => Ok(()),
        })
    }
    pub fn validate_vars_declared(&self, dom: &InputDomain) -> Result<(), ResourceBoundError> {
        let chk = |n: &str| {
            ensure!(
                dom.params.contains_key(n),
                berr(E_BOUND_UNDECLARED_VAR, format!("undeclared `{n}`"))
            );
            Ok(())
        };
        self.visit(0, &|e| match e {
            Self::Var(v)
            | Self::Linear {
                coeff: _,
                var: v,
                offset: _,
            } => chk(v),
            Self::Affine2 {
                coeff_a: _,
                var_a,
                coeff_b: _,
                var_b,
                offset: _,
            } => {
                chk(var_a)?;
                chk(var_b)
            }
            _ => Ok(()),
        })
    }
    fn visit(
        &self,
        d: usize,
        f: &impl Fn(&Self) -> Result<(), ResourceBoundError>,
    ) -> Result<(), ResourceBoundError> {
        check_depth(d)?;
        f(self)?;
        match self {
            Self::Add(l, r) | Self::Mul(l, r) | Self::Max(l, r) => {
                l.visit(d + 1, f)?;
                r.visit(d + 1, f)
            }
            Self::Sum(ts) => ts.iter().try_for_each(|t| t.visit(d + 1, f)),
            _ => Ok(()),
        }
    }
    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, ResourceBoundError> {
        self.eval_recursive(env, 0)
    }
    pub fn to_canonical_json(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out);
        out
    }
    pub fn from_canonical_json(raw: &str) -> Result<Self, ResourceBoundError> {
        parse_bound_expr_val(
            &parse_strict_json(raw).map_err(ResourceBoundError::from_json)?,
            0,
        )
    }
    fn eval_recursive(
        &self,
        env: &BTreeMap<String, u64>,
        d: usize,
    ) -> Result<u64, ResourceBoundError> {
        check_depth(d)?;
        let (add, mul) = (
            |a, b| checked_bound_add_u64(a, b).map_err(|e| map_bound_core_err(e, "add")),
            |a, b| checked_bound_mul_u64(a, b).map_err(|e| map_bound_core_err(e, "mul")),
        );
        match self {
            Self::Const(v) => Ok(*v),
            Self::Var(n) => lookup_var(env, n),
            Self::Linear { coeff, var, offset } => {
                checked_bound_eval_affine(*coeff, lookup_var(env, var)?, *offset)
                    .map_err(|e| map_bound_core_err(e, "affine"))
            }
            Self::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => add(
                add(
                    mul(*coeff_a, lookup_var(env, var_a)?)?,
                    mul(*coeff_b, lookup_var(env, var_b)?)?,
                )?,
                *offset,
            ),
            Self::Add(l, r) => add(l.eval_recursive(env, d + 1)?, r.eval_recursive(env, d + 1)?),
            Self::Mul(l, r) => mul(l.eval_recursive(env, d + 1)?, r.eval_recursive(env, d + 1)?),
            Self::Sum(ts) => ts
                .iter()
                .try_fold(0u64, |acc, t| add(acc, t.eval_recursive(env, d + 1)?)),
            Self::Max(l, r) => Ok(l
                .eval_recursive(env, d + 1)?
                .max(r.eval_recursive(env, d + 1)?)),
        }
    }
    fn write_json(&self, out: &mut String) {
        let mut bin = |op: &str, l: &Self, r: &Self| {
            let _ = write!(out, "{{\"op\":\"{op}\",\"lhs\":");
            l.write_json(out);
            out.push_str(",\"rhs\":");
            r.write_json(out);
            out.push('}');
        };
        match self {
            Self::Const(v) => {
                let _ = write!(out, "{{\"op\":\"const\",\"value\":\"{v}\"}}");
            }
            Self::Var(n) => {
                let _ = write!(out, "{{\"op\":\"var\",\"var\":{}}}", escape_json_string(n));
            }
            Self::Linear { coeff, var, offset } => {
                let _ = write!(out, "{{\"op\":\"linear\",\"coeff\":\"{coeff}\",\"var\":{},\"offset\":\"{offset}\"}}", escape_json_string(var));
            }
            Self::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => {
                let _ = write!(
                    out,
                    "{{\"op\":\"affine2\",\"coeff_a\":\"{coeff_a}\",\"var_a\":{},\
                     \"coeff_b\":\"{coeff_b}\",\"var_b\":{},\"offset\":\"{offset}\"}}",
                    escape_json_string(var_a),
                    escape_json_string(var_b)
                );
            }
            Self::Add(l, r) => bin("add", l, r),
            Self::Mul(l, r) => bin("mul", l, r),
            Self::Max(l, r) => bin("max", l, r),
            Self::Sum(ts) => {
                out.push_str("{\"op\":\"sum\",\"terms\":[");
                for (i, t) in ts.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    t.write_json(out);
                }
                out.push_str("]}");
            }
        }
    }
}
fn map_bound_core_err(err: AdmissionCoreError, msg: &str) -> ResourceBoundError {
    berr(
        if matches!(
            err,
            AdmissionCoreError::PlaceholderSentinel | AdmissionCoreError::BoundPlaceholderForbidden
        ) {
            E_BOUND_PLACEHOLDER_FORBIDDEN
        } else {
            E_BOUND_OVERFLOW
        },
        msg,
    )
}
fn req_var(o: StrictObj<'_>, key: &str) -> Result<String, ResourceBoundError> {
    let v = o.string(key)?;
    validate_var_ident(&v)?;
    Ok(v)
}
fn parse_bound_expr_val(val: &JsonValue, d: usize) -> Result<BoundExpr, ResourceBoundError> {
    check_depth(d)?;
    let raw = val.as_object().map_err(ResourceBoundError::from_json)?;
    let op = StrictObj(raw, "root").str_ref::<ResourceBoundError>("op")?;
    let o = StrictObj(raw, op);
    match op {
        "const" => {
            o.check_keys::<ResourceBoundError>(&["op", "value"])?;
            Ok(BoundExpr::Const(o.u64("value")?))
        }
        "var" => {
            o.check_keys::<ResourceBoundError>(&["op", "var"])?;
            Ok(BoundExpr::Var(req_var(o, "var")?))
        }
        "linear" => {
            o.check_keys::<ResourceBoundError>(&["op", "coeff", "var", "offset"])?;
            Ok(BoundExpr::Linear {
                coeff: o.u64("coeff")?,
                var: req_var(o, "var")?,
                offset: o.u64("offset")?,
            })
        }
        "affine2" => {
            o.check_keys::<ResourceBoundError>(&[
                "op", "coeff_a", "var_a", "coeff_b", "var_b", "offset",
            ])?;
            Ok(BoundExpr::Affine2 {
                coeff_a: o.u64("coeff_a")?,
                var_a: req_var(o, "var_a")?,
                coeff_b: o.u64("coeff_b")?,
                var_b: req_var(o, "var_b")?,
                offset: o.u64("offset")?,
            })
        }
        "add" | "mul" | "max" => {
            o.check_keys::<ResourceBoundError>(&["op", "lhs", "rhs"])?;
            let (l, r) = (
                Box::new(parse_bound_expr_val(o.req("lhs")?, d + 1)?),
                Box::new(parse_bound_expr_val(o.req("rhs")?, d + 1)?),
            );
            Ok(match op {
                "add" => BoundExpr::Add(l, r),
                "mul" => BoundExpr::Mul(l, r),
                _ => BoundExpr::Max(l, r),
            })
        }
        "sum" => {
            o.check_keys::<ResourceBoundError>(&["op", "terms"])?;
            Ok(BoundExpr::Sum(
                o.arr("terms")?
                    .iter()
                    .map(|i| parse_bound_expr_val(i, d + 1))
                    .collect::<Result<Vec<_>, _>>()?,
            ))
        }
        other => Err(berr(E_BOUND_JSON_INVALID, format!("unknown op `{other}`"))),
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenBound {
    unit: ResourceUnit,
    input_domain: InputDomain,
    expr: BoundExpr,
    execution_model: ExecutionModel,
    accounting_rule: AccountingRule,
    theorem_ref: String,
}
impl_getters!(ProvenBound {
    copy unit: ResourceUnit,
    ref input_domain: InputDomain,
    ref expr: BoundExpr,
    ref execution_model: ExecutionModel,
    copy accounting_rule: AccountingRule,
    ref theorem_ref: str,
});
impl ProvenBound {
    pub fn new(
        unit: ResourceUnit,
        input_domain: InputDomain,
        expr: BoundExpr,
        execution_model: ExecutionModel,
        accounting_rule: AccountingRule,
        theorem_ref: impl Into<String>,
    ) -> Result<Self, ResourceBoundError> {
        let theorem_ref = theorem_ref.into();
        ensure!(
            !theorem_ref.is_empty(),
            berr(E_BOUND_MISSING_THEOREM_REF, "theorem_ref empty")
        );
        ensure!(
            accounting_rule.expected_unit() == unit,
            berr(E_BOUND_ACCOUNTING_UNIT_MISMATCH, "rule/unit mismatch")
        );
        input_domain.validate()?;
        expr.validate_no_placeholder()?;
        expr.validate_vars_declared(&input_domain)?;
        Ok(Self {
            unit,
            input_domain,
            expr,
            execution_model,
            accounting_rule,
            theorem_ref,
        })
    }
    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, ResourceBoundError> {
        self.input_domain.check_point(env)?;
        self.expr.eval_u64(env)
    }
    pub fn digest_blake3(&self) -> [u8; 32] {
        let Self {
            unit,
            input_domain: InputDomain { name, params },
            expr,
            execution_model,
            accounting_rule,
            theorem_ref,
        } = self;
        let mut h = hash_domain(PROVEN_BOUND_DIGEST_DOMAIN);
        hash_len_str(&mut h, unit.as_str());
        hash_len_str(&mut h, accounting_rule.as_str());
        h.update(&execution_model.digest_blake3());
        hash_len_str(&mut h, name);
        hash_u64(&mut h, params.len() as u64);
        for (k, InputParamRange { min, max }) in params {
            hash_len_str(&mut h, k);
            hash_u64(&mut h, *min);
            hash_opt(&mut h, max.as_ref(), |h, &m| hash_u64(h, m));
        }
        hash_len_str(&mut h, &expr.to_canonical_json());
        hash_len_str(&mut h, theorem_ref);
        *h.finalize().as_bytes()
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResourceEvidence {
    NotEstablished,
    Proven(Box<ProvenBound>),
}
impl ResourceEvidence {
    pub fn proven(bound: ProvenBound) -> Self {
        Self::Proven(Box::new(bound))
    }
    pub fn as_proven(&self) -> Option<&ProvenBound> {
        match self {
            Self::NotEstablished => None,
            Self::Proven(b) => Some(b),
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundOrder {
    EqualOnDomain,
    LhsStrictlyTighter,
    RhsStrictlyTighter,
    IncomparableCrossing {
        lhs_smaller_at: BTreeMap<String, u64>,
        rhs_smaller_at: BTreeMap<String, u64>,
        lhs_at_first: u64,
        rhs_at_first: u64,
        lhs_at_second: u64,
        rhs_at_second: u64,
    },
}
pub fn compare_bounds(
    lhs: &ProvenBound,
    rhs: &ProvenBound,
    domain_points: &[BTreeMap<String, u64>],
) -> Result<BoundOrder, ResourceBoundError> {
    ensure!(
        lhs.unit() == rhs.unit(),
        berr(E_BOUND_UNIT_MISMATCH, "unit mismatch")
    );
    ensure!(
        lhs.accounting_rule() == rhs.accounting_rule(),
        berr(E_BOUND_ACCOUNTING_MISMATCH, "rule mismatch")
    );
    ensure!(
        lhs.input_domain() == rhs.input_domain(),
        berr(E_BOUND_DOMAIN_MISMATCH, "domain mismatch")
    );
    ensure!(
        !domain_points.is_empty(),
        berr(E_BOUND_EMPTY_DOMAIN, "need >= 1 point")
    );
    let (mut fl, mut fr) = (None, None);
    let mut rec = |pt: &BTreeMap<String, u64>, lv: u64, rv: u64| {
        if lv < rv && fl.is_none() {
            fl = Some((pt.clone(), lv, rv));
        } else if rv < lv && fr.is_none() {
            fr = Some((pt.clone(), lv, rv));
        }
        fl.is_some() && fr.is_some()
    };
    for pt in domain_points {
        let _ = rec(pt, lhs.eval_u64(pt)?, rhs.eval_u64(pt)?);
    }
    let (dom, all_b) = (
        lhs.input_domain(),
        lhs.input_domain().params.values().all(|r| r.max.is_some()),
    );
    for pt in &synthesize_boundary_and_crossing_points(dom, lhs.expr(), rhs.expr()) {
        match (lhs.eval_u64(pt), rhs.eval_u64(pt)) {
            (Ok(lv), Ok(rv)) => {
                if rec(pt, lv, rv) {
                    break;
                }
            }
            (Err(e), _) | (_, Err(e)) if !all_b && e.code == E_BOUND_OVERFLOW => continue,
            (Err(e), _) | (_, Err(e)) => return Err(e),
        }
    }
    Ok(match (fl, fr) {
        (None, None) => BoundOrder::EqualOnDomain,
        (Some(_), None) => BoundOrder::LhsStrictlyTighter,
        (None, Some(_)) => BoundOrder::RhsStrictlyTighter,
        (Some((pt1, l1, r1)), Some((pt2, l2, r2))) => BoundOrder::IncomparableCrossing {
            lhs_smaller_at: pt1,
            rhs_smaller_at: pt2,
            lhs_at_first: l1,
            rhs_at_first: r1,
            lhs_at_second: l2,
            rhs_at_second: r2,
        },
    })
}
pub(crate) type Monomial = BTreeMap<String, u32>;
pub(crate) type PolyU128 = BTreeMap<Monomial, u128>;
fn poly_add(p: &mut PolyU128, m: Monomial, c: u128, mt: usize) -> Option<()> {
    if c == 0 {
        return Some(());
    }
    if !p.contains_key(&m) && p.len() >= mt {
        return None;
    }
    let e = p.entry(m).or_insert(0);
    *e = e.checked_add(c)?;
    Some(())
}
fn poly_var(p: &mut PolyU128, v: &str, c: u128, mt: usize) -> Option<()> {
    poly_add(p, Monomial::from([(String::from(v), 1)]), c, mt)
}
fn poly_merge(dst: &mut PolyU128, src: PolyU128, mt: usize) -> Option<()> {
    src.into_iter()
        .try_for_each(|(m, c)| poly_add(dst, m, c, mt))
}
pub(crate) fn try_to_poly_u128(
    expr: &BoundExpr,
    d: usize,
    md: usize,
    mt: usize,
) -> Option<PolyU128> {
    if d > md {
        return None;
    }
    let mut out = PolyU128::new();
    match expr {
        BoundExpr::Const(c) => poly_add(&mut out, Monomial::new(), u128::from(*c), mt)?,
        BoundExpr::Var(v) => poly_var(&mut out, v, 1, mt)?,
        BoundExpr::Linear { coeff, var, offset } => {
            poly_add(&mut out, Monomial::new(), u128::from(*offset), mt)?;
            poly_var(&mut out, var, u128::from(*coeff), mt)?;
        }
        BoundExpr::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b,
            offset,
        } => {
            poly_add(&mut out, Monomial::new(), u128::from(*offset), mt)?;
            poly_var(&mut out, var_a, u128::from(*coeff_a), mt)?;
            poly_var(&mut out, var_b, u128::from(*coeff_b), mt)?;
        }
        BoundExpr::Add(a, b) => {
            out = try_to_poly_u128(a, d + 1, md, mt)?;
            poly_merge(&mut out, try_to_poly_u128(b, d + 1, md, mt)?, mt)?;
        }
        BoundExpr::Sum(xs) => {
            for x in xs {
                poly_merge(&mut out, try_to_poly_u128(x, d + 1, md, mt)?, mt)?;
            }
        }
        BoundExpr::Mul(a, b) => {
            let (pa, pb) = (
                try_to_poly_u128(a, d + 1, md, mt)?,
                try_to_poly_u128(b, d + 1, md, mt)?,
            );
            for (ma, ca) in &pa {
                for (mb, cb) in &pb {
                    let prod = ca.checked_mul(*cb)?;
                    let mut m = ma.clone();
                    for (v, &deg) in mb {
                        let e = m.entry(v.clone()).or_insert(0);
                        *e = e.checked_add(deg)?;
                    }
                    poly_add(&mut out, m, prod, mt)?;
                }
            }
        }
        BoundExpr::Max(_, _) => return None,
    }
    Some(out)
}
pub(crate) fn try_extract_affine_u128(poly: &PolyU128) -> Option<(u128, BTreeMap<String, u128>)> {
    let (mut c0, mut coeffs) = (0u128, BTreeMap::new());
    for (m, &c) in poly {
        if m.is_empty() {
            c0 = c0.checked_add(c)?;
        } else if m.len() == 1 {
            let (v, &deg) = m.iter().next()?;
            if deg != 1 {
                return None;
            }
            let e = coeffs.entry(v.clone()).or_insert(0u128);
            *e = e.checked_add(c)?;
        } else {
            return None;
        }
    }
    Some((c0, coeffs))
}
fn try_extract_affine_i128(expr: &BoundExpr) -> Option<(BTreeMap<String, i128>, i128)> {
    let (c0, umap) =
        try_extract_affine_u128(&try_to_poly_u128(expr, 0, MAX_BOUND_EXPR_DEPTH, 128)?)?;
    Some((
        umap.into_iter()
            .map(|(k, v)| Some((k, i128::try_from(v).ok()?)))
            .collect::<Option<_>>()?,
        i128::try_from(c0).ok()?,
    ))
}
fn param_probe_values(r: InputParamRange) -> Vec<u64> {
    let mut vals = Vec::new();
    let mut push = |v: u64| {
        if r.contains(v) && !vals.contains(&v) {
            vals.push(v);
        }
    };
    push(r.min);
    match r.max {
        Some(m) => {
            push(r.min.saturating_add((m - r.min) / 2));
            push(m);
        }
        None => {
            for d in [1u64, 10, 100, 10_000] {
                if let Some(v) = r.min.checked_add(d).filter(|&v| v < u64::MAX) {
                    push(v);
                }
            }
        }
    }
    vals
}
fn synthesize_boundary_and_crossing_points(
    dom: &InputDomain,
    lhs: &BoundExpr,
    rhs: &BoundExpr,
) -> Vec<BTreeMap<String, u64>> {
    if dom.params.is_empty() {
        return alloc::vec![BTreeMap::new()];
    }
    let (mut points, mut anchors) = (
        Vec::new(),
        [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()],
    );
    for (n, r) in &dom.params {
        let p = param_probe_values(*r);
        for (a, v) in anchors
            .iter_mut()
            .zip([p[0], p[p.len() / 2], *p.last().unwrap_or(&p[0])])
        {
            a.insert(n.clone(), v);
        }
    }
    let mut push_pt = |pt: BTreeMap<String, u64>| {
        if !points.contains(&pt) {
            points.push(pt);
        }
    };
    for a in &anchors {
        push_pt(a.clone());
    }
    for (n, r) in &dom.params {
        for a in &anchors {
            for v in param_probe_values(*r) {
                let mut pt = a.clone();
                pt.insert(n.clone(), v);
                push_pt(pt);
            }
        }
    }
    if let (Some((lc, lo)), Some((rc, ro))) =
        (try_extract_affine_i128(lhs), try_extract_affine_i128(rhs))
    {
        for (n, r) in &dom.params {
            let da = lc.get(n).copied().unwrap_or(0) - rc.get(n).copied().unwrap_or(0);
            if da == 0 {
                continue;
            }
            for a in &anchors {
                let rest = |cs: &BTreeMap<String, i128>, o: i128| {
                    a.iter()
                        .filter(|&(k, _)| k != n)
                        .try_fold(o, |acc, (k, &v)| {
                            cs.get(k)
                                .copied()
                                .unwrap_or(0)
                                .checked_mul(i128::from(v))?
                                .checked_add(acc)
                        })
                };
                let Some(db) = rest(&rc, ro).and_then(|rr| rr.checked_sub(rest(&lc, lo)?)) else {
                    continue;
                };
                if (da > 0 && db >= 0) || (da < 0 && db <= 0) {
                    if let Ok(xf) = u64::try_from(db.unsigned_abs() / da.unsigned_abs()) {
                        for c in [xf.saturating_sub(1), xf, xf.saturating_add(1)] {
                            if r.contains(c) {
                                let mut pt = a.clone();
                                pt.insert(n.clone(), c);
                                push_pt(pt);
                            }
                        }
                    }
                }
            }
        }
    }
    points
}
