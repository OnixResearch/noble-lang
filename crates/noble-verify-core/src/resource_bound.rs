#![forbid(unsafe_code)]
use crate::{
    evidence::ExecutionModel,
    recipe::*,
    witness_envelope::{mini_json::*, w_arr},
};
use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};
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
const E_PH: &str = E_BOUND_PLACEHOLDER_FORBIDDEN;
const E_OV: &str = E_BOUND_OVERFLOW;
const E_UV: &str = E_BOUND_UNKNOWN_VAR;
const E_ID: &str = E_BOUND_INVALID_DOMAIN;
const E_OD: &str = E_BOUND_OUT_OF_DOMAIN;
const E_JS: &str = E_BOUND_JSON_INVALID;
define_coded_error!(ResourceBoundError, fn berr);
use ResourceBoundError as RBE;
macro_rules! bchk {
    ($cond:expr, $c:expr, $m:expr) => {
        ensure!($cond, berr($c, $m))
    };
}
impl_json_err_map!(RBE, dup: E_JS, depth: E_BOUND_MAX_DEPTH, ovf: E_OV, syn: E_JS, miss: E_JS, unk: E_JS);
str_enum! {
    pub enum ResourceUnit,
    parse RBE,
    E_JS,
    "resource unit" {
        InclusiveNativeInstructions => "inclusive_native_instructions",
        RegionFragments => "region_fragments",
        SourceSteps => "source_steps",
        StackBytes => "stack_bytes",
    }
}
str_enum! {
    pub enum AccountingRule {
        InclusiveNativeInsnCount => "inclusive_native_insn_count",
        RegionFragmentExecutions => "region_fragment_executions",
        SourceStepFuel => "source_step_fuel",
        StaticPeakStackBytes => "static_peak_stack_bytes",
    }
}
impl AccountingRule {
    pub const fn expected_unit(self) -> ResourceUnit {
        const U: [ResourceUnit; 4] = [
            ResourceUnit::InclusiveNativeInstructions,
            ResourceUnit::RegionFragments,
            ResourceUnit::SourceSteps,
            ResourceUnit::StackBytes,
        ];
        U[self as usize]
    }
}
pub_structs! {
    #[derive(Copy, PartialOrd, Ord, Hash)]
    pub struct InputParamRange {
        min: u64,
        max: Option<u64>,
    }
    pub struct InputDomain {
        name: String,
        params: BTreeMap<String, InputParamRange>,
    }
}
impl InputParamRange {
    pub fn validate(&self, p: &str) -> Result<(), RBE> {
        bchk!(
            is_ascii_alnum_us(p) && !(self.min == u64::MAX && self.max.is_none()),
            E_ID,
            format!("param `{p}`")
        );
        if let Some(m) = self.max {
            bchk!(m != u64::MAX, E_PH, "u64::MAX");
            bchk!(self.min <= m, E_ID, "min > max");
        }
        Ok(())
    }
    pub const fn contains(&self, v: u64) -> bool {
        v >= self.min
            && match self.max {
                Some(m) => v <= m,
                None => true,
            }
    }
}
impl InputDomain {
    pub fn new(
        name: impl Into<String>,
        params: BTreeMap<String, InputParamRange>,
    ) -> Result<Self, RBE> {
        let d = Self {
            name: name.into(),
            params,
        };
        d.validate()?;
        Ok(d)
    }
    pub fn validate(&self) -> Result<(), RBE> {
        bchk!(!self.name.is_empty(), E_OD, "empty");
        self.params.iter().try_for_each(|(k, r)| r.validate(k))
    }
    pub fn check_point(&self, env: &BTreeMap<String, u64>) -> Result<(), RBE> {
        for (p, r) in &self.params {
            let v = env
                .get(p)
                .copied()
                .ok_or_else(|| berr(E_UV, format!("missing `{p}`")))?;
            bchk!(r.contains(v), E_OD, "OOD");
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
use BoundExpr as B;
fn chk_d(d: usize) -> Result<(), RBE> {
    bchk!(d <= MAX_BOUND_EXPR_DEPTH, E_BOUND_MAX_DEPTH, "depth");
    Ok(())
}
fn lookup(env: &BTreeMap<String, u64>, n: &str) -> Result<u64, RBE> {
    env.get(n)
        .copied()
        .ok_or_else(|| berr(E_UV, format!("unbound `{n}`")))
}
fn chk_var(n: &str) -> Result<(), RBE> {
    bchk!(is_ascii_alnum_us(n), E_UV, format!("var `{n}`"));
    Ok(())
}
fn no_max(vals: &[u64]) -> Result<(), RBE> {
    bchk!(vals.iter().all(|&v| v != u64::MAX), E_PH, "u64::MAX");
    Ok(())
}
impl BoundExpr {
    pub fn validate_no_placeholder(&self) -> Result<(), RBE> {
        self.visit(0, &|e| match e {
            B::Const(v) => no_max(&[*v]),
            B::Var(n) => chk_var(n),
            B::Linear { coeff, var, offset } => {
                chk_var(var)?;
                no_max(&[*coeff, *offset])
            }
            B::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => {
                chk_var(var_a)?;
                chk_var(var_b)?;
                no_max(&[*coeff_a, *coeff_b, *offset])
            }
            B::Add(_, _) | B::Mul(_, _) | B::Max(_, _) | B::Sum(_) => Ok(()),
        })
    }
    pub fn validate_vars_declared(&self, dom: &InputDomain) -> Result<(), RBE> {
        let c = |n: &str| {
            bchk!(
                dom.params.contains_key(n),
                E_BOUND_UNDECLARED_VAR,
                format!("undeclared `{n}`")
            );
            Ok(())
        };
        self.visit(0, &|e| match e {
            B::Var(v)
            | B::Linear {
                coeff: _,
                var: v,
                offset: _,
            } => c(v),
            B::Affine2 {
                coeff_a: _,
                var_a,
                coeff_b: _,
                var_b,
                offset: _,
            } => {
                c(var_a)?;
                c(var_b)
            }
            _ => Ok(()),
        })
    }
    fn visit(&self, d: usize, f: &impl Fn(&Self) -> Result<(), RBE>) -> Result<(), RBE> {
        chk_d(d)?;
        f(self)?;
        match self {
            B::Add(l, r) | B::Mul(l, r) | B::Max(l, r) => {
                l.visit(d + 1, f)?;
                r.visit(d + 1, f)
            }
            B::Sum(ts) => ts.iter().try_for_each(|t| t.visit(d + 1, f)),
            _ => Ok(()),
        }
    }
    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, RBE> {
        self.eval_rec(env, 0)
    }
    pub fn to_canonical_json(&self) -> String {
        let mut o = String::new();
        self.write_json(&mut o);
        o
    }
    pub fn from_canonical_json(raw: &str) -> Result<Self, RBE> {
        parse_expr(&parse_strict_json(raw).map_err(RBE::from_json)?, 0)
    }
    fn eval_rec(&self, env: &BTreeMap<String, u64>, d: usize) -> Result<u64, RBE> {
        chk_d(d)?;
        let add = |a, b| checked_bound_add_u64(a, b).map_err(|e| map_core(e, "add"));
        let mul = |a, b| checked_bound_mul_u64(a, b).map_err(|e| map_core(e, "mul"));
        let rec = |e: &Self| e.eval_rec(env, d + 1);
        match self {
            B::Const(v) => Ok(*v),
            B::Var(n) => lookup(env, n),
            B::Linear { coeff, var, offset } => {
                checked_bound_eval_affine(*coeff, lookup(env, var)?, *offset)
                    .map_err(|e| map_core(e, "affine"))
            }
            B::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => add(
                add(
                    mul(*coeff_a, lookup(env, var_a)?)?,
                    mul(*coeff_b, lookup(env, var_b)?)?,
                )?,
                *offset,
            ),
            B::Add(l, r) => add(rec(l)?, rec(r)?),
            B::Mul(l, r) => mul(rec(l)?, rec(r)?),
            B::Sum(ts) => ts.iter().try_fold(0u64, |a, t| add(a, rec(t)?)),
            B::Max(l, r) => Ok(rec(l)?.max(rec(r)?)),
        }
    }
    fn write_json(&self, o: &mut String) {
        let esc = escape_json_string;
        let mut bin = |op: &str, l: &Self, r: &Self| {
            let _ = write!(o, "{{\"op\":\"{op}\",\"lhs\":");
            l.write_json(o);
            o.push_str(",\"rhs\":");
            r.write_json(o);
            o.push('}');
        };
        match self {
            B::Const(v) => {
                let _ = write!(o, "{{\"op\":\"const\",\"value\":\"{v}\"}}");
            }
            B::Var(n) => {
                let _ = write!(o, "{{\"op\":\"var\",\"var\":{}}}", esc(n));
            }
            B::Linear { coeff, var, offset } => {
                let _ = write!(
                    o,
                    "{{\"op\":\"linear\",\"coeff\":\"{coeff}\",\"var\":{},\"offset\":\"{offset}\"}}",
                    esc(var)
                );
            }
            B::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => {
                let _ = write!(
                    o,
                    "{{\"op\":\"affine2\",\"coeff_a\":\"{coeff_a}\",\"var_a\":{},\
                     \"coeff_b\":\"{coeff_b}\",\"var_b\":{},\"offset\":\"{offset}\"}}",
                    esc(var_a),
                    esc(var_b)
                );
            }
            B::Add(l, r) => bin("add", l, r),
            B::Mul(l, r) => bin("mul", l, r),
            B::Max(l, r) => bin("max", l, r),
            B::Sum(ts) => {
                o.push_str("{\"op\":\"sum\",\"terms\":");
                w_arr(ts, o, Self::write_json);
                o.push('}');
            }
        }
    }
}
fn map_core(err: AdmissionCoreError, msg: &str) -> RBE {
    berr(
        if matches!(
            err,
            AdmissionCoreError::PlaceholderSentinel | AdmissionCoreError::BoundPlaceholderForbidden
        ) {
            E_PH
        } else {
            E_OV
        },
        msg,
    )
}
fn req_var(o: StrictObj<'_>, key: &str) -> Result<String, RBE> {
    let v = o.string(key)?;
    chk_var(&v)?;
    Ok(v)
}
fn parse_expr(val: &JsonValue, d: usize) -> Result<B, RBE> {
    chk_d(d)?;
    let raw = val.as_object().map_err(RBE::from_json)?;
    let op = StrictObj(raw, "root").str_ref::<RBE>("op")?;
    let o = StrictObj(raw, op);
    let allowed: &[&str] = match op {
        "const" => &["op", "value"],
        "var" => &["op", "var"],
        "linear" => &["op", "coeff", "var", "offset"],
        "affine2" => &["op", "coeff_a", "var_a", "coeff_b", "var_b", "offset"],
        "add" | "mul" | "max" => &["op", "lhs", "rhs"],
        "sum" => &["op", "terms"],
        x => return Err(berr(E_JS, format!("op `{x}`"))),
    };
    o.check_keys::<RBE>(allowed)?;
    Ok(match op {
        "const" => B::Const(o.u64("value")?),
        "var" => B::Var(req_var(o, "var")?),
        "linear" => B::Linear {
            coeff: o.u64("coeff")?,
            var: req_var(o, "var")?,
            offset: o.u64("offset")?,
        },
        "affine2" => B::Affine2 {
            coeff_a: o.u64("coeff_a")?,
            var_a: req_var(o, "var_a")?,
            coeff_b: o.u64("coeff_b")?,
            var_b: req_var(o, "var_b")?,
            offset: o.u64("offset")?,
        },
        "add" | "mul" | "max" => {
            let (l, r) = (
                Box::new(parse_expr(o.req("lhs")?, d + 1)?),
                Box::new(parse_expr(o.req("rhs")?, d + 1)?),
            );
            match op {
                "add" => B::Add(l, r),
                "mul" => B::Mul(l, r),
                _ => B::Max(l, r),
            }
        }
        _ => B::Sum(
            o.arr("terms")?
                .iter()
                .map(|i| parse_expr(i, d + 1))
                .collect::<Result<Vec<_>, _>>()?,
        ),
    })
}
sealed_record! {
    pub struct ProvenBound {
        copy unit: ResourceUnit,
        ref input_domain: InputDomain,
        ref expr: BoundExpr,
        ref execution_model: ExecutionModel,
        copy accounting_rule: AccountingRule,
        ref theorem_ref: String => str,
    }
}
impl ProvenBound {
    pub fn new(
        unit: ResourceUnit,
        input_domain: InputDomain,
        expr: BoundExpr,
        execution_model: ExecutionModel,
        accounting_rule: AccountingRule,
        theorem_ref: impl Into<String>,
    ) -> Result<Self, RBE> {
        let theorem_ref = theorem_ref.into();
        bchk!(
            !theorem_ref.is_empty(),
            E_BOUND_MISSING_THEOREM_REF,
            "empty"
        );
        bchk!(
            accounting_rule.expected_unit() == unit,
            E_BOUND_ACCOUNTING_UNIT_MISMATCH,
            "unit"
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
    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, RBE> {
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
        let mut h = H::dom(PROVEN_BOUND_DIGEST_DOMAIN);
        h.ls(unit.as_str())
            .ls(accounting_rule.as_str())
            .u(&execution_model.digest_blake3())
            .ls(name)
            .u64(params.len() as u64);
        for (k, InputParamRange { min, max }) in params {
            h.ls(k).u64(*min).opt(max.as_ref(), |h, &m| {
                h.u64(m);
            });
        }
        h.ls(&expr.to_canonical_json()).ls(theorem_ref).fin()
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
    pts: &[BTreeMap<String, u64>],
) -> Result<BoundOrder, RBE> {
    bchk!(lhs.unit() == rhs.unit(), E_BOUND_UNIT_MISMATCH, "unit");
    bchk!(
        lhs.accounting_rule() == rhs.accounting_rule(),
        E_BOUND_ACCOUNTING_MISMATCH,
        "rule"
    );
    bchk!(
        lhs.input_domain() == rhs.input_domain(),
        E_BOUND_DOMAIN_MISMATCH,
        "domain"
    );
    bchk!(!pts.is_empty(), E_BOUND_EMPTY_DOMAIN, "empty");
    let (mut fl, mut fr) = (None, None);
    let mut rec = |pt: &BTreeMap<String, u64>, lv: u64, rv: u64| {
        if lv < rv && fl.is_none() {
            fl = Some((pt.clone(), lv, rv));
        } else if rv < lv && fr.is_none() {
            fr = Some((pt.clone(), lv, rv));
        }
        fl.is_some() && fr.is_some()
    };
    for pt in pts {
        let _ = rec(pt, lhs.eval_u64(pt)?, rhs.eval_u64(pt)?);
    }
    let dom = lhs.input_domain();
    let all_b = dom.params.values().all(|r| r.max.is_some());
    for pt in &synth_points(dom, lhs.expr(), rhs.expr()) {
        match (lhs.eval_u64(pt), rhs.eval_u64(pt)) {
            (Ok(lv), Ok(rv)) => {
                if rec(pt, lv, rv) {
                    break;
                }
            }
            (Err(e), _) | (_, Err(e)) if !all_b && e.code == E_OV => continue,
            (Err(e), _) | (_, Err(e)) => return Err(e),
        }
    }
    Ok(match (fl, fr) {
        (None, None) => BoundOrder::EqualOnDomain,
        (Some(_), None) => BoundOrder::LhsStrictlyTighter,
        (None, Some(_)) => BoundOrder::RhsStrictlyTighter,
        (Some((p1, l1, r1)), Some((p2, l2, r2))) => BoundOrder::IncomparableCrossing {
            lhs_smaller_at: p1,
            rhs_smaller_at: p2,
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
fn poly_aff(p: &mut PolyU128, off: u64, ts: &[(&str, u64)], mt: usize) -> Option<()> {
    poly_add(p, Monomial::new(), u128::from(off), mt)?;
    ts.iter().try_for_each(|&(v, c)| {
        poly_add(p, Monomial::from([(String::from(v), 1)]), u128::from(c), mt)
    })
}
fn poly_merge(dst: &mut PolyU128, src: PolyU128, mt: usize) -> Option<()> {
    src.into_iter()
        .try_for_each(|(m, c)| poly_add(dst, m, c, mt))
}
pub(crate) fn try_to_poly_u128(expr: &B, d: usize, md: usize, mt: usize) -> Option<PolyU128> {
    if d > md {
        return None;
    }
    let mut o = PolyU128::new();
    match expr {
        B::Const(c) => poly_aff(&mut o, *c, &[], mt)?,
        B::Var(v) => poly_aff(&mut o, 0, &[(v, 1)], mt)?,
        B::Linear { coeff, var, offset } => poly_aff(&mut o, *offset, &[(var, *coeff)], mt)?,
        B::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b,
            offset,
        } => {
            poly_aff(&mut o, *offset, &[(var_a, *coeff_a), (var_b, *coeff_b)], mt)?;
        }
        B::Add(a, b) => {
            o = try_to_poly_u128(a, d + 1, md, mt)?;
            poly_merge(&mut o, try_to_poly_u128(b, d + 1, md, mt)?, mt)?;
        }
        B::Sum(xs) => xs
            .iter()
            .try_for_each(|x| poly_merge(&mut o, try_to_poly_u128(x, d + 1, md, mt)?, mt))?,
        B::Mul(a, b) => {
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
                    poly_add(&mut o, m, prod, mt)?;
                }
            }
        }
        B::Max(_, _) => return None,
    }
    Some(o)
}
pub(crate) fn try_extract_affine_u128(poly: &PolyU128) -> Option<(u128, BTreeMap<String, u128>)> {
    let (mut c0, mut cs) = (0u128, BTreeMap::new());
    for (m, &c) in poly {
        if m.is_empty() {
            c0 = c0.checked_add(c)?;
        } else if m.len() == 1 {
            let (v, &deg) = m.iter().next()?;
            if deg != 1 {
                return None;
            }
            let e = cs.entry(v.clone()).or_insert(0u128);
            *e = e.checked_add(c)?;
        } else {
            return None;
        }
    }
    Some((c0, cs))
}
fn extract_aff_i128(expr: &B) -> Option<(BTreeMap<String, i128>, i128)> {
    let (c0, umap) =
        try_extract_affine_u128(&try_to_poly_u128(expr, 0, MAX_BOUND_EXPR_DEPTH, 128)?)?;
    Some((
        umap.into_iter()
            .map(|(k, v)| Some((k, i128::try_from(v).ok()?)))
            .collect::<Option<_>>()?,
        i128::try_from(c0).ok()?,
    ))
}
fn probe_vals(r: InputParamRange) -> Vec<u64> {
    let mut s = BTreeSet::from([r.min]);
    match r.max {
        Some(m) => s.extend([r.min.saturating_add((m - r.min) / 2), m]),
        None => s.extend(
            [1u64, 10, 100, 10_000]
                .into_iter()
                .filter_map(|d| r.min.checked_add(d).filter(|&v| v < u64::MAX)),
        ),
    }
    s.into_iter().filter(|&v| r.contains(v)).collect()
}
fn synth_points(dom: &InputDomain, lhs: &B, rhs: &B) -> Vec<BTreeMap<String, u64>> {
    if dom.params.is_empty() {
        return alloc::vec![BTreeMap::new()];
    }
    let probes: Vec<_> = dom
        .params
        .iter()
        .map(|(n, &r)| (n, r, probe_vals(r)))
        .collect();
    let (mut pts, mut anchors) = (
        Vec::new(),
        [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()],
    );
    for &(n, _, ref p) in &probes {
        for (a, v) in anchors
            .iter_mut()
            .zip([p[0], p[p.len() / 2], *p.last().unwrap_or(&p[0])])
        {
            a.insert(n.clone(), v);
        }
    }
    pts.extend(anchors.iter().cloned());
    let mut add = |a: &BTreeMap<String, u64>, n: &str, v: u64| {
        let mut pt = a.clone();
        pt.insert(String::from(n), v);
        if !pts.contains(&pt) {
            pts.push(pt);
        }
    };
    for &(n, _, ref p) in &probes {
        for a in &anchors {
            for &v in p {
                add(a, n, v);
            }
        }
    }
    if let (Some((lc, lo)), Some((rc, ro))) = (extract_aff_i128(lhs), extract_aff_i128(rhs)) {
        let get = |m: &BTreeMap<String, i128>, k: &str| m.get(k).copied().unwrap_or(0);
        for &(n, r, _) in &probes {
            let da = get(&lc, n) - get(&rc, n);
            if da == 0 {
                continue;
            }
            for a in &anchors {
                let rest = |cs: &BTreeMap<String, i128>, o: i128| {
                    a.iter()
                        .filter(|&(k, _)| k != n)
                        .try_fold(o, |acc, (k, &v)| {
                            get(cs, k).checked_mul(i128::from(v))?.checked_add(acc)
                        })
                };
                let Some(db) = rest(&rc, ro).and_then(|rr| rr.checked_sub(rest(&lc, lo)?)) else {
                    continue;
                };
                if (da > 0 && db >= 0) || (da < 0 && db <= 0) {
                    if let Ok(xf) = u64::try_from(db.unsigned_abs() / da.unsigned_abs()) {
                        for c in [xf.saturating_sub(1), xf, xf.saturating_add(1)] {
                            if r.contains(c) {
                                add(a, n, c);
                            }
                        }
                    }
                }
            }
        }
    }
    pts
}
