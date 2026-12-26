#![forbid(unsafe_code)]
use crate::{
    evidence::ExecutionModel,
    recipe::*,
    witness_envelope::{mini_json::escape_json_string, w_arr},
};
use alloc::boxed::Box;
use noble_pcc_elf_core::admission_core::{
    checked_bound_add_u64, checked_bound_eval_affine, checked_bound_mul_u64, AdmissionCoreError,
};
use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core as nrc;
pub use nrc::bound_api::*;
define_coded_error!(ResourceBoundError);
use {
    AccountingRule as Ar, BoundExpr as B, InputDomain as Dom, InputParamRange as Ipr,
    ProvenBound as Pb, ResourceBoundError as RBE, ResourceUnit as Ru, E_BOUND_JSON_INVALID as E_JS,
    E_BOUND_OUT_OF_DOMAIN as E_OD, E_BOUND_OVERFLOW as E_OV, E_BOUND_UNDECLARED_VAR as E_UD,
    E_BOUND_UNKNOWN_VAR as E_UV,
};
type R<T = ()> = Result<T, RBE>;
type Env = M<String, u64>;
type Im = M<String, i128>;
str_enum! {
    pub enum ResourceUnit,
    parse RBE,
    E_JS,
    "unit" {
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
impl Ar {
    pub const fn expected_unit(self) -> Ru {
        use ResourceUnit::*;
        [
            InclusiveNativeInstructions,
            RegionFragments,
            SourceSteps,
            StackBytes,
        ][self as U]
    }
}
pub_structs! {
    #[derive(Copy, PartialOrd, Ord, Hash)]
    pub struct InputParamRange { min: u64, max: O<u64> }
    pub struct InputDomain { name: String, params: M<String, Ipr> }
}
impl Ipr {
    pub fn validate(&self, p: &str) -> R {
        nrc::validate_param_range_core(p.as_bytes(), self.min, self.max).map_err(RBE::ke)
    }
    pub const fn contains(&self, v: u64) -> bool {
        nrc::param_range_contains_core(self.min, self.max, v)
    }
}
impl Dom {
    pub fn new(name: impl Into<String>, params: M<String, Ipr>) -> R<Self> {
        let d = Self {
            name: name.into(),
            params,
        };
        d.validate()?;
        Ok(d)
    }
    im! {
        d;
        pub validate() -> R => { ck!(!d.name.is_empty(), E_OD); d.params.iter().try_for_each(|(k, r)| r.validate(k)) };
        pub check_point(env: &Env) -> R => d.params.iter().try_for_each(|(p, r)| { ck!(r.contains(lookup(env, p)?), E_OD); Ok(()) });
    }
}
der_eq! {
    pub enum BoundExpr {
        Const(u64),
        Var(String),
        Linear { coeff: u64, var: String, offset: u64 },
        Affine2 { coeff_a: u64, var_a: String, coeff_b: u64, var_b: String, offset: u64 },
        Add(Box<Self>, Box<Self>),
        Sum(V<Self>),
        Mul(Box<Self>, Box<Self>),
        Max(Box<Self>, Box<Self>),
    }
    pub enum ResourceEvidence { NotEstablished, Proven(Box<Pb>) }
    pub enum BoundOrder {
        EqualOnDomain,
        LhsStrictlyTighter,
        RhsStrictlyTighter,
        IncomparableCrossing {
            lhs_smaller_at: Env,
            rhs_smaller_at: Env,
            lhs_at_first: u64,
            rhs_at_first: u64,
            lhs_at_second: u64,
            rhs_at_second: u64,
        },
    }
}
fn lookup(env: &Env, n: &str) -> R<u64> {
    env.get(n).copied().ok_or_else(|| RBE::new(E_UV, n))
}
impl B {
    pub(crate) fn leaf(&self) -> O<(u64, [O<(&str, u64)>; 2])> {
        use BoundExpr::*;
        Some(match self {
            Const(v) => (*v, [None, None]),
            Var(n) => (0, [Some((n, 1)), None]),
            Linear { coeff, var, offset } => (*offset, [Some((var, *coeff)), None]),
            Affine2 {
                coeff_a: a,
                var_a: va,
                coeff_b: b,
                var_b: vb,
                offset: f,
            } => (*f, [Some((va, *a)), Some((vb, *b))]),
            _ => return None,
        })
    }
    im! {
        e;
        pub validate_no_placeholder() -> R => e.visit(0, &|x| {
            if let Some((f, [ta, tb])) = x.leaf() {
                let ((va, ca), (vb, cb)) = (ta.unwrap_or(("", 0)), tb.unwrap_or(("", 0)));
                nrc::validate_bound_leaf_no_placeholder_core(f, ta.is_some(), va.as_bytes(), ca, tb.is_some(), vb.as_bytes(), cb).map_err(RBE::ke)?;
            }
            Ok(())
        }).map(|_| ());
        pub validate_vars_declared(dom: &Dom) -> R => e.visit(0, &|x| {
            if let Some((_, ts)) = x.leaf() {
                for (v, _) in ts.into_iter().flatten() { ck!(dom.params.contains_key(v), E_UD); }
            }
            Ok(())
        }).map(|_| ());
        pub eval_u64(env: &Env) -> R<u64> => e.eval_rec(env, 0);
        pub to_canonical_json() -> String => { let mut o = String::new(); e.wj(&mut o); o };
    }
    fn visit(&self, d: U, f: &impl Fn(&Self) -> R) -> R<U> {
        use BoundExpr::*;
        nrc::check_bound_expr_depth_core(d).map_err(RBE::ke)?;
        f(self)?;
        Ok(match self {
            Add(l, r) | Mul(l, r) | Max(l, r) => l.visit(d + 1, f)?.max(r.visit(d + 1, f)?),
            Sum(ts) => ts
                .iter()
                .try_fold(d, |m, t| R::Ok(m.max(t.visit(d + 1, f)?)))?,
            _ => d,
        })
    }
    pub fn from_canonical_json(raw: &str) -> R<Self> {
        use nrc::BoundExprRpnOp as Op;
        let mut ops = vec![Op::Add; 1024];
        let n = nrc::parse_bound_expr_json_core(raw.as_bytes(), &mut ops).map_err(RBE::ke)?;
        let (mut st, ej) = (Vec::new(), || RBE::ke(E_JS));
        let sl = |o: U, l: U| raw[o..o + l].into();
        for &op in &ops[..n] {
            let node = match op {
                Op::Const(v) => Self::Const(v),
                Op::Var(o, l) => Self::Var(sl(o, l)),
                Op::Linear(c, vo, vl, f) => Self::Linear {
                    coeff: c,
                    var: sl(vo, vl),
                    offset: f,
                },
                Op::Affine2(a, ao, al, b, bo, bl, f) => Self::Affine2 {
                    coeff_a: a,
                    var_a: sl(ao, al),
                    coeff_b: b,
                    var_b: sl(bo, bl),
                    offset: f,
                },
                Op::Add | Op::Mul | Op::Max => {
                    let (r, l) = (
                        Box::new(st.pop().ok_or_else(ej)?),
                        Box::new(st.pop().ok_or_else(ej)?),
                    );
                    match op {
                        Op::Add => Self::Add(l, r),
                        Op::Mul => Self::Mul(l, r),
                        _ => Self::Max(l, r),
                    }
                }
                Op::Sum(k) => Self::Sum(st.split_off(st.len().checked_sub(k).ok_or_else(ej)?)),
            };
            st.push(node);
        }
        ck!(st.len() == 1, E_JS);
        st.pop().ok_or_else(ej)
    }
    fn eval_rec(&self, env: &Env, d: U) -> R<u64> {
        use BoundExpr::*;
        nrc::check_bound_expr_depth_core(d).map_err(RBE::ke)?;
        let rec = |e: &Self| e.eval_rec(env, d + 1);
        match self {
            Const(v) => Ok(*v),
            Var(n) => lookup(env, n),
            Linear { coeff, var, offset } => Ok(checked_bound_eval_affine(
                *coeff,
                lookup(env, var)?,
                *offset,
            )?),
            Affine2 {
                coeff_a: a,
                var_a: va,
                coeff_b: b,
                var_b: vb,
                offset: o,
            } => Ok(nrc::eval_bound_affine2_u64_core(
                *a,
                lookup(env, va)?,
                *b,
                lookup(env, vb)?,
                *o,
            )?),
            Add(l, r) => Ok(checked_bound_add_u64(rec(l)?, rec(r)?)?),
            Mul(l, r) => Ok(checked_bound_mul_u64(rec(l)?, rec(r)?)?),
            Sum(ts) => ts
                .iter()
                .try_fold(0u64, |a, t| Ok(checked_bound_add_u64(a, rec(t)?)?)),
            Max(l, r) => Ok(nrc::eval_bound_max_u64_core(rec(l)?, rec(r)?)),
        }
    }
    fn wj(&self, o: &mut String) {
        use BoundExpr::*;
        let esc = escape_json_string;
        let mut bin = |op: &str, l: &Self, r: &Self| {
            wf!(o, "{{\"op\":\"{op}\",\"lhs\":");
            l.wj(o);
            o.push_str(",\"rhs\":");
            r.wj(o);
            o.push('}');
        };
        match self {
            Const(v) => wf!(o, "{{\"op\":\"const\",\"value\":\"{v}\"}}"),
            Var(n) => wf!(o, "{{\"op\":\"var\",\"var\":{}}}", esc(n)),
            Linear {
                coeff: c,
                var: v,
                offset: f,
            } => wf!(
                o,
                "{{\"op\":\"linear\",\"coeff\":\"{c}\",\"var\":{},\"offset\":\"{f}\"}}",
                esc(v)
            ),
            Affine2 {
                coeff_a: a,
                var_a: va,
                coeff_b: b,
                var_b: vb,
                offset: f,
            } => {
                wf!(o, "{{\"op\":\"affine2\",\"coeff_a\":\"{a}\",\"var_a\":{},\"coeff_b\":\"{b}\",\"var_b\":{},\"offset\":\"{f}\"}}", esc(va), esc(vb))
            }
            Add(l, r) => bin("add", l, r),
            Mul(l, r) => bin("mul", l, r),
            Max(l, r) => bin("max", l, r),
            Sum(ts) => {
                o.push_str("{\"op\":\"sum\",\"terms\":");
                w_arr(ts, o, Self::wj);
                o.push('}');
            }
        }
    }
}
impl From<AdmissionCoreError> for RBE {
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(nrc::map_admission_error_to_bound_code(err))
    }
}
sealed_record! {
    pub struct ProvenBound(
        0 copy unit: Ru,
        1 ref input_domain: Dom,
        2 ref expr: B,
        3 ref execution_model: ExecutionModel,
        4 copy accounting_rule: Ar,
        5 ref theorem_ref: String => str,
    )
}
impl Pb {
    pub fn new(
        unit: Ru,
        dom: Dom,
        expr: B,
        em: ExecutionModel,
        ar: Ar,
        tr: impl Into<String>,
    ) -> R<Self> {
        let tr = tr.into();
        let md = if !tr.is_empty() && ar.expected_unit() == unit {
            dom.validate()?;
            expr.validate_no_placeholder()?;
            expr.validate_vars_declared(&dom)?;
            expr.visit(0, &|_| Ok(()))?
        } else {
            0
        };
        let w = nrc::verify_proven_bound_core(
            unit as u8,
            ar as u8,
            tr.len(),
            dom.name.len(),
            dom.params.len(),
            true,
            md,
            true,
            true,
        )
        .map_err(RBE::ke)?;
        ck!(
            w.unit_code() == unit as u8
                && w.accounting_rule_code() == ar as u8
                && w.theorem_ref_non_empty(),
            E_JS
        );
        Ok(Self(unit, dom, expr, em, ar, tr))
    }
    im! {
        p;
        pub eval_u64(env: &Env) -> R<u64> => { p.1.check_point(env)?; p.2.eval_u64(env) };
        pub digest_blake3() -> [u8; 32] => {
            let Self(u, Dom { name, params }, ex, em, ar, tr) = p;
            let mut h = nrc::init_proven_bound_hasher_core(u.as_str(), ar.as_str(), &em.digest_blake3(), name, params.len() as u64);
            for (k, Ipr { min, max }) in params { nrc::feed_proven_bound_param_core(&mut h, k, *min, *max); }
            nrc::finish_proven_bound_hasher_core(&mut h, &ex.to_canonical_json(), tr)
        };
    }
}
impl ResourceEvidence {
    pub fn proven(bound: Pb) -> Self {
        Self::Proven(Box::new(bound))
    }
    im!(s; pub as_proven() -> O<&Pb> => match s { Self::NotEstablished => None, Self::Proven(b) => Some(b) });
}
pub fn compare_bounds(lhs: &Pb, rhs: &Pb, pts: &[Env]) -> R<BoundOrder> {
    use {nrc::BoundOrderKindCore as K, BoundOrder as Bo};
    nrc::verify_bound_comparison_preconditions_core(
        lhs.0 as u8,
        rhs.0 as u8,
        lhs.4 as u8,
        rhs.4 as u8,
        lhs.1 == rhs.1,
        pts.len(),
    )
    .map_err(RBE::ke)?;
    let (mut tr, mut seen) = (nrc::BoundComparisonTrackerCore::empty(), Vec::new());
    let mut rec = |pt: Env, lv, rv| {
        let i = seen.len();
        seen.push(pt);
        nrc::record_bound_comparison_sample_core(&mut tr, i, lv, rv)
    };
    for pt in pts {
        let _ = rec(pt.clone(), lhs.eval_u64(pt)?, rhs.eval_u64(pt)?);
    }
    let all_b = lhs.1.params.values().all(|r| r.max.is_some());
    for pt in synth_points(&lhs.1, &lhs.2, &rhs.2) {
        match (lhs.eval_u64(&pt), rhs.eval_u64(&pt)) {
            (Ok(lv), Ok(rv)) if rec(pt, lv, rv) => break,
            (Ok(_), Ok(_)) => {}
            (Err(e), _) | (_, Err(e)) if !all_b && e.code == E_OV => continue,
            (Err(e), _) | (_, Err(e)) => return Err(e),
        }
    }
    Ok(match nrc::classify_bound_order_core(&tr) {
        K::EqualOnDomain => Bo::EqualOnDomain,
        K::LhsStrictlyTighter => Bo::LhsStrictlyTighter,
        K::RhsStrictlyTighter => Bo::RhsStrictlyTighter,
        K::IncomparableCrossing => Bo::IncomparableCrossing {
            lhs_smaller_at: seen[tr.first_lhs_idx].clone(),
            rhs_smaller_at: seen[tr.first_rhs_idx].clone(),
            lhs_at_first: tr.lhs_at_first,
            rhs_at_first: tr.rhs_at_first,
            lhs_at_second: tr.lhs_at_second,
            rhs_at_second: tr.rhs_at_second,
        },
    })
}
pub(crate) type Monomial = M<String, u32>;
pub(crate) type PolyU128 = M<Monomial, u128>;
fn poly_add(p: &mut PolyU128, m: Monomial, c: u128, mt: U) -> O<()> {
    if c == 0 {
        return Some(());
    }
    if !nrc::check_poly_term_cap_core(p.contains_key(&m), p.len(), mt) {
        return None;
    }
    let e = p.entry(m).or_insert(0);
    *e = nrc::poly_checked_add_u128_core(*e, c)?;
    Some(())
}
pub(crate) fn try_to_poly_u128(expr: &B, d: U, md: U, mt: U) -> O<PolyU128> {
    use BoundExpr::*;
    if d > md {
        return None;
    }
    let mut o = PolyU128::new();
    if let Some((f, ts)) = expr.leaf() {
        poly_add(&mut o, Monomial::new(), f.into(), mt)?;
        for (v, c) in ts.into_iter().flatten() {
            poly_add(&mut o, Monomial::from([(v.into(), 1)]), c.into(), mt)?;
        }
        return Some(o);
    }
    let r = |x| try_to_poly_u128(x, d + 1, md, mt);
    let mrg = |dst: &mut PolyU128, src: PolyU128| {
        src.into_iter()
            .try_for_each(|(m, c)| poly_add(dst, m, c, mt))
    };
    match expr {
        Add(a, b) => {
            o = r(a)?;
            mrg(&mut o, r(b)?)?;
        }
        Sum(xs) => xs.iter().try_for_each(|x| mrg(&mut o, r(x)?))?,
        Mul(a, b) => {
            let (pa, pb) = (r(a)?, r(b)?);
            for (ma, ca) in &pa {
                for (mb, cb) in &pb {
                    let prod = nrc::poly_checked_mul_u128_core(*ca, *cb)?;
                    let mut m = ma.clone();
                    for (v, &deg) in mb {
                        let e = m.entry(v.clone()).or_insert(0);
                        *e = nrc::poly_degree_checked_add_u32_core(*e, deg)?;
                    }
                    poly_add(&mut o, m, prod, mt)?;
                }
            }
        }
        _ => return None,
    }
    Some(o)
}
pub(crate) fn try_extract_affine_u128(poly: &PolyU128) -> O<(u128, M<String, u128>)> {
    let (mut c0, mut cs, add) = (0u128, M::new(), nrc::poly_checked_add_u128_core);
    for (m, &c) in poly {
        if m.is_empty() {
            c0 = add(c0, c)?;
        } else if m.len() == 1 {
            let (v, &deg) = m.iter().next()?;
            if deg != 1 {
                return None;
            }
            let e = cs.entry(v.clone()).or_insert(0);
            *e = add(*e, c)?;
        } else {
            return None;
        }
    }
    Some((c0, cs))
}
fn extract_aff_i128(expr: &B) -> O<(Im, i128)> {
    let (c0, u) = try_extract_affine_u128(&try_to_poly_u128(
        expr,
        0,
        MAX_BOUND_EXPR_DEPTH,
        nrc::MAX_BOUND_POLY_TERMS,
    )?)?;
    Some((
        u.into_iter()
            .map(|(k, v)| Some((k, i128::try_from(v).ok()?)))
            .collect::<O<_>>()?,
        i128::try_from(c0).ok()?,
    ))
}
fn synth_points(dom: &Dom, lhs: &B, rhs: &B) -> V<Env> {
    if dom.params.is_empty() {
        return V::from([M::new()]);
    }
    let ks: V<&String> = dom.params.keys().take(16).collect();
    let d = ks.len();
    let (mins, maxs): (V<_>, V<_>) = ks
        .iter()
        .map(|k| (dom.params[*k].min, dom.params[*k].max))
        .unzip();
    let cv = |m: &Im| ks.iter().map(|k| m.get(*k).copied().unwrap_or(0)).collect();
    let (aff, (lc, lo, rc, ro)) = match (extract_aff_i128(lhs), extract_aff_i128(rhs)) {
        (Some((l, lo)), Some((r, ro))) => (true, (cv(&l), lo, cv(&r), ro)),
        _ => (false, (vec![], 0, vec![], 0)),
    };
    let mut flat = vec![0u64; 512 * d];
    let n = nrc::synth_domain_points_core(&mins, &maxs, aff, &lc, lo, &rc, ro, &mut flat, 512);
    flat[..n * d]
        .chunks_exact(d)
        .map(|row| ks.iter().zip(row).map(|(&k, &v)| (k.clone(), v)).collect())
        .collect()
}
