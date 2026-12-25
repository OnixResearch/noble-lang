#![forbid(unsafe_code)]
use crate::{
    evidence::ExecutionModel,
    option_b_dag::t::{der_eq, im, pub_codes, String, M, O, S, U, V},
    recipe::*,
    witness_envelope::{mini_json::*, w_arr},
};
use alloc::boxed::Box;
use core::fmt::Write as _;
use noble_pcc_elf_core::admission_core::{
    checked_bound_add_u64, checked_bound_eval_affine, checked_bound_mul_u64, AdmissionCoreError,
};
pub const PROVEN_BOUND_DIGEST_DOMAIN: &str = "noble-proven-bound-digest/v1";
pub const MAX_BOUND_EXPR_DEPTH: usize = 32;
pub_codes!(
    E_BOUND_PLACEHOLDER_FORBIDDEN => E_PH,
    E_BOUND_OVERFLOW => E_OV,
    E_BOUND_UNIT_MISMATCH => E_UM,
    E_BOUND_ACCOUNTING_UNIT_MISMATCH => E_AU,
    E_BOUND_UNKNOWN_VAR => E_UV,
    E_BOUND_EMPTY_DOMAIN => E_ED,
    E_BOUND_INVALID_DOMAIN => E_ID,
    E_BOUND_OUT_OF_DOMAIN => E_OD,
    E_BOUND_UNDECLARED_VAR => E_UD,
    E_BOUND_DOMAIN_MISMATCH => E_DM,
    E_BOUND_ACCOUNTING_MISMATCH => E_AM,
    E_BOUND_MISSING_THEOREM_REF => E_MT,
    E_BOUND_MAX_DEPTH => E_MD,
    E_BOUND_JSON_INVALID => E_JS,
);
define_coded_error!(ResourceBoundError, fn be);
use ResourceBoundError as RBE;
type R<T = ()> = Result<T, RBE>;
type Env = M<String, u64>;
type Im = M<String, i128>;
type Ru = ResourceUnit;
type Ar = AccountingRule;
type Ipr = InputParamRange;
type Dom = InputDomain;
type Pb = ProvenBound;
macro_rules! rk {
    ($c:expr, $k:expr) => {
        ensure!($c, be($k, ""))
    };
}
macro_rules! wf {
    ($o:expr, $($t:tt)*) => {{ let _ = write!($o, $($t)*); }};
}
impl_json_err_map!(RBE, dup: E_JS, depth: E_MD, ovf: E_OV, syn: E_JS, miss: E_JS, unk: E_JS);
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
    im! {
        r;
        pub validate(p: &str) -> R => {
            rk!(is_ascii_alnum_us(p) && !(r.min == u64::MAX && r.max.is_none()), E_ID);
            if let Some(m) = r.max { rk!(m != u64::MAX, E_PH); rk!(r.min <= m, E_ID); }
            Ok(())
        };
    }
    pub const fn contains(&self, v: u64) -> bool {
        v >= self.min
            && match self.max {
                Some(m) => v <= m,
                None => true,
            }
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
        pub validate() -> R => { rk!(!d.name.is_empty(), E_OD); d.params.iter().try_for_each(|(k, r)| r.validate(k)) };
        pub check_point(env: &Env) -> R => d.params.iter().try_for_each(|(p, r)| { rk!(r.contains(lookup(env, p)?), E_OD); Ok(()) });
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
use BoundExpr as B;
fn chk_d(d: U) -> R {
    rk!(d <= MAX_BOUND_EXPR_DEPTH, E_MD);
    Ok(())
}
fn lookup(env: &Env, n: &str) -> R<u64> {
    env.get(n).copied().ok_or_else(|| be(E_UV, n))
}
fn chk_var(n: &str) -> R {
    rk!(is_ascii_alnum_us(n), E_UV);
    Ok(())
}
impl B {
    fn leaf(&self) -> O<(u64, [O<(&str, u64)>; 2])> {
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
            if let Some((f, ts)) = x.leaf() {
                rk!(f != u64::MAX, E_PH);
                for (v, c) in ts.into_iter().flatten() { chk_var(v)?; rk!(c != u64::MAX, E_PH); }
            }
            Ok(())
        });
        pub validate_vars_declared(dom: &Dom) -> R => e.visit(0, &|x| {
            if let Some((_, ts)) = x.leaf() {
                for (v, _) in ts.into_iter().flatten() { rk!(dom.params.contains_key(v), E_UD); }
            }
            Ok(())
        });
        pub eval_u64(env: &Env) -> R<u64> => e.eval_rec(env, 0);
        pub to_canonical_json() -> String => { let mut o = String::new(); e.wj(&mut o); o };
    }
    fn visit(&self, d: U, f: &impl Fn(&Self) -> R) -> R {
        use BoundExpr::*;
        chk_d(d)?;
        f(self)?;
        match self {
            Add(l, r) | Mul(l, r) | Max(l, r) => {
                l.visit(d + 1, f)?;
                r.visit(d + 1, f)
            }
            Sum(ts) => ts.iter().try_for_each(|t| t.visit(d + 1, f)),
            _ => Ok(()),
        }
    }
    pub fn from_canonical_json(raw: &str) -> R<Self> {
        parse_expr(&parse_strict_json(raw).map_err(RBE::from_json)?, 0)
    }
    fn eval_rec(&self, env: &Env, d: U) -> R<u64> {
        use BoundExpr::*;
        chk_d(d)?;
        let add = |a, b| checked_bound_add_u64(a, b).map_err(map_core);
        let mul = |a, b| checked_bound_mul_u64(a, b).map_err(map_core);
        let rec = |e: &Self| e.eval_rec(env, d + 1);
        match self {
            Const(v) => Ok(*v),
            Var(n) => lookup(env, n),
            Linear { coeff, var, offset } => {
                checked_bound_eval_affine(*coeff, lookup(env, var)?, *offset).map_err(map_core)
            }
            Affine2 {
                coeff_a: a,
                var_a: va,
                coeff_b: b,
                var_b: vb,
                offset: o,
            } => add(
                add(mul(*a, lookup(env, va)?)?, mul(*b, lookup(env, vb)?)?)?,
                *o,
            ),
            Add(l, r) => add(rec(l)?, rec(r)?),
            Mul(l, r) => mul(rec(l)?, rec(r)?),
            Sum(ts) => ts.iter().try_fold(0u64, |a, t| add(a, rec(t)?)),
            Max(l, r) => Ok(rec(l)?.max(rec(r)?)),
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
            } => wf!(
                o,
                "{{\"op\":\"affine2\",\"coeff_a\":\"{a}\",\"var_a\":{},\"coeff_b\":\"{b}\",\"var_b\":{},\"offset\":\"{f}\"}}",
                esc(va),
                esc(vb)
            ),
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
fn map_core(err: AdmissionCoreError) -> RBE {
    be(
        if matches!(
            err,
            AdmissionCoreError::PlaceholderSentinel | AdmissionCoreError::BoundPlaceholderForbidden
        ) {
            E_PH
        } else {
            E_OV
        },
        "",
    )
}
fn req_var(o: StrictObj<'_>, k: &str) -> R<String> {
    let v = o.string(k)?;
    chk_var(&v)?;
    Ok(v)
}
fn parse_expr(val: &JsonValue, d: U) -> R<B> {
    use BoundExpr::*;
    chk_d(d)?;
    let o = StrictObj(val.as_object().map_err(RBE::from_json)?, "");
    let op = o.str_ref::<RBE>("op")?;
    let (u, v) = (|k| o.u64(k), |k| req_var(o, k));
    let ks: &[&str] = match op {
        "const" => &["op", "value"],
        "var" => &["op", "var"],
        "linear" => &["op", "coeff", "var", "offset"],
        "affine2" => &["op", "coeff_a", "var_a", "coeff_b", "var_b", "offset"],
        "add" | "mul" | "max" => &["op", "lhs", "rhs"],
        "sum" => &["op", "terms"],
        x => return Err(be(E_JS, x)),
    };
    o.check_keys::<RBE>(ks)?;
    Ok(match op {
        "const" => Const(u("value")?),
        "var" => Var(v("var")?),
        "linear" => Linear {
            coeff: u("coeff")?,
            var: v("var")?,
            offset: u("offset")?,
        },
        "affine2" => Affine2 {
            coeff_a: u("coeff_a")?,
            var_a: v("var_a")?,
            coeff_b: u("coeff_b")?,
            var_b: v("var_b")?,
            offset: u("offset")?,
        },
        "add" | "mul" | "max" => {
            let rec = |k| parse_expr(o.req(k)?, d + 1).map(Box::new);
            let (l, r) = (rec("lhs")?, rec("rhs")?);
            match op {
                "add" => Add(l, r),
                "mul" => Mul(l, r),
                _ => Max(l, r),
            }
        }
        _ => Sum(o
            .arr("terms")?
            .iter()
            .map(|i| parse_expr(i, d + 1))
            .collect::<R<V<_>>>()?),
    })
}
sealed_record! {
    pub struct ProvenBound {
        copy unit: Ru,
        ref input_domain: Dom,
        ref expr: B,
        ref execution_model: ExecutionModel,
        copy accounting_rule: Ar,
        ref theorem_ref: String => str,
    }
}
impl Pb {
    pub fn new(
        unit: Ru,
        input_domain: Dom,
        expr: B,
        execution_model: ExecutionModel,
        accounting_rule: Ar,
        theorem_ref: impl Into<String>,
    ) -> R<Self> {
        let theorem_ref = theorem_ref.into();
        rk!(!theorem_ref.is_empty(), E_MT);
        rk!(accounting_rule.expected_unit() == unit, E_AU);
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
    im! {
        p;
        pub eval_u64(env: &Env) -> R<u64> => { p.input_domain.check_point(env)?; p.expr.eval_u64(env) };
        pub digest_blake3() -> [u8; 32] => {
            let Self { unit, input_domain: Dom { name, params }, expr, execution_model, accounting_rule, theorem_ref } = p;
            let mut h = H::dom(PROVEN_BOUND_DIGEST_DOMAIN);
            h.ls(unit.as_str()).ls(accounting_rule.as_str()).u(&execution_model.digest_blake3()).ls(name).u64(params.len() as u64);
            for (k, Ipr { min, max }) in params { h.ls(k).u64(*min).opt(max.as_ref(), |h, &m| { h.u64(m); }); }
            h.ls(&expr.to_canonical_json()).ls(theorem_ref).fin()
        };
    }
}
impl ResourceEvidence {
    pub fn proven(bound: Pb) -> Self {
        Self::Proven(Box::new(bound))
    }
    im! {
        s;
        pub as_proven() -> O<&Pb> => match s { Self::NotEstablished => None, Self::Proven(b) => Some(b) };
    }
}
pub fn compare_bounds(lhs: &Pb, rhs: &Pb, pts: &[Env]) -> R<BoundOrder> {
    use BoundOrder::*;
    rk!(lhs.unit() == rhs.unit(), E_UM);
    rk!(lhs.accounting_rule() == rhs.accounting_rule(), E_AM);
    rk!(lhs.input_domain() == rhs.input_domain(), E_DM);
    rk!(!pts.is_empty(), E_ED);
    let (mut fl, mut fr) = (None, None);
    let mut rec = |pt: &Env, lv: u64, rv: u64| {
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
        (None, None) => EqualOnDomain,
        (Some(_), None) => LhsStrictlyTighter,
        (None, Some(_)) => RhsStrictlyTighter,
        (Some((p1, l1, r1)), Some((p2, l2, r2))) => IncomparableCrossing {
            lhs_smaller_at: p1,
            rhs_smaller_at: p2,
            lhs_at_first: l1,
            rhs_at_first: r1,
            lhs_at_second: l2,
            rhs_at_second: r2,
        },
    })
}
pub(crate) type Monomial = M<String, u32>;
pub(crate) type PolyU128 = M<Monomial, u128>;
fn poly_add(p: &mut PolyU128, m: Monomial, c: u128, mt: U) -> O<()> {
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
fn poly_merge(dst: &mut PolyU128, src: PolyU128, mt: U) -> O<()> {
    src.into_iter()
        .try_for_each(|(m, c)| poly_add(dst, m, c, mt))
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
    match expr {
        Add(a, b) => {
            o = r(a)?;
            poly_merge(&mut o, r(b)?, mt)?;
        }
        Sum(xs) => xs.iter().try_for_each(|x| poly_merge(&mut o, r(x)?, mt))?,
        Mul(a, b) => {
            let (pa, pb) = (r(a)?, r(b)?);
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
        _ => return None,
    }
    Some(o)
}
pub(crate) fn try_extract_affine_u128(poly: &PolyU128) -> O<(u128, M<String, u128>)> {
    let (mut c0, mut cs) = (0u128, M::new());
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
fn extract_aff_i128(expr: &B) -> O<(Im, i128)> {
    let (c0, u) = try_extract_affine_u128(&try_to_poly_u128(expr, 0, MAX_BOUND_EXPR_DEPTH, 128)?)?;
    Some((
        u.into_iter()
            .map(|(k, v)| Some((k, i128::try_from(v).ok()?)))
            .collect::<O<_>>()?,
        i128::try_from(c0).ok()?,
    ))
}
fn probe_vals(r: Ipr) -> V<u64> {
    let mut s = S::from([r.min]);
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
fn synth_points(dom: &Dom, lhs: &B, rhs: &B) -> V<Env> {
    if dom.params.is_empty() {
        return V::from([M::new()]);
    }
    let probes: V<_> = dom
        .params
        .iter()
        .map(|(n, &r)| (n, r, probe_vals(r)))
        .collect();
    let (mut pts, mut anc): (V<Env>, [Env; 3]) = Default::default();
    for &(n, _, ref p) in &probes {
        for (a, v) in anc
            .iter_mut()
            .zip([p[0], p[p.len() / 2], *p.last().unwrap_or(&p[0])])
        {
            a.insert(n.clone(), v);
        }
    }
    pts.extend(anc.iter().cloned());
    let mut add = |a: &Env, n: &str, v: u64| {
        let mut pt = a.clone();
        pt.insert(n.into(), v);
        if !pts.contains(&pt) {
            pts.push(pt);
        }
    };
    for &(n, _, ref p) in &probes {
        for a in &anc {
            for &v in p {
                add(a, n, v);
            }
        }
    }
    if let (Some((lc, lo)), Some((rc, ro))) = (extract_aff_i128(lhs), extract_aff_i128(rhs)) {
        let get = |m: &Im, k: &str| m.get(k).copied().unwrap_or(0);
        for &(n, r, _) in &probes {
            let da = get(&lc, n) - get(&rc, n);
            if da == 0 {
                continue;
            }
            for a in &anc {
                let rest = |cs: &Im, o: i128| {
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
                    if let Ok(x) = u64::try_from(db.unsigned_abs() / da.unsigned_abs()) {
                        for c in [x.saturating_sub(1), x, x.saturating_add(1)] {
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
