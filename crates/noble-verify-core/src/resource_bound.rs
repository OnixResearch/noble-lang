#![forbid(unsafe_code)]
use crate::{evidence::ExecutionModel, recipe::*, witness_envelope::mini_json::escape_json_string};
use alloc::{boxed::Box, string::ToString};
use noble_pcc_elf_core::admission_core::{checked_bound_add_u64, AdmissionCoreError};
use noble_pcc_elf_core::tcb_parsers::{npkg_res_cli_core as nrc, pilot_port_res_core::ops as p};
pub use nrc::bound_api::*;
define_coded_error!(ResourceBoundError);
pub type BoundOrder = p::BOrd<Env>;
use {
    AccountingRule as Ar, BoundExpr as B, InputDomain as Dom, InputParamRange as Ipr,
    ProvenBound as Pb, ResourceBoundError as RBE, ResourceUnit as Ru, E_BOUND_JSON_INVALID as E_JS,
    E_BOUND_OUT_OF_DOMAIN as E_OD, E_BOUND_UNKNOWN_VAR as E_UV,
};
type R<T = ()> = Result<T, RBE>;
type Env = M<String, u64>;
str_enum! {
    pub enum ResourceUnit, parse RBE, E_JS, "unit" {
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
    pub fn validate(&self, k: &str) -> R {
        nrc::validate_param_range_core(k.as_bytes(), self.min, self.max).map_err(RBE::ke)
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
        pub check_point(env: &Env) -> R => d.params.iter().try_for_each(|(k, r)| {
            ck!(r.contains(env.get(k).copied().ok_or_else(|| RBE::new(E_UV, k))?), E_OD);
            Ok(())
        });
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
}
pub(crate) struct BeView<'a>(
    pub(crate) O<&'a Dom>,
    pub(crate) O<&'a Env>,
    pub(crate) O<&'a [&'a String]>,
);
impl<'a> p::BeV<'a, &'a B> for BeView<'a> {
    fn bound_node(&self, e: &'a B) -> p::BeK<'a, &'a B> {
        use {p::BeK as K, BoundExpr::*};
        match e {
            Const(v) => K::Const(*v),
            Var(n) => K::Var(n),
            Linear {
                coeff: c,
                var: v,
                offset: o,
            } => K::Linear(*c, v, *o),
            Affine2 {
                coeff_a: a,
                var_a: va,
                coeff_b: b,
                var_b: vb,
                offset: o,
            } => K::Affine2(*a, va, *b, vb, *o),
            Add(l, r) => K::Add(l, r),
            Mul(l, r) => K::Mul(l, r),
            Max(l, r) => K::Max(l, r),
            Sum(ts) => K::Sum(ts.len()),
        }
    }
    fn bound_sum_at(&self, e: &'a B, i: U) -> &'a B {
        match e {
            B::Sum(ts) => &ts[i],
            _ => e,
        }
    }
    fn bound_var_declared(&self, n: &str) -> bool {
        self.0.is_some_and(|d| d.params.contains_key(n))
    }
    fn bound_var_lookup(&self, n: &str) -> O<u64> {
        self.1.and_then(|e| e.get(n).copied())
    }
    fn bound_var_index(&self, n: &str) -> O<U> {
        self.2
            .and_then(|ks| ks.iter().position(|k| k.as_str() == n))
            .or_else(|| self.0.and_then(|d| d.params.keys().position(|k| k == n)))
    }
}
struct Js(String);
impl p::JsW for Js {
    fn push_raw(&mut self, s: &str) {
        self.0.push_str(s);
    }
    fn push_u64_dec(&mut self, v: u64) {
        self.0.push_str(&v.to_string());
    }
    fn push_escaped_str(&mut self, s: &str) {
        self.0.push_str(&escape_json_string(s));
    }
}
struct Rs<'a>(&'a str, V<B>);
impl p::RpnS for Rs<'_> {
    fn apply_op(&mut self, op: nrc::BoundExprRpnOp) -> bool {
        use nrc::BoundExprRpnOp as Op;
        let sl = |o: U, l: U| self.0[o..o + l].into();
        let node = match op {
            Op::Const(v) => B::Const(v),
            Op::Var(o, l) => B::Var(sl(o, l)),
            Op::Linear(c, o, l, f) => B::Linear {
                coeff: c,
                var: sl(o, l),
                offset: f,
            },
            Op::Affine2(a, ao, al, b, bo, bl, f) => B::Affine2 {
                coeff_a: a,
                var_a: sl(ao, al),
                coeff_b: b,
                var_b: sl(bo, bl),
                offset: f,
            },
            Op::Add | Op::Mul | Op::Max => {
                let (Some(r), Some(l)) = (self.1.pop(), self.1.pop()) else {
                    return false;
                };
                let (l, r) = (Box::new(l), Box::new(r));
                match op {
                    Op::Add => B::Add(l, r),
                    Op::Mul => B::Mul(l, r),
                    _ => B::Max(l, r),
                }
            }
            Op::Sum(k) => {
                let Some(at) = self.1.len().checked_sub(k) else {
                    return false;
                };
                B::Sum(self.1.split_off(at))
            }
        };
        self.1.push(node);
        true
    }
    fn stack_len(&self) -> U {
        self.1.len()
    }
}
impl B {
    im! {
        e;
        pub validate_no_placeholder() -> R => p::be_val(&BeView(None, None, None), e, true, false).map(|_| ()).map_err(RBE::ke);
        pub validate_vars_declared(dom: &Dom) -> R => p::be_val(&BeView(Some(dom), None, None), e, false, true).map(|_| ()).map_err(RBE::ke);
        pub to_canonical_json() -> String => {
            let mut s = Js(String::new());
            p::be_json(&BeView(None, None, None), e, &mut s);
            s.0
        };
    }
    pub fn eval_u64(&self, env: &Env) -> R<u64> {
        let v = p::be_eval(&BeView(None, Some(env), None), self).map_err(RBE::ke)?;
        checked_bound_add_u64(v, 0).map_err(RBE::from)
    }
    pub fn from_canonical_json(raw: &str) -> R<Self> {
        let mut s = Rs(raw, Vec::new());
        let _ = p::be_rpn(raw.as_bytes(), &mut s).map_err(RBE::ke)?;
        s.1.pop().ek(E_JS)
    }
}
impl From<AdmissionCoreError> for RBE {
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(nrc::map_admission_error_to_bound_code(err))
    }
}
sealed_record! {
    pub struct ProvenBound(
        0 copy unit: Ru, 1 ref input_domain: Dom, 2 ref expr: B,
        3 ref execution_model: ExecutionModel, 4 copy accounting_rule: Ar,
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
            p::be_val(&BeView(Some(&dom), None, None), &expr, true, true).map_err(RBE::ke)?
        } else {
            0
        };
        let _w = p::pb_pol(
            unit as u8,
            ar as u8,
            tr.len(),
            dom.name.len(),
            dom.params.len(),
            md,
        )
        .map_err(RBE::ke)?;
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
struct Ch<'a>(&'a Pb, &'a Pb, &'a [Env], &'a [&'a String], V<Env>);
impl p::CmpH for Ch<'_> {
    fn eval_and_record(&mut self, ei: O<U>, row: &[u64]) -> Result<p::CmpS, &'static str> {
        let pt = match ei {
            Some(i) => self.2[i].clone(),
            None => self
                .3
                .iter()
                .zip(row)
                .map(|(&k, &v)| (k.clone(), v))
                .collect(),
        };
        let (lv, rv) = (
            self.0.eval_u64(&pt).map_err(|e| e.code)?,
            self.1.eval_u64(&pt).map_err(|e| e.code)?,
        );
        let idx = self.4.len();
        self.4.push(pt);
        Ok((idx, lv, rv))
    }
}
pub fn compare_bounds(lhs: &Pb, rhs: &Pb, pts: &[Env]) -> R<BoundOrder> {
    let ks: V<&String> = lhs.1.params.keys().take(p::POLY_V).collect();
    let (mins, maxs): (V<_>, V<_>) = ks
        .iter()
        .map(|k| (lhs.1.params[*k].min, lhs.1.params[*k].max))
        .unzip();
    let all_b = lhs.1.params.values().all(|r| r.max.is_some());
    let mut h = Ch(lhs, rhs, pts, &ks, Vec::new());
    let (kind, tr, _w) = p::be_cmp(
        lhs.0 as u8,
        rhs.0 as u8,
        lhs.4 as u8,
        rhs.4 as u8,
        lhs.1 == rhs.1,
        pts.len(),
        all_b,
        &mins,
        &maxs,
        &BeView(Some(&lhs.1), None, Some(&ks)),
        &lhs.2,
        &rhs.2,
        &mut h,
    )
    .map_err(RBE::ke)?;
    p::be_ord(
        kind,
        &tr,
        h.4.get(tr.first_lhs_idx).cloned(),
        h.4.get(tr.first_rhs_idx).cloned(),
    )
    .map_err(RBE::ke)
}
