#![forbid(unsafe_code)]
use crate::{evidence::ExecutionModel, recipe::*};
use alloc::{borrow::ToOwned, boxed::Box, string::ToString};
use noble_pcc_elf_core::admission_core::{checked_bound_add_u64, AdmissionCoreError};
use noble_pcc_elf_core::tcb_parsers::{
    npkg_res_cli_core as nrc,
    optb_dag_env_core::{env_esc_into, env_esc_len},
    pilot_port_res_core::ops as p,
};
pub use nrc::bound_api::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
pub type ResourceBoundError = crate::recipe::CodedError<12>;
pub type BoundOrder = p::BOrd<Env>;
use {
    AccountingRule as Ar, BoundExpr as B, InputDomain as Dom, InputParamRange as Ipr,
    ProvenBound as Pb, ResourceBoundError as RBE, ResourceUnit as Ru, E_BOUND_JSON_INVALID as E_JS,
    E_BOUND_OUT_OF_DOMAIN as E_OD, E_BOUND_UNKNOWN_VAR as E_UV,
};
type R<T = ()> = Result<T, RBE>;
type Env = M<String, u64>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct UnknownUnit<'a>(&'a str);
impl core::fmt::Display for UnknownUnit<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "unknown unit `{}`", self.0)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Utf8Display<'a>(&'a [u8]);
impl core::fmt::Display for Utf8Display<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if let Ok(s) = core::str::from_utf8(self.0) {
            f.write_str(s)
        } else {
            Ok(())
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn utf8_bytes_to_string(bs: &[u8]) -> String {
    Utf8Display(bs).to_string()
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResourceUnit {
    InclusiveNativeInstructions,
    RegionFragments,
    SourceSteps,
    StackBytes,
}
impl ResourceUnit {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InclusiveNativeInstructions => "inclusive_native_instructions",
            Self::RegionFragments => "region_fragments",
            Self::SourceSteps => "source_steps",
            Self::StackBytes => "stack_bytes",
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_strict(raw: &str) -> R<Self> {
        let b = raw.as_bytes();
        if bytes_eq(b, "inclusive_native_instructions".as_bytes()) {
            Ok(Self::InclusiveNativeInstructions)
        } else if bytes_eq(b, "region_fragments".as_bytes()) {
            Ok(Self::RegionFragments)
        } else if bytes_eq(b, "source_steps".as_bytes()) {
            Ok(Self::SourceSteps)
        } else if bytes_eq(b, "stack_bytes".as_bytes()) {
            Ok(Self::StackBytes)
        } else {
            Err(RBE::new(E_JS, UnknownUnit(raw).to_string()))
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        (*final(it)).obeys_prophetic_iter_laws() == (*old(it)).obeys_prophetic_iter_laws(),
        (*final(it)).obeys_prophetic_iter_laws() ==> ({
            if (*old(it)).remaining().len() > 0 {
                (*final(it)).remaining() == (*old(it)).remaining().drop_first()
                    && ret == Some((*old(it)).remaining()[0])
            } else {
                (*final(it)).remaining() == (*old(it)).remaining() && ret is None
            }
        }),
))]
pub(crate) fn next_item<I: Iterator>(it: &mut I) -> O<I::Item> {
    it.next()
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn dom_eq(a: &Dom, b: &Dom) -> bool {
    if !bytes_eq(a.name.as_str().as_bytes(), b.name.as_str().as_bytes())
        || a.params.len() != b.params.len()
    {
        return false;
    }
    let mut it = a.params.iter();
    let mut rem = a.params.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
    while rem > 0 {
        match next_item(&mut it) {
            Some((k, r)) => {
                match b.params.get(k) {
                    Some(br) => {
                        if r.min != br.min || r.max != br.max {
                            return false;
                        }
                    }
                    None => return false,
                }
                rem = rem - 1;
            }
            None => break,
        }
    }
    true
}
use crate::recipe::bytes_eq;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccountingRule {
    InclusiveNativeInsnCount,
    RegionFragmentExecutions,
    SourceStepFuel,
    StaticPeakStackBytes,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AccountingRule {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InclusiveNativeInsnCount => "inclusive_native_insn_count",
            Self::RegionFragmentExecutions => "region_fragment_executions",
            Self::SourceStepFuel => "source_step_fuel",
            Self::StaticPeakStackBytes => "static_peak_stack_bytes",
        }
    }
}
impl Ar {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn expected_unit(self) -> Ru {
        match self {
            Self::InclusiveNativeInsnCount => Ru::InclusiveNativeInstructions,
            Self::RegionFragmentExecutions => Ru::RegionFragments,
            Self::SourceStepFuel => Ru::SourceSteps,
            Self::StaticPeakStackBytes => Ru::StackBytes,
        }
    }
}
#[derive(Copy, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputParamRange {
    pub min: u64,
    pub max: O<u64>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputDomain {
    pub name: String,
    pub params: M<String, Ipr>,
}
impl Ipr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate(&self, k: &str) -> R {
        match nrc::validate_param_range_core(k.as_bytes(), self.min, self.max) {
            Ok(()) => Ok(()),
            Err(c) => Err(RBE::ke(c)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contains(&self, v: u64) -> bool {
        nrc::param_range_contains_core(self.min, self.max, v)
    }
}
impl Dom {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(name: impl Into<String>, params: M<String, Ipr>) -> R<Self> {
        let d = Self {
            name: name.into(),
            params,
        };
        d.validate()?;
        Ok(d)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate(&self) -> R {
        if !(!self.name.as_str().is_empty()) {
            return Err(crate::recipe::ErrKey::ke(E_OD));
        }
        let mut it = self.params.iter();
        let mut rem = self.params.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
        while rem > 0 {
            match next_item(&mut it) {
                Some((k, r)) => {
                    r.validate(k.as_str())?;
                    rem = rem - 1;
                }
                None => break,
            }
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn check_point(&self, env: &Env) -> R {
        let mut it = self.params.iter();
        let mut rem = self.params.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
        while rem > 0 {
            match next_item(&mut it) {
                Some((k, r)) => {
                    let v = match env.get(k) {
                        Some(x) => *x,
                        None => return Err(RBE::new(E_UV, k.as_str())),
                    };
                    if !(r.contains(v)) {
                        return Err(crate::recipe::ErrKey::ke(E_OD));
                    }
                    rem = rem - 1;
                }
                None => break,
            }
        }
        Ok(())
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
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
    Add(Box<Self>, Box<Self>),
    Sum(V<Self>),
    Mul(Box<Self>, Box<Self>),
    Max(Box<Self>, Box<Self>),
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Clone for BoundExpr {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases self))]
    fn clone(&self) -> Self {
        match self {
            Self::Const(v) => Self::Const(*v),
            Self::Var(n) => Self::Var(n.clone()),
            Self::Linear { coeff, var, offset } => Self::Linear {
                coeff: *coeff,
                var: var.clone(),
                offset: *offset,
            },
            Self::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => Self::Affine2 {
                coeff_a: *coeff_a,
                var_a: var_a.clone(),
                coeff_b: *coeff_b,
                var_b: var_b.clone(),
                offset: *offset,
            },
            Self::Add(l, r) => Self::Add(Box::new((**l).clone()), Box::new((**r).clone())),
            Self::Mul(l, r) => Self::Mul(Box::new((**l).clone()), Box::new((**r).clone())),
            Self::Max(l, r) => Self::Max(Box::new((**l).clone()), Box::new((**r).clone())),
            Self::Sum(ts) => {
                let mut out: V<Self> = V::new();
                let mut i: U = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= ts@.len(),
                        decreases_to!(*self => *ts),
                    decreases ts@.len() - i,
                ))]
                while i < ts.len() {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        vstd::std_specs::vec::axiom_vec_index_decreases(*ts, i as int);
                    }
                    out.push(ts[i].clone());
                    i = i + 1;
                }
                Self::Sum(out)
            }
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResourceEvidence {
    NotEstablished,
    Proven(Box<Pb>),
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct BeView<'a>(
    pub(crate) O<&'a Dom>,
    pub(crate) O<&'a Env>,
    pub(crate) O<&'a [&'a String]>,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> p::BeV<'a, &'a B> for BeView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_node(&self, e: &'a B) -> p::BeK<'a, &'a B> {
        use {p::BeK as K, BoundExpr::*};
        match e {
            Const(v) => K::Const(*v),
            Var(n) => K::Var(n.as_str()),
            Linear {
                coeff: c,
                var: v,
                offset: o,
            } => K::Linear(*c, v.as_str(), *o),
            Affine2 {
                coeff_a: a,
                var_a: va,
                coeff_b: b,
                var_b: vb,
                offset: o,
            } => K::Affine2(*a, va.as_str(), *b, vb.as_str(), *o),
            Add(l, r) => K::Add(l, r),
            Mul(l, r) => K::Mul(l, r),
            Max(l, r) => K::Max(l, r),
            Sum(ts) => K::Sum(ts.len()),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_sum_at(&self, e: &'a B, i: U) -> &'a B {
        match e {
            B::Sum(ts) => {
                if i < ts.len() {
                    &ts[i]
                } else {
                    e
                }
            }
            _ => e,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_var_declared(&self, n: &str) -> bool {
        match self.0 {
            Some(d) => d.params.contains_key(n),
            None => false,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_var_lookup(&self, n: &str) -> O<u64> {
        match self.1 {
            Some(e) => match e.get(n) {
                Some(v) => Some(*v),
                None => None,
            },
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_var_index(&self, n: &str) -> O<U> {
        if let Some(ks) = self.2 {
            let mut i: U = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= ks@.len(),
                decreases ks@.len() - i,
            ))]
            while i < ks.len() {
                if bytes_eq(ks[i].as_str().as_bytes(), n.as_bytes()) {
                    return Some(i);
                }
                i = i + 1;
            }
        }
        if let Some(d) = self.0 {
            let mut it = d.params.keys();
            let mut rem = d.params.len();
            let mut idx: U = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
            while rem > 0 {
                match next_item(&mut it) {
                    Some(k) => {
                        if bytes_eq(k.as_str().as_bytes(), n.as_bytes()) {
                            return Some(idx);
                        }
                        if idx < U::MAX {
                            idx = idx + 1;
                        }
                        rem = rem - 1;
                    }
                    None => break,
                }
            }
        }
        None
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct JsBytes(V<u8>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl p::JsW for JsBytes {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn push_raw(&mut self, s: &str) {
        self.0.extend_from_slice(s.as_bytes());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn push_u64_dec(&mut self, v: u64) {
        let mut buf = [0u8; 20];
        let mut pos: U = 20;
        let mut x = v;
        if x == 0 {
            pos = 19;
            buf[19] = 48u8;
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant 0 <= pos <= 20,
                decreases x,
            ))]
            while x > 0 && pos > 0 {
                pos = pos - 1;
                buf[pos] = 48u8 + (x % 10) as u8;
                x = x / 10;
            }
        }
        self.0.extend_from_slice(&buf[pos..20]);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn push_escaped_str(&mut self, s: &str) {
        let raw = s.as_bytes();
        let len = env_esc_len(raw);
        let mut tmp = vec![0u8; len];
        let n = env_esc_into(raw, tmp.as_mut_slice());
        self.0.extend_from_slice(&tmp[0..n]);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn slice_str(s: &str, o: U, l: U) -> O<String> {
    let end = match o.checked_add(l) {
        Some(e) => e,
        None => return None,
    };
    if end > s.len() || !s.is_char_boundary(o) || !s.is_char_boundary(end) {
        return None;
    }
    let (_, rest) = s.split_at(o);
    if !rest.is_char_boundary(l) {
        return None;
    }
    let (sub, _) = rest.split_at(l);
    Some(sub.to_owned())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Rs<'a>(&'a str, V<B>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl p::RpnS for Rs<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn apply_op(&mut self, op: nrc::BoundExprRpnOp) -> bool {
        use nrc::BoundExprRpnOp as Op;
        let node = match op {
            Op::Const(v) => B::Const(v),
            Op::Var(o, l) => match slice_str(self.0, o, l) {
                Some(v) => B::Var(v),
                None => return false,
            },
            Op::Linear(c, o, l, f) => match slice_str(self.0, o, l) {
                Some(v) => B::Linear {
                    coeff: c,
                    var: v,
                    offset: f,
                },
                None => return false,
            },
            Op::Affine2(a, ao, al, b, bo, bl, f) => {
                let (va, vb) = match (slice_str(self.0, ao, al), slice_str(self.0, bo, bl)) {
                    (Some(x), Some(y)) => (x, y),
                    _ => return false,
                };
                B::Affine2 {
                    coeff_a: a,
                    var_a: va,
                    coeff_b: b,
                    var_b: vb,
                    offset: f,
                }
            }
            Op::Add | Op::Mul | Op::Max => {
                let (r, l) = match (self.1.pop(), self.1.pop()) {
                    (Some(x), Some(y)) => (x, y),
                    _ => return false,
                };
                let (l, r) = (Box::new(l), Box::new(r));
                match op {
                    Op::Add => B::Add(l, r),
                    Op::Mul => B::Mul(l, r),
                    _ => B::Max(l, r),
                }
            }
            Op::Sum(k) => {
                let at = match self.1.len().checked_sub(k) {
                    Some(x) => x,
                    None => return false,
                };
                B::Sum(self.1.split_off(at))
            }
        };
        self.1.push(node);
        true
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn stack_len(&self) -> U {
        self.1.len()
    }
}
impl B {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn val_with(&self, dom: O<&Dom>, no_ph: bool, chk_v: bool) -> R {
        match p::be_val(&BeView(dom, None, None), self, no_ph, chk_v) {
            Ok(_) => Ok(()),
            Err(c) => Err(RBE::ke(c)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate_no_placeholder(&self) -> R {
        self.val_with(None, true, false)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate_vars_declared(&self, dom: &Dom) -> R {
        self.val_with(Some(dom), false, true)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn to_canonical_json_bytes(&self) -> V<u8> {
        let mut s = JsBytes(V::new());
        p::be_json(&BeView(None, None, None), self, &mut s);
        s.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_canonical_json(&self) -> String {
        let bs = self.to_canonical_json_bytes();
        utf8_bytes_to_string(bs.as_slice())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn eval_u64(&self, env: &Env) -> R<u64> {
        let v = match p::be_eval(&BeView(None, Some(env), None), self) {
            Ok(v) => v,
            Err(c) => return Err(RBE::ke(c)),
        };
        match checked_bound_add_u64(v, 0) {
            Ok(x) => Ok(x),
            Err(e) => Err(RBE::from(e)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_canonical_json(raw: &str) -> R<Self> {
        let mut s = Rs(raw, V::new());
        match p::be_rpn(raw.as_bytes(), &mut s) {
            Ok(_) => {}
            Err(c) => return Err(RBE::ke(c)),
        }
        s.1.pop().ek(E_JS)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<AdmissionCoreError> for RBE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(nrc::map_admission_error_to_bound_code(err))
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<AdmissionCoreError> for RBE {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(v: AdmissionCoreError) -> Self {
        arbitrary()
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenBound(Ru, Dom, B, ExecutionModel, Ar, String);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ProvenBound {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn unit(&self) -> Ru {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn input_domain(&self) -> &Dom {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expr(&self) -> &B {
        &self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> &ExecutionModel {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn accounting_rule(&self) -> Ar {
        self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn theorem_ref(&self) -> &str {
        &self.5
    }
}
impl Pb {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(
        unit: Ru,
        dom: Dom,
        expr: B,
        em: ExecutionModel,
        ar: Ar,
        tr: impl Into<String>,
    ) -> R<Self> {
        let tr = tr.into();
        let md = if !tr.as_str().is_empty() && (ar.expected_unit() as u8) == (unit as u8) {
            dom.validate()?;
            match p::be_val(&BeView(Some(&dom), None, None), &expr, true, true) {
                Ok(d) => d,
                Err(c) => return Err(RBE::ke(c)),
            }
        } else {
            0
        };
        match p::pb_pol(
            unit as u8,
            ar as u8,
            tr.as_str().len(),
            dom.name.as_str().len(),
            dom.params.len(),
            md,
        ) {
            Ok(_) => Ok(Self(unit, dom, expr, em, ar, tr)),
            Err(c) => Err(RBE::ke(c)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn eval_u64(&self, env: &Env) -> R<u64> {
        self.1.check_point(env)?;
        self.2.eval_u64(env)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn digest_blake3(&self) -> [u8; 32] {
        let Self(u, Dom { name, params }, ex, em, ar, tr) = self;
        let mut h = nrc::init_proven_bound_hasher_core(
            u.as_str(),
            ar.as_str(),
            &em.digest_blake3(),
            name.as_str(),
            params.len() as u64,
        );
        let mut it = params.iter();
        let mut rem = params.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
        while rem > 0 {
            match next_item(&mut it) {
                Some((k, Ipr { min, max })) => {
                    nrc::feed_proven_bound_param_core(&mut h, k.as_str(), *min, *max);
                    rem = rem - 1;
                }
                None => break,
            }
        }
        let jb = ex.to_canonical_json_bytes();
        h.update_len_prefixed(jb.as_slice());
        h.update_len_prefixed(tr.as_str().as_bytes());
        h.finalize()
    }
}
impl ResourceEvidence {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven(bound: Pb) -> Self {
        Self::Proven(Box::new(bound))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn as_proven(&self) -> O<&Pb> {
        match self {
            Self::NotEstablished => None,
            Self::Proven(b) => Some(b),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Ch<'a>(&'a Pb, &'a Pb, &'a [Env], &'a [&'a String], V<Env>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl p::CmpH for Ch<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn eval_and_record(&mut self, ei: O<U>, row: &[u64]) -> Result<p::CmpS, &'static str> {
        let pt = match ei {
            Some(i) => {
                if i >= self.2.len() {
                    return Err(E_JS);
                }
                self.2[i].clone()
            }
            None => {
                let mut m = M::new();
                let n = if self.3.len() < row.len() {
                    self.3.len()
                } else {
                    row.len()
                };
                let mut j: U = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant j <= n, n <= self.3@.len(), n <= row@.len(),
                    decreases n - j,
                ))]
                while j < n {
                    m.insert(self.3[j].clone(), row[j]);
                    j = j + 1;
                }
                m
            }
        };
        let (lv, rv) = match (self.0.eval_u64(&pt), self.1.eval_u64(&pt)) {
            (Ok(a), Ok(b)) => (a, b),
            (Err(e), _) | (_, Err(e)) => return Err(e.code),
        };
        let idx = self.4.len();
        self.4.push(pt);
        Ok((idx, lv, rv))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compare_bounds(lhs: &Pb, rhs: &Pb, pts: &[Env]) -> R<BoundOrder> {
    let mut ks: V<&String> = V::new();
    let mut mins: V<u64> = V::new();
    let mut maxs: V<O<u64>> = V::new();
    let mut all_b = true;
    let mut it = lhs.1.params.iter();
    let mut rem = lhs.1.params.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ks@.len() == mins@.len(),
            mins@.len() == maxs@.len(),
            mins@.len() <= p::POLY_V,
        decreases rem,
    ))]
    while rem > 0 {
        match next_item(&mut it) {
            Some((k, r)) => {
                if r.max.is_none() {
                    all_b = false;
                }
                if ks.len() < p::POLY_V {
                    ks.push(k);
                    mins.push(r.min);
                    maxs.push(r.max);
                }
                rem = rem - 1;
            }
            None => break,
        }
    }
    let mut h = Ch(lhs, rhs, pts, ks.as_slice(), V::new());
    let (kind, tr, _w) = match p::be_cmp(
        lhs.0 as u8,
        rhs.0 as u8,
        lhs.4 as u8,
        rhs.4 as u8,
        dom_eq(&lhs.1, &rhs.1),
        pts.len(),
        all_b,
        mins.as_slice(),
        maxs.as_slice(),
        &BeView(Some(&lhs.1), None, Some(ks.as_slice())),
        &lhs.2,
        &rhs.2,
        &mut h,
    ) {
        Ok(v) => v,
        Err(c) => return Err(RBE::ke(c)),
    };
    let lp = if tr.first_lhs_idx < h.4.len() {
        Some(h.4[tr.first_lhs_idx].clone())
    } else {
        None
    };
    let rp = if tr.first_rhs_idx < h.4.len() {
        Some(h.4[tr.first_rhs_idx].clone())
    } else {
        None
    };
    match p::be_ord(kind, &tr, lp, rp) {
        Ok(v) => Ok(v),
        Err(c) => Err(RBE::ke(c)),
    }
}
