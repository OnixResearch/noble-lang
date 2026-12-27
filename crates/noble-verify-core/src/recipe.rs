#![forbid(unsafe_code)]
pub(crate) use crate::option_b_dag::t::*;
pub(crate) use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256 as blake3_bytes,
    tcb_parsers::{dag_cic_link_core as dcl, ssa_ast_recipe_core as sar},
};
pub use sar::{E_RECIPE_INVALID_DIGEST, E_RECIPE_STALE_CALLER_CONTRACT};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait ErrKey: Sized {
    type K;
    fn ke(k: Self::K) -> Self;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait ToEk<T> {
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T> ToEk<T> for O<T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E> {
        self.ok_or_else(|| E::ke(k))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, X> ToEk<T> for Result<T, X> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E> {
        self.ok().ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn to_u<E: ErrKey>(v: u64, k: E::K) -> Result<U, E> {
    dcl::recipe_checked_u64_to_usize(v).ek(k)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodedError<const TAG: u8> {
    pub code: &'static str,
    pub message: String,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<const TAG: u8> CodedError<TAG> {
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(code: &'static str, m: impl Into<String>) -> Self {
        Self {
            code,
            message: m.into(),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<const TAG: u8> ErrKey for CodedError<TAG> {
    type K = &'static str;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ke(k: &'static str) -> Self {
        Self::new(k, "")
    }
}
use core::fmt::{Display, Formatter, Result as FmtResult};
fn fmt_coded(code: &str, msg: &str, f: &mut Formatter<'_>) -> FmtResult {
    f.write_str(code)?;
    f.write_str(": ")?;
    f.write_str(msg)
}
impl<const TAG: u8> Display for CodedError<TAG> {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        fmt_coded(self.code, &self.message, f)
    }
}
impl<const TAG: u8> core::error::Error for CodedError<TAG> {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait ErrorKindCode: Copy {
    fn kind_code(self) -> &'static str;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KindError<K> {
    pub kind: K,
    pub code: &'static str,
    pub message: String,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<K: ErrorKindCode> KindError<K> {
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(kind: K, m: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.kind_code(),
            message: m.into(),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<K: ErrorKindCode> ErrKey for KindError<K> {
    type K = K;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ke(k: K) -> Self {
        Self::new(k, "")
    }
}
impl<K> Display for KindError<K> {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "{}: {}", self.code, self.message)
    }
}
impl<K: core::fmt::Debug> core::error::Error for KindError<K> {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn map_ke<T, E: ErrKey>(r: Result<T, E::K>) -> Result<T, E> {
    match r {
        Ok(v) => Ok(v),
        Err(k) => Err(E::ke(k)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn opt_as_str(o: &O<String>) -> O<&str> {
    match o {
        Some(v) => Some(v.as_str()),
        None => None,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn cow_bytes<'a>(c: &'a alloc::borrow::Cow<'a, [u8]>) -> &'a [u8] {
    match c {
        alloc::borrow::Cow::Borrowed(b) => b,
        alloc::borrow::Cow::Owned(v) => v.as_slice(),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn i8_to_ord(c: i8) -> core::cmp::Ordering {
    if c < 0 {
        core::cmp::Ordering::Less
    } else if c > 0 {
        core::cmp::Ordering::Greater
    } else {
        core::cmp::Ordering::Equal
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait MapElem<Out> {
    fn map_elem(&self) -> Out;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl MapElem<String> for String {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn map_elem(&self) -> String {
        self.clone()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn map_slice<In: MapElem<Out>, Out>(xs: &[In]) -> V<Out> {
    let mut out: V<Out> = V::new();
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        out.push(xs[i].map_elem());
        i = i + 1;
    }
    out
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct H(sar::CoreDomainHasher);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl H {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn dom(d: &str) -> Self {
        Self(sar::CoreDomainHasher::new_domain(d.as_bytes()))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn raw(p: &[u8]) -> Self {
        Self(sar::CoreDomainHasher::new_raw(p))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn u(&mut self, b: &[u8]) -> &mut Self {
        self.0.update_bytes(b);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn fl(&mut self, v: B) -> &mut Self {
        self.0.update_bool(v);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn cs(&mut self, x: &str) -> &mut Self {
        self.0.update_cstr(x.as_bytes());
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn lcs(&mut self, x: &str) -> &mut Self {
        self.put_len_cstr(x)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn put_len_cstr(&mut self, x: &str) -> &mut Self {
        let b = x.as_bytes();
        self.0.update_len_prefixed_cstr(b);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn bs(&mut self, ps: &[&[u8]]) -> &mut Self {
        self.0.update_slices(ps);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn lss(&mut self, xs: &[&str]) -> &mut Self {
        self.0.update_str_lp_slice(xs);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn lcss(&mut self, xs: &[&str]) -> &mut Self {
        self.0.update_str_lpc_slice(xs);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn u64s(&mut self, vs: &[u64]) -> &mut Self {
        self.0.update_u64_slice(vs);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn u64(&mut self, v: u64) -> &mut Self {
        self.0.update_u64_le(v);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn oh(&mut self, o: O<&B3>) -> &mut Self {
        dcl::recipe_hash_opt_b3(&mut self.0, o);
        self
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn fin(&self) -> B3 {
        self.0.finalize()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn bytes_eq(a: &[u8], b: &[u8]) -> B {
    if a.len() != b.len() {
        return false;
    }
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a.len(),
            a.len() == b.len(),
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn check_allowed_keys<V_>(m: &M<String, V_>, ok: &[&str]) -> B {
    let mut found: U = 0;
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ok.len(),
            found <= i,
        decreases ok.len() - i,
    ))]
    while i < ok.len() {
        let mut dup = false;
        let mut j: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i,
                i < ok.len(),
            decreases i - j,
        ))]
        while j < i {
            if bytes_eq(ok[j].as_bytes(), ok[i].as_bytes()) {
                dup = true;
            }
            j = j + 1;
        }
        if !dup && m.contains_key(ok[i]) {
            found = found + 1;
        }
        i = i + 1;
    }
    found == m.len()
}
pub type RecipeError = crate::recipe::CodedError<1>;
type R<T = ()> = Result<T, RecipeError>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_blake3_hex64(v: &str, _f: &str) -> R {
    sar::validate_recipe_blake3_hex64(v.as_bytes()).map_err(|e| RecipeError::ke(e.error_code()))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeLayerIdentity {
    pub canonical_ssa_blake3: String,
    pub contract_id: String,
    pub abi_id: String,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RecipeLayerIdentity {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn tup(&self) -> (&String, &String, &String) {
        let Self {
            canonical_ssa_blake3,
            contract_id,
            abi_id,
        } = self;
        (canonical_ssa_blake3, contract_id, abi_id)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RecipeLayerIdentity {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(a: impl Into<String>, b: impl Into<String>, c: impl Into<String>) -> R<Self> {
        let id = Self {
            canonical_ssa_blake3: a.into(),
            contract_id: b.into(),
            abi_id: c.into(),
        };
        id.validate()?;
        Ok(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate(&self) -> R {
        let (a, b, c) = self.tup();
        map_ke(dcl::recipe_validate_layer_identity_bytes(
            a.as_str().as_bytes(),
            b.as_str().as_bytes(),
            c.as_str().as_bytes(),
        ))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_caller_import_compatibility(exp: &str, nc: &RecipeLayerIdentity) -> R {
    let (a, b, c) = nc.tup();
    map_ke(dcl::recipe_verify_caller_compat_bytes(
        exp.as_bytes(),
        a.as_str().as_bytes(),
        b.as_str().as_bytes(),
        c.as_str().as_bytes(),
    ))
}
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn spec_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
        a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
    }
    pub open spec fn spec_i8_ord(c: i8) -> core::cmp::Ordering {
        if c < 0 {
            core::cmp::Ordering::Less
        } else if c > 0 {
            core::cmp::Ordering::Greater
        } else {
            core::cmp::Ordering::Equal
        }
    }
    pub proof fn lemma_bytes_eq_reflexive(a: Seq<u8>)
        ensures
            spec_bytes_eq(a, a),
    {
    }
    pub proof fn lemma_bytes_eq_symmetric(a: Seq<u8>, b: Seq<u8>)
        ensures
            spec_bytes_eq(a, b) <==> spec_bytes_eq(b, a),
    {
    }
    pub proof fn lemma_bytes_eq_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
        requires
            spec_bytes_eq(a, b),
            spec_bytes_eq(b, c),
        ensures
            spec_bytes_eq(a, c),
    {
    }
    pub proof fn lemma_bytes_eq_extensional(a: Seq<u8>, b: Seq<u8>)
        ensures
            spec_bytes_eq(a, b) <==> (a =~= b),
    {
    }
    pub proof fn lemma_bytes_eq_diff_len_false(a: Seq<u8>, b: Seq<u8>)
        requires
            a.len() != b.len(),
        ensures
            !spec_bytes_eq(a, b),
    {
    }
    pub proof fn lemma_bytes_eq_empty()
        ensures
            spec_bytes_eq(Seq::empty(), Seq::empty()),
    {
    }
    pub proof fn lemma_bytes_eq_singleton(x: u8, y: u8)
        ensures
            spec_bytes_eq(seq![x], seq![y]) <==> x == y,
    {
        assert(seq![x][0] == x);
        assert(seq![y][0] == y);
    }
    pub proof fn lemma_i8_ord_neg(c: i8)
        requires
            c < 0,
        ensures
            spec_i8_ord(c) == core::cmp::Ordering::Less,
    {
    }
    pub proof fn lemma_i8_ord_pos(c: i8)
        requires
            c > 0,
        ensures
            spec_i8_ord(c) == core::cmp::Ordering::Greater,
    {
    }
    pub proof fn lemma_i8_ord_zero()
        ensures
            spec_i8_ord(0) == core::cmp::Ordering::Equal,
    {
    }
    pub proof fn lemma_i8_ord_trichotomy(c: i8)
        ensures
            spec_i8_ord(c) == core::cmp::Ordering::Less
                || spec_i8_ord(c) == core::cmp::Ordering::Equal
                || spec_i8_ord(c) == core::cmp::Ordering::Greater,
    {
    }
    pub proof fn lemma_i8_ord_antisymmetric(c: i8)
        requires
            c > i8::MIN,
        ensures
            spec_i8_ord(c) == core::cmp::Ordering::Less
                <==> spec_i8_ord((-c) as i8) == core::cmp::Ordering::Greater,
    {
    }
}
