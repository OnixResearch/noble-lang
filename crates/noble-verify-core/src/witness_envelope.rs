#![forbid(unsafe_code)]
use crate::{
    option_b_dag::{utf8_lossy_empty, Ops},
    recipe::*,
};
use alloc::borrow::ToOwned;
use mini_json::{JsonValue as J, *};
use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core as dce;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness;
pub use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub type WitnessEnvelopeError = crate::recipe::CodedError<14>;
use WitnessEnvelopeError as WE;
type R<T = ()> = Result<T, WE>;
pub type SlotLocationKind = dce::CoreSlotLocationKind<String>;
pub type SlotWitnessEntry = dce::CoreSlotWitnessEntry<String>;
pub type AllocationWitness = dce::CoreAllocationWitness<V<String>, V<SlotWitnessEntry>>;
pub type RewriteSite = dce::CoreRewriteSite<String>;
pub type RewriteWitness = dce::CoreRewriteWitness<String, V<RewriteSite>>;
pub type CalleeDependencyEntry = dce::CoreCalleeDependencyEntry<String>;
pub type DependencyWitness = dce::CoreDependencyWitness<V<CalleeDependencyEntry>>;
pub type FragmentLayoutEntry = dce::CoreFragmentLayoutEntry<V<u64>>;
pub type LayoutWitness = dce::CoreLayoutWitness<V<FragmentLayoutEntry>>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessEnvelopeV1 {
    pub schema: String,
    pub allocation: O<AllocationWitness>,
    pub rewrite: O<RewriteWitness>,
    pub dependency: O<DependencyWitness>,
    pub layout: O<LayoutWitness>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
const E_V: &'static str = E_WITNESS_INVALID_VALUE;
pub mod mini_json {
    use super::*;
    use crate::{
        option_b_dag::{
            t::{String, Vec, M as Bm},
            unesc_raw, utf8_lossy_empty, Ops,
        },
        recipe::check_allowed_keys,
    };
    use alloc::borrow::{Cow, ToOwned};
    use core::marker::PhantomData as Pd;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;
    use StrictJsonErrClass as Ec;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum MiniJsonError {
        Syntax(String),
        DuplicateKey(String),
        IntegerOverflow(String),
        DepthExceeded,
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[derive(Debug, PartialEq, Eq)]
    pub enum JsonValue {
        Null,
        Bool(bool),
        IntRaw(String),
        Str(String),
        Array(Vec<JsonValue>),
        Object(Bm<String, JsonValue>),
    }
    impl Clone for JsonValue {
        fn clone(&self) -> Self {
            match self {
                Self::Null => Self::Null,
                Self::Bool(v) => Self::Bool(*v),
                Self::IntRaw(s) => Self::IntRaw(s.clone()),
                Self::Str(s) => Self::Str(s.clone()),
                Self::Array(xs) => Self::Array(xs.clone()),
                Self::Object(m) => Self::Object(m.clone()),
            }
        }
    }
    use {JsonValue as J, MiniJsonError as M};
    type R<T> = Result<T, M>;
    #[cfg(verus_keep_ghost)]
    verus! {
    impl vstd::std_specs::convert::FromSpecImpl<Ec> for M {
        open spec fn obeys_from_spec() -> bool {
            false
        }
        open spec fn from_spec(_v: Ec) -> Self {
            vstd::prelude::arbitrary()
        }
    }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl From<Ec> for M {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn from(c: Ec) -> Self {
            match c {
                Ec::Depth => Self::DepthExceeded,
                Ec::Duplicate => Self::DuplicateKey(String::new()),
                Ec::Overflow => Self::IntegerOverflow(String::new()),
                Ec::Syntax => Self::Syntax(String::new()),
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn un(s: &str) -> R<String> {
        match unesc_raw(s, 1) {
            Ok(Cow::Owned(o)) => Ok(o),
            Ok(Cow::Borrowed(b)) => Ok(b.to_owned()),
            Err(e) => Err(M::Syntax(e.message)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn str_sub<'a>(src: &'a str, a: U, b: U) -> &'a str {
        if a <= b && b <= src.len() && src.is_char_boundary(a) && src.is_char_boundary(b) {
            let (_, rest) = src.split_at(a);
            let len = b - a;
            if len <= rest.len() && rest.is_char_boundary(len) {
                let (sub, _) = rest.split_at(len);
                return sub;
            }
        }
        ""
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl J {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn as_object(&self) -> R<&Bm<String, J>> {
            match self {
                Self::Object(x) => Ok(x),
                _ => Err(M::Syntax("Object".to_owned())),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn as_array(&self) -> R<&[J]> {
            match self {
                Self::Array(x) => Ok(x),
                _ => Err(M::Syntax("Array".to_owned())),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn as_str(&self) -> R<&str> {
            match self {
                Self::Str(x) => Ok(x),
                _ => Err(M::Syntax("Str".to_owned())),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn as_bool(&self) -> R<bool> {
            match self {
                Self::Bool(x) => Ok(*x),
                _ => Err(M::Syntax("Bool".to_owned())),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn as_u64_strict(&self) -> R<u64> {
            match self {
                Self::IntRaw(s) | Self::Str(s) => parse_u64_decimal_strict(s.as_str()),
                _ => Err(M::Syntax("u64".to_owned())),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn as_u32_strict(&self) -> R<u32> {
            Ok(dce::env_codec_u64_to_u32(self.as_u64_strict()?)?)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn as_usize_strict(&self) -> R<usize> {
            let v = self.as_u64_strict()?;
            if v <= (usize::MAX as u64) {
                Ok(v as usize)
            } else {
                Err(M::IntegerOverflow("usize".to_owned()))
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_u64_decimal_strict(r: &str) -> R<u64> {
        Ok(env_u64_cls(r.as_bytes())?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn escape_json_string(s: &str) -> String {
        let mut b = alloc::vec::from_elem(0u8, env_esc_len(s.as_bytes()));
        let n = env_esc_into(s.as_bytes(), b.as_mut_slice());
        b.truncate(n);
        utf8_lossy_empty(b.as_slice())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    struct Jb;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl dce::CoreJsonBuild<J, String, Vec<J>, Bm<String, J>, M> for Jb {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_unesc_span(&self, src: &str, a: U, b: U) -> R<String> {
            un(str_sub(src, a, b))
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_int_span(&self, src: &str, a: U, b: U) -> J {
            J::IntRaw(str_sub(src, a, b).to_owned())
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_str(&self, s: String) -> J {
            J::Str(s)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_bool(&self, v: B) -> J {
            J::Bool(v)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_null(&self) -> J {
            J::Null
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_arr(&self, v: Vec<J>) -> J {
            J::Array(v)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_obj(&self, m: Bm<String, J>) -> J {
            J::Object(m)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_dup(&self, k: String) -> M {
            M::DuplicateKey(k)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        fn jb_cls(&self, c: Ec) -> M {
            c.into()
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) fn parse_w(s: &str) -> R<(J, VerifiedEnvelopeCodecWitness)> {
        use noble_pcc_elf_core::tcb_parsers::strict_json_core as sjc;
        if let Err(e) = sjc::validate_strict_json_document(s.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            if e != sjc::StrictJsonCoreError::DuplicateKey {
                return Err(env_map_strict_json_err_class(e).into());
            }
        }
        let mut sc = StrictJsonScanner::new(s.as_bytes(), MAX_STRICT_JSON_DEPTH)?;
        if sc.cur.pos > sc.cur.bytes.len() || sc.max_depth > MAX_STRICT_JSON_DEPTH {
            return Err(M::Syntax("bounds".into()));
        }
        let v = dce::env_codec_parse_json_value_core(&Ops, &Jb, &mut sc, s, 0, 1_000_000)?;
        sc.finish()?;
        Ok((
            v,
            dce::env_codec_verify_parse_witness(s.len(), MAX_STRICT_JSON_DEPTH, 0, true)?,
        ))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_strict_json(s: &str) -> R<J> {
        Ok(parse_w(s)?.0)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn from_mini_json_err<const TAG: u8>(
        e: MiniJsonError,
        codes: [&'static str; 4],
    ) -> crate::recipe::CodedError<TAG> {
        let (code, msg) = match e {
            MiniJsonError::DuplicateKey(k) => (codes[0], k),
            MiniJsonError::DepthExceeded => (codes[1], "depth".into()),
            MiniJsonError::IntegerOverflow(m) => (codes[2], m),
            MiniJsonError::Syntax(m) => (codes[3], m),
        };
        crate::recipe::CodedError::new(code, msg)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub trait JsonErrMap: Sized + From<M> {
        fn missing(key: &str) -> Self;
        fn unknown(key: &str) -> Self;
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub struct StrictObj<'a, E>(pub &'a Bm<String, J>, Pd<E>);
    impl<E> Clone for StrictObj<'_, E> {
        fn clone(&self) -> Self {
            *self
        }
    }
    impl<E> Copy for StrictObj<'_, E> {}
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn j_to_string(j: &J) -> R<String> {
        match j.as_str() {
            Ok(s) => Ok(s.to_owned()),
            Err(e) => Err(e),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl<'a, E: JsonErrMap> StrictObj<'a, E> {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn new(m: &'a Bm<String, J>) -> Self {
            Self(m, Pd)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn from_val(v: &'a J, ks: &[&str]) -> Result<Self, E> {
            let o = Self::new(v.as_object()?);
            o.check_keys(ks)?;
            Ok(o)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn check_keys(self, ks: &[&str]) -> Result<(), E> {
            if check_allowed_keys(self.0, ks) {
                Ok(())
            } else {
                Err(E::unknown("unknown"))
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn req(self, k: &str) -> Result<&'a J, E> {
            match self.0.get(k) {
                Some(v) => Ok(v),
                None => Err(E::missing(k)),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn opt_get(self, k: &str) -> Option<&'a J> {
            match self.0.get(k) {
                None | Some(J::Null) => None,
                Some(v) => Some(v),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn string(self, k: &str) -> Result<String, E> {
            Ok(j_to_string(self.req(k)?)?)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn opt_string(self, k: &str) -> Result<Option<String>, E> {
            match self.opt_get(k) {
                Some(v) => Ok(Some(j_to_string(v)?)),
                None => Ok(None),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn bool_val(self, k: &str) -> Result<bool, E> {
            Ok(J::as_bool(self.req(k)?)?)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn opt_bool(self, k: &str) -> Result<Option<bool>, E> {
            match self.opt_get(k) {
                Some(v) => Ok(Some(J::as_bool(v)?)),
                None => Ok(None),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn u64(self, k: &str) -> Result<u64, E> {
            Ok(J::as_u64_strict(self.req(k)?)?)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn opt_u64(self, k: &str) -> Result<Option<u64>, E> {
            match self.opt_get(k) {
                Some(v) => Ok(Some(J::as_u64_strict(v)?)),
                None => Ok(None),
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn u32(self, k: &str) -> Result<u32, E> {
            Ok(J::as_u32_strict(self.req(k)?)?)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn usize_val(self, k: &str) -> Result<usize, E> {
            Ok(J::as_usize_strict(self.req(k)?)?)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn arr(self, k: &str) -> Result<&'a [J], E> {
            Ok(J::as_array(self.req(k)?)?)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn str_vec(self, k: &str) -> Result<Vec<String>, E> {
            let xs = self.arr(k)?;
            let mut out: Vec<String> = Vec::new();
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
            while i < xs.len() {
                out.push(j_to_string(&xs[i])?);
                i = i + 1;
            }
            Ok(out)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn obj(self, k: &str, ks: &[&str]) -> Result<Self, E> {
            Self::from_val(self.req(k)?, ks)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn opt_obj(self, k: &str, ks: &[&str]) -> Result<Option<Self>, E> {
            match self.opt_get(k) {
                Some(v) => Ok(Some(Self::from_val(v, ks)?)),
                None => Ok(None),
            }
        }
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<crate::witness_envelope::mini_json::MiniJsonError> for WE {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(_v: crate::witness_envelope::mini_json::MiniJsonError) -> Self {
        vstd::prelude::arbitrary()
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<crate::witness_envelope::mini_json::MiniJsonError> for WE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: crate::witness_envelope::mini_json::MiniJsonError) -> Self {
        mini_json::from_mini_json_err(e, [E_WITNESS_DUPLICATE_FIELD, E_V, E_V, E_V])
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::witness_envelope::mini_json::JsonErrMap for WE {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn missing(k: &str) -> Self {
        Self::new(E_WITNESS_MISSING_FIELD, k)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn unknown(k: &str) -> Self {
        Self::new(E_WITNESS_UNKNOWN_FIELD, k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn push_u64_dec(out: &mut V<u8>, mut v: u64) {
    if v == 0 {
        out.push(48u8);
        return;
    }
    let mut rev = V::<u8>::with_capacity(20);
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases v))]
    while v > 0 {
        let d = (v % 10) as u8;
        rev.push(48u8 + d);
        v = v / 10;
    }
    let mut i: U = rev.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rev.len(),
        decreases i,
    ))]
    while i > 0 {
        i = i - 1;
        out.push(rev[i]);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Jw<'a>(&'a mut V<u8>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::EnvJsonWriteHost for Jw<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jw_str(&mut self, x: &str) {
        self.0.extend_from_slice(x.as_bytes())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jw_esc_str(&mut self, x: &str) {
        {
            let mut b = alloc::vec::from_elem(0u8, env_esc_len(x.as_bytes()));
            let n = env_esc_into(x.as_bytes(), b.as_mut_slice());
            b.truncate(n);
            self.0.extend_from_slice(b.as_slice());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jw_u32(&mut self, v: u32) {
        push_u64_dec(self.0, v as u64)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jw_u64(&mut self, v: u64) {
        push_u64_dec(self.0, v)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jw_close_brace(&mut self) {
        self.0.push(125u8)
    }
}
type Er = WitnessEnvCoreError;
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_we(e: WE) -> Er {
    dce::env_codec_err_from_code(e.code.as_bytes())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_we_res<T>(r: Result<T, WE>) -> Result<T, Er> {
    match r {
        Ok(x) => Ok(x),
        Err(e) => Err(map_we(e)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_mj_res<T>(r: Result<T, MiniJsonError>) -> Result<T, Er> {
    map_we_res(match r {
        Ok(x) => Ok(x),
        Err(e) => Err(WE::from(e)),
    })
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sobj(v: &J) -> Result<StrictObj<'_, WE>, Er> {
    Ok(StrictObj::new(map_mj_res(v.as_object())?))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Jr;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreEnvJsonRead<String, J> for Jr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_check_keys(&self, v: &J, ks: &[&str]) -> Result<(), Er> {
        match StrictObj::<WE>::from_val(v, ks) {
            Ok(_) => Ok(()),
            Err(e) => Err(map_we(e)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_req_u64(&self, v: &J, k: &str) -> Result<u64, Er> {
        map_we_res(sobj(v)?.u64(k))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_req_u32(&self, v: &J, k: &str) -> Result<u32, Er> {
        map_we_res(sobj(v)?.u32(k))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_req_str(&self, v: &J, k: &str) -> Result<String, Er> {
        map_we_res(sobj(v)?.string(k))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_as_str(&self, v: &J) -> Result<String, Er> {
        Ok(map_mj_res(v.as_str())?.to_owned())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_as_u64(&self, v: &J) -> Result<u64, Er> {
        map_mj_res(v.as_u64_strict())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_req_arr<'a>(&self, v: &'a J, k: &str) -> Result<&'a [J], Er> {
        map_we_res(sobj(v)?.arr(k))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_opt_val<'a>(&self, v: &'a J, k: &str) -> O<&'a J> {
        match v.as_object() {
            Ok(m) => match m.get(k) {
                Some(J::Null) | None => None,
                Some(x) => Some(x),
            },
            Err(_) => None,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WitnessEnvelopeV1 {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(
        allocation: O<AllocationWitness>,
        rewrite: O<RewriteWitness>,
        dependency: O<DependencyWitness>,
        layout: O<LayoutWitness>,
    ) -> Self {
        Self {
            schema: WITNESS_ENVELOPE_SCHEMA_V1.to_owned(),
            allocation,
            rewrite,
            dependency,
            layout,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate_witness(&self) -> R<VerifiedWitnessEnvelopeWitness> {
        {
            match dce::env_codec_validate_envelope_parts(
                &Ops,
                &self.schema,
                &self.allocation,
                &self.rewrite,
                &self.dependency,
                &self.layout,
            ) {
                Ok(w) => Ok(w),
                Err(x) => Err(WE::new(x.error_code(), self.schema.as_str())),
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate(&self) -> R {
        match self.validate_witness() {
            Ok(_) => Ok(()),
            Err(err) => Err(err),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn digest_blake3(&self) -> R<[u8; 32]> {
        {
            let vw = self.validate_witness()?;
            let expected: U = (if vw.has_allocation() { 1 } else { 0 })
                + (if vw.has_rewrite() { 1 } else { 0 })
                + (if vw.has_dependency() { 1 } else { 0 })
                + (if vw.has_layout() { 1 } else { 0 });
            if vw.validated_sections() > 4 || vw.validated_sections() != expected {
                return Err(WE::new(E_V, self.schema.as_str()));
            }
            let canon = self.to_canonical_json();
            match dce::env_codec_verify_and_digest(&vw, canon.as_str().as_bytes()) {
                Ok((d, _cw)) => Ok(d),
                Err(x) => Err(WE::new(x.error_code(), self.schema.as_str())),
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_canonical_json(&self) -> String {
        {
            let mut o = V::<u8>::new();
            dce::env_codec_write_envelope_parts(
                &Ops,
                &self.schema,
                &self.allocation,
                &self.rewrite,
                &self.dependency,
                &self.layout,
                &mut Jw(&mut o),
            );
            utf8_lossy_empty(o.as_slice())
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_strict_json(raw: &str) -> R<Self> {
        let (v, pw) = mini_json::parse_w(raw)?;
        let (schema, allocation, rewrite, dependency, layout) =
            match dce::env_codec_read_envelope_parts(&Ops, &v, &Jr) {
                Ok(parts) => parts,
                Err(e) => return Err(WE::new(e.error_code(), "")),
            };
        let env = Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        };
        let ew = env.validate_witness()?;
        match dce::env_codec_finalize_from_strict_json(&pw, &ew) {
            Ok(_cw) => Ok(env),
            Err(x) => Err(WE::new(x.error_code(), env.schema.as_str())),
        }
    }
}
