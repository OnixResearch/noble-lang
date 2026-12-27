#![forbid(unsafe_code)]
use crate::{
    option_b_dag::{utf8_lossy_empty, Ops},
    recipe::*,
};
use alloc::borrow::{Cow, ToOwned};
use mini_json::{JsonValue as J, *};
use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core as dce;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness;
pub use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
define_coded_error!(@v WitnessEnvelopeError, fn we);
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
pub_structs! {
    @v pub struct WitnessEnvelopeV1 {
        schema: String, allocation: O<AllocationWitness>, rewrite: O<RewriteWitness>,
        dependency: O<DependencyWitness>, layout: O<LayoutWitness>,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
const E_V: &'static str = E_WITNESS_INVALID_VALUE;
pub mod mini_json {
    use super::*;
    use crate::{
        option_b_dag::{
            t::{der_eq, im, String, Vec, M as Bm},
            unesc_raw, utf8_lossy_empty, Ops,
        },
        recipe::check_allowed_keys,
    };
    use alloc::borrow::{Cow, ToOwned};
    use core::marker::PhantomData as Pd;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;
    use StrictJsonErrClass as Ec;
    der_eq! {
        @v pub enum MiniJsonError { Syntax(String), DuplicateKey(String), IntegerOverflow(String), DepthExceeded }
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
    macro_rules! jv_as {
        ($($m:ident : $r:ty => $v:ident),+ $(,)?) => {
            $(
                #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
                pub fn $m(&self) -> R<$r> {
                    match self {
                        Self::$v(x) => Ok(x),
                        _ => Err(M::Syntax(stringify!($v).to_owned())),
                    }
                }
            )+
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl J {
        jv_as!(as_object: &Bm<String, J> => Object, as_array: &[J] => Array, as_str: &str => Str);
        im! {
            @v j;
            pub as_u64_strict() -> R<u64> => match j {
                Self::IntRaw(s) | Self::Str(s) => parse_u64_decimal_strict(s.as_str()),
                _ => Err(M::Syntax("u64".to_owned())),
            };
            pub as_u32_strict() -> R<u32> => Ok(dce::env_codec_u64_to_u32(j.as_u64_strict()?)?);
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
        im! {
            @v _s;
            jb_unesc_span(src: &str, a: U, b: U) -> R<String> => un(str_sub(src, a, b));
            jb_int_span(src: &str, a: U, b: U) -> J => J::IntRaw(str_sub(src, a, b).to_owned());
            jb_str(s: String) -> J => J::Str(s);
            jb_bool(v: B) -> J => J::Bool(v);
            jb_null() -> J => J::Null;
            jb_arr(v: Vec<J>) -> J => J::Array(v);
            jb_obj(m: Bm<String, J>) -> J => J::Object(m);
            jb_dup(k: String) -> M => M::DuplicateKey(k);
            jb_cls(c: Ec) -> M => c.into();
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
    pub(crate) trait JsonErrMap: Sized + From<M> {
        fn missing(key: &str) -> Self;
        fn unknown(key: &str) -> Self;
    }
    macro_rules! impl_json_err_map {
        (@m $m:meta; $t:ty, dup: $du:expr, depth: $dp:expr, ovf: $ov:expr, syn: $sy:expr, miss: $ms:expr, unk: $uk:expr) => {
            #[$m]
            impl From<$crate::witness_envelope::mini_json::MiniJsonError> for $t {
                #[$m]
                fn from(e: $crate::witness_envelope::mini_json::MiniJsonError) -> Self {
                    use $crate::witness_envelope::mini_json::MiniJsonError::*;
                    match e {
                        DuplicateKey(k) => Self::new($du, k),
                        DepthExceeded => Self::new($dp, "depth"),
                        IntegerOverflow(m) => Self::new($ov, m),
                        Syntax(m) => Self::new($sy, m),
                    }
                }
            }
            #[$m]
            impl $crate::witness_envelope::mini_json::JsonErrMap for $t {
                #[$m]
                fn missing(k: &str) -> Self {
                    Self::new($ms, k)
                }
                #[$m]
                fn unknown(k: &str) -> Self {
                    Self::new($uk, k)
                }
            }
        };
        (@v $t:ty, $($rest:tt)*) => {
            #[cfg(verus_keep_ghost)]
            vstd::prelude::verus! {
            impl vstd::std_specs::convert::FromSpecImpl<$crate::witness_envelope::mini_json::MiniJsonError> for $t {
                open spec fn obeys_from_spec() -> bool {
                    false
                }
                open spec fn from_spec(_v: $crate::witness_envelope::mini_json::MiniJsonError) -> Self {
                    vstd::prelude::arbitrary()
                }
            }
            }
            $crate::witness_envelope::mini_json::impl_json_err_map!(
                @m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $t, $($rest)*
            );
        };
        ($($rest:tt)*) => {
            $crate::witness_envelope::mini_json::impl_json_err_map!(
                @m cfg_attr(any(), vstd::prelude::verus_verify); $($rest)*
            );
        };
    }
    pub(crate) use impl_json_err_map;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) struct StrictObj<'a, E>(pub &'a Bm<String, J>, Pd<E>);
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
    macro_rules! og {
        ($($m:ident : $r:ty => $f:expr),+ $(,)?) => {
            $(
                #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
                pub(crate) fn $m(self, k: &str) -> Result<$r, E> {
                    Ok($f(self.req(k)?)?)
                }
            )+
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl<'a, E: JsonErrMap> StrictObj<'a, E> {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub(crate) fn new(m: &'a Bm<String, J>) -> Self {
            Self(m, Pd)
        }
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub(crate) fn from_val(v: &'a J, ks: &[&str]) -> Result<Self, E> {
            let o = Self::new(v.as_object()?);
            o.check_keys(ks)?;
            Ok(o)
        }
        im! {
            @v val s;
            pub(crate) check_keys(ks: &[&str]) -> Result<(), E> => if check_allowed_keys(s.0, ks) {
                Ok(())
            } else {
                Err(E::unknown("unknown"))
            };
            pub(crate) req(k: &str) -> Result<&'a J, E> => match s.0.get(k) {
                Some(v) => Ok(v),
                None => Err(E::missing(k)),
            };
        }
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(requires forall|x: &J| f.requires((x,)))
        )]
        pub(crate) fn opt_with<T>(
            self,
            k: &str,
            f: impl FnOnce(&J) -> Result<T, E>,
        ) -> Result<Option<T>, E> {
            match self.0.get(k) {
                None | Some(J::Null) => Ok(None),
                Some(v) => Ok(Some(f(v)?)),
            }
        }
        og!(
            string: String => j_to_string,
            u64: u64 => J::as_u64_strict,
            u32: u32 => J::as_u32_strict,
            arr: &'a [J] => J::as_array,
        );
    }
}
impl_json_err_map!(
    @v WE, dup: E_WITNESS_DUPLICATE_FIELD, depth: E_V, ovf: E_V, syn: E_V,
    miss: E_WITNESS_MISSING_FIELD, unk: E_WITNESS_UNKNOWN_FIELD
);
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
    im! {
        @v mut s;
        jw_str(x: &str) => s.0.extend_from_slice(x.as_bytes());
        jw_esc_str(x: &str) => {
            let mut b = alloc::vec::from_elem(0u8, env_esc_len(x.as_bytes()));
            let n = env_esc_into(x.as_bytes(), b.as_mut_slice());
            b.truncate(n);
            s.0.extend_from_slice(b.as_slice());
        };
        jw_u32(v: u32) => push_u64_dec(s.0, v as u64);
        jw_u64(v: u64) => push_u64_dec(s.0, v);
        jw_close_brace() => s.0.push(125u8);
    }
}
type Er = WitnessEnvCoreError;
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_we(e: WE) -> Er {
    dce::env_codec_err_from_code(e.code.as_bytes())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sobj(v: &J) -> Result<StrictObj<'_, WE>, Er> {
    match v.as_object() {
        Ok(m) => Ok(StrictObj::new(m)),
        Err(e) => Err(map_we(e.into())),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Jr;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreEnvJsonRead<String, J> for Jr {
    im! {
        @v _s;
        jr_check_keys(v: &J, ks: &[&str]) -> Result<(), Er> => match StrictObj::<WE>::from_val(v, ks) {
            Ok(_) => Ok(()),
            Err(e) => Err(map_we(e)),
        };
        jr_req_u64(v: &J, k: &str) -> Result<u64, Er> => match sobj(v)?.u64(k) {
            Ok(x) => Ok(x),
            Err(e) => Err(map_we(e)),
        };
        jr_req_u32(v: &J, k: &str) -> Result<u32, Er> => match sobj(v)?.u32(k) {
            Ok(x) => Ok(x),
            Err(e) => Err(map_we(e)),
        };
        jr_req_str(v: &J, k: &str) -> Result<String, Er> => match sobj(v)?.string(k) {
            Ok(x) => Ok(x),
            Err(e) => Err(map_we(e)),
        };
        jr_as_str(v: &J) -> Result<String, Er> => match v.as_str() {
            Ok(s) => Ok(s.to_owned()),
            Err(e) => Err(map_we(e.into())),
        };
        jr_as_u64(v: &J) -> Result<u64, Er> => match v.as_u64_strict() {
            Ok(x) => Ok(x),
            Err(e) => Err(map_we(e.into())),
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn jr_req_arr<'a>(&self, v: &'a J, k: &str) -> Result<&'a [J], Er> {
        match sobj(v)?.arr(k) {
            Ok(x) => Ok(x),
            Err(e) => Err(map_we(e)),
        }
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
    im! {
        @v e;
        pub validate_witness() -> R<VerifiedWitnessEnvelopeWitness> => {
            match dce::env_codec_validate_envelope_parts(
                &Ops, &e.schema, &e.allocation, &e.rewrite, &e.dependency, &e.layout,
            ) {
                Ok(w) => Ok(w),
                Err(x) => Err(we(x.error_code(), e.schema.as_str())),
            }
        };
        pub validate() -> R => match e.validate_witness() {
            Ok(_) => Ok(()),
            Err(err) => Err(err),
        };
        pub digest_blake3() -> R<[u8; 32]> => {
            let vw = e.validate_witness()?;
            let expected: U = (if vw.has_allocation() { 1 } else { 0 })
                + (if vw.has_rewrite() { 1 } else { 0 })
                + (if vw.has_dependency() { 1 } else { 0 })
                + (if vw.has_layout() { 1 } else { 0 });
            if vw.validated_sections() > 4 || vw.validated_sections() != expected {
                return Err(we(E_V, e.schema.as_str()));
            }
            let canon = e.to_canonical_json();
            match dce::env_codec_verify_and_digest(&vw, canon.as_str().as_bytes()) {
                Ok((d, _cw)) => Ok(d),
                Err(x) => Err(we(x.error_code(), e.schema.as_str())),
            }
        };
        pub to_canonical_json() -> String => {
            let mut o = V::<u8>::new();
            dce::env_codec_write_envelope_parts(
                &Ops, &e.schema, &e.allocation, &e.rewrite, &e.dependency, &e.layout, &mut Jw(&mut o),
            );
            utf8_lossy_empty(o.as_slice())
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_strict_json(raw: &str) -> R<Self> {
        let (v, pw) = mini_json::parse_w(raw)?;
        let (schema, allocation, rewrite, dependency, layout) =
            match dce::env_codec_read_envelope_parts(&Ops, &v, &Jr) {
                Ok(parts) => parts,
                Err(e) => return Err(we(e.error_code(), "")),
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
            Err(x) => Err(we(x.error_code(), env.schema.as_str())),
        }
    }
}
