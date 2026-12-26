#![forbid(unsafe_code)]
use crate::{option_b_dag::Ops, recipe::*};
use mini_json::{escape_json_string as esc, JsonValue as J, *};
use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core as dce;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness;
pub use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::*;
define_coded_error!(WitnessEnvelopeError, fn we);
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
    pub struct WitnessEnvelopeV1 {
        schema: String, allocation: O<AllocationWitness>, rewrite: O<RewriteWitness>,
        dependency: O<DependencyWitness>, layout: O<LayoutWitness>,
    }
}
const E_V: &str = E_WITNESS_INVALID_VALUE;
pub mod mini_json {
    use super::*;
    use crate::{
        option_b_dag::{
            t::{der_eq, im, String, Vec, M as Bm},
            unesc_raw, Ops,
        },
        recipe::check_allowed_keys,
    };
    use core::marker::PhantomData as Pd;
    use StrictJsonErrClass as Ec;
    der_eq! {
        pub enum MiniJsonError { Syntax(String), DuplicateKey(String), IntegerOverflow(String), DepthExceeded }
        pub enum JsonValue {
            Null, Bool(bool), IntRaw(String), Str(String), Array(Vec<JsonValue>), Object(Bm<String, JsonValue>),
        }
    }
    use {JsonValue as J, MiniJsonError as M};
    type R<T> = Result<T, M>;
    impl From<Ec> for M {
        fn from(c: Ec) -> Self {
            match c {
                Ec::Depth => Self::DepthExceeded,
                Ec::Duplicate => Self::DuplicateKey(String::new()),
                Ec::Overflow => Self::IntegerOverflow(String::new()),
                Ec::Syntax => Self::Syntax(String::new()),
            }
        }
    }
    fn un(s: &str) -> R<String> {
        unesc_raw(s, 1)
            .map(alloc::borrow::Cow::into_owned)
            .map_err(|e| M::Syntax(e.message))
    }
    macro_rules! jv_as {
        ($($m:ident : $r:ty => $v:ident),+ $(,)?) => {
            $(pub fn $m(&self) -> R<$r> {
                match self { Self::$v(x) => Ok(x), _ => Err(M::Syntax(stringify!($v).into())) }
            })+
        };
    }
    impl J {
        jv_as!(as_object: &Bm<String, J> => Object, as_array: &[J] => Array, as_str: &str => Str);
        im! {
            j;
            pub as_u64_strict() -> R<u64> => match j { Self::IntRaw(s) | Self::Str(s) => parse_u64_decimal_strict(s), _ => Err(M::Syntax("u64".into())) };
            pub as_u32_strict() -> R<u32> => Ok(dce::env_codec_u64_to_u32(j.as_u64_strict()?)?);
        }
    }
    pub fn parse_u64_decimal_strict(r: &str) -> R<u64> {
        Ok(env_u64_cls(r.as_bytes())?)
    }
    pub fn escape_json_string(s: &str) -> String {
        let mut b = alloc::vec![0u8; env_esc_len(s.as_bytes())];
        let n = env_esc_into(s.as_bytes(), &mut b);
        b.truncate(n);
        String::from_utf8(b).unwrap_or_default()
    }
    struct Jb;
    impl dce::CoreJsonBuild<J, String, Vec<J>, Bm<String, J>, M> for Jb {
        im! {
            _s;
            jb_unesc_span(src: &str, a: U, b: U) -> R<String> => un(&src[a..b]);
            jb_int_span(src: &str, a: U, b: U) -> J => J::IntRaw(src[a..b].into());
            jb_str(s: String) -> J => J::Str(s);
            jb_bool(v: B) -> J => J::Bool(v);
            jb_null() -> J => J::Null;
            jb_arr(v: Vec<J>) -> J => J::Array(v);
            jb_obj(m: Bm<String, J>) -> J => J::Object(m);
            jb_dup(k: String) -> M => M::DuplicateKey(k);
            jb_cls(c: Ec) -> M => c.into();
        }
    }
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
    pub fn parse_strict_json(s: &str) -> R<J> {
        Ok(parse_w(s)?.0)
    }
    pub(crate) trait JsonErrMap: Sized + From<M> {
        fn missing(key: &str) -> Self;
        fn unknown(key: &str) -> Self;
    }
    macro_rules! impl_json_err_map {
        ($t:ty, dup: $du:expr, depth: $dp:expr, ovf: $ov:expr, syn: $sy:expr, miss: $ms:expr, unk: $uk:expr) => {
            impl From<$crate::witness_envelope::mini_json::MiniJsonError> for $t {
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
            impl $crate::witness_envelope::mini_json::JsonErrMap for $t {
                fn missing(k: &str) -> Self {
                    Self::new($ms, k)
                }
                fn unknown(k: &str) -> Self {
                    Self::new($uk, k)
                }
            }
        };
    }
    pub(crate) use impl_json_err_map;
    pub(crate) struct StrictObj<'a, E>(pub &'a Bm<String, J>, Pd<E>);
    impl<E> Clone for StrictObj<'_, E> {
        fn clone(&self) -> Self {
            *self
        }
    }
    impl<E> Copy for StrictObj<'_, E> {}
    macro_rules! og {
        ($($m:ident : $r:ty => $f:expr),+ $(,)?) => {
            $(pub(crate) fn $m(self, k: &str) -> Result<$r, E> { Ok($f(self.req(k)?)?) })+
        };
    }
    impl<'a, E: JsonErrMap> StrictObj<'a, E> {
        pub(crate) fn new(m: &'a Bm<String, J>) -> Self {
            Self(m, Pd)
        }
        pub(crate) fn from_val(v: &'a J, ks: &[&str]) -> Result<Self, E> {
            let o = Self::new(v.as_object()?);
            o.check_keys(ks)?;
            Ok(o)
        }
        im! {
            val s;
            pub(crate) check_keys(ks: &[&str]) -> Result<(), E> => check_allowed_keys(s.0.keys(), ks, E::unknown);
            pub(crate) req(k: &str) -> Result<&'a J, E> => s.0.get(k).ok_or_else(|| E::missing(k));
        }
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
            string: String => |j: &'a J| j.as_str().map(String::from),
            u64: u64 => J::as_u64_strict,
            u32: u32 => J::as_u32_strict,
            arr: &'a [J] => J::as_array,
        );
    }
}
impl_json_err_map!(
    WE, dup: E_WITNESS_DUPLICATE_FIELD, depth: E_V, ovf: E_V, syn: E_V,
    miss: E_WITNESS_MISSING_FIELD, unk: E_WITNESS_UNKNOWN_FIELD
);
pub(crate) fn w_arr<T>(xs: &[T], o: &mut String, mut f: impl FnMut(&T, &mut String)) {
    o.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            o.push(',');
        }
        f(x, o);
    }
    o.push(']');
}
struct Jw<'a>(&'a mut String);
impl dce::EnvJsonWriteHost for Jw<'_> {
    im! {
        mut s;
        jw_str(x: &str) => s.0.push_str(x);
        jw_esc_str(x: &str) => s.0.push_str(&esc(x));
        jw_u32(v: u32) => wf!(s.0, "{v}");
        jw_u64(v: u64) => wf!(s.0, "{v}");
        jw_close_brace() => s.0.push('}');
    }
}
type Er = WitnessEnvCoreError;
fn map_we(e: WE) -> Er {
    dce::env_codec_err_from_code(e.code.as_bytes())
}
fn sobj(v: &J) -> Result<StrictObj<'_, WE>, Er> {
    Ok(StrictObj::new(v.as_object().map_err(|e| map_we(e.into()))?))
}
struct Jr;
impl dce::CoreEnvJsonRead<String, J> for Jr {
    im! {
        _s;
        jr_check_keys(v: &J, ks: &[&str]) -> Result<(), Er> => StrictObj::<WE>::from_val(v, ks).map(|_| ()).map_err(map_we);
        jr_req_u64(v: &J, k: &str) -> Result<u64, Er> => sobj(v)?.u64(k).map_err(map_we);
        jr_req_u32(v: &J, k: &str) -> Result<u32, Er> => sobj(v)?.u32(k).map_err(map_we);
        jr_req_str(v: &J, k: &str) -> Result<String, Er> => sobj(v)?.string(k).map_err(map_we);
        jr_as_str(v: &J) -> Result<String, Er> => v.as_str().map(String::from).map_err(|e| map_we(e.into()));
        jr_as_u64(v: &J) -> Result<u64, Er> => v.as_u64_strict().map_err(|e| map_we(e.into()));
    }
    fn jr_req_arr<'a>(&self, v: &'a J, k: &str) -> Result<&'a [J], Er> {
        sobj(v)?.arr(k).map_err(map_we)
    }
    fn jr_opt_val<'a>(&self, v: &'a J, k: &str) -> O<&'a J> {
        v.as_object()
            .ok()
            .and_then(|m| m.get(k))
            .filter(|x| !matches!(x, J::Null))
    }
}
impl WitnessEnvelopeV1 {
    pub fn new(
        allocation: O<AllocationWitness>,
        rewrite: O<RewriteWitness>,
        dependency: O<DependencyWitness>,
        layout: O<LayoutWitness>,
    ) -> Self {
        Self {
            schema: WITNESS_ENVELOPE_SCHEMA_V1.into(),
            allocation,
            rewrite,
            dependency,
            layout,
        }
    }
    im! {
        e;
        pub validate_witness() -> R<VerifiedWitnessEnvelopeWitness> => {
            dce::env_codec_validate_envelope_parts(
                &Ops, &e.schema, &e.allocation, &e.rewrite, &e.dependency, &e.layout,
            ).map_err(|x| we(x.error_code(), &e.schema))
        };
        pub validate() -> R => e.validate_witness().map(|_| ());
        pub digest_blake3() -> R<[u8; 32]> => {
            let (d, _cw) = dce::env_codec_verify_and_digest(&e.validate_witness()?, e.to_canonical_json().as_bytes())
                .map_err(|x| we(x.error_code(), &e.schema))?;
            Ok(d)
        };
        pub to_canonical_json() -> String => {
            let mut o = String::new();
            dce::env_codec_write_envelope_parts(
                &Ops, &e.schema, &e.allocation, &e.rewrite, &e.dependency, &e.layout, &mut Jw(&mut o),
            );
            o
        };
    }
    pub fn from_strict_json(raw: &str) -> R<Self> {
        let (v, pw) = mini_json::parse_w(raw)?;
        let (schema, allocation, rewrite, dependency, layout) =
            dce::env_codec_read_envelope_parts(&Ops, &v, &Jr)
                .map_err(|e| we(e.error_code(), ""))?;
        let env = Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        };
        let ew = env.validate_witness()?;
        let _cw = dce::env_codec_finalize_from_strict_json(&pw, &ew)
            .map_err(|x| we(x.error_code(), &env.schema))?;
        Ok(env)
    }
}
