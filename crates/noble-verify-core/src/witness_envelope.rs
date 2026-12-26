#![forbid(unsafe_code)]
use crate::recipe::*;
use mini_json::{escape_json_string as esc, JsonValue as J, *};
pub use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::*;
define_coded_error!(WitnessEnvelopeError, fn we);
use {SlotLocationTag as St, WitnessEnvelopeError as WE};
type R<T = ()> = Result<T, WE>;
type Swe = SlotWitnessEntry;
type Aw = AllocationWitness;
type Rw = RewriteWitness;
type Dw = DependencyWitness;
type Lw = LayoutWitness;
const E_V: &str = E_WITNESS_INVALID_VALUE;
pub mod mini_json {
    use super::*;
    use crate::{
        option_b_dag::{
            t::{der_eq, im, String, Vec, M as Bm},
            unesc_raw,
        },
        recipe::check_allowed_keys,
    };
    use core::marker::PhantomData as Pd;
    use {StrictJsonErrClass as Ec, StrictJsonTok as Tk};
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
            pub as_u32_strict() -> R<u32> => u32::try_from(j.as_u64_strict()?).map_err(|_| M::IntegerOverflow("u32".into()));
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
    fn pv(sc: &mut StrictJsonScanner<'_>, src: &str, d: usize) -> R<J> {
        match sc.next_tok(d)? {
            Tk::Obj(nd) => {
                let (mut m, mut sn, mut st) = (Bm::new(), Vec::new(), false);
                while let Some(((a, b), kh, dup)) = sc.next_obj_kv(&mut st, nd, &sn)? {
                    let k = un(&src[a..b])?;
                    if dup {
                        return Err(M::DuplicateKey(k));
                    }
                    sn.push(kh);
                    m.insert(k, pv(sc, src, nd)?);
                }
                Ok(J::Object(m))
            }
            Tk::Arr(nd) => {
                let (mut a, mut st) = (Vec::new(), false);
                while sc.next_arr_elem(&mut st, nd)? {
                    a.push(pv(sc, src, nd)?);
                }
                Ok(J::Array(a))
            }
            Tk::Str(a, b) => Ok(J::Str(un(&src[a..b])?)),
            Tk::Int(a, b) => Ok(J::IntRaw(src[a..b].into())),
            Tk::Bool(v) => Ok(J::Bool(v)),
            Tk::Null => Ok(J::Null),
        }
    }
    pub fn parse_strict_json(s: &str) -> R<J> {
        use noble_pcc_elf_core::tcb_parsers::strict_json_core as sjc;
        if let Err(e) = sjc::validate_strict_json_document(s.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            if e != sjc::StrictJsonCoreError::DuplicateKey {
                return Err(env_map_strict_json_err_class(e).into());
            }
        }
        let mut sc = StrictJsonScanner::new(s.as_bytes(), MAX_STRICT_JSON_DEPTH)?;
        let v = pv(&mut sc, s, 0)?;
        sc.finish()?;
        Ok(v)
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
            str_ref: &'a str => J::as_str,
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
trait JCodec: Sized {
    fn wr(&self, o: &mut String);
    fn rd(v: &J) -> R<Self>;
    fn rdf(o: StrictObj<'_, WE>, k: &str) -> R<Self> {
        Self::rd(o.req(k)?)
    }
}
macro_rules! jc_p {
    ($($t:ty : |$s:ident, $o:ident| $w:expr; |$v:ident| $r:expr);+ $(;)?) => {
        $(impl JCodec for $t {
            fn wr(&self, $o: &mut String) { let $s = self; $w }
            fn rd($v: &J) -> R<Self> { $r }
        })+
    };
}
jc_p!(
    u64: |s, o| wf!(o, "{s}"); |v| Ok(v.as_u64_strict()?);
    u32: |s, o| wf!(o, "{s}"); |v| Ok(v.as_u32_strict()?);
    String: |s, o| o.push_str(&esc(s)); |v| Ok(v.as_str()?.into());
);
impl<T: JCodec> JCodec for V<T> {
    fn wr(&self, o: &mut String) {
        w_arr(self, o, T::wr);
    }
    fn rd(v: &J) -> R<Self> {
        v.as_array()?.iter().map(T::rd).collect()
    }
}
impl<T: JCodec> JCodec for O<T> {
    fn wr(&self, o: &mut String) {
        match self {
            None => o.push_str("null"),
            Some(x) => x.wr(o),
        }
    }
    fn rd(v: &J) -> R<Self> {
        match v {
            J::Null => Ok(None),
            _ => Ok(Some(T::rd(v)?)),
        }
    }
    fn rdf(o: StrictObj<'_, WE>, k: &str) -> R<Self> {
        o.opt_with(k, T::rd)
    }
}
der_eq! { pub enum SlotLocationKind { Reg(String), Stack { rbp_offset: u32 }, Const(u64), Folded, Dead } }
use SlotLocationKind as SL;
pub_structs! { pub struct SlotWitnessEntry { slot: u32, location: SL } }
impl JCodec for Swe {
    fn wr(&self, o: &mut String) {
        let Self { slot, location } = self;
        wf!(o, "{{\"slot\":{slot},\"kind\":");
        match location {
            SL::Reg(r) => wf!(o, "\"reg\",\"reg\":{}}}", esc(r)),
            SL::Stack { rbp_offset: p } => wf!(o, "\"stack\",\"rbp_offset\":{p}}}"),
            SL::Const(v) => wf!(o, "\"const\",\"value\":{v}}}"),
            SL::Folded => o.push_str("\"folded\"}"),
            SL::Dead => o.push_str("\"dead\"}"),
        }
    }
    fn rd(v: &J) -> R<Self> {
        let s: StrictObj<'_, WE> = StrictObj::new(v.as_object()?);
        let (slot, k) = (s.u32("slot")?, s.str_ref("kind")?);
        let (t, ks) = env_slot_tag(k.as_bytes()).map_err(|_| we(E_V, k))?;
        s.check_keys(ks)?;
        let location = match t {
            St::Reg => SL::Reg(s.string("reg")?),
            St::Stack => SL::Stack {
                rbp_offset: s.u32("rbp_offset")?,
            },
            St::Const => SL::Const(s.u64("value")?),
            St::Folded => SL::Folded,
            St::Dead => SL::Dead,
        };
        Ok(Self { slot, location })
    }
}
macro_rules! jstructs {
    ($(pub struct $t:ident { $f0:ident : $t0:ty $(, $f:ident : $tf:ty)* $(,)? })+) => {
        pub_structs! { $(pub struct $t { $f0: $t0 $(, $f: $tf)* })+ }
        $(impl JCodec for $t {
            fn wr(&self, o: &mut String) {
                let Self { $f0 $(, $f)* } = self;
                wf!(o, "{{\"{}\":", stringify!($f0));
                $f0.wr(o);
                $(wf!(o, ",\"{}\":", stringify!($f)); $f.wr(o);)*
                o.push('}');
            }
            fn rd(v: &J) -> R<Self> {
                let o: StrictObj<'_, WE> = StrictObj::from_val(v, &[stringify!($f0) $(, stringify!($f))*])?;
                Ok(Self { $f0: <$t0>::rdf(o, stringify!($f0))? $(, $f: <$tf>::rdf(o, stringify!($f))?)* })
            }
        })+
    };
}
jstructs! {
    pub struct AllocationWitness { frame_bytes: u64, saved_callee_regs: V<String>, slots: V<Swe> }
    pub struct RewriteSite { offset: u64, original_len: u32, rewritten_len: u32, rule_id: String }
    pub struct RewriteWitness { pass_name: String, rewritten_sites: V<RewriteSite> }
    pub struct CalleeDependencyEntry { symbol: String, artifact_blake3_hex: String, call_offset: u64 }
    pub struct DependencyWitness { callees: V<CalleeDependencyEntry> }
    pub struct FragmentLayoutEntry { offset: u64, len: u64, jump_targets: V<u64> }
    pub struct LayoutWitness { text_bytes: u64, epilogue_offset: u64, fragments: V<FragmentLayoutEntry> }
    pub struct WitnessEnvelopeV1 { schema: String, allocation: O<Aw>, rewrite: O<Rw>, dependency: O<Dw>, layout: O<Lw> }
}
impl WitnessEnvelopeV1 {
    pub fn new(allocation: O<Aw>, rewrite: O<Rw>, dependency: O<Dw>, layout: O<Lw>) -> Self {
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
            let Self { schema: s, allocation: a, rewrite: w, dependency: d, layout: l } = e;
            let ne = |x: &str| env_id_ok(x.as_bytes()).is_ok();
            let ao = a.as_ref().is_none_or(|a| {
                a.saved_callee_regs.iter().all(|r| ne(r))
                    && a.slots.iter().all(|x| match &x.location { SL::Reg(r) => ne(r), _ => true })
            });
            let wo = w.as_ref().is_none_or(|w| ne(&w.pass_name) && w.rewritten_sites.iter().all(|x| ne(&x.rule_id)));
            let do_ = d.as_ref().is_none_or(|d| {
                d.callees.iter().all(|c| env_callee_ok(c.symbol.as_bytes(), c.artifact_blake3_hex.as_bytes()).is_ok())
            });
            let lo = l.as_ref().is_none_or(|l| l.fragments.iter().all(|f| env_frag_ok(f.len).is_ok()));
            env_custody(s.as_bytes(), [a.is_some(), w.is_some(), d.is_some(), l.is_some()], [ao, wo, do_, lo])
                .map_err(|x| we(x.error_code(), s))
        };
        pub validate() -> R => e.validate_witness().map(|_| ());
        pub digest_blake3() -> R<[u8; 32]> => Ok(env_digest(&e.validate_witness()?, e.to_canonical_json().as_bytes()));
        pub to_canonical_json() -> String => { let mut o = String::new(); e.wr(&mut o); o };
    }
    pub fn from_strict_json(raw: &str) -> R<Self> {
        let env = Self::rd(&parse_strict_json(raw)?)?;
        let _w = env.validate_witness()?;
        Ok(env)
    }
}
