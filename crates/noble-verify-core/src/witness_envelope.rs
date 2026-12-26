#![forbid(unsafe_code)]
use crate::recipe::*;
use mini_json::{escape_json_string as esc, JsonValue as J, *};
pub_strs!(
    WITNESS_ENVELOPE_SCHEMA_V1 = "noble-witness-envelope/v1",
    WITNESS_ENVELOPE_DIGEST_DOMAIN = "noble-witness-envelope-digest/v1",
);
pub const MAX_STRICT_JSON_DEPTH: usize = 32;
pub_err_codes!(
    E_WITNESS_UNSUPPORTED_VERSION,
    E_WITNESS_DUPLICATE_FIELD,
    E_WITNESS_UNKNOWN_FIELD,
    E_WITNESS_MISSING_FIELD,
    E_WITNESS_INVALID_VALUE
);
define_coded_error!(WitnessEnvelopeError, fn we);
use WitnessEnvelopeError as WE;
type R<T = ()> = Result<T, WE>;
type Swe = SlotWitnessEntry;
type Aw = AllocationWitness;
type Rs = RewriteSite;
type Rw = RewriteWitness;
type Cde = CalleeDependencyEntry;
type Dw = DependencyWitness;
type Fle = FragmentLayoutEntry;
type Lw = LayoutWitness;
const E_V: &str = E_WITNESS_INVALID_VALUE;
pub mod mini_json {
    use super::MAX_STRICT_JSON_DEPTH;
    use crate::{
        option_b_dag::{
            t::{der_eq, im, String, ToString, Vec, M as Bm},
            NdjsonCursor, OptionBNoStdError,
        },
        recipe::{check_allowed_keys, wf},
    };
    use alloc::format;
    use noble_pcc_elf_core::tcb_parsers::strict_json_core::*;
    der_eq! {
        pub enum MiniJsonError {
            Syntax(String),
            DuplicateKey(String),
            IntegerOverflow(String),
            DepthExceeded,
        }
        pub enum JsonValue {
            Null,
            Bool(bool),
            IntRaw(String),
            Str(String),
            Array(Vec<JsonValue>),
            Object(Bm<String, JsonValue>),
        }
    }
    use {JsonValue as J, MiniJsonError as M};
    type R<T> = Result<T, M>;
    macro_rules! jv_as {
        ($($m:ident : $r:ty => $v:ident),+ $(,)?) => {
            $(pub fn $m(&self) -> R<$r> {
                match self {
                    Self::$v(x) => Ok(x),
                    _ => Err(M::Syntax(stringify!($v).into())),
                }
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
    pub fn parse_u64_decimal_strict(raw: &str) -> R<u64> {
        parse_strict_u64_decimal(raw.as_bytes()).map_err(|e| match e {
            StrictJsonCoreError::NegativeInteger | StrictJsonCoreError::IntegerOverflow => {
                M::IntegerOverflow(raw.into())
            }
            _ => M::Syntax(raw.into()),
        })
    }
    pub fn escape_json_string(s: &str) -> String {
        let mut o = String::with_capacity(s.len().saturating_add(2));
        o.push('"');
        for c in s.chars() {
            match c {
                '"' | '\\' | '\n' | '\r' | '\t' => {
                    o.push('\\');
                    o.push(match c {
                        '\n' => 'n',
                        '\r' => 'r',
                        '\t' => 't',
                        _ => c,
                    });
                }
                c if (c as u32) < 0x20 => wf!(&mut o, "\\u{:04x}", c as u32),
                c => o.push(c),
            }
        }
        o.push('"');
        o
    }
    fn map_cur(err: OptionBNoStdError) -> M {
        err.message
            .split("DuplicateKey: duplicate JSON key `")
            .nth(1)
            .and_then(|r| r.strip_suffix('`'))
            .map_or_else(
                || M::Syntax(err.message.clone()),
                |k| M::DuplicateKey(k.into()),
            )
    }
    fn parse_val(c: &mut NdjsonCursor<'_>, d: usize) -> R<J> {
        c.skip_ws();
        let nd = || check_json_depth(d, MAX_STRICT_JSON_DEPTH).map_err(|_| M::DepthExceeded);
        match c.peek().ok_or_else(|| M::Syntax("EOF".into()))? {
            b'{' => {
                let (n, mut m) = (nd()?, Bm::new());
                c.parse_object_with(n, &map_cur, |c, k| {
                    m.insert(k.into(), parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(J::Object(m))
            }
            b'[' => {
                let (n, mut a) = (nd()?, Vec::new());
                c.parse_array_with(n, &map_cur, |c, _| {
                    a.push(parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(J::Array(a))
            }
            b'"' => c
                .parse_string_cow()
                .map(|s| J::Str(s.into_owned()))
                .map_err(map_cur),
            b't' | b'f' => c.parse_bool().map(J::Bool).map_err(map_cur),
            b'n' => c.parse_null().map(|()| J::Null).map_err(map_cur),
            b'-' | b'0'..=b'9' => c
                .parse_int_raw_token()
                .map(|s| J::IntRaw(s.into()))
                .map_err(|e| M::Syntax(format!("{e:?}"))),
            b => Err(M::Syntax(format!("{b:02x}"))),
        }
    }
    pub fn parse_strict_json(input: &str) -> R<J> {
        let dup = match validate_strict_json_document(input.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            Ok(()) => false,
            Err(StrictJsonCoreError::DepthExceeded) => return Err(M::DepthExceeded),
            Err(StrictJsonCoreError::DuplicateKey) => true,
            Err(e) => return Err(M::Syntax(format!("{e:?}"))),
        };
        let mut cur = NdjsonCursor::new(input, 1);
        let v = parse_val(&mut cur, 0)?;
        cur.expect_eof().map_err(map_cur)?;
        if dup {
            return Err(M::DuplicateKey(String::new()));
        }
        Ok(v)
    }
    pub(crate) trait JsonErrMap: Sized + From<M> {
        fn missing(key: &str) -> Self;
        fn unknown(key: &str) -> Self;
    }
    macro_rules! impl_json_err_map {
        ($ty:ty, dup: $dup:expr, depth: $dep:expr, ovf: $ovf:expr, syn: $syn:expr, miss: $miss:expr, unk: $unk:expr) => {
            impl From<$crate::witness_envelope::mini_json::MiniJsonError> for $ty {
                fn from(err: $crate::witness_envelope::mini_json::MiniJsonError) -> Self {
                    use $crate::witness_envelope::mini_json::MiniJsonError::*;
                    match err {
                        DuplicateKey(k) => Self::new($dup, k),
                        DepthExceeded => Self::new($dep, "depth"),
                        IntegerOverflow(m) => Self::new($ovf, m),
                        Syntax(m) => Self::new($syn, m),
                    }
                }
            }
            impl $crate::witness_envelope::mini_json::JsonErrMap for $ty {
                fn missing(k: &str) -> Self {
                    Self::new($miss, k)
                }
                fn unknown(k: &str) -> Self {
                    Self::new($unk, k)
                }
            }
        };
    }
    pub(crate) use impl_json_err_map;
    pub(crate) struct StrictObj<'a, E>(pub &'a Bm<String, J>, core::marker::PhantomData<E>);
    impl<E> Clone for StrictObj<'_, E> {
        fn clone(&self) -> Self {
            *self
        }
    }
    impl<E> Copy for StrictObj<'_, E> {}
    macro_rules! obj_get {
        ($($m:ident : $r:ty => $f:expr),+ $(,)?) => {
            $(pub(crate) fn $m(self, k: &str) -> Result<$r, E> { self.get_as(k, $f) })+
        };
    }
    impl<'a, E: JsonErrMap> StrictObj<'a, E> {
        pub(crate) fn new(m: &'a Bm<String, J>) -> Self {
            Self(m, core::marker::PhantomData)
        }
        pub(crate) fn from_val(v: &'a J, ks: &[&str]) -> Result<Self, E> {
            let o = Self::new(v.as_object()?);
            o.check_keys(ks)?;
            Ok(o)
        }
        pub(crate) fn check_keys(self, ks: &[&str]) -> Result<(), E> {
            check_allowed_keys(self.0.keys(), ks, E::unknown)
        }
        pub(crate) fn req(self, k: &str) -> Result<&'a J, E> {
            self.0.get(k).ok_or_else(|| E::missing(k))
        }
        pub(crate) fn get_as<T>(self, k: &str, f: fn(&'a J) -> R<T>) -> Result<T, E> {
            Ok(f(self.req(k)?)?)
        }
        obj_get!(
            str_ref: &'a str => J::as_str,
            string: String => |j| j.as_str().map(ToString::to_string),
            u64: u64 => J::as_u64_strict,
            u32: u32 => J::as_u32_strict,
            arr: &'a [J] => J::as_array,
        );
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
    }
}
impl_json_err_map!(
    WE,
    dup: E_WITNESS_DUPLICATE_FIELD,
    depth: E_V,
    ovf: E_V,
    syn: E_V,
    miss: E_WITNESS_MISSING_FIELD,
    unk: E_WITNESS_UNKNOWN_FIELD
);
pub(crate) fn w_arr<T>(items: &[T], out: &mut String, mut f: impl FnMut(&T, &mut String)) {
    out.push('[');
    for (i, x) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        f(x, out);
    }
    out.push(']');
}
fn chk_ne(s: &str) -> R {
    ck!(!s.is_empty(), E_V);
    Ok(())
}
trait JCodec: Sized {
    fn wr(&self, o: &mut String);
    fn rd(v: &J) -> R<Self>;
    fn rdf(o: StrictObj<'_, WE>, k: &str) -> R<Self> {
        Self::rd(o.req(k)?)
    }
}
impl JCodec for String {
    fn wr(&self, o: &mut String) {
        o.push_str(&esc(self));
    }
    fn rd(v: &J) -> R<Self> {
        Ok(v.as_str()?.into())
    }
}
impl JCodec for u64 {
    fn wr(&self, o: &mut String) {
        wf!(o, "{self}");
    }
    fn rd(v: &J) -> R<Self> {
        Ok(v.as_u64_strict()?)
    }
}
impl JCodec for u32 {
    fn wr(&self, o: &mut String) {
        wf!(o, "{self}");
    }
    fn rd(v: &J) -> R<Self> {
        Ok(v.as_u32_strict()?)
    }
}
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
der_eq! {
    pub enum SlotLocationKind { Reg(String), Stack { rbp_offset: u32 }, Const(u64), Folded, Dead }
}
use SlotLocationKind as SL;
pub_structs! {
    pub struct SlotWitnessEntry { slot: u32, location: SL }
}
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
        let (slot, k, c) = (s.u32("slot")?, s.str_ref("kind")?, |ks| s.check_keys(ks));
        let location = match k {
            "reg" => {
                c(&["slot", "kind", "reg"])?;
                SL::Reg(s.string("reg")?)
            }
            "stack" => {
                c(&["slot", "kind", "rbp_offset"])?;
                SL::Stack {
                    rbp_offset: s.u32("rbp_offset")?,
                }
            }
            "const" => {
                c(&["slot", "kind", "value"])?;
                SL::Const(s.u64("value")?)
            }
            "folded" | "dead" => {
                c(&["slot", "kind"])?;
                if k == "folded" {
                    SL::Folded
                } else {
                    SL::Dead
                }
            }
            x => return Err(we(E_V, x)),
        };
        Ok(Self { slot, location })
    }
}
macro_rules! jstructs {
    ($(pub struct $ty:ident { $f0:ident : $t0:ty $(, $f:ident : $t:ty)* $(,)? })+) => {
        pub_structs! { $(pub struct $ty { $f0: $t0 $(, $f: $t)* })+ }
        $(impl JCodec for $ty {
            fn wr(&self, o: &mut String) {
                let Self { $f0 $(, $f)* } = self;
                wf!(o, "{{\"{}\":", stringify!($f0));
                $f0.wr(o);
                $(wf!(o, ",\"{}\":", stringify!($f)); $f.wr(o);)*
                o.push('}');
            }
            fn rd(v: &J) -> R<Self> {
                let o: StrictObj<'_, WE> = StrictObj::from_val(v, &[stringify!($f0) $(, stringify!($f))*])?;
                Ok(Self { $f0: <$t0>::rdf(o, stringify!($f0))? $(, $f: <$t>::rdf(o, stringify!($f))?)* })
            }
        })+
    };
}
jstructs! {
    pub struct AllocationWitness { frame_bytes: u64, saved_callee_regs: V<String>, slots: V<Swe> }
    pub struct RewriteSite { offset: u64, original_len: u32, rewritten_len: u32, rule_id: String }
    pub struct RewriteWitness { pass_name: String, rewritten_sites: V<Rs> }
    pub struct CalleeDependencyEntry { symbol: String, artifact_blake3_hex: String, call_offset: u64 }
    pub struct DependencyWitness { callees: V<Cde> }
    pub struct FragmentLayoutEntry { offset: u64, len: u64, jump_targets: V<u64> }
    pub struct LayoutWitness { text_bytes: u64, epilogue_offset: u64, fragments: V<Fle> }
    pub struct WitnessEnvelopeV1 {
        schema: String,
        allocation: O<Aw>,
        rewrite: O<Rw>,
        dependency: O<Dw>,
        layout: O<Lw>,
    }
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
        pub validate() -> R => {
            let Self { schema, allocation, rewrite, dependency, layout } = e;
            ensure!(schema == WITNESS_ENVELOPE_SCHEMA_V1, we(E_WITNESS_UNSUPPORTED_VERSION, schema));
            if let Some(a) = allocation {
                a.saved_callee_regs.iter().try_for_each(|r| chk_ne(r))?;
                a.slots.iter().try_for_each(|s| match &s.location { SL::Reg(r) => chk_ne(r), _ => Ok(()) })?;
            }
            if let Some(w) = rewrite {
                chk_ne(&w.pass_name)?;
                w.rewritten_sites.iter().try_for_each(|s| chk_ne(&s.rule_id))?;
            }
            if let Some(d) = dependency {
                ck!(d.callees.iter().all(|c| !c.symbol.is_empty() && c.artifact_blake3_hex.len() == 64), E_V);
            }
            if let Some(l) = layout { ck!(l.fragments.iter().all(|f| f.len != 0), E_V); }
            Ok(())
        };
        pub digest_blake3() -> R<[u8; 32]> => {
            e.validate()?;
            Ok(H::dom(WITNESS_ENVELOPE_DIGEST_DOMAIN).ls(&e.to_canonical_json()).fin())
        };
        pub to_canonical_json() -> String => {
            let mut o = String::new();
            e.wr(&mut o);
            o
        };
    }
    pub fn from_strict_json(raw: &str) -> R<Self> {
        let env = Self::rd(&parse_strict_json(raw)?)?;
        env.validate()?;
        Ok(env)
    }
}
