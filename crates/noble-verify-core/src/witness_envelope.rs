#![forbid(unsafe_code)]
use crate::{
    option_b_dag::t::{der_eq, im, String, O, V},
    recipe::*,
};
use core::fmt::Write as _;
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
macro_rules! wf {
    ($o:expr, $($t:tt)*) => {{ let _ = write!($o, $($t)*); }};
}
macro_rules! rv {
    ($c:expr) => {
        ensure!($c, we(E_V, ""))
    };
}
pub mod mini_json {
    use super::MAX_STRICT_JSON_DEPTH;
    use crate::{
        option_b_dag::{
            t::{der_eq, im, String, ToString, Vec, M as Bm},
            NdjsonCursor, OptionBNoStdError,
        },
        recipe::check_allowed_keys,
    };
    use alloc::format;
    use core::fmt::Write as _;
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
                c if (c as u32) < 0x20 => {
                    let _ = write!(o, "\\u{:04x}", c as u32);
                }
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
        let (nd, mc) = (
            || check_json_depth(d, MAX_STRICT_JSON_DEPTH).map_err(|_| M::DepthExceeded),
            map_cur,
        );
        match c.peek().ok_or_else(|| M::Syntax("EOF".into()))? {
            b'{' => {
                let (n, mut m) = (nd()?, Bm::new());
                c.parse_object_with(n, &mc, |c, k| {
                    m.insert(k.into(), parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(J::Object(m))
            }
            b'[' => {
                let (n, mut a) = (nd()?, Vec::new());
                c.parse_array_with(n, &mc, |c, _| {
                    a.push(parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(J::Array(a))
            }
            b'"' => c
                .parse_string_cow()
                .map(|s| J::Str(s.into_owned()))
                .map_err(mc),
            b't' | b'f' => c.parse_bool().map(J::Bool).map_err(mc),
            b'n' => c.parse_null().map(|()| J::Null).map_err(mc),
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
    pub(crate) trait JsonErrMap: Sized {
        fn from_json(err: M) -> Self;
        fn missing(key: &str, ctx: &str) -> Self;
        fn unknown(key: &str, ctx: &str) -> Self;
    }
    macro_rules! impl_json_err_map {
        ($ty:ty, dup: $dup:expr, depth: $dep:expr, ovf: $ovf:expr, syn: $syn:expr, miss: $miss:expr, unk: $unk:expr) => {
            impl $crate::witness_envelope::mini_json::JsonErrMap for $ty {
                fn from_json(err: $crate::witness_envelope::mini_json::MiniJsonError) -> Self {
                    use $crate::witness_envelope::mini_json::MiniJsonError as J;
                    match err {
                        J::DuplicateKey(k) => Self::new($dup, k),
                        J::DepthExceeded => Self::new($dep, "depth"),
                        J::IntegerOverflow(m) => Self::new($ovf, m),
                        J::Syntax(m) => Self::new($syn, m),
                    }
                }
                fn missing(k: &str, _: &str) -> Self {
                    Self::new($miss, k)
                }
                fn unknown(k: &str, _: &str) -> Self {
                    Self::new($unk, k)
                }
            }
        };
    }
    pub(crate) use impl_json_err_map;
    #[derive(Clone, Copy)]
    pub(crate) struct StrictObj<'a>(pub &'a Bm<String, J>, pub &'a str);
    macro_rules! obj_get {
        ($($m:ident : $r:ty => $f:expr),+ $(,)?) => {
            $(pub(crate) fn $m<E: JsonErrMap>(self, k: &str) -> Result<$r, E> { self.get_as(k, $f) })+
        };
    }
    impl<'a> StrictObj<'a> {
        pub(crate) fn from_val<E: JsonErrMap>(
            v: &'a J,
            ks: &[&str],
            ctx: &'a str,
        ) -> Result<Self, E> {
            let o = Self(v.as_object().map_err(E::from_json)?, ctx);
            o.check_keys(ks)?;
            Ok(o)
        }
        pub(crate) fn check_keys<E: JsonErrMap>(self, ks: &[&str]) -> Result<(), E> {
            check_allowed_keys(self.0.keys(), ks, |k| E::unknown(k, self.1))
        }
        pub(crate) fn req<E: JsonErrMap>(self, k: &str) -> Result<&'a J, E> {
            self.0.get(k).ok_or_else(|| E::missing(k, self.1))
        }
        pub(crate) fn get_as<T, E: JsonErrMap>(
            self,
            k: &str,
            f: fn(&'a J) -> R<T>,
        ) -> Result<T, E> {
            f(self.req(k)?).map_err(E::from_json)
        }
        obj_get!(
            str_ref: &'a str => J::as_str,
            string: String => |j| j.as_str().map(ToString::to_string),
            u64: u64 => J::as_u64_strict,
            u32: u32 => J::as_u32_strict,
            arr: &'a [J] => J::as_array,
        );
        pub(crate) fn opt_with<T, E: JsonErrMap>(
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
macro_rules! wobj {
    (@v $o:ident, $e:expr, s) => { $o.push_str(&esc($e)) };
    (@v $o:ident, $e:expr, d) => { wf!($o, "{}", $e) };
    (@v $o:ident, $e:expr, [$f:expr]) => { w_arr($e, $o, $f) };
    (@v $o:ident, $e:expr, ($f:expr)) => {
        match $e {
            None => $o.push_str("null"),
            Some(x) => $f(x, $o),
        }
    };
    ($out:expr, $v:expr, $ty:ident { $f0:ident : $k0:tt $(, $f:ident : $k:tt)* $(,)? }) => {{
        let $ty { $f0 $(, $f)* }: &$ty = $v;
        let o: &mut String = $out;
        wf!(o, "{{\"{}\":", stringify!($f0));
        wobj!(@v o, $f0, $k0);
        $(wf!(o, ",\"{}\":", stringify!($f)); wobj!(@v o, $f, $k);)*
        o.push('}');
    }};
}
fn chk_schema(s: &str) -> R {
    ensure!(
        s == WITNESS_ENVELOPE_SCHEMA_V1,
        we(E_WITNESS_UNSUPPORTED_VERSION, s)
    );
    Ok(())
}
fn chk_ne(s: &str) -> R {
    rv!(!s.is_empty());
    Ok(())
}
fn obj<'a>(v: &'a J, ks: &[&str]) -> R<StrictObj<'a>> {
    StrictObj::from_val(v, ks, "")
}
fn p_arr<T>(o: StrictObj<'_>, k: &str, f: impl Fn(&J) -> R<T>) -> R<V<T>> {
    o.arr(k)?.iter().map(f).collect()
}
macro_rules! pobj {
    (@f $o:ident, $k:expr, [$f:expr]) => { p_arr($o, $k, $f)? };
    (@f $o:ident, $k:expr, ($ty:ident { $($fs:tt)* })) => { $o.opt_with($k, |v| pobj!(v, $ty { $($fs)* }))? };
    (@f $o:ident, $k:expr, schema) => {{ let s = $o.string($k)?; chk_schema(&s)?; s }};
    (@f $o:ident, $k:expr, $m:ident) => { $o.$m($k)? };
    ($v:expr, $ty:ident { $($f:ident : $spec:tt),+ $(,)? }) => {{
        let o = obj($v, &[$(stringify!($f)),+])?;
        Ok($ty { $($f: pobj!(@f o, stringify!($f), $spec)),+ })
    }};
}
der_eq! {
    pub enum SlotLocationKind { Reg(String), Stack { rbp_offset: u32 }, Const(u64), Folded, Dead }
}
use SlotLocationKind as SL;
pub_structs! {
    pub struct SlotWitnessEntry { slot: u32, location: SL }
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
            chk_schema(schema)?;
            if let Some(a) = allocation {
                a.saved_callee_regs.iter().try_for_each(|r| chk_ne(r))?;
                a.slots.iter().try_for_each(|s| match &s.location { SL::Reg(r) => chk_ne(r), _ => Ok(()) })?;
            }
            if let Some(w) = rewrite {
                chk_ne(&w.pass_name)?;
                w.rewritten_sites.iter().try_for_each(|s| chk_ne(&s.rule_id))?;
            }
            if let Some(d) = dependency {
                rv!(d.callees.iter().all(|c| !c.symbol.is_empty() && c.artifact_blake3_hex.len() == 64));
            }
            if let Some(l) = layout { rv!(l.fragments.iter().all(|f| f.len != 0)); }
            Ok(())
        };
        pub digest_blake3() -> R<[u8; 32]> => {
            e.validate()?;
            Ok(H::dom(WITNESS_ENVELOPE_DIGEST_DOMAIN).ls(&e.to_canonical_json()).fin())
        };
        pub to_canonical_json() -> String => {
            let mut o = String::new();
            wobj!(
                &mut o,
                e,
                Self {
                    schema: s,
                    allocation: (|v, o| wobj!(
                        o,
                        v,
                        Aw {
                            frame_bytes: d,
                            saved_callee_regs: [|r, o| o.push_str(&esc(r))],
                            slots: [|Swe { slot, location }, o| {
                                wf!(o, "{{\"slot\":{slot},\"kind\":");
                                match location {
                                    SL::Reg(r) => wf!(o, "\"reg\",\"reg\":{}}}", esc(r)),
                                    SL::Stack { rbp_offset: p } => wf!(o, "\"stack\",\"rbp_offset\":{p}}}"),
                                    SL::Const(v) => wf!(o, "\"const\",\"value\":{v}}}"),
                                    SL::Folded => o.push_str("\"folded\"}"),
                                    SL::Dead => o.push_str("\"dead\"}"),
                                }
                            }],
                        }
                    )),
                    rewrite: (|v, o| wobj!(
                        o,
                        v,
                        Rw {
                            pass_name: s,
                            rewritten_sites: [|x, o| wobj!(o, x, Rs { offset: d, original_len: d, rewritten_len: d, rule_id: s })],
                        }
                    )),
                    dependency: (|v, o| wobj!(
                        o,
                        v,
                        Dw {
                            callees: [|x, o| wobj!(o, x, Cde { symbol: s, artifact_blake3_hex: s, call_offset: d })],
                        }
                    )),
                    layout: (|v, o| wobj!(
                        o,
                        v,
                        Lw {
                            text_bytes: d,
                            epilogue_offset: d,
                            fragments: [|x, o| wobj!(o, x, Fle { offset: d, len: d, jump_targets: [|t, o| wf!(o, "{t}")] })],
                        }
                    )),
                }
            );
            o
        };
    }
    pub fn from_strict_json(raw: &str) -> R<Self> {
        let fj = WE::from_json;
        let root = parse_strict_json(raw).map_err(fj)?;
        let env: Self = pobj!(
            &root,
            Self {
                schema: schema,
                allocation: (Aw {
                    frame_bytes: u64,
                    saved_callee_regs: [|i| i.as_str().map(Into::into).map_err(fj)],
                    slots: [|i| {
                        let s = StrictObj(i.as_object().map_err(fj)?, "");
                        let (slot, k) = (s.u32("slot")?, s.str_ref("kind")?);
                        let ks: &[&str] = match k {
                            "reg" => &["slot", "kind", "reg"],
                            "stack" => &["slot", "kind", "rbp_offset"],
                            "const" => &["slot", "kind", "value"],
                            "folded" | "dead" => &["slot", "kind"],
                            x => return Err(we(E_V, x)),
                        };
                        s.check_keys(ks)?;
                        let location = match k {
                            "reg" => SL::Reg(s.string("reg")?),
                            "stack" => SL::Stack {
                                rbp_offset: s.u32("rbp_offset")?,
                            },
                            "const" => SL::Const(s.u64("value")?),
                            "folded" => SL::Folded,
                            _ => SL::Dead,
                        };
                        Ok(Swe { slot, location })
                    }],
                }),
                rewrite: (Rw {
                    pass_name: string,
                    rewritten_sites: [|i| pobj!(
                        i,
                        Rs {
                            offset: u64,
                            original_len: u32,
                            rewritten_len: u32,
                            rule_id: string
                        }
                    )],
                }),
                dependency: (Dw {
                    callees: [|i| pobj!(
                        i,
                        Cde {
                            symbol: string,
                            artifact_blake3_hex: string,
                            call_offset: u64
                        }
                    )],
                }),
                layout: (Lw {
                    text_bytes: u64,
                    epilogue_offset: u64,
                    fragments: [|i| pobj!(
                        i,
                        Fle {
                            offset: u64,
                            len: u64,
                            jump_targets: [|t| t.as_u64_strict().map_err(fj)],
                        }
                    )],
                }),
            }
        )?;
        env.validate()?;
        Ok(env)
    }
}
