#![forbid(unsafe_code)]
use crate::recipe::*;
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt::Write as _;
use mini_json::{escape_json_string as esc, *};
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
define_coded_error!(WitnessEnvelopeError, fn werr_e);
use WitnessEnvelopeError as WE;
pub mod mini_json {
    use super::MAX_STRICT_JSON_DEPTH;
    use crate::{
        option_b_dag::{NdjsonCursor, OptionBNoStdError},
        recipe::check_allowed_keys,
    };
    use alloc::{
        collections::BTreeMap,
        format,
        string::{String, ToString},
        vec::Vec,
    };
    use noble_pcc_elf_core::tcb_parsers::strict_json_core::*;
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum MiniJsonError {
        Syntax(String),
        DuplicateKey(String),
        IntegerOverflow(String),
        DepthExceeded,
    }
    use MiniJsonError as M;
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum JsonValue {
        Null,
        Bool(bool),
        IntRaw(String),
        Str(String),
        Array(Vec<JsonValue>),
        Object(BTreeMap<String, JsonValue>),
    }
    macro_rules! jv_as {
        ($($m:ident : $r:ty => $v:ident $l:literal),+ $(,)?) => {
            $(pub fn $m(&self) -> Result<$r, M> {
                match self {
                    Self::$v(x) => Ok(x),
                    _ => Err(M::Syntax(concat!("expected ", $l).into())),
                }
            })+
        };
    }
    impl JsonValue {
        jv_as!(
            as_object: &BTreeMap<String, JsonValue> => Object "object",
            as_array: &[JsonValue] => Array "array",
            as_str: &str => Str "string",
        );
        pub fn as_u64_strict(&self) -> Result<u64, M> {
            match self {
                Self::IntRaw(s) | Self::Str(s) => parse_u64_decimal_strict(s),
                _ => Err(M::Syntax("expected u64".into())),
            }
        }
        pub fn as_u32_strict(&self) -> Result<u32, M> {
            let v = self.as_u64_strict()?;
            u32::try_from(v).map_err(|_| M::IntegerOverflow(format!("`{v}`>u32")))
        }
    }
    pub fn parse_u64_decimal_strict(raw: &str) -> Result<u64, M> {
        parse_strict_u64_decimal(raw.as_bytes()).map_err(|e| match e {
            StrictJsonCoreError::NegativeInteger | StrictJsonCoreError::IntegerOverflow => {
                M::IntegerOverflow(format!("`{raw}` OOB"))
            }
            _ => M::Syntax(format!("decimal `{raw}` ({e:?})")),
        })
    }
    pub fn escape_json_string(s: &str) -> String {
        let mut o = String::with_capacity(s.len().saturating_add(2));
        o.push('"');
        for ch in s.chars() {
            match ch {
                '"' => o.push_str("\\\""),
                '\\' => o.push_str("\\\\"),
                '\n' => o.push_str("\\n"),
                '\r' => o.push_str("\\r"),
                '\t' => o.push_str("\\t"),
                c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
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
                |k| M::DuplicateKey(k.to_string()),
            )
    }
    fn parse_val(cur: &mut NdjsonCursor<'_>, d: usize) -> Result<JsonValue, M> {
        use JsonValue as J;
        cur.skip_ws();
        let nd = || check_json_depth(d, MAX_STRICT_JSON_DEPTH).map_err(|_| M::DepthExceeded);
        match cur.peek().ok_or_else(|| M::Syntax("EOF".into()))? {
            b'{' => {
                let (n, mut m) = (nd()?, BTreeMap::new());
                cur.parse_object_with(n, &map_cur, |c, k| {
                    m.insert(k.to_string(), parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(J::Object(m))
            }
            b'[' => {
                let (n, mut a) = (nd()?, Vec::new());
                cur.parse_array_with(n, &map_cur, |c, _| {
                    a.push(parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(J::Array(a))
            }
            b'"' => cur
                .parse_string_cow()
                .map(|s| J::Str(s.into_owned()))
                .map_err(map_cur),
            b't' | b'f' => cur.parse_bool().map(J::Bool).map_err(map_cur),
            b'n' => cur.parse_null().map(|()| J::Null).map_err(map_cur),
            b'-' | b'0'..=b'9' => cur
                .parse_int_raw_token()
                .map(|s| J::IntRaw(s.to_string()))
                .map_err(|e| M::Syntax(format!("int: {e:?}"))),
            b => Err(M::Syntax(format!("0x{b:02x}"))),
        }
    }
    pub fn parse_strict_json(input: &str) -> Result<JsonValue, M> {
        let dup = match validate_strict_json_document(input.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            Ok(()) => false,
            Err(StrictJsonCoreError::DepthExceeded) => return Err(M::DepthExceeded),
            Err(StrictJsonCoreError::DuplicateKey) => true,
            Err(e) => return Err(M::Syntax(format!("JSON: {e:?}"))),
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
                        J::DuplicateKey(k) => Self::new($dup, alloc::format!("dup `{k}`")),
                        J::DepthExceeded => Self::new($dep, "depth"),
                        J::IntegerOverflow(m) => Self::new($ovf, m),
                        J::Syntax(m) => Self::new($syn, m),
                    }
                }
                fn missing(k: &str, c: &str) -> Self {
                    Self::new($miss, alloc::format!("missing `{k}` in {c}"))
                }
                fn unknown(k: &str, c: &str) -> Self {
                    Self::new($unk, alloc::format!("unknown `{k}` in {c}"))
                }
            }
        };
    }
    pub(crate) use impl_json_err_map;
    #[derive(Clone, Copy)]
    pub(crate) struct StrictObj<'a>(pub &'a BTreeMap<String, JsonValue>, pub &'a str);
    macro_rules! obj_get {
        ($($m:ident : $r:ty => $f:path),+ $(,)?) => {
            $(pub(crate) fn $m<E: JsonErrMap>(self, k: &str) -> Result<$r, E> { self.get_as(k, $f) })+
        };
    }
    impl<'a> StrictObj<'a> {
        pub(crate) fn from_val<E: JsonErrMap>(
            v: &'a JsonValue,
            allowed: &[&str],
            ctx: &'a str,
        ) -> Result<Self, E> {
            let o = Self(v.as_object().map_err(E::from_json)?, ctx);
            o.check_keys(allowed)?;
            Ok(o)
        }
        pub(crate) fn check_keys<E: JsonErrMap>(self, allowed: &[&str]) -> Result<(), E> {
            check_allowed_keys(self.0.keys(), allowed, |k| E::unknown(k, self.1))
        }
        pub(crate) fn req<E: JsonErrMap>(self, k: &str) -> Result<&'a JsonValue, E> {
            self.0.get(k).ok_or_else(|| E::missing(k, self.1))
        }
        pub(crate) fn get_as<T, E: JsonErrMap>(
            self,
            k: &str,
            f: fn(&'a JsonValue) -> Result<T, M>,
        ) -> Result<T, E> {
            f(self.req(k)?).map_err(E::from_json)
        }
        obj_get!(
            str_ref: &'a str => JsonValue::as_str,
            u64: u64 => JsonValue::as_u64_strict,
            u32: u32 => JsonValue::as_u32_strict,
            arr: &'a [JsonValue] => JsonValue::as_array,
        );
        pub(crate) fn string<E: JsonErrMap>(self, k: &str) -> Result<String, E> {
            self.str_ref(k).map(str::to_string)
        }
        pub(crate) fn opt_with<T, E: JsonErrMap>(
            self,
            k: &str,
            f: fn(&JsonValue) -> Result<T, E>,
        ) -> Result<Option<T>, E> {
            match self.0.get(k) {
                None | Some(JsonValue::Null) => Ok(None),
                Some(v) => Ok(Some(f(v)?)),
            }
        }
    }
}
impl_json_err_map!(
    WE,
    dup: E_WITNESS_DUPLICATE_FIELD,
    depth: E_WITNESS_INVALID_VALUE,
    ovf: E_WITNESS_INVALID_VALUE,
    syn: E_WITNESS_INVALID_VALUE,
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
fn w_opt<T>(out: &mut String, lbl: &str, opt: &Option<T>, f: fn(&T, &mut String)) {
    out.push_str(lbl);
    match opt {
        None => out.push_str("null"),
        Some(v) => f(v, out),
    }
}
fn chk_schema(s: &str) -> Result<(), WE> {
    ensure!(
        s == WITNESS_ENVELOPE_SCHEMA_V1,
        werr_e(E_WITNESS_UNSUPPORTED_VERSION, format!("schema `{s}`"))
    );
    Ok(())
}
fn chk_ne(s: &str, m: &'static str) -> Result<(), WE> {
    ensure!(!s.is_empty(), werr_e(E_WITNESS_INVALID_VALUE, m));
    Ok(())
}
fn obj<'a>(v: &'a JsonValue, ks: &[&str], ctx: &'a str) -> Result<StrictObj<'a>, WE> {
    StrictObj::from_val(v, ks, ctx)
}
fn p_arr<T>(
    o: StrictObj<'_>,
    k: &str,
    f: impl Fn(&JsonValue) -> Result<T, WE>,
) -> Result<Vec<T>, WE> {
    o.arr(k)?.iter().map(f).collect()
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotLocationKind {
    Reg(String),
    Stack { rbp_offset: u32 },
    Const(u64),
    Folded,
    Dead,
}
use SlotLocationKind as SL;
pub_structs! {
    pub struct SlotWitnessEntry {
        slot: u32,
        location: SlotLocationKind,
    }
    pub struct AllocationWitness {
        frame_bytes: u64,
        saved_callee_regs: Vec<String>,
        slots: Vec<SlotWitnessEntry>,
    }
    pub struct RewriteSite {
        offset: u64,
        original_len: u32,
        rewritten_len: u32,
        rule_id: String,
    }
    pub struct RewriteWitness {
        pass_name: String,
        rewritten_sites: Vec<RewriteSite>,
    }
    pub struct CalleeDependencyEntry {
        symbol: String,
        artifact_blake3_hex: String,
        call_offset: u64,
    }
    pub struct DependencyWitness {
        callees: Vec<CalleeDependencyEntry>,
    }
    pub struct FragmentLayoutEntry {
        offset: u64,
        len: u64,
        jump_targets: Vec<u64>,
    }
    pub struct LayoutWitness {
        text_bytes: u64,
        epilogue_offset: u64,
        fragments: Vec<FragmentLayoutEntry>,
    }
    pub struct WitnessEnvelopeV1 {
        schema: String,
        allocation: Option<AllocationWitness>,
        rewrite: Option<RewriteWitness>,
        dependency: Option<DependencyWitness>,
        layout: Option<LayoutWitness>,
    }
}
impl WitnessEnvelopeV1 {
    pub fn new(
        allocation: Option<AllocationWitness>,
        rewrite: Option<RewriteWitness>,
        dependency: Option<DependencyWitness>,
        layout: Option<LayoutWitness>,
    ) -> Self {
        Self {
            schema: WITNESS_ENVELOPE_SCHEMA_V1.to_string(),
            allocation,
            rewrite,
            dependency,
            layout,
        }
    }
    pub fn validate(&self) -> Result<(), WE> {
        let Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        } = self;
        chk_schema(schema)?;
        if let Some(a) = allocation {
            a.saved_callee_regs
                .iter()
                .try_for_each(|r| chk_ne(r, "empty reg"))?;
            a.slots.iter().try_for_each(|e| match e.location {
                SL::Reg(ref r) => chk_ne(r, "empty slot reg"),
                _ => Ok(()),
            })?;
        }
        if let Some(rw) = rewrite {
            chk_ne(&rw.pass_name, "empty pass")?;
            rw.rewritten_sites
                .iter()
                .try_for_each(|s| chk_ne(&s.rule_id, "empty rule"))?;
        }
        if let Some(d) = dependency {
            ensure!(
                d.callees
                    .iter()
                    .all(|c| !c.symbol.is_empty() && c.artifact_blake3_hex.len() == 64),
                werr_e(E_WITNESS_INVALID_VALUE, "callee")
            );
        }
        if let Some(l) = layout {
            ensure!(
                l.fragments.iter().all(|f| f.len != 0),
                werr_e(E_WITNESS_INVALID_VALUE, "zero frag")
            );
        }
        Ok(())
    }
    pub fn digest_blake3(&self) -> Result<[u8; 32], WE> {
        self.validate()?;
        Ok(H::dom(WITNESS_ENVELOPE_DIGEST_DOMAIN)
            .ls(&self.to_canonical_json())
            .fin())
    }
    pub fn to_canonical_json(&self) -> String {
        let Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        } = self;
        let mut o = format!("{{\"schema\":{}", esc(schema));
        w_opt(&mut o, ",\"allocation\":", allocation, w_alloc);
        w_opt(&mut o, ",\"rewrite\":", rewrite, w_rw);
        w_opt(&mut o, ",\"dependency\":", dependency, w_dep);
        w_opt(&mut o, ",\"layout\":", layout, w_lay);
        o.push('}');
        o
    }
    pub fn from_strict_json(raw: &str) -> Result<Self, WE> {
        let root = parse_strict_json(raw).map_err(WE::from_json)?;
        let o = obj(
            &root,
            &["schema", "allocation", "rewrite", "dependency", "layout"],
            "envelope",
        )?;
        let schema = o.string("schema")?;
        chk_schema(&schema)?;
        let env = Self {
            schema,
            allocation: o.opt_with("allocation", p_alloc)?,
            rewrite: o.opt_with("rewrite", p_rw)?,
            dependency: o.opt_with("dependency", p_dep)?,
            layout: o.opt_with("layout", p_lay)?,
        };
        env.validate()?;
        Ok(env)
    }
}
fn w_alloc(
    AllocationWitness {
        frame_bytes,
        saved_callee_regs,
        slots,
    }: &AllocationWitness,
    out: &mut String,
) {
    let _ = write!(
        out,
        "{{\"frame_bytes\":{frame_bytes},\"saved_callee_regs\":"
    );
    w_arr(saved_callee_regs, out, |r, o| o.push_str(&esc(r)));
    out.push_str(",\"slots\":");
    w_arr(slots, out, |SlotWitnessEntry { slot, location }, o| {
        let _ = write!(o, "{{\"slot\":{slot},\"kind\":");
        match location {
            SL::Reg(r) => {
                let _ = write!(o, "\"reg\",\"reg\":{}}}", esc(r));
            }
            SL::Stack { rbp_offset } => {
                let _ = write!(o, "\"stack\",\"rbp_offset\":{rbp_offset}}}");
            }
            SL::Const(v) => {
                let _ = write!(o, "\"const\",\"value\":{v}}}");
            }
            SL::Folded => o.push_str("\"folded\"}"),
            SL::Dead => o.push_str("\"dead\"}"),
        }
    });
    out.push('}');
}
fn p_alloc(val: &JsonValue) -> Result<AllocationWitness, WE> {
    let o = obj(
        val,
        &["frame_bytes", "saved_callee_regs", "slots"],
        "allocation",
    )?;
    let regs = p_arr(o, "saved_callee_regs", |i| {
        i.as_str().map(str::to_string).map_err(WE::from_json)
    })?;
    let slots = p_arr(o, "slots", |i| {
        let s = StrictObj(i.as_object().map_err(WE::from_json)?, "slot");
        let (slot, k) = (s.u32("slot")?, s.str_ref("kind")?);
        let loc = match k {
            "reg" => {
                s.check_keys(&["slot", "kind", "reg"])?;
                SL::Reg(s.string("reg")?)
            }
            "stack" => {
                s.check_keys(&["slot", "kind", "rbp_offset"])?;
                SL::Stack {
                    rbp_offset: s.u32("rbp_offset")?,
                }
            }
            "const" => {
                s.check_keys(&["slot", "kind", "value"])?;
                SL::Const(s.u64("value")?)
            }
            "folded" | "dead" => {
                s.check_keys(&["slot", "kind"])?;
                if k == "folded" {
                    SL::Folded
                } else {
                    SL::Dead
                }
            }
            x => return Err(werr_e(E_WITNESS_INVALID_VALUE, format!("slot `{x}`"))),
        };
        Ok(SlotWitnessEntry {
            slot,
            location: loc,
        })
    })?;
    Ok(AllocationWitness {
        frame_bytes: o.u64("frame_bytes")?,
        saved_callee_regs: regs,
        slots,
    })
}
fn w_rw(
    RewriteWitness {
        pass_name,
        rewritten_sites,
    }: &RewriteWitness,
    out: &mut String,
) {
    let _ = write!(
        out,
        "{{\"pass_name\":{},\"rewritten_sites\":",
        esc(pass_name)
    );
    w_arr(
        rewritten_sites,
        out,
        |RewriteSite {
             offset,
             original_len,
             rewritten_len,
             rule_id,
         },
         o| {
            let _ = write!(
                o,
                "{{\"offset\":{offset},\"original_len\":{original_len},\
                 \"rewritten_len\":{rewritten_len},\"rule_id\":{}}}",
                esc(rule_id)
            );
        },
    );
    out.push('}');
}
fn p_rw(val: &JsonValue) -> Result<RewriteWitness, WE> {
    let o = obj(val, &["pass_name", "rewritten_sites"], "rewrite")?;
    Ok(RewriteWitness {
        pass_name: o.string("pass_name")?,
        rewritten_sites: p_arr(o, "rewritten_sites", |i| {
            let s = obj(
                i,
                &["offset", "original_len", "rewritten_len", "rule_id"],
                "site",
            )?;
            Ok(RewriteSite {
                offset: s.u64("offset")?,
                original_len: s.u32("original_len")?,
                rewritten_len: s.u32("rewritten_len")?,
                rule_id: s.string("rule_id")?,
            })
        })?,
    })
}
fn w_dep(DependencyWitness { callees }: &DependencyWitness, out: &mut String) {
    out.push_str("{\"callees\":");
    w_arr(
        callees,
        out,
        |CalleeDependencyEntry {
             symbol,
             artifact_blake3_hex,
             call_offset,
         },
         o| {
            let _ = write!(
                o,
                "{{\"symbol\":{},\"artifact_blake3_hex\":{},\"call_offset\":{call_offset}}}",
                esc(symbol),
                esc(artifact_blake3_hex)
            );
        },
    );
    out.push('}');
}
fn p_dep(val: &JsonValue) -> Result<DependencyWitness, WE> {
    let o = obj(val, &["callees"], "dependency")?;
    Ok(DependencyWitness {
        callees: p_arr(o, "callees", |i| {
            let c = obj(
                i,
                &["symbol", "artifact_blake3_hex", "call_offset"],
                "callee",
            )?;
            Ok(CalleeDependencyEntry {
                symbol: c.string("symbol")?,
                artifact_blake3_hex: c.string("artifact_blake3_hex")?,
                call_offset: c.u64("call_offset")?,
            })
        })?,
    })
}
fn w_lay(
    LayoutWitness {
        text_bytes,
        epilogue_offset,
        fragments,
    }: &LayoutWitness,
    out: &mut String,
) {
    let _ = write!(
        out,
        "{{\"text_bytes\":{text_bytes},\"epilogue_offset\":{epilogue_offset},\"fragments\":"
    );
    w_arr(
        fragments,
        out,
        |FragmentLayoutEntry {
             offset,
             len,
             jump_targets,
         },
         o| {
            let _ = write!(o, "{{\"offset\":{offset},\"len\":{len},\"jump_targets\":");
            w_arr(jump_targets, o, |t, o2| {
                let _ = write!(o2, "{t}");
            });
            o.push('}');
        },
    );
    out.push('}');
}
fn p_lay(val: &JsonValue) -> Result<LayoutWitness, WE> {
    let o = obj(
        val,
        &["text_bytes", "epilogue_offset", "fragments"],
        "layout",
    )?;
    Ok(LayoutWitness {
        text_bytes: o.u64("text_bytes")?,
        epilogue_offset: o.u64("epilogue_offset")?,
        fragments: p_arr(o, "fragments", |i| {
            let f = obj(i, &["offset", "len", "jump_targets"], "fragment")?;
            Ok(FragmentLayoutEntry {
                offset: f.u64("offset")?,
                len: f.u64("len")?,
                jump_targets: p_arr(f, "jump_targets", |t| {
                    t.as_u64_strict().map_err(WE::from_json)
                })?,
            })
        })?,
    })
}
