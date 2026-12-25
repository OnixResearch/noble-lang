#![forbid(unsafe_code)]
use crate::recipe::*;
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt::Write as _;
use mini_json::*;
pub const WITNESS_ENVELOPE_SCHEMA_V1: &str = "noble-witness-envelope/v1";
pub const WITNESS_ENVELOPE_DIGEST_DOMAIN: &str = "noble-witness-envelope-digest/v1";
pub const MAX_STRICT_JSON_DEPTH: usize = 32;
pub_err_codes!(
    E_WITNESS_UNSUPPORTED_VERSION,
    E_WITNESS_DUPLICATE_FIELD,
    E_WITNESS_UNKNOWN_FIELD,
    E_WITNESS_MISSING_FIELD,
    E_WITNESS_INVALID_VALUE
);
define_coded_error!(WitnessEnvelopeError);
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
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum JsonValue {
        Null,
        Bool(bool),
        IntRaw(String),
        Str(String),
        Array(Vec<JsonValue>),
        Object(BTreeMap<String, JsonValue>),
    }
    impl JsonValue {
        pub fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, MiniJsonError> {
            match self {
                Self::Object(m) => Ok(m),
                _ => Err(MiniJsonError::Syntax("expected object".into())),
            }
        }
        pub fn as_array(&self) -> Result<&[JsonValue], MiniJsonError> {
            match self {
                Self::Array(a) => Ok(a),
                _ => Err(MiniJsonError::Syntax("expected array".into())),
            }
        }
        pub fn as_str(&self) -> Result<&str, MiniJsonError> {
            match self {
                Self::Str(s) => Ok(s.as_str()),
                _ => Err(MiniJsonError::Syntax("expected string".into())),
            }
        }
        pub fn as_u64_strict(&self) -> Result<u64, MiniJsonError> {
            match self {
                Self::IntRaw(s) | Self::Str(s) => parse_u64_decimal_strict(s),
                _ => Err(MiniJsonError::Syntax("expected u64".into())),
            }
        }
        pub fn as_u32_strict(&self) -> Result<u32, MiniJsonError> {
            let v = self.as_u64_strict()?;
            u32::try_from(v).map_err(|_| MiniJsonError::IntegerOverflow(format!("`{v}` > u32")))
        }
    }
    pub fn parse_u64_decimal_strict(raw: &str) -> Result<u64, MiniJsonError> {
        parse_strict_u64_decimal(raw.as_bytes()).map_err(|e| match e {
            StrictJsonCoreError::NegativeInteger | StrictJsonCoreError::IntegerOverflow => {
                MiniJsonError::IntegerOverflow(format!("`{raw}` OOB"))
            }
            _ => MiniJsonError::Syntax(format!("bad decimal `{raw}` ({e:?})")),
        })
    }
    pub fn escape_json_string(s: &str) -> String {
        let mut out = String::with_capacity(s.len().saturating_add(2));
        out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }
    fn map_cur(err: OptionBNoStdError) -> MiniJsonError {
        err.message
            .split("DuplicateKey: duplicate JSON key `")
            .nth(1)
            .and_then(|r| r.strip_suffix('`'))
            .map_or_else(
                || MiniJsonError::Syntax(err.message.clone()),
                |k| MiniJsonError::DuplicateKey(k.to_string()),
            )
    }
    fn parse_val(cur: &mut NdjsonCursor<'_>, d: usize) -> Result<JsonValue, MiniJsonError> {
        cur.skip_ws();
        match cur
            .peek()
            .ok_or_else(|| MiniJsonError::Syntax("unexpected EOF".into()))?
        {
            b'{' => {
                let n = check_json_depth(d, MAX_STRICT_JSON_DEPTH)
                    .map_err(|_| MiniJsonError::DepthExceeded)?;
                let mut m = BTreeMap::new();
                cur.parse_object_with(n, &map_cur, |c, k| {
                    m.insert(k.to_string(), parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(JsonValue::Object(m))
            }
            b'[' => {
                let n = check_json_depth(d, MAX_STRICT_JSON_DEPTH)
                    .map_err(|_| MiniJsonError::DepthExceeded)?;
                let mut a = Vec::new();
                cur.parse_array_with(n, &map_cur, |c, _| {
                    a.push(parse_val(c, n)?);
                    Ok(())
                })?;
                Ok(JsonValue::Array(a))
            }
            b'"' => cur
                .parse_string_cow()
                .map(|s| JsonValue::Str(s.into_owned()))
                .map_err(map_cur),
            b't' | b'f' => cur.parse_bool().map(JsonValue::Bool).map_err(map_cur),
            b'n' => cur.parse_null().map(|()| JsonValue::Null).map_err(map_cur),
            b'-' | b'0'..=b'9' => cur
                .parse_int_raw_token()
                .map(|s| JsonValue::IntRaw(s.to_string()))
                .map_err(|e| MiniJsonError::Syntax(format!("bad int: {e:?}"))),
            b => Err(MiniJsonError::Syntax(format!("unexpected 0x{b:02x}"))),
        }
    }
    pub fn parse_strict_json(input: &str) -> Result<JsonValue, MiniJsonError> {
        let dup = match validate_strict_json_document(input.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            Ok(()) => false,
            Err(StrictJsonCoreError::DepthExceeded) => return Err(MiniJsonError::DepthExceeded),
            Err(StrictJsonCoreError::DuplicateKey) => true,
            Err(e) => return Err(MiniJsonError::Syntax(format!("strict JSON: {e:?}"))),
        };
        let mut cur = NdjsonCursor::new(input, 1);
        let value = parse_val(&mut cur, 0)?;
        cur.expect_eof().map_err(map_cur)?;
        if dup {
            return Err(MiniJsonError::DuplicateKey(String::new()));
        }
        Ok(value)
    }
    pub(crate) trait JsonErrMap: Sized {
        fn from_json(err: MiniJsonError) -> Self;
        fn missing(key: &str, ctx: &str) -> Self;
        fn unknown(key: &str, ctx: &str) -> Self;
    }
    #[derive(Clone, Copy)]
    pub(crate) struct StrictObj<'a>(pub &'a BTreeMap<String, JsonValue>, pub &'a str);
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
            f: fn(&'a JsonValue) -> Result<T, MiniJsonError>,
        ) -> Result<T, E> {
            f(self.req(k)?).map_err(E::from_json)
        }
        pub(crate) fn str_ref<E: JsonErrMap>(self, k: &str) -> Result<&'a str, E> {
            self.get_as(k, JsonValue::as_str)
        }
        pub(crate) fn string<E: JsonErrMap>(self, k: &str) -> Result<String, E> {
            self.str_ref(k).map(str::to_string)
        }
        pub(crate) fn u64<E: JsonErrMap>(self, k: &str) -> Result<u64, E> {
            self.get_as(k, JsonValue::as_u64_strict)
        }
        pub(crate) fn u32<E: JsonErrMap>(self, k: &str) -> Result<u32, E> {
            self.get_as(k, JsonValue::as_u32_strict)
        }
        pub(crate) fn arr<E: JsonErrMap>(self, k: &str) -> Result<&'a [JsonValue], E> {
            self.get_as(k, JsonValue::as_array)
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
impl JsonErrMap for WitnessEnvelopeError {
    fn from_json(err: MiniJsonError) -> Self {
        match err {
            MiniJsonError::DuplicateKey(k) => {
                Self::new(E_WITNESS_DUPLICATE_FIELD, format!("dup field `{k}`"))
            }
            MiniJsonError::DepthExceeded => {
                Self::new(E_WITNESS_INVALID_VALUE, "JSON depth exceeded")
            }
            MiniJsonError::IntegerOverflow(m) | MiniJsonError::Syntax(m) => {
                Self::new(E_WITNESS_INVALID_VALUE, m)
            }
        }
    }
    fn missing(k: &str, ctx: &str) -> Self {
        Self::new(E_WITNESS_MISSING_FIELD, format!("missing `{k}` in {ctx}"))
    }
    fn unknown(k: &str, ctx: &str) -> Self {
        Self::new(E_WITNESS_UNKNOWN_FIELD, format!("unknown `{k}` in {ctx}"))
    }
}
fn w_arr<T>(items: &[T], out: &mut String, mut f: impl FnMut(&T, &mut String)) {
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
fn check_schema(s: &str) -> Result<(), WitnessEnvelopeError> {
    ensure!(
        s == WITNESS_ENVELOPE_SCHEMA_V1,
        WitnessEnvelopeError::new(E_WITNESS_UNSUPPORTED_VERSION, format!("bad schema `{s}`"))
    );
    Ok(())
}
fn check_ne(s: &str, msg: &'static str) -> Result<(), WitnessEnvelopeError> {
    ensure!(
        !s.is_empty(),
        WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, msg)
    );
    Ok(())
}
fn parse_arr<T>(
    o: StrictObj<'_>,
    k: &str,
    f: impl Fn(&JsonValue) -> Result<T, WitnessEnvelopeError>,
) -> Result<Vec<T>, WitnessEnvelopeError> {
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotWitnessEntry {
    pub slot: u32,
    pub location: SlotLocationKind,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllocationWitness {
    pub frame_bytes: u64,
    pub saved_callee_regs: Vec<String>,
    pub slots: Vec<SlotWitnessEntry>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteSite {
    pub offset: u64,
    pub original_len: u32,
    pub rewritten_len: u32,
    pub rule_id: String,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteWitness {
    pub pass_name: String,
    pub rewritten_sites: Vec<RewriteSite>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeDependencyEntry {
    pub symbol: String,
    pub artifact_blake3_hex: String,
    pub call_offset: u64,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DependencyWitness {
    pub callees: Vec<CalleeDependencyEntry>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FragmentLayoutEntry {
    pub offset: u64,
    pub len: u64,
    pub jump_targets: Vec<u64>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutWitness {
    pub text_bytes: u64,
    pub epilogue_offset: u64,
    pub fragments: Vec<FragmentLayoutEntry>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessEnvelopeV1 {
    pub schema: String,
    pub allocation: Option<AllocationWitness>,
    pub rewrite: Option<RewriteWitness>,
    pub dependency: Option<DependencyWitness>,
    pub layout: Option<LayoutWitness>,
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
    pub fn validate(&self) -> Result<(), WitnessEnvelopeError> {
        let Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        } = self;
        check_schema(schema)?;
        if let Some(a) = allocation {
            for r in &a.saved_callee_regs {
                check_ne(r, "empty saved_callee_regs")?;
            }
            for e in &a.slots {
                if let SlotLocationKind::Reg(ref reg) = e.location {
                    check_ne(reg, "empty slot reg")?;
                }
            }
        }
        if let Some(rw) = rewrite {
            check_ne(&rw.pass_name, "empty pass_name")?;
            for s in &rw.rewritten_sites {
                check_ne(&s.rule_id, "empty rule_id")?;
            }
        }
        if let Some(dep) = dependency {
            ensure!(
                dep.callees
                    .iter()
                    .all(|c| !c.symbol.is_empty() && c.artifact_blake3_hex.len() == 64),
                WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "bad callee entry")
            );
        }
        if let Some(lay) = layout {
            ensure!(
                lay.fragments.iter().all(|f| f.len != 0),
                WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "zero fragment")
            );
        }
        Ok(())
    }
    pub fn digest_blake3(&self) -> Result<[u8; 32], WitnessEnvelopeError> {
        self.validate()?;
        let mut h = hash_domain(WITNESS_ENVELOPE_DIGEST_DOMAIN);
        hash_len_str(&mut h, &self.to_canonical_json());
        Ok(*h.finalize().as_bytes())
    }
    pub fn to_canonical_json(&self) -> String {
        let Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        } = self;
        let mut out = format!("{{\"schema\":{}", escape_json_string(schema));
        w_opt(&mut out, ",\"allocation\":", allocation, write_alloc);
        w_opt(&mut out, ",\"rewrite\":", rewrite, write_rw);
        w_opt(&mut out, ",\"dependency\":", dependency, write_dep);
        w_opt(&mut out, ",\"layout\":", layout, write_lay);
        out.push('}');
        out
    }
    pub fn from_strict_json(raw: &str) -> Result<Self, WitnessEnvelopeError> {
        let root = parse_strict_json(raw).map_err(WitnessEnvelopeError::from_json)?;
        let o = StrictObj::from_val(
            &root,
            &["schema", "allocation", "rewrite", "dependency", "layout"],
            "witness envelope",
        )?;
        let schema = o.string("schema")?;
        check_schema(&schema)?;
        let env = Self {
            schema,
            allocation: o.opt_with("allocation", parse_alloc)?,
            rewrite: o.opt_with("rewrite", parse_rw)?,
            dependency: o.opt_with("dependency", parse_dep)?,
            layout: o.opt_with("layout", parse_lay)?,
        };
        env.validate()?;
        Ok(env)
    }
}
fn write_alloc(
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
    w_arr(saved_callee_regs, out, |r, o| {
        o.push_str(&escape_json_string(r))
    });
    out.push_str(",\"slots\":");
    w_arr(slots, out, |SlotWitnessEntry { slot, location }, o| {
        let _ = write!(o, "{{\"slot\":{slot},\"kind\":");
        match location {
            SlotLocationKind::Reg(r) => {
                let _ = write!(o, "\"reg\",\"reg\":{}}}", escape_json_string(r));
            }
            SlotLocationKind::Stack { rbp_offset } => {
                let _ = write!(o, "\"stack\",\"rbp_offset\":{rbp_offset}}}");
            }
            SlotLocationKind::Const(v) => {
                let _ = write!(o, "\"const\",\"value\":{v}}}");
            }
            SlotLocationKind::Folded => o.push_str("\"folded\"}"),
            SlotLocationKind::Dead => o.push_str("\"dead\"}"),
        }
    });
    out.push('}');
}
fn parse_alloc(val: &JsonValue) -> Result<AllocationWitness, WitnessEnvelopeError> {
    let o = StrictObj::from_val(
        val,
        &["frame_bytes", "saved_callee_regs", "slots"],
        "allocation",
    )?;
    let saved_callee_regs = parse_arr(o, "saved_callee_regs", |i| {
        i.as_str()
            .map(str::to_string)
            .map_err(WitnessEnvelopeError::from_json)
    })?;
    let slots = parse_arr(o, "slots", |item| {
        let s = StrictObj(
            item.as_object().map_err(WitnessEnvelopeError::from_json)?,
            "slot",
        );
        let (slot, kind) = (s.u32("slot")?, s.str_ref("kind")?);
        let location = match kind {
            "reg" => {
                s.check_keys(&["slot", "kind", "reg"])?;
                SlotLocationKind::Reg(s.string("reg")?)
            }
            "stack" => {
                s.check_keys(&["slot", "kind", "rbp_offset"])?;
                SlotLocationKind::Stack {
                    rbp_offset: s.u32("rbp_offset")?,
                }
            }
            "const" => {
                s.check_keys(&["slot", "kind", "value"])?;
                SlotLocationKind::Const(s.u64("value")?)
            }
            "folded" | "dead" => {
                s.check_keys(&["slot", "kind"])?;
                if kind == "folded" {
                    SlotLocationKind::Folded
                } else {
                    SlotLocationKind::Dead
                }
            }
            other => {
                return Err(WitnessEnvelopeError::new(
                    E_WITNESS_INVALID_VALUE,
                    format!("bad slot kind `{other}`"),
                ))
            }
        };
        Ok(SlotWitnessEntry { slot, location })
    })?;
    Ok(AllocationWitness {
        frame_bytes: o.u64("frame_bytes")?,
        saved_callee_regs,
        slots,
    })
}
fn write_rw(
    RewriteWitness {
        pass_name,
        rewritten_sites,
    }: &RewriteWitness,
    out: &mut String,
) {
    let _ = write!(
        out,
        "{{\"pass_name\":{},\"rewritten_sites\":",
        escape_json_string(pass_name)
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
                escape_json_string(rule_id)
            );
        },
    );
    out.push('}');
}
fn parse_rw(val: &JsonValue) -> Result<RewriteWitness, WitnessEnvelopeError> {
    let o = StrictObj::from_val(val, &["pass_name", "rewritten_sites"], "rewrite")?;
    Ok(RewriteWitness {
        pass_name: o.string("pass_name")?,
        rewritten_sites: parse_arr(o, "rewritten_sites", |i| {
            let s = StrictObj::from_val(
                i,
                &["offset", "original_len", "rewritten_len", "rule_id"],
                "rewrite site",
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
fn write_dep(DependencyWitness { callees }: &DependencyWitness, out: &mut String) {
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
                escape_json_string(symbol),
                escape_json_string(artifact_blake3_hex)
            );
        },
    );
    out.push('}');
}
fn parse_dep(val: &JsonValue) -> Result<DependencyWitness, WitnessEnvelopeError> {
    let o = StrictObj::from_val(val, &["callees"], "dependency")?;
    Ok(DependencyWitness {
        callees: parse_arr(o, "callees", |i| {
            let c = StrictObj::from_val(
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
fn write_lay(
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
fn parse_lay(val: &JsonValue) -> Result<LayoutWitness, WitnessEnvelopeError> {
    let o = StrictObj::from_val(
        val,
        &["text_bytes", "epilogue_offset", "fragments"],
        "layout",
    )?;
    Ok(LayoutWitness {
        text_bytes: o.u64("text_bytes")?,
        epilogue_offset: o.u64("epilogue_offset")?,
        fragments: parse_arr(o, "fragments", |i| {
            let f = StrictObj::from_val(i, &["offset", "len", "jump_targets"], "fragment")?;
            Ok(FragmentLayoutEntry {
                offset: f.u64("offset")?,
                len: f.u64("len")?,
                jump_targets: parse_arr(f, "jump_targets", |t| {
                    t.as_u64_strict().map_err(WitnessEnvelopeError::from_json)
                })?,
            })
        })?,
    })
}
