#![forbid(unsafe_code)]
//! Versioned Witness Envelope (`noble-witness-envelope/v1`) and zero-dependency
//! `#![no_std]` strict JSON codec for untrusted compiler hint sections.

use alloc::{collections::BTreeMap, format, string::{String, ToString}, vec::Vec};
use core::fmt::Write as _;

use crate::recipe::{define_coded_error, hash_domain, hash_len_str};

pub const WITNESS_ENVELOPE_SCHEMA_V1: &str = "noble-witness-envelope/v1";
pub const WITNESS_ENVELOPE_DIGEST_DOMAIN: &str = "noble-witness-envelope-digest/v1";
pub const MAX_STRICT_JSON_DEPTH: usize = 32;

pub const E_WITNESS_UNSUPPORTED_VERSION: &str = "E_WITNESS_UNSUPPORTED_VERSION";
pub const E_WITNESS_DUPLICATE_FIELD: &str = "E_WITNESS_DUPLICATE_FIELD";
pub const E_WITNESS_UNKNOWN_FIELD: &str = "E_WITNESS_UNKNOWN_FIELD";
pub const E_WITNESS_MISSING_FIELD: &str = "E_WITNESS_MISSING_FIELD";
pub const E_WITNESS_INVALID_VALUE: &str = "E_WITNESS_INVALID_VALUE";

define_coded_error!(WitnessEnvelopeError);

pub mod mini_json {
    use alloc::{collections::BTreeMap, format, string::{String, ToString}, vec::Vec};
    use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
        check_json_depth, parse_strict_u64_decimal, validate_strict_json_document,
        StrictJsonCoreError,
    };
    use crate::option_b_dag::{NdjsonCursor, OptionBNoStdError};
    use super::MAX_STRICT_JSON_DEPTH;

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
            match self { Self::Object(m) => Ok(m), _ => Err(MiniJsonError::Syntax("expected JSON object".to_string())) }
        }
        pub fn as_array(&self) -> Result<&[JsonValue], MiniJsonError> {
            match self { Self::Array(a) => Ok(a), _ => Err(MiniJsonError::Syntax("expected JSON array".to_string())) }
        }
        pub fn as_str(&self) -> Result<&str, MiniJsonError> {
            match self { Self::Str(s) => Ok(s.as_str()), _ => Err(MiniJsonError::Syntax("expected JSON string".to_string())) }
        }
        pub fn as_u64_strict(&self) -> Result<u64, MiniJsonError> {
            match self {
                Self::IntRaw(s) | Self::Str(s) => parse_u64_decimal_strict(s),
                _ => Err(MiniJsonError::Syntax("expected unsigned 64-bit integer".to_string())),
            }
        }
        pub fn as_u32_strict(&self) -> Result<u32, MiniJsonError> {
            let v = self.as_u64_strict()?;
            u32::try_from(v).map_err(|_| MiniJsonError::IntegerOverflow(format!("value `{v}` exceeds u32::MAX")))
        }
    }

    pub fn parse_u64_decimal_strict(raw: &str) -> Result<u64, MiniJsonError> {
        parse_strict_u64_decimal(raw.as_bytes()).map_err(|err| match err {
            StrictJsonCoreError::EmptyNumber => MiniJsonError::Syntax("empty integer literal".to_string()),
            StrictJsonCoreError::NegativeInteger => MiniJsonError::IntegerOverflow(format!("negative integer `{raw}` is outside unsigned u64 range")),
            StrictJsonCoreError::LeadingZeroNumber => MiniJsonError::Syntax(format!("non-canonical leading-zero integer `{raw}` forbidden in strict RFC 8259 JSON")),
            StrictJsonCoreError::IntegerOverflow => MiniJsonError::IntegerOverflow(format!("integer `{raw}` overflows u64::MAX")),
            _ => MiniJsonError::Syntax(format!("invalid unsigned decimal integer `{raw}`")),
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

    fn map_cursor_err(err: OptionBNoStdError) -> MiniJsonError {
        if let Some(key) = err.message.split("DuplicateKey: duplicate JSON key `").nth(1).and_then(|r| r.strip_suffix('`')) {
            return MiniJsonError::DuplicateKey(key.to_string());
        }
        MiniJsonError::Syntax(err.message)
    }

    fn parse_cursor_value(cur: &mut NdjsonCursor<'_>, depth: usize) -> Result<JsonValue, MiniJsonError> {
        cur.skip_ws();
        let b = cur.peek().ok_or_else(|| MiniJsonError::Syntax("unexpected EOF".to_string()))?;
        match b {
            b'{' => {
                let next = check_json_depth(depth, MAX_STRICT_JSON_DEPTH).map_err(|_| MiniJsonError::DepthExceeded)?;
                let mut map = BTreeMap::new();
                cur.parse_object_with(next, &map_cursor_err, |c, k| {
                    map.insert(k.to_string(), parse_cursor_value(c, next)?);
                    Ok(())
                })?;
                Ok(JsonValue::Object(map))
            }
            b'[' => {
                let next = check_json_depth(depth, MAX_STRICT_JSON_DEPTH).map_err(|_| MiniJsonError::DepthExceeded)?;
                let mut items = Vec::new();
                cur.parse_array_with(next, &map_cursor_err, |c, _| {
                    items.push(parse_cursor_value(c, next)?);
                    Ok(())
                })?;
                Ok(JsonValue::Array(items))
            }
            b'"' => cur.parse_string_cow().map(|s| JsonValue::Str(s.into_owned())).map_err(map_cursor_err),
            b't' | b'f' => cur.parse_bool().map(JsonValue::Bool).map_err(map_cursor_err),
            b'n' => cur.parse_null().map(|()| JsonValue::Null).map_err(map_cursor_err),
            b'-' | b'0'..=b'9' => cur.parse_int_raw_token().map(|s| JsonValue::IntRaw(s.to_string())).map_err(|err| match err {
                StrictJsonCoreError::LeadingZeroNumber => MiniJsonError::Syntax("non-canonical leading-zero integer forbidden in strict RFC 8259 JSON".to_string()),
                StrictJsonCoreError::FloatForbidden => MiniJsonError::Syntax("floating-point numbers are forbidden in exact TCB JSON".to_string()),
                _ => MiniJsonError::Syntax("expected digits in number".to_string()),
            }),
            other => Err(MiniJsonError::Syntax(format!("unexpected byte 0x{other:02x}"))),
        }
    }

    pub fn parse_strict_json(input: &str) -> Result<JsonValue, MiniJsonError> {
        let mut saw_verus_dup = false;
        match validate_strict_json_document(input.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            Ok(()) => {}
            Err(StrictJsonCoreError::DepthExceeded) => return Err(MiniJsonError::DepthExceeded),
            Err(StrictJsonCoreError::DuplicateKey) => saw_verus_dup = true,
            Err(err) => return Err(MiniJsonError::Syntax(format!("strict JSON verification failed: {err:?}"))),
        }
        let mut cur = NdjsonCursor::new(input, 1);
        let value = parse_cursor_value(&mut cur, 0)?;
        cur.expect_eof().map_err(map_cursor_err)?;
        if saw_verus_dup {
            return Err(MiniJsonError::DuplicateKey(String::new()));
        }
        Ok(value)
    }
}

use mini_json::{escape_json_string, parse_strict_json, JsonValue, MiniJsonError};

fn map_json_err(err: MiniJsonError) -> WitnessEnvelopeError {
    match err {
        MiniJsonError::DuplicateKey(k) => WitnessEnvelopeError::new(E_WITNESS_DUPLICATE_FIELD, format!("duplicate JSON field `{k}` in witness envelope")),
        MiniJsonError::DepthExceeded => WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "witness envelope exceeded maximum JSON nesting depth"),
        MiniJsonError::IntegerOverflow(msg) | MiniJsonError::Syntax(msg) => WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, msg),
    }
}

fn as_checked_obj<'a>(val: &'a JsonValue, allowed: &[&str], ctx: &str) -> Result<&'a BTreeMap<String, JsonValue>, WitnessEnvelopeError> {
    let obj = val.as_object().map_err(map_json_err)?;
    reject_unknown_keys(obj, allowed, ctx)?;
    Ok(obj)
}

fn reject_unknown_keys(obj: &BTreeMap<String, JsonValue>, allowed: &[&str], ctx: &str) -> Result<(), WitnessEnvelopeError> {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(WitnessEnvelopeError::new(E_WITNESS_UNKNOWN_FIELD, format!("unknown field `{key}` in {ctx}")));
        }
    }
    Ok(())
}

fn req_val<'a>(obj: &'a BTreeMap<String, JsonValue>, key: &str, ctx: &str) -> Result<&'a JsonValue, WitnessEnvelopeError> {
    obj.get(key).ok_or_else(|| WitnessEnvelopeError::new(E_WITNESS_MISSING_FIELD, format!("missing required field `{key}` in {ctx}")))
}
fn req_str(obj: &BTreeMap<String, JsonValue>, key: &str, ctx: &str) -> Result<String, WitnessEnvelopeError> {
    req_val(obj, key, ctx)?.as_str().map(str::to_string).map_err(map_json_err)
}
fn req_u64(obj: &BTreeMap<String, JsonValue>, key: &str, ctx: &str) -> Result<u64, WitnessEnvelopeError> {
    req_val(obj, key, ctx)?.as_u64_strict().map_err(map_json_err)
}
fn req_u32(obj: &BTreeMap<String, JsonValue>, key: &str, ctx: &str) -> Result<u32, WitnessEnvelopeError> {
    req_val(obj, key, ctx)?.as_u32_strict().map_err(map_json_err)
}
fn req_arr<'a>(obj: &'a BTreeMap<String, JsonValue>, key: &str, ctx: &str) -> Result<&'a [JsonValue], WitnessEnvelopeError> {
    req_val(obj, key, ctx)?.as_array().map_err(map_json_err)
}
fn opt_section<T>(obj: &BTreeMap<String, JsonValue>, key: &str, f: fn(&JsonValue) -> Result<T, WitnessEnvelopeError>) -> Result<Option<T>, WitnessEnvelopeError> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => Ok(Some(f(v)?)),
    }
}

fn write_json_array<T>(items: &[T], out: &mut String, mut write_item: impl FnMut(&T, &mut String)) {
    out.push('[');
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 { out.push(','); }
        write_item(item, out);
    }
    out.push(']');
}

fn write_opt_section<T>(out: &mut String, label: &str, opt: &Option<T>, f: fn(&T, &mut String)) {
    out.push_str(label);
    match opt {
        None => out.push_str("null"),
        Some(v) => f(v, out),
    }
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
pub struct SlotWitnessEntry { pub slot: u32, pub location: SlotLocationKind }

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
pub struct RewriteWitness { pub pass_name: String, pub rewritten_sites: Vec<RewriteSite> }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeDependencyEntry {
    pub symbol: String,
    pub artifact_blake3_hex: String,
    pub call_offset: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DependencyWitness { pub callees: Vec<CalleeDependencyEntry> }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FragmentLayoutEntry { pub offset: u64, pub len: u64, pub jump_targets: Vec<u64> }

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

fn check_non_empty(s: &str, msg: &'static str) -> Result<(), WitnessEnvelopeError> {
    if s.is_empty() { Err(WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, msg)) } else { Ok(()) }
}

impl WitnessEnvelopeV1 {
    pub fn new(
        allocation: Option<AllocationWitness>,
        rewrite: Option<RewriteWitness>,
        dependency: Option<DependencyWitness>,
        layout: Option<LayoutWitness>,
    ) -> Self {
        Self { schema: WITNESS_ENVELOPE_SCHEMA_V1.to_string(), allocation, rewrite, dependency, layout }
    }

    pub fn validate(&self) -> Result<(), WitnessEnvelopeError> {
        let Self { schema, allocation, rewrite, dependency, layout } = self;
        if schema != WITNESS_ENVELOPE_SCHEMA_V1 {
            return Err(WitnessEnvelopeError::new(
                E_WITNESS_UNSUPPORTED_VERSION,
                format!("unsupported witness envelope schema `{schema}` (expected `{WITNESS_ENVELOPE_SCHEMA_V1}`)"),
            ));
        }
        if let Some(alloc) = allocation {
            for r in &alloc.saved_callee_regs { check_non_empty(r, "empty register name in allocation.saved_callee_regs")?; }
            for entry in &alloc.slots {
                if let SlotLocationKind::Reg(ref reg) = entry.location {
                    check_non_empty(reg, "empty register name in allocation.slots")?;
                }
            }
        }
        if let Some(rw) = rewrite {
            check_non_empty(&rw.pass_name, "empty pass_name in rewrite witness")?;
            for s in &rw.rewritten_sites { check_non_empty(&s.rule_id, "empty rule_id in rewrite.rewritten_sites")?; }
        }
        if let Some(dep) = dependency {
            for c in &dep.callees {
                if c.symbol.is_empty() || c.artifact_blake3_hex.len() != 64 {
                    return Err(WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "invalid callee entry in dependency witness"));
                }
            }
        }
        if let Some(lay) = layout {
            if lay.fragments.iter().any(|f| f.len == 0) {
                return Err(WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "zero-length fragment in layout witness"));
            }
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
        let Self { schema, allocation, rewrite, dependency, layout } = self;
        let mut out = format!("{{\"schema\":{}", escape_json_string(schema));
        write_opt_section(&mut out, ",\"allocation\":", allocation, write_allocation_json);
        write_opt_section(&mut out, ",\"rewrite\":", rewrite, write_rewrite_json);
        write_opt_section(&mut out, ",\"dependency\":", dependency, write_dependency_json);
        write_opt_section(&mut out, ",\"layout\":", layout, write_layout_json);
        out.push('}');
        out
    }

    pub fn from_strict_json(raw: &str) -> Result<Self, WitnessEnvelopeError> {
        let root = parse_strict_json(raw).map_err(map_json_err)?;
        let obj = as_checked_obj(&root, &["schema", "allocation", "rewrite", "dependency", "layout"], "witness envelope")?;
        let schema = req_str(obj, "schema", "witness envelope")?;
        if schema != WITNESS_ENVELOPE_SCHEMA_V1 {
            return Err(WitnessEnvelopeError::new(
                E_WITNESS_UNSUPPORTED_VERSION,
                format!("unsupported witness envelope schema `{schema}` (expected `{WITNESS_ENVELOPE_SCHEMA_V1}`)"),
            ));
        }
        let env = Self {
            schema,
            allocation: opt_section(obj, "allocation", parse_allocation_json)?,
            rewrite: opt_section(obj, "rewrite", parse_rewrite_json)?,
            dependency: opt_section(obj, "dependency", parse_dependency_json)?,
            layout: opt_section(obj, "layout", parse_layout_json)?,
        };
        env.validate()?;
        Ok(env)
    }
}

fn write_allocation_json(alloc: &AllocationWitness, out: &mut String) {
    let AllocationWitness { frame_bytes, saved_callee_regs, slots } = alloc;
    let _ = write!(out, "{{\"frame_bytes\":{frame_bytes},\"saved_callee_regs\":");
    write_json_array(saved_callee_regs, out, |r, o| o.push_str(&escape_json_string(r)));
    out.push_str(",\"slots\":");
    write_json_array(slots, out, |SlotWitnessEntry { slot, location }, o| {
        let _ = write!(o, "{{\"slot\":{slot},\"kind\":");
        match location {
            SlotLocationKind::Reg(reg) => { let _ = write!(o, "\"reg\",\"reg\":{}}}", escape_json_string(reg)); }
            SlotLocationKind::Stack { rbp_offset } => { let _ = write!(o, "\"stack\",\"rbp_offset\":{rbp_offset}}}"); }
            SlotLocationKind::Const(v) => { let _ = write!(o, "\"const\",\"value\":{v}}}"); }
            SlotLocationKind::Folded => o.push_str("\"folded\"}"),
            SlotLocationKind::Dead => o.push_str("\"dead\"}"),
        }
    });
    out.push('}');
}

fn parse_allocation_json(val: &JsonValue) -> Result<AllocationWitness, WitnessEnvelopeError> {
    let obj = as_checked_obj(val, &["frame_bytes", "saved_callee_regs", "slots"], "allocation witness")?;
    let frame_bytes = req_u64(obj, "frame_bytes", "allocation witness")?;
    let saved_callee_regs = req_arr(obj, "saved_callee_regs", "allocation witness")?
        .iter().map(|i| i.as_str().map(str::to_string).map_err(map_json_err)).collect::<Result<Vec<_>, _>>()?;
    let slots = req_arr(obj, "slots", "allocation witness")?.iter().map(|item| {
        let sobj = item.as_object().map_err(map_json_err)?;
        let slot = req_u32(sobj, "slot", "allocation slot")?;
        let location = match req_str(sobj, "kind", "allocation slot")?.as_str() {
            "reg" => { reject_unknown_keys(sobj, &["slot", "kind", "reg"], "allocation slot (reg)")?; SlotLocationKind::Reg(req_str(sobj, "reg", "allocation slot (reg)")?) }
            "stack" => { reject_unknown_keys(sobj, &["slot", "kind", "rbp_offset"], "allocation slot (stack)")?; SlotLocationKind::Stack { rbp_offset: req_u32(sobj, "rbp_offset", "allocation slot (stack)")? } }
            "const" => { reject_unknown_keys(sobj, &["slot", "kind", "value"], "allocation slot (const)")?; SlotLocationKind::Const(req_u64(sobj, "value", "allocation slot (const)")?) }
            "folded" => { reject_unknown_keys(sobj, &["slot", "kind"], "allocation slot (folded)")?; SlotLocationKind::Folded }
            "dead" => { reject_unknown_keys(sobj, &["slot", "kind"], "allocation slot (dead)")?; SlotLocationKind::Dead }
            other => return Err(WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, format!("unknown slot location kind `{other}`"))),
        };
        Ok(SlotWitnessEntry { slot, location })
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(AllocationWitness { frame_bytes, saved_callee_regs, slots })
}

fn write_rewrite_json(rw: &RewriteWitness, out: &mut String) {
    let RewriteWitness { pass_name, rewritten_sites } = rw;
    let _ = write!(out, "{{\"pass_name\":{},\"rewritten_sites\":", escape_json_string(pass_name));
    write_json_array(rewritten_sites, out, |RewriteSite { offset, original_len, rewritten_len, rule_id }, o| {
        let _ = write!(o, "{{\"offset\":{offset},\"original_len\":{original_len},\"rewritten_len\":{rewritten_len},\"rule_id\":{}}}", escape_json_string(rule_id));
    });
    out.push('}');
}

fn parse_rewrite_json(val: &JsonValue) -> Result<RewriteWitness, WitnessEnvelopeError> {
    let obj = as_checked_obj(val, &["pass_name", "rewritten_sites"], "rewrite witness")?;
    let pass_name = req_str(obj, "pass_name", "rewrite witness")?;
    let rewritten_sites = req_arr(obj, "rewritten_sites", "rewrite witness")?.iter().map(|item| {
        let sobj = as_checked_obj(item, &["offset", "original_len", "rewritten_len", "rule_id"], "rewrite site")?;
        Ok(RewriteSite {
            offset: req_u64(sobj, "offset", "rewrite site")?,
            original_len: req_u32(sobj, "original_len", "rewrite site")?,
            rewritten_len: req_u32(sobj, "rewritten_len", "rewrite site")?,
            rule_id: req_str(sobj, "rule_id", "rewrite site")?,
        })
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(RewriteWitness { pass_name, rewritten_sites })
}

fn write_dependency_json(dep: &DependencyWitness, out: &mut String) {
    let DependencyWitness { callees } = dep;
    out.push_str("{\"callees\":");
    write_json_array(callees, out, |CalleeDependencyEntry { symbol, artifact_blake3_hex, call_offset }, o| {
        let _ = write!(o, "{{\"symbol\":{},\"artifact_blake3_hex\":{},\"call_offset\":{call_offset}}}", escape_json_string(symbol), escape_json_string(artifact_blake3_hex));
    });
    out.push('}');
}

fn parse_dependency_json(val: &JsonValue) -> Result<DependencyWitness, WitnessEnvelopeError> {
    let obj = as_checked_obj(val, &["callees"], "dependency witness")?;
    let callees = req_arr(obj, "callees", "dependency witness")?.iter().map(|item| {
        let cobj = as_checked_obj(item, &["symbol", "artifact_blake3_hex", "call_offset"], "callee dependency")?;
        Ok(CalleeDependencyEntry {
            symbol: req_str(cobj, "symbol", "callee dependency")?,
            artifact_blake3_hex: req_str(cobj, "artifact_blake3_hex", "callee dependency")?,
            call_offset: req_u64(cobj, "call_offset", "callee dependency")?,
        })
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(DependencyWitness { callees })
}

fn write_layout_json(lay: &LayoutWitness, out: &mut String) {
    let LayoutWitness { text_bytes, epilogue_offset, fragments } = lay;
    let _ = write!(out, "{{\"text_bytes\":{text_bytes},\"epilogue_offset\":{epilogue_offset},\"fragments\":");
    write_json_array(fragments, out, |FragmentLayoutEntry { offset, len, jump_targets }, o| {
        let _ = write!(o, "{{\"offset\":{offset},\"len\":{len},\"jump_targets\":");
        write_json_array(jump_targets, o, |tgt, o2| { let _ = write!(o2, "{tgt}"); });
        o.push('}');
    });
    out.push('}');
}

fn parse_layout_json(val: &JsonValue) -> Result<LayoutWitness, WitnessEnvelopeError> {
    let obj = as_checked_obj(val, &["text_bytes", "epilogue_offset", "fragments"], "layout witness")?;
    let text_bytes = req_u64(obj, "text_bytes", "layout witness")?;
    let epilogue_offset = req_u64(obj, "epilogue_offset", "layout witness")?;
    let fragments = req_arr(obj, "fragments", "layout witness")?.iter().map(|item| {
        let fobj = as_checked_obj(item, &["offset", "len", "jump_targets"], "layout fragment")?;
        let jump_targets = req_arr(fobj, "jump_targets", "layout fragment")?
            .iter().map(|t| t.as_u64_strict().map_err(map_json_err)).collect::<Result<Vec<_>, _>>()?;
        Ok(FragmentLayoutEntry {
            offset: req_u64(fobj, "offset", "layout fragment")?,
            len: req_u64(fobj, "len", "layout fragment")?,
            jump_targets,
        })
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(LayoutWitness { text_bytes, epilogue_offset, fragments })
}
