#![forbid(unsafe_code)]
//! Versioned Witness Envelope (`noble-witness-envelope/v1`) and zero-dependency `#![no_std]` strict JSON codec.

use alloc::{collections::BTreeMap, format, string::{String, ToString}, vec::Vec};
use core::fmt::Write as _;
use crate::recipe::{check_allowed_keys, define_coded_error, ensure, hash_domain, hash_len_str, pub_err_codes};

pub const WITNESS_ENVELOPE_SCHEMA_V1: &str = "noble-witness-envelope/v1";
pub const WITNESS_ENVELOPE_DIGEST_DOMAIN: &str = "noble-witness-envelope-digest/v1";
pub const MAX_STRICT_JSON_DEPTH: usize = 32;
pub_err_codes!(E_WITNESS_UNSUPPORTED_VERSION, E_WITNESS_DUPLICATE_FIELD, E_WITNESS_UNKNOWN_FIELD, E_WITNESS_MISSING_FIELD, E_WITNESS_INVALID_VALUE);
define_coded_error!(WitnessEnvelopeError);

pub mod mini_json {
    use alloc::{collections::BTreeMap, format, string::{String, ToString}, vec::Vec};
    use noble_pcc_elf_core::tcb_parsers::strict_json_core::{check_json_depth, parse_strict_u64_decimal, validate_strict_json_document, StrictJsonCoreError};
    use crate::option_b_dag::{NdjsonCursor, OptionBNoStdError};
    use super::MAX_STRICT_JSON_DEPTH;

    #[derive(Clone, Debug, PartialEq, Eq)] pub enum MiniJsonError { Syntax(String), DuplicateKey(String), IntegerOverflow(String), DepthExceeded }
    #[derive(Clone, Debug, PartialEq, Eq)] pub enum JsonValue { Null, Bool(bool), IntRaw(String), Str(String), Array(Vec<JsonValue>), Object(BTreeMap<String, JsonValue>) }
    impl JsonValue {
        pub fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, MiniJsonError> { match self { Self::Object(m) => Ok(m), _ => Err(MiniJsonError::Syntax("expected object".to_string())) } }
        pub fn as_array(&self) -> Result<&[JsonValue], MiniJsonError> { match self { Self::Array(a) => Ok(a), _ => Err(MiniJsonError::Syntax("expected array".to_string())) } }
        pub fn as_str(&self) -> Result<&str, MiniJsonError> { match self { Self::Str(s) => Ok(s.as_str()), _ => Err(MiniJsonError::Syntax("expected string".to_string())) } }
        pub fn as_u64_strict(&self) -> Result<u64, MiniJsonError> { match self { Self::IntRaw(s) | Self::Str(s) => parse_u64_decimal_strict(s), _ => Err(MiniJsonError::Syntax("expected u64".to_string())) } }
        pub fn as_u32_strict(&self) -> Result<u32, MiniJsonError> { let v = self.as_u64_strict()?; u32::try_from(v).map_err(|_| MiniJsonError::IntegerOverflow(format!("`{v}` > u32::MAX"))) }
    }
    pub fn parse_u64_decimal_strict(raw: &str) -> Result<u64, MiniJsonError> {
        parse_strict_u64_decimal(raw.as_bytes()).map_err(|e| match e {
            StrictJsonCoreError::NegativeInteger | StrictJsonCoreError::IntegerOverflow => MiniJsonError::IntegerOverflow(format!("`{raw}` outside u64")),
            _ => MiniJsonError::Syntax(format!("invalid decimal `{raw}` ({e:?})")),
        })
    }
    pub fn escape_json_string(s: &str) -> String {
        let mut out = String::with_capacity(s.len().saturating_add(2)); out.push('"');
        for ch in s.chars() {
            match ch { '"' => out.push_str("\\\""), '\\' => out.push_str("\\\\"), '\n' => out.push_str("\\n"), '\r' => out.push_str("\\r"), '\t' => out.push_str("\\t"), c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)), c => out.push(c) }
        }
        out.push('"'); out
    }
    fn map_cur(err: OptionBNoStdError) -> MiniJsonError {
        if let Some(k) = err.message.split("DuplicateKey: duplicate JSON key `").nth(1).and_then(|r| r.strip_suffix('`')) { return MiniJsonError::DuplicateKey(k.to_string()); }
        MiniJsonError::Syntax(err.message)
    }
    fn parse_val(cur: &mut NdjsonCursor<'_>, depth: usize) -> Result<JsonValue, MiniJsonError> {
        cur.skip_ws();
        match cur.peek().ok_or_else(|| MiniJsonError::Syntax("unexpected EOF".to_string()))? {
            b'{' => { let n = check_json_depth(depth, MAX_STRICT_JSON_DEPTH).map_err(|_| MiniJsonError::DepthExceeded)?; let mut m = BTreeMap::new(); cur.parse_object_with(n, &map_cur, |c, k| { m.insert(k.to_string(), parse_val(c, n)?); Ok(()) })?; Ok(JsonValue::Object(m)) }
            b'[' => { let n = check_json_depth(depth, MAX_STRICT_JSON_DEPTH).map_err(|_| MiniJsonError::DepthExceeded)?; let mut a = Vec::new(); cur.parse_array_with(n, &map_cur, |c, _| { a.push(parse_val(c, n)?); Ok(()) })?; Ok(JsonValue::Array(a)) }
            b'"' => cur.parse_string_cow().map(|s| JsonValue::Str(s.into_owned())).map_err(map_cur),
            b't' | b'f' => cur.parse_bool().map(JsonValue::Bool).map_err(map_cur),
            b'n' => cur.parse_null().map(|()| JsonValue::Null).map_err(map_cur),
            b'-' | b'0'..=b'9' => cur.parse_int_raw_token().map(|s| JsonValue::IntRaw(s.to_string())).map_err(|e| MiniJsonError::Syntax(format!("bad int: {e:?}"))),
            b => Err(MiniJsonError::Syntax(format!("unexpected 0x{b:02x}"))),
        }
    }
    pub fn parse_strict_json(input: &str) -> Result<JsonValue, MiniJsonError> {
        let saw_dup = match validate_strict_json_document(input.as_bytes(), MAX_STRICT_JSON_DEPTH) {
            Ok(()) => false, Err(StrictJsonCoreError::DepthExceeded) => return Err(MiniJsonError::DepthExceeded),
            Err(StrictJsonCoreError::DuplicateKey) => true, Err(e) => return Err(MiniJsonError::Syntax(format!("strict JSON failed: {e:?}"))),
        };
        let mut cur = NdjsonCursor::new(input, 1);
        let value = parse_val(&mut cur, 0)?; cur.expect_eof().map_err(map_cur)?;
        if saw_dup { return Err(MiniJsonError::DuplicateKey(String::new())); }
        Ok(value)
    }
}

use mini_json::{escape_json_string, parse_strict_json, JsonValue, MiniJsonError};
fn map_json_err(err: MiniJsonError) -> WitnessEnvelopeError {
    match err { MiniJsonError::DuplicateKey(k) => WitnessEnvelopeError::new(E_WITNESS_DUPLICATE_FIELD, format!("duplicate field `{k}`")), MiniJsonError::DepthExceeded => WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "JSON depth exceeded"), MiniJsonError::IntegerOverflow(m) | MiniJsonError::Syntax(m) => WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, m) }
}
fn reject_unknown_keys(o: &BTreeMap<String, JsonValue>, allowed: &[&str], ctx: &str) -> Result<(), WitnessEnvelopeError> { check_allowed_keys(o.keys(), allowed, |k| WitnessEnvelopeError::new(E_WITNESS_UNKNOWN_FIELD, format!("unknown `{k}` in {ctx}"))) }
fn as_obj<'a>(v: &'a JsonValue, allowed: &[&str], ctx: &str) -> Result<&'a BTreeMap<String, JsonValue>, WitnessEnvelopeError> { let o = v.as_object().map_err(map_json_err)?; reject_unknown_keys(o, allowed, ctx)?; Ok(o) }
fn req_val<'a>(o: &'a BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<&'a JsonValue, WitnessEnvelopeError> { o.get(k).ok_or_else(|| WitnessEnvelopeError::new(E_WITNESS_MISSING_FIELD, format!("missing `{k}` in {ctx}"))) }
fn req_str(o: &BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<String, WitnessEnvelopeError> { req_val(o, k, ctx)?.as_str().map(str::to_string).map_err(map_json_err) }
fn req_u64(o: &BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<u64, WitnessEnvelopeError> { req_val(o, k, ctx)?.as_u64_strict().map_err(map_json_err) }
fn req_u32(o: &BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<u32, WitnessEnvelopeError> { req_val(o, k, ctx)?.as_u32_strict().map_err(map_json_err) }
fn req_arr<'a>(o: &'a BTreeMap<String, JsonValue>, k: &str, ctx: &str) -> Result<&'a [JsonValue], WitnessEnvelopeError> { req_val(o, k, ctx)?.as_array().map_err(map_json_err) }
fn opt_sec<T>(o: &BTreeMap<String, JsonValue>, k: &str, f: fn(&JsonValue) -> Result<T, WitnessEnvelopeError>) -> Result<Option<T>, WitnessEnvelopeError> { match o.get(k) { None | Some(JsonValue::Null) => Ok(None), Some(v) => Ok(Some(f(v)?)) } }
fn w_arr<T>(items: &[T], out: &mut String, mut f: impl FnMut(&T, &mut String)) { out.push('['); for (i, x) in items.iter().enumerate() { if i > 0 { out.push(','); } f(x, out); } out.push(']'); }
fn w_opt<T>(out: &mut String, lbl: &str, opt: &Option<T>, f: fn(&T, &mut String)) { out.push_str(lbl); match opt { None => out.push_str("null"), Some(v) => f(v, out) } }

#[derive(Clone, Debug, PartialEq, Eq)] pub enum SlotLocationKind { Reg(String), Stack { rbp_offset: u32 }, Const(u64), Folded, Dead }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct SlotWitnessEntry { pub slot: u32, pub location: SlotLocationKind }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct AllocationWitness { pub frame_bytes: u64, pub saved_callee_regs: Vec<String>, pub slots: Vec<SlotWitnessEntry> }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct RewriteSite { pub offset: u64, pub original_len: u32, pub rewritten_len: u32, pub rule_id: String }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct RewriteWitness { pub pass_name: String, pub rewritten_sites: Vec<RewriteSite> }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct CalleeDependencyEntry { pub symbol: String, pub artifact_blake3_hex: String, pub call_offset: u64 }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct DependencyWitness { pub callees: Vec<CalleeDependencyEntry> }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct FragmentLayoutEntry { pub offset: u64, pub len: u64, pub jump_targets: Vec<u64> }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct LayoutWitness { pub text_bytes: u64, pub epilogue_offset: u64, pub fragments: Vec<FragmentLayoutEntry> }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct WitnessEnvelopeV1 { pub schema: String, pub allocation: Option<AllocationWitness>, pub rewrite: Option<RewriteWitness>, pub dependency: Option<DependencyWitness>, pub layout: Option<LayoutWitness> }

fn check_schema(schema: &str) -> Result<(), WitnessEnvelopeError> { ensure!(schema == WITNESS_ENVELOPE_SCHEMA_V1, WitnessEnvelopeError::new(E_WITNESS_UNSUPPORTED_VERSION, format!("unsupported schema `{schema}`"))); Ok(()) }
fn check_non_empty(s: &str, msg: &'static str) -> Result<(), WitnessEnvelopeError> { ensure!(!s.is_empty(), WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, msg)); Ok(()) }

impl WitnessEnvelopeV1 {
    pub fn new(allocation: Option<AllocationWitness>, rewrite: Option<RewriteWitness>, dependency: Option<DependencyWitness>, layout: Option<LayoutWitness>) -> Self { Self { schema: WITNESS_ENVELOPE_SCHEMA_V1.to_string(), allocation, rewrite, dependency, layout } }
    pub fn validate(&self) -> Result<(), WitnessEnvelopeError> {
        let Self { schema, allocation, rewrite, dependency, layout } = self;
        check_schema(schema)?;
        if let Some(a) = allocation {
            for r in &a.saved_callee_regs { check_non_empty(r, "empty saved_callee_regs")?; }
            for e in &a.slots { if let SlotLocationKind::Reg(ref reg) = e.location { check_non_empty(reg, "empty slot reg")?; } }
        }
        if let Some(rw) = rewrite { check_non_empty(&rw.pass_name, "empty pass_name")?; for s in &rw.rewritten_sites { check_non_empty(&s.rule_id, "empty rule_id")?; } }
        if let Some(dep) = dependency { ensure!(dep.callees.iter().all(|c| !c.symbol.is_empty() && c.artifact_blake3_hex.len() == 64), WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "invalid callee entry")); }
        if let Some(lay) = layout { ensure!(lay.fragments.iter().all(|f| f.len != 0), WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, "zero-length fragment")); }
        Ok(())
    }
    pub fn digest_blake3(&self) -> Result<[u8; 32], WitnessEnvelopeError> { self.validate()?; let mut h = hash_domain(WITNESS_ENVELOPE_DIGEST_DOMAIN); hash_len_str(&mut h, &self.to_canonical_json()); Ok(*h.finalize().as_bytes()) }
    pub fn to_canonical_json(&self) -> String {
        let Self { schema, allocation, rewrite, dependency, layout } = self;
        let mut out = format!("{{\"schema\":{}", escape_json_string(schema));
        w_opt(&mut out, ",\"allocation\":", allocation, write_alloc); w_opt(&mut out, ",\"rewrite\":", rewrite, write_rw);
        w_opt(&mut out, ",\"dependency\":", dependency, write_dep); w_opt(&mut out, ",\"layout\":", layout, write_lay);
        out.push('}'); out
    }
    pub fn from_strict_json(raw: &str) -> Result<Self, WitnessEnvelopeError> {
        let root = parse_strict_json(raw).map_err(map_json_err)?;
        let obj = as_obj(&root, &["schema", "allocation", "rewrite", "dependency", "layout"], "witness envelope")?;
        let schema = req_str(obj, "schema", "witness envelope")?; check_schema(&schema)?;
        let env = Self { schema, allocation: opt_sec(obj, "allocation", parse_alloc)?, rewrite: opt_sec(obj, "rewrite", parse_rw)?, dependency: opt_sec(obj, "dependency", parse_dep)?, layout: opt_sec(obj, "layout", parse_lay)? };
        env.validate()?; Ok(env)
    }
}

fn write_alloc(AllocationWitness { frame_bytes, saved_callee_regs, slots }: &AllocationWitness, out: &mut String) {
    let _ = write!(out, "{{\"frame_bytes\":{frame_bytes},\"saved_callee_regs\":"); w_arr(saved_callee_regs, out, |r, o| o.push_str(&escape_json_string(r)));
    out.push_str(",\"slots\":");
    w_arr(slots, out, |SlotWitnessEntry { slot, location }, o| {
        let _ = write!(o, "{{\"slot\":{slot},\"kind\":");
        match location {
            SlotLocationKind::Reg(reg) => { let _ = write!(o, "\"reg\",\"reg\":{}}}", escape_json_string(reg)); }
            SlotLocationKind::Stack { rbp_offset } => { let _ = write!(o, "\"stack\",\"rbp_offset\":{rbp_offset}}}"); }
            SlotLocationKind::Const(v) => { let _ = write!(o, "\"const\",\"value\":{v}}}"); }
            SlotLocationKind::Folded => o.push_str("\"folded\"}"), SlotLocationKind::Dead => o.push_str("\"dead\"}"),
        }
    });
    out.push('}');
}
fn parse_alloc(val: &JsonValue) -> Result<AllocationWitness, WitnessEnvelopeError> {
    let o = as_obj(val, &["frame_bytes", "saved_callee_regs", "slots"], "allocation")?;
    let frame_bytes = req_u64(o, "frame_bytes", "allocation")?;
    let saved_callee_regs = req_arr(o, "saved_callee_regs", "allocation")?.iter().map(|i| i.as_str().map(str::to_string).map_err(map_json_err)).collect::<Result<Vec<_>, _>>()?;
    let slots = req_arr(o, "slots", "allocation")?.iter().map(|item| {
        let s = item.as_object().map_err(map_json_err)?; let slot = req_u32(s, "slot", "slot")?;
        let location = match req_str(s, "kind", "slot")?.as_str() {
            "reg" => { reject_unknown_keys(s, &["slot", "kind", "reg"], "slot")?; SlotLocationKind::Reg(req_str(s, "reg", "slot")?) }
            "stack" => { reject_unknown_keys(s, &["slot", "kind", "rbp_offset"], "slot")?; SlotLocationKind::Stack { rbp_offset: req_u32(s, "rbp_offset", "slot")? } }
            "const" => { reject_unknown_keys(s, &["slot", "kind", "value"], "slot")?; SlotLocationKind::Const(req_u64(s, "value", "slot")?) }
            "folded" => { reject_unknown_keys(s, &["slot", "kind"], "slot")?; SlotLocationKind::Folded }
            "dead" => { reject_unknown_keys(s, &["slot", "kind"], "slot")?; SlotLocationKind::Dead }
            other => return Err(WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, format!("unknown slot kind `{other}`"))),
        };
        Ok(SlotWitnessEntry { slot, location })
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(AllocationWitness { frame_bytes, saved_callee_regs, slots })
}
fn write_rw(RewriteWitness { pass_name, rewritten_sites }: &RewriteWitness, out: &mut String) {
    let _ = write!(out, "{{\"pass_name\":{},\"rewritten_sites\":", escape_json_string(pass_name));
    w_arr(rewritten_sites, out, |RewriteSite { offset, original_len, rewritten_len, rule_id }, o| { let _ = write!(o, "{{\"offset\":{offset},\"original_len\":{original_len},\"rewritten_len\":{rewritten_len},\"rule_id\":{}}}", escape_json_string(rule_id)); });
    out.push('}');
}
fn parse_rw(val: &JsonValue) -> Result<RewriteWitness, WitnessEnvelopeError> {
    let o = as_obj(val, &["pass_name", "rewritten_sites"], "rewrite")?;
    let rewritten_sites = req_arr(o, "rewritten_sites", "rewrite")?.iter().map(|i| { let s = as_obj(i, &["offset", "original_len", "rewritten_len", "rule_id"], "rewrite site")?; Ok(RewriteSite { offset: req_u64(s, "offset", "rewrite site")?, original_len: req_u32(s, "original_len", "rewrite site")?, rewritten_len: req_u32(s, "rewritten_len", "rewrite site")?, rule_id: req_str(s, "rule_id", "rewrite site")? }) }).collect::<Result<Vec<_>, _>>()?;
    Ok(RewriteWitness { pass_name: req_str(o, "pass_name", "rewrite")?, rewritten_sites })
}
fn write_dep(DependencyWitness { callees }: &DependencyWitness, out: &mut String) {
    out.push_str("{\"callees\":");
    w_arr(callees, out, |CalleeDependencyEntry { symbol, artifact_blake3_hex, call_offset }, o| { let _ = write!(o, "{{\"symbol\":{},\"artifact_blake3_hex\":{},\"call_offset\":{call_offset}}}", escape_json_string(symbol), escape_json_string(artifact_blake3_hex)); });
    out.push('}');
}
fn parse_dep(val: &JsonValue) -> Result<DependencyWitness, WitnessEnvelopeError> {
    let o = as_obj(val, &["callees"], "dependency")?;
    let callees = req_arr(o, "callees", "dependency")?.iter().map(|i| { let c = as_obj(i, &["symbol", "artifact_blake3_hex", "call_offset"], "callee")?; Ok(CalleeDependencyEntry { symbol: req_str(c, "symbol", "callee")?, artifact_blake3_hex: req_str(c, "artifact_blake3_hex", "callee")?, call_offset: req_u64(c, "call_offset", "callee")? }) }).collect::<Result<Vec<_>, _>>()?;
    Ok(DependencyWitness { callees })
}
fn write_lay(LayoutWitness { text_bytes, epilogue_offset, fragments }: &LayoutWitness, out: &mut String) {
    let _ = write!(out, "{{\"text_bytes\":{text_bytes},\"epilogue_offset\":{epilogue_offset},\"fragments\":");
    w_arr(fragments, out, |FragmentLayoutEntry { offset, len, jump_targets }, o| { let _ = write!(o, "{{\"offset\":{offset},\"len\":{len},\"jump_targets\":"); w_arr(jump_targets, o, |t, o2| { let _ = write!(o2, "{t}"); }); o.push('}'); });
    out.push('}');
}
fn parse_lay(val: &JsonValue) -> Result<LayoutWitness, WitnessEnvelopeError> {
    let o = as_obj(val, &["text_bytes", "epilogue_offset", "fragments"], "layout")?;
    let fragments = req_arr(o, "fragments", "layout")?.iter().map(|i| {
        let f = as_obj(i, &["offset", "len", "jump_targets"], "fragment")?;
        let jump_targets = req_arr(f, "jump_targets", "fragment")?.iter().map(|t| t.as_u64_strict().map_err(map_json_err)).collect::<Result<Vec<_>, _>>()?;
        Ok(FragmentLayoutEntry { offset: req_u64(f, "offset", "fragment")?, len: req_u64(f, "len", "fragment")?, jump_targets })
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(LayoutWitness { text_bytes: req_u64(o, "text_bytes", "layout")?, epilogue_offset: req_u64(o, "epilogue_offset", "layout")?, fragments })
}
