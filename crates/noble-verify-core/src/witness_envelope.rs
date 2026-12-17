#![forbid(unsafe_code)]
//! Versioned Witness Envelope (`noble-witness-envelope/v1`) and zero-dependency
//! `#![no_std]` strict JSON codec for untrusted compiler hint sections.
//!
//! All sections in [`WitnessEnvelopeV1`] are strictly data-only untrusted hints
//! (allocation, rewrite, dependency, layout) with ZERO verification claims or
//! Lean proof tactics. Unknown schema versions, duplicate JSON keys, and unknown
//! fields are rejected fail-closed.

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

/// Canonical schema identifier for v1 witness envelopes.
pub const WITNESS_ENVELOPE_SCHEMA_V1: &str = "noble-witness-envelope/v1";

/// Domain tag for canonical BLAKE3 digest of a [`WitnessEnvelopeV1`].
pub const WITNESS_ENVELOPE_DIGEST_DOMAIN: &str = "noble-witness-envelope-digest/v1";

/// Maximum JSON nesting depth accepted by the `#![no_std]` strict JSON parser.
pub const MAX_STRICT_JSON_DEPTH: usize = 32;

/// Denial code: unsupported witness envelope schema version.
pub const E_WITNESS_UNSUPPORTED_VERSION: &str = "E_WITNESS_UNSUPPORTED_VERSION";
/// Denial code: duplicate JSON field detected.
pub const E_WITNESS_DUPLICATE_FIELD: &str = "E_WITNESS_DUPLICATE_FIELD";
/// Denial code: unknown JSON field detected.
pub const E_WITNESS_UNKNOWN_FIELD: &str = "E_WITNESS_UNKNOWN_FIELD";
/// Denial code: required JSON field missing.
pub const E_WITNESS_MISSING_FIELD: &str = "E_WITNESS_MISSING_FIELD";
/// Denial code: malformed JSON syntax or invalid field value.
pub const E_WITNESS_INVALID_VALUE: &str = "E_WITNESS_INVALID_VALUE";

/// Fail-closed error returned when parsing or validating a [`WitnessEnvelopeV1`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessEnvelopeError {
    pub code: &'static str,
    pub message: String,
}

impl WitnessEnvelopeError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for WitnessEnvelopeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Zero-dependency `#![no_std]` + `alloc` strict JSON parser & canonical encoder.
///
/// Guarantees:
/// - Rejects duplicate object keys (`MiniJsonError::DuplicateKey`).
/// - Distinguishes integer overflow / negative integers (`MiniJsonError::IntegerOverflow`)
///   from general syntax errors so checked arithmetic callers can emit `E_BOUND_OVERFLOW`.
/// - Enforces bounded recursion depth (`MAX_STRICT_JSON_DEPTH`) and whole-input EOF exhaustion.
pub(crate) mod mini_json {
    use alloc::{
        collections::BTreeMap,
        format,
        string::{String, ToString},
        vec::Vec,
    };

    use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
        check_json_depth, check_json_eof, parse_strict_u64_decimal, scan_json_int_token,
        skip_json_ws, validate_strict_json_document, StrictJsonCoreError,
    };

    use super::MAX_STRICT_JSON_DEPTH;

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) enum MiniJsonError {
        Syntax(String),
        DuplicateKey(String),
        IntegerOverflow(String),
        DepthExceeded,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) enum JsonValue {
        Null,
        Bool(bool),
        /// Raw integer token preserved exactly so callers can detect negative or > `u64::MAX`.
        IntRaw(String),
        Str(String),
        Array(Vec<JsonValue>),
        Object(BTreeMap<String, JsonValue>),
    }

    impl JsonValue {
        pub(crate) fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, MiniJsonError> {
            match self {
                Self::Object(map) => Ok(map),
                _ => Err(MiniJsonError::Syntax("expected JSON object".to_string())),
            }
        }

        pub(crate) fn as_array(&self) -> Result<&[JsonValue], MiniJsonError> {
            match self {
                Self::Array(items) => Ok(items),
                _ => Err(MiniJsonError::Syntax("expected JSON array".to_string())),
            }
        }

        pub(crate) fn as_str(&self) -> Result<&str, MiniJsonError> {
            match self {
                Self::Str(s) => Ok(s.as_str()),
                _ => Err(MiniJsonError::Syntax("expected JSON string".to_string())),
            }
        }

        pub(crate) fn as_u64_strict(&self) -> Result<u64, MiniJsonError> {
            let raw = match self {
                Self::IntRaw(s) => s.as_str(),
                Self::Str(s) => s.as_str(),
                _ => {
                    return Err(MiniJsonError::Syntax(
                        "expected unsigned 64-bit integer".to_string(),
                    ));
                }
            };
            parse_u64_decimal_strict(raw)
        }

        pub(crate) fn as_u32_strict(&self) -> Result<u32, MiniJsonError> {
            let v = self.as_u64_strict()?;
            u32::try_from(v)
                .map_err(|_| MiniJsonError::IntegerOverflow(format!("value `{v}` exceeds u32::MAX")))
        }
    }

    pub(crate) fn parse_u64_decimal_strict(raw: &str) -> Result<u64, MiniJsonError> {
        parse_strict_u64_decimal(raw.as_bytes()).map_err(|err| match err {
            StrictJsonCoreError::EmptyNumber => {
                MiniJsonError::Syntax("empty integer literal".to_string())
            }
            StrictJsonCoreError::NegativeInteger => MiniJsonError::IntegerOverflow(format!(
                "negative integer `{raw}` is outside unsigned u64 range"
            )),
            StrictJsonCoreError::LeadingZeroNumber => MiniJsonError::Syntax(format!(
                "non-canonical leading-zero integer `{raw}` forbidden in strict RFC 8259 JSON"
            )),
            StrictJsonCoreError::IntegerOverflow => {
                MiniJsonError::IntegerOverflow(format!("integer `{raw}` overflows u64::MAX"))
            }
            _ => MiniJsonError::Syntax(format!("invalid unsigned decimal integer `{raw}`")),
        })
    }

    pub(crate) fn escape_json_string(s: &str) -> String {
        let mut out = String::with_capacity(s.len().saturating_add(2));
        out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c if (c as u32) < 0x20 => {
                    out.push_str(&format!("\\u{:04x}", c as u32));
                }
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }

    impl<'a> Parser<'a> {
        fn new(input: &'a str) -> Self {
            Self {
                bytes: input.as_bytes(),
                pos: 0,
            }
        }

        fn skip_ws(&mut self) {
            self.pos = skip_json_ws(self.bytes, self.pos);
        }

        fn peek(&self) -> Option<u8> {
            self.bytes.get(self.pos).copied()
        }

        fn next_byte(&mut self) -> Option<u8> {
            let b = self.peek()?;
            self.pos += 1;
            Some(b)
        }

        fn expect_bytes(&mut self, lit: &[u8]) -> Result<(), MiniJsonError> {
            let end = self
                .pos
                .checked_add(lit.len())
                .ok_or_else(|| MiniJsonError::Syntax("position overflow".to_string()))?;
            let slice = self
                .bytes
                .get(self.pos..end)
                .ok_or_else(|| MiniJsonError::Syntax("unexpected EOF".to_string()))?;
            if slice == lit {
                self.pos = end;
                Ok(())
            } else {
                Err(MiniJsonError::Syntax("unexpected literal".to_string()))
            }
        }

        fn parse_value(&mut self, depth: usize) -> Result<JsonValue, MiniJsonError> {
            self.skip_ws();
            let b = self
                .peek()
                .ok_or_else(|| MiniJsonError::Syntax("unexpected EOF".to_string()))?;
            match b {
                b'{' => {
                    let next_depth = check_json_depth(depth, MAX_STRICT_JSON_DEPTH)
                        .map_err(|_| MiniJsonError::DepthExceeded)?;
                    self.parse_object(next_depth)
                }
                b'[' => {
                    let next_depth = check_json_depth(depth, MAX_STRICT_JSON_DEPTH)
                        .map_err(|_| MiniJsonError::DepthExceeded)?;
                    self.parse_array(next_depth)
                }
                b'"' => self.parse_string().map(JsonValue::Str),
                b't' => {
                    self.expect_bytes(b"true")?;
                    Ok(JsonValue::Bool(true))
                }
                b'f' => {
                    self.expect_bytes(b"false")?;
                    Ok(JsonValue::Bool(false))
                }
                b'n' => {
                    self.expect_bytes(b"null")?;
                    Ok(JsonValue::Null)
                }
                b'-' | b'0'..=b'9' => self.parse_int_raw(),
                other => Err(MiniJsonError::Syntax(format!(
                    "unexpected byte 0x{other:02x} at offset {}",
                    self.pos
                ))),
            }
        }

        fn parse_object(&mut self, depth: usize) -> Result<JsonValue, MiniJsonError> {
            self.pos += 1; // '{'
            let mut map = BTreeMap::new();
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(JsonValue::Object(map));
            }
            loop {
                self.skip_ws();
                if self.peek() != Some(b'"') {
                    return Err(MiniJsonError::Syntax(format!(
                        "expected string key at offset {}",
                        self.pos
                    )));
                }
                let key = self.parse_string()?;
                self.skip_ws();
                if self.next_byte() != Some(b':') {
                    return Err(MiniJsonError::Syntax(format!(
                        "expected `:` after key `{key}`"
                    )));
                }
                let val = self.parse_value(depth)?;
                if map.contains_key(&key) {
                    return Err(MiniJsonError::DuplicateKey(key));
                }
                map.insert(key, val);
                self.skip_ws();
                match self.next_byte() {
                    Some(b',') => continue,
                    Some(b'}') => return Ok(JsonValue::Object(map)),
                    _ => {
                        return Err(MiniJsonError::Syntax(format!(
                            "expected `,` or `}}` at offset {}",
                            self.pos
                        )));
                    }
                }
            }
        }

        fn parse_array(&mut self, depth: usize) -> Result<JsonValue, MiniJsonError> {
            self.pos += 1; // '['
            let mut items = Vec::new();
            self.skip_ws();
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(JsonValue::Array(items));
            }
            loop {
                let item = self.parse_value(depth)?;
                items.push(item);
                self.skip_ws();
                match self.next_byte() {
                    Some(b',') => continue,
                    Some(b']') => return Ok(JsonValue::Array(items)),
                    _ => {
                        return Err(MiniJsonError::Syntax(format!(
                            "expected `,` or `]` at offset {}",
                            self.pos
                        )));
                    }
                }
            }
        }

        fn parse_string(&mut self) -> Result<String, MiniJsonError> {
            if self.next_byte() != Some(b'"') {
                return Err(MiniJsonError::Syntax("expected `\"`".to_string()));
            }
            let mut out = String::new();
            while let Some(b) = self.next_byte() {
                match b {
                    b'"' => return Ok(out),
                    b'\\' => {
                        let esc = self.next_byte().ok_or_else(|| {
                            MiniJsonError::Syntax("unterminated escape sequence".to_string())
                        })?;
                        match esc {
                            b'"' => out.push('"'),
                            b'\\' => out.push('\\'),
                            b'/' => out.push('/'),
                            b'b' => out.push('\u{0008}'),
                            b'f' => out.push('\u{000C}'),
                            b'n' => out.push('\n'),
                            b'r' => out.push('\r'),
                            b't' => out.push('\t'),
                            b'u' => {
                                let mut hex = [0u8; 4];
                                for slot in &mut hex {
                                    *slot = self.next_byte().ok_or_else(|| {
                                        MiniJsonError::Syntax(
                                            "truncated \\u escape".to_string(),
                                        )
                                    })?;
                                }
                                let hex_str = core::str::from_utf8(&hex).map_err(|_| {
                                    MiniJsonError::Syntax("non-ASCII \\u escape".to_string())
                                })?;
                                let code = u32::from_str_radix(hex_str, 16).map_err(|_| {
                                    MiniJsonError::Syntax("invalid \\u hex".to_string())
                                })?;
                                let ch = char::from_u32(code).ok_or_else(|| {
                                    MiniJsonError::Syntax("invalid Unicode scalar".to_string())
                                })?;
                                out.push(ch);
                            }
                            _ => {
                                return Err(MiniJsonError::Syntax(
                                    "unsupported JSON string escape".to_string(),
                                ));
                            }
                        }
                    }
                    c if c < 0x20 => {
                        return Err(MiniJsonError::Syntax(
                            "unescaped control character in JSON string".to_string(),
                        ));
                    }
                    first => {
                        if first.is_ascii() {
                            out.push(first as char);
                        } else {
                            // Decode valid UTF-8 multi-byte sequence from underlying &str slice.
                            let start = self.pos - 1;
                            let mut end = self.pos;
                            while end < self.bytes.len() && (self.bytes[end] & 0xC0) == 0x80 {
                                end += 1;
                            }
                            let slice = self.bytes.get(start..end).ok_or_else(|| {
                                MiniJsonError::Syntax("truncated UTF-8 sequence".to_string())
                            })?;
                            let ch_str = core::str::from_utf8(slice).map_err(|_| {
                                MiniJsonError::Syntax("invalid UTF-8 in JSON string".to_string())
                            })?;
                            out.push_str(ch_str);
                            self.pos = end;
                        }
                    }
                }
            }
            Err(MiniJsonError::Syntax("unterminated JSON string".to_string()))
        }

        fn parse_int_raw(&mut self) -> Result<JsonValue, MiniJsonError> {
            let start = self.pos;
            let (end, _is_neg) = scan_json_int_token(self.bytes, start).map_err(|err| match err {
                StrictJsonCoreError::LeadingZeroNumber => MiniJsonError::Syntax(
                    "non-canonical leading-zero integer forbidden in strict RFC 8259 JSON"
                        .to_string(),
                ),
                StrictJsonCoreError::FloatForbidden => MiniJsonError::Syntax(
                    "floating-point numbers are forbidden in exact TCB JSON".to_string(),
                ),
                _ => MiniJsonError::Syntax("expected digits in number".to_string()),
            })?;
            self.pos = end;
            let raw = core::str::from_utf8(&self.bytes[start..self.pos])
                .map_err(|_| MiniJsonError::Syntax("invalid UTF-8 in number".to_string()))?;
            Ok(JsonValue::IntRaw(raw.to_string()))
        }
    }

    pub(crate) fn parse_strict_json(input: &str) -> Result<JsonValue, MiniJsonError> {
        let verus_gate = validate_strict_json_document(input.as_bytes(), MAX_STRICT_JSON_DEPTH);
        let mut saw_verus_dup = false;
        match verus_gate {
            Ok(()) => {}
            Err(StrictJsonCoreError::DepthExceeded) => return Err(MiniJsonError::DepthExceeded),
            Err(StrictJsonCoreError::DuplicateKey) => {
                saw_verus_dup = true;
            }
            Err(err) => {
                return Err(MiniJsonError::Syntax(format!(
                    "strict JSON verification failed: {err:?}"
                )));
            }
        }
        let mut parser = Parser::new(input);
        let value = parser.parse_value(0)?;
        if check_json_eof(parser.bytes, parser.pos).is_err() {
            return Err(MiniJsonError::Syntax(format!(
                "trailing characters after JSON root at offset {}",
                parser.pos
            )));
        }
        if saw_verus_dup {
            return Err(MiniJsonError::DuplicateKey(String::new()));
        }
        Ok(value)
    }
}

use mini_json::{escape_json_string, parse_strict_json, JsonValue, MiniJsonError};

fn map_json_err(err: MiniJsonError) -> WitnessEnvelopeError {
    match err {
        MiniJsonError::DuplicateKey(k) => WitnessEnvelopeError::new(
            E_WITNESS_DUPLICATE_FIELD,
            format!("duplicate JSON field `{k}` in witness envelope"),
        ),
        MiniJsonError::IntegerOverflow(msg) => {
            WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, msg)
        }
        MiniJsonError::DepthExceeded => WitnessEnvelopeError::new(
            E_WITNESS_INVALID_VALUE,
            "witness envelope exceeded maximum JSON nesting depth",
        ),
        MiniJsonError::Syntax(msg) => WitnessEnvelopeError::new(E_WITNESS_INVALID_VALUE, msg),
    }
}

fn reject_unknown_keys(
    obj: &BTreeMap<String, JsonValue>,
    allowed: &[&str],
    context: &str,
) -> Result<(), WitnessEnvelopeError> {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(WitnessEnvelopeError::new(
                E_WITNESS_UNKNOWN_FIELD,
                format!("unknown field `{key}` in {context}"),
            ));
        }
    }
    Ok(())
}

fn require_field<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
    context: &str,
) -> Result<&'a JsonValue, WitnessEnvelopeError> {
    obj.get(key).ok_or_else(|| {
        WitnessEnvelopeError::new(
            E_WITNESS_MISSING_FIELD,
            format!("missing required field `{key}` in {context}"),
        )
    })
}

/// Where one SSA slot is placed in the lowered image (untrusted hint).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotLocationKind {
    Reg(String),
    Stack { rbp_offset: u32 },
    Const(u64),
    Folded,
    Dead,
}

/// One slot entry inside [`AllocationWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotWitnessEntry {
    pub slot: u32,
    pub location: SlotLocationKind,
}

/// Register/stack allocation hint section inside [`WitnessEnvelopeV1`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllocationWitness {
    pub frame_bytes: u64,
    pub saved_callee_regs: Vec<String>,
    pub slots: Vec<SlotWitnessEntry>,
}

/// One rewrite site recorded in [`RewriteWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteSite {
    pub offset: u64,
    pub original_len: u32,
    pub rewritten_len: u32,
    pub rule_id: String,
}

/// Superoptimization / peephole rewrite hint section inside [`WitnessEnvelopeV1`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteWitness {
    pub pass_name: String,
    pub rewritten_sites: Vec<RewriteSite>,
}

/// One callee dependency hint inside [`DependencyWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeDependencyEntry {
    pub symbol: String,
    pub artifact_blake3_hex: String,
    pub call_offset: u64,
}

/// Callee dependency hint section inside [`WitnessEnvelopeV1`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DependencyWitness {
    pub callees: Vec<CalleeDependencyEntry>,
}

/// One decoded fragment layout hint inside [`LayoutWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FragmentLayoutEntry {
    pub offset: u64,
    pub len: u64,
    pub jump_targets: Vec<u64>,
}

/// Image layout hint section inside [`WitnessEnvelopeV1`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutWitness {
    pub text_bytes: u64,
    pub epilogue_offset: u64,
    pub fragments: Vec<FragmentLayoutEntry>,
}

/// Versioned data-only witness envelope (`noble-witness-envelope/v1`).
///
/// Contains strictly untrusted compiler hint sections (`allocation`, `rewrite`,
/// `dependency`, `layout`). Never carries proof claims or verification verdicts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessEnvelopeV1 {
    pub schema: String,
    pub allocation: Option<AllocationWitness>,
    pub rewrite: Option<RewriteWitness>,
    pub dependency: Option<DependencyWitness>,
    pub layout: Option<LayoutWitness>,
}

impl WitnessEnvelopeV1 {
    /// Constructs a new v1 witness envelope with canonical schema tag.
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

    /// Validates schema version and every populated section.
    pub fn validate(&self) -> Result<(), WitnessEnvelopeError> {
        let Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        } = self;
        if schema != WITNESS_ENVELOPE_SCHEMA_V1 {
            return Err(WitnessEnvelopeError::new(
                E_WITNESS_UNSUPPORTED_VERSION,
                format!(
                    "unsupported witness envelope schema `{schema}` (expected `{WITNESS_ENVELOPE_SCHEMA_V1}`)"
                ),
            ));
        }
        if let Some(alloc) = allocation {
            for r in &alloc.saved_callee_regs {
                if r.is_empty() {
                    return Err(WitnessEnvelopeError::new(
                        E_WITNESS_INVALID_VALUE,
                        "empty register name in allocation.saved_callee_regs",
                    ));
                }
            }
            for entry in &alloc.slots {
                if let SlotLocationKind::Reg(ref reg) = entry.location {
                    if reg.is_empty() {
                        return Err(WitnessEnvelopeError::new(
                            E_WITNESS_INVALID_VALUE,
                            "empty register name in allocation.slots",
                        ));
                    }
                }
            }
        }
        if let Some(rw) = rewrite {
            if rw.pass_name.is_empty() {
                return Err(WitnessEnvelopeError::new(
                    E_WITNESS_INVALID_VALUE,
                    "empty pass_name in rewrite witness",
                ));
            }
            for site in &rw.rewritten_sites {
                if site.rule_id.is_empty() {
                    return Err(WitnessEnvelopeError::new(
                        E_WITNESS_INVALID_VALUE,
                        "empty rule_id in rewrite.rewritten_sites",
                    ));
                }
            }
        }
        if let Some(dep) = dependency {
            for c in &dep.callees {
                if c.symbol.is_empty() || c.artifact_blake3_hex.len() != 64 {
                    return Err(WitnessEnvelopeError::new(
                        E_WITNESS_INVALID_VALUE,
                        "invalid callee entry in dependency witness",
                    ));
                }
            }
        }
        if let Some(lay) = layout {
            for frag in &lay.fragments {
                if frag.len == 0 {
                    return Err(WitnessEnvelopeError::new(
                        E_WITNESS_INVALID_VALUE,
                        "zero-length fragment in layout witness",
                    ));
                }
            }
        }
        Ok(())
    }

    /// Computes canonical BLAKE3 digest over EVERY field (ZERO `..` wildcards).
    pub fn digest_blake3(&self) -> Result<[u8; 32], WitnessEnvelopeError> {
        self.validate()?;
        let canonical = self.to_canonical_json();
        let mut h = blake3::Hasher::new();
        h.update(WITNESS_ENVELOPE_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(canonical.len() as u64).to_le_bytes());
        h.update(canonical.as_bytes());
        Ok(*h.finalize().as_bytes())
    }

    /// Serializes this envelope into deterministic canonical JSON (exhaustive destructuring).
    pub fn to_canonical_json(&self) -> String {
        let Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        } = self;
        let mut out = String::from("{");
        out.push_str("\"schema\":");
        out.push_str(&escape_json_string(schema));
        out.push_str(",\"allocation\":");
        match allocation {
            None => out.push_str("null"),
            Some(alloc) => write_allocation_json(alloc, &mut out),
        }
        out.push_str(",\"rewrite\":");
        match rewrite {
            None => out.push_str("null"),
            Some(rw) => write_rewrite_json(rw, &mut out),
        }
        out.push_str(",\"dependency\":");
        match dependency {
            None => out.push_str("null"),
            Some(dep) => write_dependency_json(dep, &mut out),
        }
        out.push_str(",\"layout\":");
        match layout {
            None => out.push_str("null"),
            Some(lay) => write_layout_json(lay, &mut out),
        }
        out.push('}');
        out
    }

    /// Parses and strictly validates a [`WitnessEnvelopeV1`] from JSON text.
    ///
    /// Rejects unsupported schema versions (`E_WITNESS_UNSUPPORTED_VERSION`),
    /// duplicate keys (`E_WITNESS_DUPLICATE_FIELD`), and unknown fields
    /// (`E_WITNESS_UNKNOWN_FIELD`).
    pub fn from_strict_json(raw: &str) -> Result<Self, WitnessEnvelopeError> {
        let root = parse_strict_json(raw).map_err(map_json_err)?;
        let obj = root.as_object().map_err(map_json_err)?;
        reject_unknown_keys(
            obj,
            &["schema", "allocation", "rewrite", "dependency", "layout"],
            "witness envelope",
        )?;

        let schema = require_field(obj, "schema", "witness envelope")?
            .as_str()
            .map_err(map_json_err)?
            .to_string();
        if schema != WITNESS_ENVELOPE_SCHEMA_V1 {
            return Err(WitnessEnvelopeError::new(
                E_WITNESS_UNSUPPORTED_VERSION,
                format!(
                    "unsupported witness envelope schema `{schema}` (expected `{WITNESS_ENVELOPE_SCHEMA_V1}`)"
                ),
            ));
        }

        let allocation = match obj.get("allocation") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(parse_allocation_json(v)?),
        };
        let rewrite = match obj.get("rewrite") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(parse_rewrite_json(v)?),
        };
        let dependency = match obj.get("dependency") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(parse_dependency_json(v)?),
        };
        let layout = match obj.get("layout") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(parse_layout_json(v)?),
        };

        let env = Self {
            schema,
            allocation,
            rewrite,
            dependency,
            layout,
        };
        env.validate()?;
        Ok(env)
    }
}

fn write_allocation_json(alloc: &AllocationWitness, out: &mut String) {
    let AllocationWitness {
        frame_bytes,
        saved_callee_regs,
        slots,
    } = alloc;
    out.push_str("{\"frame_bytes\":");
    out.push_str(&frame_bytes.to_string());
    out.push_str(",\"saved_callee_regs\":[");
    for (idx, reg) in saved_callee_regs.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str(&escape_json_string(reg));
    }
    out.push_str("],\"slots\":[");
    for (idx, entry) in slots.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let SlotWitnessEntry { slot, location } = entry;
        out.push_str("{\"slot\":");
        out.push_str(&slot.to_string());
        match location {
            SlotLocationKind::Reg(reg) => {
                out.push_str(",\"kind\":\"reg\",\"reg\":");
                out.push_str(&escape_json_string(reg));
            }
            SlotLocationKind::Stack { rbp_offset } => {
                out.push_str(",\"kind\":\"stack\",\"rbp_offset\":");
                out.push_str(&rbp_offset.to_string());
            }
            SlotLocationKind::Const(v) => {
                out.push_str(",\"kind\":\"const\",\"value\":");
                out.push_str(&v.to_string());
            }
            SlotLocationKind::Folded => {
                out.push_str(",\"kind\":\"folded\"");
            }
            SlotLocationKind::Dead => {
                out.push_str(",\"kind\":\"dead\"");
            }
        }
        out.push('}');
    }
    out.push_str("]}");
}

fn parse_allocation_json(val: &JsonValue) -> Result<AllocationWitness, WitnessEnvelopeError> {
    let obj = val.as_object().map_err(map_json_err)?;
    reject_unknown_keys(
        obj,
        &["frame_bytes", "saved_callee_regs", "slots"],
        "allocation witness",
    )?;
    let frame_bytes = require_field(obj, "frame_bytes", "allocation witness")?
        .as_u64_strict()
        .map_err(map_json_err)?;
    let regs_arr = require_field(obj, "saved_callee_regs", "allocation witness")?
        .as_array()
        .map_err(map_json_err)?;
    let mut saved_callee_regs = Vec::with_capacity(regs_arr.len());
    for item in regs_arr {
        saved_callee_regs.push(item.as_str().map_err(map_json_err)?.to_string());
    }
    let slots_arr = require_field(obj, "slots", "allocation witness")?
        .as_array()
        .map_err(map_json_err)?;
    let mut slots = Vec::with_capacity(slots_arr.len());
    for item in slots_arr {
        let sobj = item.as_object().map_err(map_json_err)?;
        let slot = require_field(sobj, "slot", "allocation slot")?
            .as_u32_strict()
            .map_err(map_json_err)?;
        let kind = require_field(sobj, "kind", "allocation slot")?
            .as_str()
            .map_err(map_json_err)?;
        let location = match kind {
            "reg" => {
                reject_unknown_keys(sobj, &["slot", "kind", "reg"], "allocation slot (reg)")?;
                let reg = require_field(sobj, "reg", "allocation slot (reg)")?
                    .as_str()
                    .map_err(map_json_err)?
                    .to_string();
                SlotLocationKind::Reg(reg)
            }
            "stack" => {
                reject_unknown_keys(
                    sobj,
                    &["slot", "kind", "rbp_offset"],
                    "allocation slot (stack)",
                )?;
                let rbp_offset = require_field(sobj, "rbp_offset", "allocation slot (stack)")?
                    .as_u32_strict()
                    .map_err(map_json_err)?;
                SlotLocationKind::Stack { rbp_offset }
            }
            "const" => {
                reject_unknown_keys(sobj, &["slot", "kind", "value"], "allocation slot (const)")?;
                let value = require_field(sobj, "value", "allocation slot (const)")?
                    .as_u64_strict()
                    .map_err(map_json_err)?;
                SlotLocationKind::Const(value)
            }
            "folded" => {
                reject_unknown_keys(sobj, &["slot", "kind"], "allocation slot (folded)")?;
                SlotLocationKind::Folded
            }
            "dead" => {
                reject_unknown_keys(sobj, &["slot", "kind"], "allocation slot (dead)")?;
                SlotLocationKind::Dead
            }
            other => {
                return Err(WitnessEnvelopeError::new(
                    E_WITNESS_INVALID_VALUE,
                    format!("unknown slot location kind `{other}`"),
                ));
            }
        };
        slots.push(SlotWitnessEntry { slot, location });
    }
    Ok(AllocationWitness {
        frame_bytes,
        saved_callee_regs,
        slots,
    })
}

fn write_rewrite_json(rw: &RewriteWitness, out: &mut String) {
    let RewriteWitness {
        pass_name,
        rewritten_sites,
    } = rw;
    out.push_str("{\"pass_name\":");
    out.push_str(&escape_json_string(pass_name));
    out.push_str(",\"rewritten_sites\":[");
    for (idx, site) in rewritten_sites.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let RewriteSite {
            offset,
            original_len,
            rewritten_len,
            rule_id,
        } = site;
        out.push_str("{\"offset\":");
        out.push_str(&offset.to_string());
        out.push_str(",\"original_len\":");
        out.push_str(&original_len.to_string());
        out.push_str(",\"rewritten_len\":");
        out.push_str(&rewritten_len.to_string());
        out.push_str(",\"rule_id\":");
        out.push_str(&escape_json_string(rule_id));
        out.push('}');
    }
    out.push_str("]}");
}

fn parse_rewrite_json(val: &JsonValue) -> Result<RewriteWitness, WitnessEnvelopeError> {
    let obj = val.as_object().map_err(map_json_err)?;
    reject_unknown_keys(obj, &["pass_name", "rewritten_sites"], "rewrite witness")?;
    let pass_name = require_field(obj, "pass_name", "rewrite witness")?
        .as_str()
        .map_err(map_json_err)?
        .to_string();
    let sites_arr = require_field(obj, "rewritten_sites", "rewrite witness")?
        .as_array()
        .map_err(map_json_err)?;
    let mut rewritten_sites = Vec::with_capacity(sites_arr.len());
    for item in sites_arr {
        let sobj = item.as_object().map_err(map_json_err)?;
        reject_unknown_keys(
            sobj,
            &["offset", "original_len", "rewritten_len", "rule_id"],
            "rewrite site",
        )?;
        rewritten_sites.push(RewriteSite {
            offset: require_field(sobj, "offset", "rewrite site")?
                .as_u64_strict()
                .map_err(map_json_err)?,
            original_len: require_field(sobj, "original_len", "rewrite site")?
                .as_u32_strict()
                .map_err(map_json_err)?,
            rewritten_len: require_field(sobj, "rewritten_len", "rewrite site")?
                .as_u32_strict()
                .map_err(map_json_err)?,
            rule_id: require_field(sobj, "rule_id", "rewrite site")?
                .as_str()
                .map_err(map_json_err)?
                .to_string(),
        });
    }
    Ok(RewriteWitness {
        pass_name,
        rewritten_sites,
    })
}

fn write_dependency_json(dep: &DependencyWitness, out: &mut String) {
    let DependencyWitness { callees } = dep;
    out.push_str("{\"callees\":[");
    for (idx, callee) in callees.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let CalleeDependencyEntry {
            symbol,
            artifact_blake3_hex,
            call_offset,
        } = callee;
        out.push_str("{\"symbol\":");
        out.push_str(&escape_json_string(symbol));
        out.push_str(",\"artifact_blake3_hex\":");
        out.push_str(&escape_json_string(artifact_blake3_hex));
        out.push_str(",\"call_offset\":");
        out.push_str(&call_offset.to_string());
        out.push('}');
    }
    out.push_str("]}");
}

fn parse_dependency_json(val: &JsonValue) -> Result<DependencyWitness, WitnessEnvelopeError> {
    let obj = val.as_object().map_err(map_json_err)?;
    reject_unknown_keys(obj, &["callees"], "dependency witness")?;
    let arr = require_field(obj, "callees", "dependency witness")?
        .as_array()
        .map_err(map_json_err)?;
    let mut callees = Vec::with_capacity(arr.len());
    for item in arr {
        let cobj = item.as_object().map_err(map_json_err)?;
        reject_unknown_keys(
            cobj,
            &["symbol", "artifact_blake3_hex", "call_offset"],
            "callee dependency",
        )?;
        callees.push(CalleeDependencyEntry {
            symbol: require_field(cobj, "symbol", "callee dependency")?
                .as_str()
                .map_err(map_json_err)?
                .to_string(),
            artifact_blake3_hex: require_field(cobj, "artifact_blake3_hex", "callee dependency")?
                .as_str()
                .map_err(map_json_err)?
                .to_string(),
            call_offset: require_field(cobj, "call_offset", "callee dependency")?
                .as_u64_strict()
                .map_err(map_json_err)?,
        });
    }
    Ok(DependencyWitness { callees })
}

fn write_layout_json(lay: &LayoutWitness, out: &mut String) {
    let LayoutWitness {
        text_bytes,
        epilogue_offset,
        fragments,
    } = lay;
    out.push_str("{\"text_bytes\":");
    out.push_str(&text_bytes.to_string());
    out.push_str(",\"epilogue_offset\":");
    out.push_str(&epilogue_offset.to_string());
    out.push_str(",\"fragments\":[");
    for (idx, frag) in fragments.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let FragmentLayoutEntry {
            offset,
            len,
            jump_targets,
        } = frag;
        out.push_str("{\"offset\":");
        out.push_str(&offset.to_string());
        out.push_str(",\"len\":");
        out.push_str(&len.to_string());
        out.push_str(",\"jump_targets\":[");
        for (jidx, tgt) in jump_targets.iter().enumerate() {
            if jidx > 0 {
                out.push(',');
            }
            out.push_str(&tgt.to_string());
        }
        out.push_str("]}");
    }
    out.push_str("]}");
}

fn parse_layout_json(val: &JsonValue) -> Result<LayoutWitness, WitnessEnvelopeError> {
    let obj = val.as_object().map_err(map_json_err)?;
    reject_unknown_keys(
        obj,
        &["text_bytes", "epilogue_offset", "fragments"],
        "layout witness",
    )?;
    let text_bytes = require_field(obj, "text_bytes", "layout witness")?
        .as_u64_strict()
        .map_err(map_json_err)?;
    let epilogue_offset = require_field(obj, "epilogue_offset", "layout witness")?
        .as_u64_strict()
        .map_err(map_json_err)?;
    let arr = require_field(obj, "fragments", "layout witness")?
        .as_array()
        .map_err(map_json_err)?;
    let mut fragments = Vec::with_capacity(arr.len());
    for item in arr {
        let fobj = item.as_object().map_err(map_json_err)?;
        reject_unknown_keys(fobj, &["offset", "len", "jump_targets"], "layout fragment")?;
        let offset = require_field(fobj, "offset", "layout fragment")?
            .as_u64_strict()
            .map_err(map_json_err)?;
        let len = require_field(fobj, "len", "layout fragment")?
            .as_u64_strict()
            .map_err(map_json_err)?;
        let targets_arr = require_field(fobj, "jump_targets", "layout fragment")?
            .as_array()
            .map_err(map_json_err)?;
        let mut jump_targets = Vec::with_capacity(targets_arr.len());
        for t in targets_arr {
            jump_targets.push(t.as_u64_strict().map_err(map_json_err)?);
        }
        fragments.push(FragmentLayoutEntry {
            offset,
            len,
            jump_targets,
        });
    }
    Ok(LayoutWitness {
        text_bytes,
        epilogue_offset,
        fragments,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn witness_envelope_v1_round_trip_and_digest_stability() {
        let env = WitnessEnvelopeV1::new(
            Some(AllocationWitness {
                frame_bytes: 176,
                saved_callee_regs: vec!["rbx".into(), "r12".into()],
                slots: vec![
                    SlotWitnessEntry {
                        slot: 0,
                        location: SlotLocationKind::Reg("rdi".into()),
                    },
                    SlotWitnessEntry {
                        slot: 4,
                        location: SlotLocationKind::Stack { rbp_offset: 8 },
                    },
                    SlotWitnessEntry {
                        slot: 5,
                        location: SlotLocationKind::Const(64),
                    },
                    SlotWitnessEntry {
                        slot: 6,
                        location: SlotLocationKind::Folded,
                    },
                    SlotWitnessEntry {
                        slot: 7,
                        location: SlotLocationKind::Dead,
                    },
                ],
            }),
            Some(RewriteWitness {
                pass_name: "superopt_peephole".into(),
                rewritten_sites: vec![RewriteSite {
                    offset: 48,
                    original_len: 4,
                    rewritten_len: 3,
                    rule_id: "shift_by_one_d1".into(),
                }],
            }),
            Some(DependencyWitness {
                callees: vec![CalleeDependencyEntry {
                    symbol: "kv_slot_commit".into(),
                    artifact_blake3_hex: "ab".repeat(32),
                    call_offset: 96,
                }],
            }),
            Some(LayoutWitness {
                text_bytes: 128,
                epilogue_offset: 112,
                fragments: vec![
                    FragmentLayoutEntry {
                        offset: 0,
                        len: 112,
                        jump_targets: vec![112],
                    },
                    FragmentLayoutEntry {
                        offset: 112,
                        len: 16,
                        jump_targets: vec![],
                    },
                ],
            }),
        );
        let json = env.to_canonical_json();
        let parsed = WitnessEnvelopeV1::from_strict_json(&json).expect("valid v1 envelope");
        assert_eq!(parsed, env);
        assert_eq!(
            parsed.digest_blake3().expect("digest"),
            env.digest_blake3().expect("digest")
        );
    }

    #[test]
    fn witness_envelope_rejects_bad_version_duplicates_and_unknown_fields() {
        let bad_ver = r#"{"schema":"noble-witness-envelope/v2","allocation":null,"rewrite":null,"dependency":null,"layout":null}"#;
        let err = WitnessEnvelopeV1::from_strict_json(bad_ver).expect_err("must reject v2");
        assert_eq!(err.code, E_WITNESS_UNSUPPORTED_VERSION);

        let dup = r#"{"schema":"noble-witness-envelope/v1","schema":"noble-witness-envelope/v1"}"#;
        let err = WitnessEnvelopeV1::from_strict_json(dup).expect_err("must reject duplicate key");
        assert_eq!(err.code, E_WITNESS_DUPLICATE_FIELD);

        let unknown = r#"{"schema":"noble-witness-envelope/v1","proof_claim":"forged"}"#;
        let err =
            WitnessEnvelopeV1::from_strict_json(unknown).expect_err("must reject unknown field");
        assert_eq!(err.code, E_WITNESS_UNKNOWN_FIELD);
    }

    #[test]
    fn p3_10_rejects_non_rfc8259_leading_zero_integers() {
        for bad in [
            r#"{"schema":"noble-witness-envelope/v1","allocation":{"stack_bytes":00,"callee_saved_count":0,"spilled_slots":0,"live_ranges":0},"rewrite":null,"dependency":null,"layout":null}"#,
            r#"{"schema":"noble-witness-envelope/v1","allocation":{"stack_bytes":01,"callee_saved_count":0,"spilled_slots":0,"live_ranges":0},"rewrite":null,"dependency":null,"layout":null}"#,
            r#"{"schema":"noble-witness-envelope/v1","allocation":{"stack_bytes":-01,"callee_saved_count":0,"spilled_slots":0,"live_ranges":0},"rewrite":null,"dependency":null,"layout":null}"#,
        ] {
            let err = WitnessEnvelopeV1::from_strict_json(bad)
                .expect_err("leading-zero integer must fail closed in strict JSON");
            assert_eq!(err.code, E_WITNESS_INVALID_VALUE);
        }
        assert!(mini_json::parse_u64_decimal_strict("00").is_err());
        assert!(mini_json::parse_u64_decimal_strict("01").is_err());
        assert_eq!(mini_json::parse_u64_decimal_strict("0").unwrap(), 0);
    }
}
