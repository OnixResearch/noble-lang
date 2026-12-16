//! Normative `noble-canon-json/v1` strict JSON parser, canonicalizer, and domain-separated BLAKE3.
//!
//! Implements `docs/identity-canonicalization-protocol.md` bit-for-bit:
//! - Rejects leading UTF-8 BOM (`E_CANON_BOM_FORBIDDEN`)
//! - Rejects duplicate object keys post-unescaping (`E_CANON_DUPLICATE_KEY`)
//! - Rejects prototype-pollution keys `__proto__`, `constructor`, `prototype` (`E_CANON_FORBIDDEN_KEY`)
//! - Rejects all-ASCII-digit object keys `/^[0-9]+$/` (`E_CANON_NUMERIC_OBJECT_KEY`)
//! - Rejects astral (`>= U+10000`) object keys while allowing astral values (`E_CANON_ASTRAL_OBJECT_KEY`)
//! - Rejects integers outside `[-(2^53 - 1), +(2^53 - 1)]` (`E_CANON_UNSAFE_INTEGER`)
//! - Rejects fractional or scientific-notation numbers (`E_CANON_NONINTEGER_NUMBER`)
//! - Rejects `NaN` / `Infinity` / `-Infinity` (`E_CANON_NONFINITE_NUMBER`)
//! - Rejects lone or reversed UTF-16 surrogates (`E_CANON_LONE_SURROGATE`)
//! - Rejects empty or NUL-containing BLAKE3 domains (`E_CANON_INVALID_DOMAIN`)
//! - Normalizes integer `-0` to `0`
//! - Serializes compact RFC 8259 UTF-8 with ascending UTF-8 key order and exact escaping parity.

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

/// Maximum exact signed safe integer in IEEE-754 binary64: `+(2^53 - 1)`.
pub const MAX_SAFE_INT: i64 = 9_007_199_254_740_991;
/// Minimum exact signed safe integer in IEEE-754 binary64: `-(2^53 - 1)`.
pub const MIN_SAFE_INT: i64 = -9_007_199_254_740_991;
/// Maximum JSON nesting depth to prevent stack exhaustion on adversarial payloads.
const MAX_JSON_DEPTH: usize = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CanonErrorCode {
    #[serde(rename = "E_CANON_BOM_FORBIDDEN")]
    BomForbidden,
    #[serde(rename = "E_CANON_DUPLICATE_KEY")]
    DuplicateKey,
    #[serde(rename = "E_CANON_FORBIDDEN_KEY")]
    ForbiddenKey,
    #[serde(rename = "E_CANON_NUMERIC_OBJECT_KEY")]
    NumericObjectKey,
    #[serde(rename = "E_CANON_ASTRAL_OBJECT_KEY")]
    AstralObjectKey,
    #[serde(rename = "E_CANON_UNSAFE_INTEGER")]
    UnsafeInteger,
    #[serde(rename = "E_CANON_NONINTEGER_NUMBER")]
    NonintegerNumber,
    #[serde(rename = "E_CANON_NONFINITE_NUMBER")]
    NonfiniteNumber,
    #[serde(rename = "E_CANON_LONE_SURROGATE")]
    LoneSurrogate,
    #[serde(rename = "E_CANON_INVALID_DOMAIN")]
    InvalidDomain,
    #[serde(rename = "E_CANON_SYNTAX")]
    Syntax,
}

impl CanonErrorCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BomForbidden => "E_CANON_BOM_FORBIDDEN",
            Self::DuplicateKey => "E_CANON_DUPLICATE_KEY",
            Self::ForbiddenKey => "E_CANON_FORBIDDEN_KEY",
            Self::NumericObjectKey => "E_CANON_NUMERIC_OBJECT_KEY",
            Self::AstralObjectKey => "E_CANON_ASTRAL_OBJECT_KEY",
            Self::UnsafeInteger => "E_CANON_UNSAFE_INTEGER",
            Self::NonintegerNumber => "E_CANON_NONINTEGER_NUMBER",
            Self::NonfiniteNumber => "E_CANON_NONFINITE_NUMBER",
            Self::LoneSurrogate => "E_CANON_LONE_SURROGATE",
            Self::InvalidDomain => "E_CANON_INVALID_DOMAIN",
            Self::Syntax => "E_CANON_SYNTAX",
        }
    }
}

impl fmt::Display for CanonErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CanonError {
    pub code: CanonErrorCode,
    pub message: String,
}

impl CanonError {
    pub fn new(code: CanonErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for CanonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for CanonError {}

/// Validated 64-character lowercase hexadecimal BLAKE3 digest.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct Hex64(String);

impl Hex64 {
    pub fn parse(raw: &str) -> Result<Self, CanonError> {
        if raw.len() == 64 && raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            Ok(Self(raw.to_string()))
        } else {
            Err(CanonError::new(
                CanonErrorCode::Syntax,
                format!("expected 64-char lowercase hex digest, got length {}", raw.len()),
            ))
        }
    }

    pub fn from_digest_bytes(bytes: &[u8; 32]) -> Self {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for &b in bytes {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        Self(out)
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn into_inner(self) -> String {
        self.0
    }
}

impl fmt::Display for Hex64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Validated non-empty NUL-free domain tag for domain-separated BLAKE3.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CanonDomain<'a>(&'a str);

impl<'a> CanonDomain<'a> {
    pub fn new(domain: &'a str) -> Result<Self, CanonError> {
        if domain.is_empty() {
            return Err(CanonError::new(
                CanonErrorCode::InvalidDomain,
                "BLAKE3 domain tag must be non-empty",
            ));
        }
        if domain.as_bytes().contains(&0) {
            return Err(CanonError::new(
                CanonErrorCode::InvalidDomain,
                "BLAKE3 domain tag must not contain a NUL byte (0x00)",
            ));
        }
        Ok(Self(domain))
    }

    pub fn as_str(&self) -> &'a str {
        self.0
    }
}

/// Canonical compact UTF-8 JSON string produced solely by `noble-canon-json/v1`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct CanonicalJson(String);

impl CanonicalJson {
    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }

    pub fn into_inner(self) -> String {
        self.0
    }
}

impl fmt::Display for CanonicalJson {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Standard unkeyed BLAKE3 digest in 64-char lowercase hex.
pub fn blake3_hex(data: &[u8]) -> Hex64 {
    let hash = blake3::hash(data);
    Hex64::from_digest_bytes(hash.as_bytes())
}

/// Domain-separated BLAKE3: `lowercase_hex_64(BLAKE3(utf8(domain) || 0x00 || payload))`.
pub fn blake3_domain(domain: &str, payload: &[u8]) -> Result<Hex64, CanonError> {
    let valid = CanonDomain::new(domain)?;
    let mut hasher = blake3::Hasher::new();
    hasher.update(valid.as_str().as_bytes());
    hasher.update(&[0u8]);
    hasher.update(payload);
    Ok(Hex64::from_digest_bytes(hasher.finalize().as_bytes()))
}

/// Hex-encode arbitrary bytes as lowercase ASCII hexadecimal.
pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Validated `noble-canon-json/v1` AST value.
///
/// Every instance is guaranteed by construction to satisfy:
/// - Integers strictly in `[MIN_SAFE_INT, MAX_SAFE_INT]`, never `-0` or float
/// - Object keys unique, sorted in ascending UTF-8 order, non-forbidden, non-numeric, BMP-only
/// - All strings valid Unicode scalar sequences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonValue {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<CanonValue>),
    Object(BTreeMap<String, CanonValue>),
}

impl CanonValue {
    pub fn to_canonical_json(&self) -> CanonicalJson {
        let mut buf = String::new();
        write_canon_value(self, &mut buf);
        CanonicalJson(buf)
    }

    pub fn to_serde_value(&self) -> Value {
        match self {
            Self::Null => Value::Null,
            Self::Bool(b) => Value::Bool(*b),
            Self::Int(n) => Value::from(*n),
            Self::Str(s) => Value::String(s.clone()),
            Self::Array(arr) => Value::Array(arr.iter().map(Self::to_serde_value).collect()),
            Self::Object(map) => {
                let mut out = Map::with_capacity(map.len());
                for (k, v) in map {
                    out.insert(k.clone(), v.to_serde_value());
                }
                Value::Object(out)
            }
        }
    }

    pub fn from_serde_value(value: &Value) -> Result<Self, CanonError> {
        from_serde_value_depth(value, 0)
    }
}

fn from_serde_value_depth(value: &Value, depth: usize) -> Result<CanonValue, CanonError> {
    if depth > MAX_JSON_DEPTH {
        return Err(CanonError::new(
            CanonErrorCode::Syntax,
            "JSON nesting depth exceeds maximum allowed limit",
        ));
    }
    match value {
        Value::Null => Ok(CanonValue::Null),
        Value::Bool(b) => Ok(CanonValue::Bool(*b)),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                if !(MIN_SAFE_INT..=MAX_SAFE_INT).contains(&i) {
                    return Err(CanonError::new(
                        CanonErrorCode::UnsafeInteger,
                        format!("integer {i} is outside IEEE-754 safe integer range"),
                    ));
                }
                Ok(CanonValue::Int(i))
            } else if let Some(u) = n.as_u64() {
                if u > MAX_SAFE_INT as u64 {
                    return Err(CanonError::new(
                        CanonErrorCode::UnsafeInteger,
                        format!("integer {u} is outside IEEE-754 safe integer range"),
                    ));
                }
                Ok(CanonValue::Int(u as i64))
            } else {
                Err(CanonError::new(
                    CanonErrorCode::NonintegerNumber,
                    format!("floating-point or non-integer number `{n}` is forbidden"),
                ))
            }
        }
        Value::String(s) => Ok(CanonValue::Str(s.clone())),
        Value::Array(arr) => {
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                out.push(from_serde_value_depth(item, depth + 1)?);
            }
            Ok(CanonValue::Array(out))
        }
        Value::Object(map) => {
            let mut out = BTreeMap::new();
            for (k, v) in map {
                validate_object_key(k)?;
                if out.contains_key(k) {
                    return Err(CanonError::new(
                        CanonErrorCode::DuplicateKey,
                        format!("duplicate object key `{k}`"),
                    ));
                }
                out.insert(k.clone(), from_serde_value_depth(v, depth + 1)?);
            }
            Ok(CanonValue::Object(out))
        }
    }
}

/// Validates an unescaped object key against all `noble-canon-json/v1` rules.
pub fn validate_object_key(key: &str) -> Result<(), CanonError> {
    if matches!(key, "__proto__" | "constructor" | "prototype") {
        return Err(CanonError::new(
            CanonErrorCode::ForbiddenKey,
            format!("prototype-pollution object key `{key}` is forbidden"),
        ));
    }
    if !key.is_empty() && key.bytes().all(|b| b.is_ascii_digit()) {
        return Err(CanonError::new(
            CanonErrorCode::NumericObjectKey,
            format!("all-digit numeric object key `{key}` is forbidden"),
        ));
    }
    if key.chars().any(|c| (c as u32) >= 0x1_0000) {
        return Err(CanonError::new(
            CanonErrorCode::AstralObjectKey,
            format!("object key `{key}` contains astral Unicode scalar >= U+10000"),
        ));
    }
    Ok(())
}

/// Strict `noble-canon-json/v1` parser operating directly on raw UTF-8 JSON text.
pub fn parse_canon_json(raw: &str) -> Result<CanonValue, CanonError> {
    parse_canon_json_bytes(raw.as_bytes())
}

/// Strict `noble-canon-json/v1` parser operating directly on raw UTF-8 bytes.
pub fn parse_canon_json_bytes(bytes: &[u8]) -> Result<CanonValue, CanonError> {
    parse_canon_json_bytes_inner(bytes, false)
}

/// Validates raw UTF-8 JSON for all `noble-canon-json/v1` structural/key invariants
/// (no BOM, no duplicate keys post-unescaping, no forbidden/numeric/astral keys, no lone
/// surrogates, no non-finite numbers, bounded nesting depth, no trailing bytes) while
/// permitting finite floating-point numbers in legacy display-only fields.
pub fn validate_json_keys_strict_allow_floats(raw: &str) -> Result<(), CanonError> {
    let _ = parse_canon_json_bytes_inner(raw.as_bytes(), true)?;
    Ok(())
}

fn parse_canon_json_bytes_inner(bytes: &[u8], allow_floats: bool) -> Result<CanonValue, CanonError> {
    if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        return Err(CanonError::new(
            CanonErrorCode::BomForbidden,
            "leading UTF-8 BOM (0xEF 0xBB 0xBF) is forbidden",
        ));
    }
    let text = std::str::from_utf8(bytes).map_err(|e| {
        CanonError::new(
            CanonErrorCode::Syntax,
            format!("input is not valid UTF-8: {e}"),
        )
    })?;
    let mut parser = StrictJsonParser {
        bytes: text.as_bytes(),
        pos: 0,
        allow_floats,
    };
    parser.skip_ws();
    let val = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(CanonError::new(
            CanonErrorCode::Syntax,
            format!("unexpected trailing content at byte offset {}", parser.pos),
        ));
    }
    Ok(val)
}

/// Parses raw JSON under strict `noble-canon-json/v1` rules and returns compact canonical JSON.
pub fn canonicalize_json_str(raw: &str) -> Result<CanonicalJson, CanonError> {
    let val = parse_canon_json(raw)?;
    Ok(val.to_canonical_json())
}

/// Parses raw JSON under strict `noble-canon-json/v1` rules and computes domain-separated BLAKE3.
pub fn canonical_blake3_domain_str(domain: &str, raw: &str) -> Result<Hex64, CanonError> {
    let _valid_domain = CanonDomain::new(domain)?;
    let canon = canonicalize_json_str(raw)?;
    blake3_domain(domain, canon.as_bytes())
}

/// Canonicalizes a `serde_json::Value` under strict `noble-canon-json/v1` rules.
pub fn canonicalize_serde_value(value: &Value) -> Result<CanonicalJson, CanonError> {
    let canon = CanonValue::from_serde_value(value)?;
    Ok(canon.to_canonical_json())
}

/// Canonicalizes any `Serialize` value under strict `noble-canon-json/v1` rules.
pub fn canonical_json_of<T: Serialize>(value: &T) -> Result<CanonicalJson, CanonError> {
    let raw = serde_json::to_value(value).map_err(|e| {
        CanonError::new(
            CanonErrorCode::Syntax,
            format!("failed to convert value to JSON: {e}"),
        )
    })?;
    canonicalize_serde_value(&raw)
}

/// Domain-separated BLAKE3 of any `Serialize` value under strict `noble-canon-json/v1` rules.
pub fn canonical_blake3_domain_of<T: Serialize>(
    domain: &str,
    value: &T,
) -> Result<Hex64, CanonError> {
    let _valid_domain = CanonDomain::new(domain)?;
    let canon = canonical_json_of(value)?;
    blake3_domain(domain, canon.as_bytes())
}

struct StrictJsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
    allow_floats: bool,
}

impl<'a> StrictJsonParser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn starts_with(&self, literal: &[u8]) -> bool {
        self.bytes[self.pos..].starts_with(literal)
    }

    fn parse_value(&mut self, depth: usize) -> Result<CanonValue, CanonError> {
        if depth > MAX_JSON_DEPTH {
            return Err(CanonError::new(
                CanonErrorCode::Syntax,
                "JSON nesting depth exceeds maximum allowed limit",
            ));
        }
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err(CanonError::new(
                CanonErrorCode::Syntax,
                "unexpected end of JSON input",
            ));
        };
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => self.parse_string().map(CanonValue::Str),
            b't' => self.expect_literal(b"true", CanonValue::Bool(true)),
            b'f' => self.expect_literal(b"false", CanonValue::Bool(false)),
            b'n' => self.expect_literal(b"null", CanonValue::Null),
            b'N' if self.starts_with(b"NaN") => Err(CanonError::new(
                CanonErrorCode::NonfiniteNumber,
                "non-finite number `NaN` is forbidden",
            )),
            b'I' if self.starts_with(b"Infinity") => Err(CanonError::new(
                CanonErrorCode::NonfiniteNumber,
                "non-finite number `Infinity` is forbidden",
            )),
            b'+' if self.starts_with(b"+Infinity") => Err(CanonError::new(
                CanonErrorCode::NonfiniteNumber,
                "non-finite number `+Infinity` is forbidden",
            )),
            b'-' if self.starts_with(b"-Infinity") => Err(CanonError::new(
                CanonErrorCode::NonfiniteNumber,
                "non-finite number `-Infinity` is forbidden",
            )),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(CanonError::new(
                CanonErrorCode::Syntax,
                format!("unexpected byte 0x{other:02x} at offset {}", self.pos),
            )),
        }
    }

    fn expect_literal(&mut self, lit: &[u8], val: CanonValue) -> Result<CanonValue, CanonError> {
        if self.starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(CanonError::new(
                CanonErrorCode::Syntax,
                format!("invalid JSON literal at byte offset {}", self.pos),
            ))
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<CanonValue, CanonError> {
        self.pos += 1; // '{'
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(CanonValue::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(CanonError::new(
                    CanonErrorCode::Syntax,
                    format!("expected string object key at byte offset {}", self.pos),
                ));
            }
            let key = self.parse_string()?;
            validate_object_key(&key)?;
            if map.contains_key(&key) {
                return Err(CanonError::new(
                    CanonErrorCode::DuplicateKey,
                    format!("duplicate object key `{key}` (post-unescaping)"),
                ));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(CanonError::new(
                    CanonErrorCode::Syntax,
                    format!("expected `:` after object key at byte offset {}", self.pos),
                ));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(CanonValue::Object(map));
                }
                _ => {
                    return Err(CanonError::new(
                        CanonErrorCode::Syntax,
                        format!("expected `,` or `}}` at byte offset {}", self.pos),
                    ));
                }
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<CanonValue, CanonError> {
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(CanonValue::Array(items));
        }
        loop {
            let val = self.parse_value(depth)?;
            items.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(CanonValue::Array(items));
                }
                _ => {
                    return Err(CanonError::new(
                        CanonErrorCode::Syntax,
                        format!("expected `,` or `]` at byte offset {}", self.pos),
                    ));
                }
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, CanonError> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let Some(esc) = self.peek() else {
                    return Err(CanonError::new(
                        CanonErrorCode::Syntax,
                        "unterminated escape sequence in JSON string",
                    ));
                };
                self.pos += 1;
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
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            // High surrogate MUST be followed by \uXXXX low surrogate
                            if !self.starts_with(b"\\u") {
                                return Err(CanonError::new(
                                    CanonErrorCode::LoneSurrogate,
                                    format!("unpaired high UTF-16 surrogate \\u{code:04X}"),
                                ));
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err(CanonError::new(
                                    CanonErrorCode::LoneSurrogate,
                                    format!(
                                        "high surrogate \\u{code:04X} followed by non-low-surrogate \\u{low:04X}"
                                    ),
                                ));
                            }
                            let scalar = 0x1_0000u32
                                + (((u32::from(code) - 0xD800) << 10) | (u32::from(low) - 0xDC00));
                            let ch = char::from_u32(scalar).ok_or_else(|| {
                                CanonError::new(
                                    CanonErrorCode::LoneSurrogate,
                                    "invalid surrogate pair scalar value",
                                )
                            })?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err(CanonError::new(
                                CanonErrorCode::LoneSurrogate,
                                format!("unpaired or reversed low UTF-16 surrogate \\u{code:04X}"),
                            ));
                        } else {
                            let ch = char::from_u32(u32::from(code)).ok_or_else(|| {
                                CanonError::new(
                                    CanonErrorCode::Syntax,
                                    format!("invalid Unicode code point \\u{code:04X}"),
                                )
                            })?;
                            out.push(ch);
                        }
                    }
                    other => {
                        return Err(CanonError::new(
                            CanonErrorCode::Syntax,
                            format!("invalid JSON escape \\x{other:02x}"),
                        ));
                    }
                }
                continue;
            }
            if b < 0x20 {
                return Err(CanonError::new(
                    CanonErrorCode::Syntax,
                    format!("unescaped control character 0x{b:02x} in JSON string"),
                ));
            }
            // Fast-path UTF-8 chunk scan until quote, backslash, or control char
            let start = self.pos;
            while self.pos < self.bytes.len() {
                let c = self.bytes[self.pos];
                if c == b'"' || c == b'\\' || c < 0x20 {
                    break;
                }
                self.pos += 1;
            }
            let slice = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| {
                CanonError::new(
                    CanonErrorCode::Syntax,
                    format!("invalid UTF-8 inside JSON string: {e}"),
                )
            })?;
            out.push_str(slice);
        }
        Err(CanonError::new(
            CanonErrorCode::Syntax,
            "unterminated JSON string literal",
        ))
    }

    fn parse_hex4(&mut self) -> Result<u16, CanonError> {
        if self.pos + 4 > self.bytes.len() {
            return Err(CanonError::new(
                CanonErrorCode::Syntax,
                "truncated \\uXXXX escape in JSON string",
            ));
        }
        let mut val: u16 = 0;
        for i in 0..4 {
            let d = match self.bytes[self.pos + i] {
                b @ b'0'..=b'9' => u16::from(b - b'0'),
                b @ b'a'..=b'f' => u16::from(b - b'a' + 10),
                b @ b'A'..=b'F' => u16::from(b - b'A' + 10),
                other => {
                    return Err(CanonError::new(
                        CanonErrorCode::Syntax,
                        format!("invalid hex digit 0x{other:02x} in \\uXXXX escape"),
                    ));
                }
            };
            val = (val << 4) | d;
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_number(&mut self) -> Result<CanonValue, CanonError> {
        let start = self.pos;
        let negative = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };

        let Some(first) = self.peek() else {
            return Err(CanonError::new(
                CanonErrorCode::Syntax,
                "expected digit after `-` in JSON number",
            ));
        };
        if first == b'0' {
            self.pos += 1;
            if matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(CanonError::new(
                    CanonErrorCode::Syntax,
                    "leading zero in JSON number is forbidden",
                ));
            }
        } else if first.is_ascii_digit() {
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        } else {
            return Err(CanonError::new(
                CanonErrorCode::Syntax,
                format!("expected digit in JSON number at byte offset {}", self.pos),
            ));
        }

        // Check for fractional or scientific-notation part -> E_CANON_NONINTEGER_NUMBER
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            if self.peek() == Some(b'.') {
                self.pos += 1;
                if !matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(CanonError::new(
                        CanonErrorCode::Syntax,
                        "expected fractional digits after `.`",
                    ));
                }
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                if !matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(CanonError::new(
                        CanonErrorCode::Syntax,
                        "expected exponent digits",
                    ));
                }
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            let tok = std::str::from_utf8(&self.bytes[start..self.pos]).unwrap_or("<non-utf8>");
            if self.allow_floats {
                let parsed: f64 = tok.parse().map_err(|_| {
                    CanonError::new(
                        CanonErrorCode::NonfiniteNumber,
                        format!("invalid floating-point JSON number `{tok}`"),
                    )
                })?;
                if !parsed.is_finite() {
                    return Err(CanonError::new(
                        CanonErrorCode::NonfiniteNumber,
                        format!("non-finite JSON number `{tok}` is forbidden"),
                    ));
                }
                return Ok(CanonValue::Null);
            }
            return Err(CanonError::new(
                CanonErrorCode::NonintegerNumber,
                format!("non-integer or scientific-notation JSON number `{tok}` is forbidden"),
            ));
        }

        let token = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| {
            CanonError::new(CanonErrorCode::Syntax, format!("number UTF-8 error: {e}"))
        })?;
        // Normalize integer `-0` to `0`
        if token == "-0" {
            return Ok(CanonValue::Int(0));
        }

        let digits = if negative { &token[1..] } else { token };
        let mut mag: u64 = 0;
        let limit = MAX_SAFE_INT as u64;
        for &d in digits.as_bytes() {
            let digit = u64::from(d - b'0');
            match mag.checked_mul(10).and_then(|m| m.checked_add(digit)) {
                Some(next) if next <= limit => mag = next,
                _ => {
                    return Err(CanonError::new(
                        CanonErrorCode::UnsafeInteger,
                        format!(
                            "integer `{token}` is outside IEEE-754 safe integer range [{MIN_SAFE_INT}, {MAX_SAFE_INT}]"
                        ),
                    ));
                }
            }
        }
        let signed = if negative { -(mag as i64) } else { mag as i64 };
        Ok(CanonValue::Int(signed))
    }
}

fn write_canon_value(value: &CanonValue, out: &mut String) {
    match value {
        CanonValue::Null => out.push_str("null"),
        CanonValue::Bool(true) => out.push_str("true"),
        CanonValue::Bool(false) => out.push_str("false"),
        CanonValue::Int(n) => {
            use std::fmt::Write as _;
            let _ = write!(out, "{n}");
        }
        CanonValue::Str(s) => write_canon_string(s, out),
        CanonValue::Array(arr) => {
            out.push('[');
            for (i, item) in arr.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_canon_value(item, out);
            }
            out.push(']');
        }
        CanonValue::Object(map) => {
            out.push('{');
            for (i, (k, v)) in map.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_canon_string(k, out);
                out.push(':');
                write_canon_value(v, out);
            }
            out.push('}');
        }
    }
}

fn write_canon_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\u{0008}' => out.push_str("\\b"),
            '\u{0009}' => out.push_str("\\t"),
            '\u{000A}' => out.push_str("\\n"),
            '\u{000C}' => out.push_str("\\f"),
            '\u{000D}' => out.push_str("\\r"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            // Note: `/` (U+002F) and all scalars >= U+0020 (including BMP & astral) emitted verbatim as UTF-8.
            c => out.push(c),
        }
    }
    out.push('"');
}
