#![forbid(unsafe_code)]
//! Strict RFC 8259 JSON object parser enforcing:
//! - Hard byte-size cap (`max_bytes`)
//! - Strict duplicate-key rejection at EVERY nesting level
//! - Hard nesting depth cap (`max_depth`)
//! - Non-object root rejection
//! - Trailing-token rejection
//! - Null-byte / control-character smuggling defense in keys

use alloc::{borrow::ToOwned, format, string::String, vec::Vec};
use core::fmt;

use crate::error::{
    FirewallError, E_DUPLICATE_JSON_KEY, E_JSON_DEPTH_EXCEEDED, E_JSON_SYNTAX, E_NON_OBJECT_ROOT,
    E_PAYLOAD_TOO_LARGE, E_PROMPT_INJECTION,
};

/// Maximum JSON container elements permitted in a single array/object to bound allocation.
pub const MAX_JSON_CONTAINER_ITEMS: usize = 4096;

fn has_disallowed_key_chars(key: &str) -> bool {
    key.chars().any(|c| {
        c == '\0'
            || (c as u32) < 0x20
            || c == '\x7f'
            || matches!(
                c,
                '\u{00AD}'
                    | '\u{034F}'
                    | '\u{061C}'
                    | '\u{200B}'..='\u{200F}'
                    | '\u{202A}'..='\u{202E}'
                    | '\u{2060}'..='\u{2064}'
                    | '\u{2066}'..='\u{2069}'
                    | '\u{FEFF}'
            )
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum StrictFailure {
    DuplicateKey(String),
    ControlCharKey(String),
    DepthExceeded(usize),
    ContainerTooLarge(usize),
}

struct BoundedStrictSeed<'a> {
    depth: usize,
    max_depth: usize,
    failure: &'a mut Option<StrictFailure>,
}

impl<'de> serde::de::DeserializeSeed<'de> for BoundedStrictSeed<'_> {
    type Value = serde_json::Value;

    fn deserialize<D: serde::Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> serde::de::Visitor<'de> for BoundedStrictSeed<'_> {
    type Value = serde_json::Value;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("strict RFC 8259 JSON value without duplicate keys")
    }

    fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Bool(v))
    }

    fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }

    fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }

    fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Self::Value, E> {
        serde_json::Number::from_f64(v)
            .map(serde_json::Value::Number)
            .ok_or_else(|| E::custom("non-finite JSON float"))
    }

    fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v.to_owned()))
    }

    fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v))
    }

    fn visit_none<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }

    fn visit_unit<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        let next_depth = self.depth.saturating_add(1);
        if next_depth > self.max_depth {
            *self.failure = Some(StrictFailure::DepthExceeded(next_depth));
            return Err(serde::de::Error::custom(format!(
                "JSON nesting depth {next_depth} exceeds max {}",
                self.max_depth
            )));
        }
        let initial_cap = seq.size_hint().unwrap_or(0).min(256);
        let mut items = Vec::with_capacity(initial_cap);
        while let Some(elem) = seq.next_element_seed(BoundedStrictSeed {
            depth: next_depth,
            max_depth: self.max_depth,
            failure: self.failure,
        })? {
            if items.len() >= MAX_JSON_CONTAINER_ITEMS {
                *self.failure = Some(StrictFailure::ContainerTooLarge(MAX_JSON_CONTAINER_ITEMS));
                return Err(serde::de::Error::custom("JSON array exceeds max element cap"));
            }
            items.push(elem);
        }
        Ok(serde_json::Value::Array(items))
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let next_depth = self.depth.saturating_add(1);
        if next_depth > self.max_depth {
            *self.failure = Some(StrictFailure::DepthExceeded(next_depth));
            return Err(serde::de::Error::custom(format!(
                "JSON nesting depth {next_depth} exceeds max {}",
                self.max_depth
            )));
        }
        let mut obj = serde_json::Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if obj.len() >= MAX_JSON_CONTAINER_ITEMS {
                *self.failure = Some(StrictFailure::ContainerTooLarge(MAX_JSON_CONTAINER_ITEMS));
                return Err(serde::de::Error::custom("JSON object exceeds max key cap"));
            }
            if has_disallowed_key_chars(&key) {
                *self.failure = Some(StrictFailure::ControlCharKey(key.clone()));
                return Err(serde::de::Error::custom(
                    "JSON object key contains forbidden control/invisible character",
                ));
            }
            if obj.contains_key(&key) {
                *self.failure = Some(StrictFailure::DuplicateKey(key.clone()));
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON object key `{key}`"
                )));
            }
            let val = map.next_value_seed(BoundedStrictSeed {
                depth: next_depth,
                max_depth: self.max_depth,
                failure: self.failure,
            })?;
            obj.insert(key, val);
        }
        Ok(serde_json::Value::Object(obj))
    }
}

/// Parse UTF-8 JSON bytes strictly as a JSON object with hard byte-size and nesting-depth caps
/// and zero-tolerance duplicate-key rejection at every nesting level.
pub fn parse_strict_json_object_bounded(
    raw_bytes: &[u8],
    max_bytes: usize,
    max_depth: usize,
) -> Result<serde_json::Value, FirewallError> {
    if raw_bytes.len() > max_bytes {
        return Err(FirewallError::new(
            E_PAYLOAD_TOO_LARGE,
            format!("payload size {} B exceeds max {max_bytes} B", raw_bytes.len()),
        ));
    }
    let raw_str = core::str::from_utf8(raw_bytes)
        .map_err(|e| FirewallError::new(E_JSON_SYNTAX, format!("payload is not valid UTF-8: {e}")))?;

    let mut failure = None;
    let mut de = serde_json::Deserializer::from_str(raw_str);
    let parsed = serde::de::DeserializeSeed::deserialize(
        BoundedStrictSeed {
            depth: 0,
            max_depth,
            failure: &mut failure,
        },
        &mut de,
    );
    if let Some(fail) = failure {
        return match fail {
            StrictFailure::DuplicateKey(k) => Err(FirewallError::new(
                E_DUPLICATE_JSON_KEY,
                format!("RFC 8259 strict JSON rejected duplicate object key `{k}`"),
            )),
            StrictFailure::ControlCharKey(_) => Err(FirewallError::new(
                E_PROMPT_INJECTION,
                "strict JSON rejected forbidden NUL/control/invisible character in object key",
            )),
            StrictFailure::DepthExceeded(d) => Err(FirewallError::new(
                E_JSON_DEPTH_EXCEEDED,
                format!("JSON nesting depth {d} exceeds policy limit {max_depth}"),
            )),
            StrictFailure::ContainerTooLarge(cap) => Err(FirewallError::new(
                E_PAYLOAD_TOO_LARGE,
                format!("JSON container exceeds max element cap {cap}"),
            )),
        };
    }
    let val = parsed.map_err(|e| FirewallError::new(E_JSON_SYNTAX, format!("JSON syntax error: {e}")))?;
    de.end()
        .map_err(|e| FirewallError::new(E_JSON_SYNTAX, format!("trailing data after JSON root: {e}")))?;
    if !val.is_object() {
        return Err(FirewallError::new(
            E_NON_OBJECT_ROOT,
            "JSON-RPC 2.0 root payload must be a JSON object",
        ));
    }
    Ok(val)
}
