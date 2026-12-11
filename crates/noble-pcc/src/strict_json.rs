#![forbid(unsafe_code)]
//! Strict JSON object decoder (`R35 P2-1`) owned directly by the Option B `noble-pcc` TCB.
//! Rejects duplicate keys at any nesting level, non-object roots, invalid syntax, and trailing tokens.

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrictJsonError {
    DuplicateKey(String),
    NonObjectRoot,
    Syntax(String),
}

impl fmt::Display for StrictJsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateKey(k) => write!(f, "duplicate JSON object key `{k}`"),
            Self::NonObjectRoot => write!(f, "root JSON value must be an object (positional array structs are forbidden)"),
            Self::Syntax(msg) => write!(f, "{msg}"),
        }
    }
}

impl std::error::Error for StrictJsonError {}

struct StrictJsonValueSeed<'a> { dup_key: &'a mut Option<String> }

impl<'de> serde::de::DeserializeSeed<'de> for StrictJsonValueSeed<'_> {
    type Value = serde_json::Value;
    fn deserialize<D: serde::Deserializer<'de>>(self, d: D) -> Result<Self::Value, D::Error> {
        d.deserialize_any(self)
    }
}

impl<'de> serde::de::Visitor<'de> for StrictJsonValueSeed<'_> {
    type Value = serde_json::Value;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("any valid JSON value without duplicate object keys")
    }
    fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> { Ok(serde_json::Value::Bool(v)) }
    fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> { Ok(serde_json::Value::Number(v.into())) }
    fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> { Ok(serde_json::Value::Number(v.into())) }
    fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Self::Value, E> {
        serde_json::Number::from_f64(v).map(serde_json::Value::Number).ok_or_else(|| E::custom("non-finite JSON float"))
    }
    fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> { Ok(serde_json::Value::String(v.to_owned())) }
    fn visit_string<E>(self, v: String) -> Result<Self::Value, E> { Ok(serde_json::Value::String(v)) }
    fn visit_none<E>(self) -> Result<Self::Value, E> { Ok(serde_json::Value::Null) }
    fn visit_unit<E>(self) -> Result<Self::Value, E> { Ok(serde_json::Value::Null) }
    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        let mut vec = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(1024));
        while let Some(elem) = seq.next_element_seed(StrictJsonValueSeed { dup_key: self.dup_key })? {
            vec.push(elem);
        }
        Ok(serde_json::Value::Array(vec))
    }
    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut obj = serde_json::Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if obj.contains_key(&key) {
                *self.dup_key = Some(key.clone());
                return Err(serde::de::Error::custom(format!("duplicate JSON object key `{key}`")));
            }
            let val = map.next_value_seed(StrictJsonValueSeed { dup_key: self.dup_key })?;
            obj.insert(key, val);
        }
        Ok(serde_json::Value::Object(obj))
    }
}

/// Parse a raw JSON string strictly as a JSON object (`R35 P2-1`), rejecting duplicate keys at
/// any nesting level, non-object roots, syntax errors, and trailing tokens.
pub fn parse_strict_json_object(raw: &str) -> Result<serde_json::Value, StrictJsonError> {
    let mut dup_key = None;
    let mut de = serde_json::Deserializer::from_str(raw);
    let parsed = serde::de::DeserializeSeed::deserialize(StrictJsonValueSeed { dup_key: &mut dup_key }, &mut de);
    if let Some(key) = dup_key {
        return Err(StrictJsonError::DuplicateKey(key));
    }
    let val = parsed.map_err(|e| StrictJsonError::Syntax(e.to_string()))?;
    de.end().map_err(|e| StrictJsonError::Syntax(e.to_string()))?;
    if !val.is_object() {
        return Err(StrictJsonError::NonObjectRoot);
    }
    Ok(val)
}

#[cfg(test)]
mod tests {
    use super::{parse_strict_json_object, StrictJsonError};

    #[test]
    fn strict_json_rejects_duplicate_keys_and_non_object_roots() {
        assert_eq!(parse_strict_json_object(r#"[1, 2]"#), Err(StrictJsonError::NonObjectRoot));
        assert_eq!(parse_strict_json_object(r#"{"a":1,"a":2}"#), Err(StrictJsonError::DuplicateKey("a".to_string())));
        assert_eq!(parse_strict_json_object(r#"{"outer":{"k":1,"k":2}}"#), Err(StrictJsonError::DuplicateKey("k".to_string())));
        assert!(matches!(parse_strict_json_object(r#"{"a":1} trailing"#), Err(StrictJsonError::Syntax(_))));
        assert!(parse_strict_json_object(r#"{"a":1,"b":[true,null,"x"]}"#).is_ok());
    }
}
