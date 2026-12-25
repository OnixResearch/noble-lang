use serde::de::{self, DeserializeOwned, DeserializeSeed, Visitor};
use serde_json::{Map, Number, Value};
use std::fmt;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrictJsonError {
    DuplicateKey(String),
    NonObjectRoot,
    Syntax(String),
}
impl std::error::Error for StrictJsonError {}
impl fmt::Display for StrictJsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateKey(k) => write!(f, "duplicate JSON object key `{k}`"),
            Self::NonObjectRoot => f.write_str(
                "root JSON value must be an object (positional array structs are forbidden)",
            ),
            Self::Syntax(m) => f.write_str(m),
        }
    }
}
struct Seed<'a>(&'a mut Option<String>);
impl<'de> DeserializeSeed<'de> for Seed<'_> {
    type Value = Value;
    fn deserialize<D: de::Deserializer<'de>>(self, d: D) -> Result<Value, D::Error> {
        d.deserialize_any(self)
    }
}
macro_rules! visit_val {
    ($($f:ident($t:ty) => $e:expr),+ $(,)?) => {
        $( fn $f<E>(self, v: $t) -> Result<Value, E> { Ok($e(v)) } )+
    };
}
impl<'de> Visitor<'de> for Seed<'_> {
    type Value = Value;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("valid JSON without duplicate keys")
    }
    visit_val!(
        visit_bool(bool) => Value::Bool,
        visit_i64(i64) => |n: i64| Value::Number(n.into()),
        visit_u64(u64) => |n: u64| Value::Number(n.into()),
        visit_str(&str) => |s: &str| Value::String(s.to_owned()),
        visit_string(String) => Value::String,
    );
    fn visit_f64<E: de::Error>(self, v: f64) -> Result<Value, E> {
        Number::from_f64(v)
            .map(Value::Number)
            .ok_or_else(|| E::custom("non-finite JSON float"))
    }
    fn visit_unit<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }
    fn visit_none<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }
    fn visit_seq<A: de::SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut out = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(1024));
        while let Some(e) = seq.next_element_seed(Seed(self.0))? {
            out.push(e);
        }
        Ok(Value::Array(out))
    }
    fn visit_map<A: de::MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
        let mut obj = Map::new();
        while let Some(k) = map.next_key::<String>()? {
            if obj.contains_key(&k) {
                *self.0 = Some(k.clone());
                return Err(de::Error::custom(format!(
                    "duplicate JSON object key `{k}`"
                )));
            }
            obj.insert(k, map.next_value_seed(Seed(self.0))?);
        }
        Ok(Value::Object(obj))
    }
}
pub fn parse_strict_json_object(raw: &str) -> Result<Value, StrictJsonError> {
    let (mut dup, mut de) = (None, serde_json::Deserializer::from_str(raw));
    let parsed = Seed(&mut dup).deserialize(&mut de);
    if let Some(k) = dup {
        return Err(StrictJsonError::DuplicateKey(k));
    }
    let val = parsed.map_err(|e| StrictJsonError::Syntax(e.to_string()))?;
    de.end()
        .map_err(|e| StrictJsonError::Syntax(e.to_string()))?;
    val.is_object()
        .then_some(val)
        .ok_or(StrictJsonError::NonObjectRoot)
}
pub fn parse_strict_json_mapped<E>(
    raw: &str,
    dup: &'static str,
    bad: &'static str,
    lbl: &str,
    mk: fn(&'static str, String) -> E,
) -> Result<Value, E> {
    parse_strict_json_object(raw).map_err(|e| match e {
        StrictJsonError::DuplicateKey(k) => mk(dup, format!("{lbl} JSON duplicate key `{k}`")),
        StrictJsonError::NonObjectRoot => mk(bad, format!("{lbl} JSON root must be an object")),
        StrictJsonError::Syntax(m) => mk(bad, format!("{lbl} JSON syntax error: {m}")),
    })
}
pub fn parse_strict_json_as<T: DeserializeOwned, E>(
    raw: &str,
    dup: &'static str,
    unk: &'static str,
    bad: &'static str,
    lbl: &str,
    mk: fn(&'static str, String) -> E,
) -> Result<T, E> {
    serde_json::from_value(parse_strict_json_mapped(raw, dup, bad, lbl, mk)?).map_err(|e| {
        let m = e.to_string();
        mk(
            if m.contains("unknown field") {
                unk
            } else {
                bad
            },
            format!("{lbl} JSON: {m}"),
        )
    })
}
