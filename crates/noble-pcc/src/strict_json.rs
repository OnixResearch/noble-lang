use serde::de::{self, DeserializeOwned, DeserializeSeed, Visitor};
use serde_json::{Map, Number, Value as V};
use std::fmt;
type S = String;
type SS = &'static str;
type R<T, E> = Result<T, E>;
type Sj = StrictJsonError;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrictJsonError {
    DuplicateKey(S),
    NonObjectRoot,
    Syntax(S),
}
impl std::error::Error for Sj {}
impl fmt::Display for Sj {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateKey(k) => write!(f, "duplicate JSON object key `{k}`"),
            Self::NonObjectRoot => f.write_str("root JSON value must be an object"),
            Self::Syntax(m) => f.write_str(m),
        }
    }
}
struct Seed<'a>(&'a mut Option<S>);
impl<'de> DeserializeSeed<'de> for Seed<'_> {
    type Value = V;
    fn deserialize<D: de::Deserializer<'de>>(self, d: D) -> R<V, D::Error> {
        d.deserialize_any(self)
    }
}
macro_rules! vv {
    ($($f:ident($($v:ident : $t:ty)?) => $e:expr),+) => {
        $(fn $f<E>(self $(, $v: $t)?) -> R<V, E> { Ok($e) })+
    };
}
impl<'de> Visitor<'de> for Seed<'_> {
    type Value = V;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("JSON")
    }
    vv!(
        visit_bool(v: bool) => V::Bool(v),
        visit_i64(v: i64) => V::Number(v.into()),
        visit_u64(v: u64) => V::Number(v.into()),
        visit_str(v: &str) => V::String(v.into()),
        visit_string(v: S) => V::String(v),
        visit_unit() => V::Null,
        visit_none() => V::Null
    );
    fn visit_f64<E: de::Error>(self, v: f64) -> R<V, E> {
        Number::from_f64(v)
            .map(V::Number)
            .ok_or_else(|| E::custom("non-finite"))
    }
    fn visit_seq<A: de::SeqAccess<'de>>(self, mut s: A) -> R<V, A::Error> {
        let mut o = Vec::with_capacity(s.size_hint().unwrap_or(0).min(1024));
        while let Some(e) = s.next_element_seed(Seed(self.0))? {
            o.push(e);
        }
        Ok(V::Array(o))
    }
    fn visit_map<A: de::MapAccess<'de>>(self, mut m: A) -> R<V, A::Error> {
        let mut o = Map::new();
        while let Some(k) = m.next_key::<S>()? {
            if o.contains_key(&k) {
                *self.0 = Some(k);
                return Err(de::Error::custom("duplicate JSON key"));
            }
            o.insert(k, m.next_value_seed(Seed(self.0))?);
        }
        Ok(V::Object(o))
    }
}
pub fn parse_strict_json_object(raw: &str) -> R<V, Sj> {
    let (mut dup, mut de) = (None, serde_json::Deserializer::from_str(raw));
    let se = |e: serde_json::Error| Sj::Syntax(e.to_string());
    let p = Seed(&mut dup).deserialize(&mut de);
    if let Some(k) = dup {
        return Err(Sj::DuplicateKey(k));
    }
    let v = p.map_err(se)?;
    de.end().map_err(se)?;
    v.is_object().then_some(v).ok_or(Sj::NonObjectRoot)
}
pub fn parse_strict_json_mapped<E>(
    raw: &str,
    dup: SS,
    bad: SS,
    lbl: &str,
    mk: fn(SS, S) -> E,
) -> R<V, E> {
    parse_strict_json_object(raw).map_err(|e| match e {
        Sj::DuplicateKey(k) => mk(dup, format!("{lbl} duplicate JSON key `{k}`")),
        Sj::NonObjectRoot => mk(bad, format!("{lbl} non-object")),
        Sj::Syntax(m) => mk(bad, format!("{lbl}: {m}")),
    })
}
pub fn parse_strict_json_as<T: DeserializeOwned, E>(
    raw: &str,
    dup: SS,
    unk: SS,
    bad: SS,
    lbl: &str,
    mk: fn(SS, S) -> E,
) -> R<T, E> {
    serde_json::from_value(parse_strict_json_mapped(raw, dup, bad, lbl, mk)?).map_err(|e| {
        let m = e.to_string();
        mk(
            if m.contains("unknown field") {
                unk
            } else {
                bad
            },
            format!("{lbl}: {m}"),
        )
    })
}
