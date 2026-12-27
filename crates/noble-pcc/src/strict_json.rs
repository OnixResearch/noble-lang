use alloc::{borrow::ToOwned, collections::BTreeMap, string::String};
use core::fmt;
use noble_verify_core::{
    ports::concat_strs,
    witness_envelope::mini_json::{
        parse_strict_json, JsonErrMap, JsonValue, MiniJsonError, StrictObj,
    },
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrictJsonError {
    DuplicateKey(String),
    NonObjectRoot,
    Syntax(String),
}

impl core::error::Error for StrictJsonError {}

impl fmt::Display for StrictJsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateKey(k) => write!(f, "duplicate JSON object key `{k}`"),
            Self::NonObjectRoot => f.write_str("root JSON value must be an object"),
            Self::Syntax(m) => f.write_str(m),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_strict_json_object(raw: &str) -> Result<BTreeMap<String, JsonValue>, StrictJsonError> {
    let v = match parse_strict_json(raw) {
        Ok(val) => val,
        Err(MiniJsonError::DuplicateKey(k)) => return Err(StrictJsonError::DuplicateKey(k)),
        Err(MiniJsonError::DepthExceeded) => {
            return Err(StrictJsonError::Syntax("depth exceeded".to_owned()))
        }
        Err(MiniJsonError::IntegerOverflow(m)) => return Err(StrictJsonError::Syntax(m)),
        Err(MiniJsonError::Syntax(m)) => return Err(StrictJsonError::Syntax(m)),
    };
    match v {
        JsonValue::Object(m) => Ok(m),
        _ => Err(StrictJsonError::NonObjectRoot),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_strict_json_mapped(
    raw: &str,
    dup: &'static str,
    bad: &'static str,
    lbl: &str,
) -> Result<BTreeMap<String, JsonValue>, (&'static str, String)> {
    match parse_strict_json_object(raw) {
        Ok(m) => Ok(m),
        Err(StrictJsonError::DuplicateKey(k)) => Err((
            dup,
            concat_strs(&[lbl, " duplicate JSON key `", k.as_str(), "`"]),
        )),
        Err(StrictJsonError::NonObjectRoot) => Err((bad, concat_strs(&[lbl, " non-object"]))),
        Err(StrictJsonError::Syntax(m)) => Err((bad, concat_strs(&[lbl, ": ", m.as_str()]))),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DecodeObjError {
    Duplicate(String),
    Unknown(String),
    Bad(String),
}

#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<MiniJsonError> for DecodeObjError {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: MiniJsonError) -> Self { vstd::prelude::arbitrary() }
}
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<MiniJsonError> for DecodeObjError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: MiniJsonError) -> Self {
        match e {
            MiniJsonError::DuplicateKey(k) => Self::Duplicate(k),
            MiniJsonError::DepthExceeded => Self::Bad("depth".to_owned()),
            MiniJsonError::IntegerOverflow(m) => Self::Bad(m),
            MiniJsonError::Syntax(m) => Self::Bad(m),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl JsonErrMap for DecodeObjError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn missing(key: &str) -> Self {
        Self::Bad(concat_strs(&["missing field `", key, "`"]))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn unknown(key: &str) -> Self {
        Self::Unknown(key.to_owned())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub type DecodeObj<'a> = StrictObj<'a, DecodeObjError>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn map_decode_err(
    err: DecodeObjError,
    dup: &'static str,
    unk: &'static str,
    bad: &'static str,
    lbl: &str,
) -> (&'static str, String) {
    match err {
        DecodeObjError::Duplicate(k) => (
            dup,
            concat_strs(&[lbl, " duplicate JSON key `", k.as_str(), "`"]),
        ),
        DecodeObjError::Unknown(k) => (
            unk,
            concat_strs(&[lbl, ": unknown field `", k.as_str(), "`"]),
        ),
        DecodeObjError::Bad(m) => (bad, concat_strs(&[lbl, ": ", m.as_str()])),
    }
}
