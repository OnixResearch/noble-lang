#![forbid(unsafe_code)]
//! Local `ProofScope` and `RefinementError` types for `noble-lower` utilities
//! (`propagate_hash`, `unikernel`, `pcc_mem`).

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofScope {
    Unbounded { max_admissible_len: u64 },
    Bounded { lengths: Vec<u64> },
    LoopFree,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum ProofScopeWire {
    Unbounded {
        #[serde(default)]
        max_admissible_len: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        max_admissible_len_str: Option<String>,
    },
    Bounded {
        lengths: Vec<u64>,
    },
    LoopFree,
}

impl Serialize for ProofScope {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let wire = match self {
            ProofScope::Unbounded { max_admissible_len } => ProofScopeWire::Unbounded {
                max_admissible_len: Some(*max_admissible_len),
                max_admissible_len_str: Some(max_admissible_len.to_string()),
            },
            ProofScope::Bounded { lengths } => ProofScopeWire::Bounded {
                lengths: lengths.clone(),
            },
            ProofScope::LoopFree => ProofScopeWire::LoopFree,
        };
        wire.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for ProofScope {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        match ProofScopeWire::deserialize(deserializer)? {
            ProofScopeWire::Unbounded {
                max_admissible_len,
                max_admissible_len_str,
            } => match (max_admissible_len, max_admissible_len_str) {
                (Some(n), Some(s)) => {
                    let parsed = s.parse::<u64>().map_err(serde::de::Error::custom)?;
                    if parsed != n {
                        return Err(serde::de::Error::custom(format!(
                            "ProofScope::Unbounded max_admissible_len ({n}) != max_admissible_len_str (`{s}`)"
                        )));
                    }
                    Ok(ProofScope::Unbounded {
                        max_admissible_len: n,
                    })
                }
                (Some(n), None) => Ok(ProofScope::Unbounded {
                    max_admissible_len: n,
                }),
                (None, Some(s)) => Ok(ProofScope::Unbounded {
                    max_admissible_len: s.parse::<u64>().map_err(serde::de::Error::custom)?,
                }),
                (None, None) => Err(serde::de::Error::custom(
                    "ProofScope::Unbounded requires max_admissible_len or max_admissible_len_str",
                )),
            },
            ProofScopeWire::Bounded { lengths } => Ok(ProofScope::Bounded { lengths }),
            ProofScopeWire::LoopFree => Ok(ProofScope::LoopFree),
        }
    }
}

impl ProofScope {
    pub fn default_unbounded() -> Self {
        Self::Unbounded {
            max_admissible_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
        }
    }

    pub fn max_admissible_len_str(&self) -> Option<String> {
        match self {
            ProofScope::Unbounded { max_admissible_len } => Some(max_admissible_len.to_string()),
            ProofScope::Bounded { .. } | ProofScope::LoopFree => None,
        }
    }

    pub fn admits_call_len(&self, call_len: u64) -> bool {
        match self {
            ProofScope::Unbounded { max_admissible_len } => call_len <= *max_admissible_len,
            ProofScope::Bounded { lengths } => lengths.contains(&call_len),
            ProofScope::LoopFree => true,
        }
    }
}

pub const UNBOUNDED_MAX_N_EXCLUSIVE: u64 =
    noble_pcc_elf_core::extent_math::UNBOUNDED_MAX_N_EXCLUSIVE;
pub const DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN: u64 =
    noble_pcc_elf_core::extent_math::MAX_ADMISSIBLE_UNBOUNDED_LEN;
pub const DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN_STR: &str = "4611686018427387903";

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RefinementError {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub details: Option<Value>,
}

impl RefinementError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            details: None,
        }
    }

    pub fn with_details(mut self, details: Value) -> Self {
        self.details = Some(details);
        self
    }

    pub fn to_json(&self) -> Value {
        let mut obj = json!({
            "status": "rejected",
            "admission_status": "rejected",
            "verified": false,
            "numeric_preflight_ok": false,
            "call_admitted": false,
            "unconditional_call_admitted": false,
            "code": self.code,
            "error": self.message,
        });
        if let Some(d) = &self.details {
            obj["details"] = d.clone();
        }
        obj
    }
}

impl std::fmt::Display for RefinementError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}
