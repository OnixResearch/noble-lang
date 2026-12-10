//! Core `ProofScope` type shared by `noble-pcc` receipt ingestion and linkset admission.
//!
//! Legacy Alive2 refinement store, `RefinementError`, and CLI parsing live in
//! `crates/noble-pcc-legacy/src/refinement_store.rs`.

use serde::{Deserialize, Serialize};

use noble_pcc_core::extent_math::MAX_ADMISSIBLE_UNBOUNDED_LEN as CORE_MAX_ADMISSIBLE_UNBOUNDED_LEN;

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
    Bounded { lengths: Vec<u64> },
    LoopFree,
}

impl Serialize for ProofScope {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let wire = match self {
            ProofScope::Unbounded { max_admissible_len } => ProofScopeWire::Unbounded {
                max_admissible_len: Some(*max_admissible_len),
                max_admissible_len_str: Some(max_admissible_len.to_string()),
            },
            ProofScope::Bounded { lengths } => ProofScopeWire::Bounded { lengths: lengths.clone() },
            ProofScope::LoopFree => ProofScopeWire::LoopFree,
        };
        wire.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for ProofScope {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        match ProofScopeWire::deserialize(deserializer)? {
            ProofScopeWire::Unbounded { max_admissible_len, max_admissible_len_str } => {
                match (max_admissible_len, max_admissible_len_str) {
                    (Some(n), Some(s)) => {
                        let parsed = s.parse::<u64>().map_err(serde::de::Error::custom)?;
                        if parsed != n {
                            return Err(serde::de::Error::custom(format!(
                                "ProofScope::Unbounded max_admissible_len ({n}) != max_admissible_len_str (`{s}`)"
                            )));
                        }
                        Ok(ProofScope::Unbounded { max_admissible_len: n })
                    }
                    (Some(n), None) => Ok(ProofScope::Unbounded { max_admissible_len: n }),
                    (None, Some(s)) => Ok(ProofScope::Unbounded {
                        max_admissible_len: s.parse::<u64>().map_err(serde::de::Error::custom)?,
                    }),
                    (None, None) => Err(serde::de::Error::custom(
                        "ProofScope::Unbounded requires max_admissible_len or max_admissible_len_str",
                    )),
                }
            }
            ProofScopeWire::Bounded { lengths } => Ok(ProofScope::Bounded { lengths }),
            ProofScopeWire::LoopFree => Ok(ProofScope::LoopFree),
        }
    }
}

impl ProofScope {
    pub fn default_unbounded() -> Self {
        Self::Unbounded { max_admissible_len: CORE_MAX_ADMISSIBLE_UNBOUNDED_LEN }
    }

    pub fn max_admissible_len_str(&self) -> Option<String> {
        match self {
            ProofScope::Unbounded { max_admissible_len } => Some(max_admissible_len.to_string()),
            _ => None,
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
