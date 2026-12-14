#![forbid(unsafe_code)]
//! Shared `ProofScope` and `RefinementError` types extracted during Step 6 retirement of
//! `refinement_store.rs` (superseded by offline-first `crates/noble-store-core`).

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
    noble_pcc_core::extent_math::UNBOUNDED_MAX_N_EXCLUSIVE;
pub const DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN: u64 =
    noble_pcc_core::extent_math::MAX_ADMISSIBLE_UNBOUNDED_LEN;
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

pub fn parse_u64_dec_or_hex(raw: &str, flag: &str) -> Result<u64, RefinementError> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16)
            .map_err(|_| RefinementError::new("E_USAGE", format!("invalid hex u64 `{raw}` for {flag}")))
    } else {
        trimmed
            .parse::<u64>()
            .map_err(|_| RefinementError::new("E_USAGE", format!("invalid u64 `{raw}` for {flag}")))
    }
}

pub fn parse_proof_scope_cli(raw: &str) -> Result<ProofScope, RefinementError> {
    let trimmed = raw.trim();
    if trimmed.eq_ignore_ascii_case("unbounded") {
        return Ok(ProofScope::default_unbounded());
    }
    if let Some(rest) = trimmed
        .strip_prefix("unbounded:")
        .or_else(|| trimmed.strip_prefix("UNBOUNDED:"))
    {
        let max_admissible_len = rest.trim().parse::<u64>().map_err(|_| {
            RefinementError::new(
                "E_USAGE",
                format!("invalid unbounded max length `{rest}` in --proof-scope"),
            )
        })?;
        return Ok(ProofScope::Unbounded { max_admissible_len });
    }
    if trimmed.eq_ignore_ascii_case("loop-free") || trimmed.eq_ignore_ascii_case("loop_free") {
        return Ok(ProofScope::LoopFree);
    }
    if let Some(rest) = trimmed
        .strip_prefix("bounded:")
        .or_else(|| trimmed.strip_prefix("BOUNDED:"))
    {
        let mut lengths = Vec::new();
        for part in rest.split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            let v = p.parse::<u64>().map_err(|_| {
                RefinementError::new(
                    "E_USAGE",
                    format!("invalid bounded length `{p}` in --proof-scope"),
                )
            })?;
            if !lengths.contains(&v) {
                lengths.push(v);
            }
        }
        if lengths.is_empty() {
            return Err(RefinementError::new(
                "E_USAGE",
                "--proof-scope bounded:<csv> requires at least one length (e.g. bounded:0,1,2,4)",
            ));
        }
        return Ok(ProofScope::Bounded { lengths });
    }
    Err(RefinementError::new(
        "E_USAGE",
        format!("invalid --proof-scope `{raw}` (expected `unbounded`, `unbounded:<MAX>`, `bounded:<0,1,2,4>`, or `loop-free`)"),
    ))
}

pub fn format_proof_scope_relation_op(scope: &ProofScope) -> String {
    match scope {
        ProofScope::Unbounded { max_admissible_len } => format!("⊑[∀n≤{max_admissible_len}]"),
        ProofScope::Bounded { lengths } => {
            let items = lengths
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",");
            format!("⊑[n∈{{{items}}}]")
        }
        ProofScope::LoopFree => "⊑[loop-free]".to_string(),
    }
}
