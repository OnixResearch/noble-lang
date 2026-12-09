//! Core `ProofScope` and `RefinementError` types shared by `noble-pcc` receipt ingestion and
//! linkset admission.
//!
//! The legacy Alive2 refinement store, LLVM IR loop-free analyzer, `register-refinement`,
//! `resolve-pinned`, and `resolve-and-check-call` commands live in `crates/noble-pcc-legacy`.

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use noble_pcc_core::extent_math::{
    MAX_ADMISSIBLE_UNBOUNDED_LEN as CORE_MAX_ADMISSIBLE_UNBOUNDED_LEN,
    UNBOUNDED_MAX_N_EXCLUSIVE as CORE_UNBOUNDED_MAX_N_EXCLUSIVE,
};

pub const UNBOUNDED_MAX_N_EXCLUSIVE: u64 = CORE_UNBOUNDED_MAX_N_EXCLUSIVE;
pub const DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN: u64 = CORE_MAX_ADMISSIBLE_UNBOUNDED_LEN;
pub const DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN_STR: &str = "4611686018427387903";

// ---------------------------------------------------------------------------
// First-Class Proof Scope (`GPU-HW-48B` + `GPU-HW-49B` exact-u64 string serialization)
// ---------------------------------------------------------------------------

/// Machine-checked domain of validity for a proved refinement or PCC certificate.
///
/// Backwards-compatible with legacy records (`proof_scope: None`). When present,
/// `resolve-pinned --call-len <N>` and `resolve-and-check-call` enforce `admits_call_len(N)`
/// fail-closed with `E_REFINEMENT_SCOPE_EXCEEDED`.
///
/// `ProofScope::Unbounded` ALWAYS serializes exact decimal `max_admissible_len_str` alongside
/// `max_admissible_len` to eliminate JS Float64 rounding (`2^62 - 1 -> 2^62`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofScope {
    /// Arbitrary-`n` inductive loop-invariant proof valid for every `0 <= n <= max_admissible_len`.
    Unbounded { max_admissible_len: u64 },
    /// Bounded-length proof valid ONLY for lengths explicitly listed in `lengths`.
    Bounded { lengths: Vec<u64> },
    /// Straight-line / loop-free kernel valid for all inputs.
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
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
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
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let wire = ProofScopeWire::deserialize(deserializer)?;
        match wire {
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
                (None, Some(s)) => {
                    let parsed = s.parse::<u64>().map_err(serde::de::Error::custom)?;
                    Ok(ProofScope::Unbounded {
                        max_admissible_len: parsed,
                    })
                }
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
            _ => None,
        }
    }

    pub fn parse_cli(raw: &str) -> Result<Self, RefinementError> {
        let trimmed = raw.trim();
        if trimmed.eq_ignore_ascii_case("unbounded") {
            return Ok(Self::default_unbounded());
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
            return Ok(Self::Unbounded { max_admissible_len });
        }
        if trimmed.eq_ignore_ascii_case("loop-free") || trimmed.eq_ignore_ascii_case("loop_free") {
            return Ok(Self::LoopFree);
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
            return Ok(Self::Bounded { lengths });
        }
        Err(RefinementError::new(
            "E_USAGE",
            format!(
                "invalid --proof-scope `{raw}` (expected `unbounded`, `unbounded:<MAX>`, `bounded:<0,1,2,4>`, or `loop-free`)"
            ),
        ))
    }

    pub fn admits_call_len(&self, call_len: u64) -> bool {
        match self {
            ProofScope::Unbounded { max_admissible_len } => call_len <= *max_admissible_len,
            ProofScope::Bounded { lengths } => lengths.contains(&call_len),
            ProofScope::LoopFree => true,
        }
    }

    pub fn format_relation_op(&self) -> String {
        match self {
            ProofScope::Unbounded { max_admissible_len } => {
                format!("⊑[∀n≤{max_admissible_len}]")
            }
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
}


// ---------------------------------------------------------------------------
// Structured Fail-Closed Errors
// ---------------------------------------------------------------------------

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
        u64::from_str_radix(hex, 16).map_err(|_| {
            RefinementError::new(
                "E_USAGE",
                format!("invalid hex u64 `{raw}` for {flag}"),
            )
        })
    } else {
        trimmed.parse::<u64>().map_err(|_| {
            RefinementError::new(
                "E_USAGE",
                format!("invalid u64 `{raw}` for {flag}"),
            )
        })
    }
}
