#![forbid(unsafe_code)]
//! Resource Evidence & Checked Bound Arithmetic (`noble-verify-core::resource_bound`).
//!
//! Enforces:
//! - Closed [`ResourceUnit`] & [`AccountingRule`] enums (zero implicit unit coercion).
//! - Private-constructor [`ProvenBound`] (ZERO `Deserialize`, ZERO `Default`, rejects
//!   `u64::MAX` sentinel placeholders fail-closed with [`E_BOUND_PLACEHOLDER_FORBIDDEN`]).
//! - Exact checked `u64` evaluation (`checked_add`/`checked_mul` ONLY; overflow ->
//!   [`E_BOUND_OVERFLOW`]) and strict JSON deserialization rejecting negative or
//!   overflowing big-int values with [`E_BOUND_OVERFLOW`].
//! - Unit-safe multi-point domain comparison [`compare_bounds`] rejecting unit mismatches
//!   ([`E_BOUND_UNIT_MISMATCH`]) and detecting crossing bounds ([`BoundOrder::IncomparableCrossing`]).

use alloc::{
    boxed::Box,
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use crate::evidence::ExecutionModel;
use crate::witness_envelope::mini_json::{
    escape_json_string, parse_strict_json, JsonValue, MiniJsonError,
};

/// Domain tag for canonical BLAKE3 digest of a [`ProvenBound`].
pub const PROVEN_BOUND_DIGEST_DOMAIN: &str = "noble-proven-bound-digest/v1";

/// Maximum AST depth permitted for [`BoundExpr`].
pub const MAX_BOUND_EXPR_DEPTH: usize = 32;

/// Denial code: placeholder sentinel (`u64::MAX`) used as a proven bound.
pub const E_BOUND_PLACEHOLDER_FORBIDDEN: &str = "E_BOUND_PLACEHOLDER_FORBIDDEN";
/// Denial code: arithmetic overflow during bound evaluation or deserialization.
pub const E_BOUND_OVERFLOW: &str = "E_BOUND_OVERFLOW";
/// Denial code: attempted comparison between bounds with incompatible [`ResourceUnit`]s.
pub const E_BOUND_UNIT_MISMATCH: &str = "E_BOUND_UNIT_MISMATCH";
/// Denial code: [`AccountingRule`] does not match the declared [`ResourceUnit`].
pub const E_BOUND_ACCOUNTING_UNIT_MISMATCH: &str = "E_BOUND_ACCOUNTING_UNIT_MISMATCH";
/// Denial code: bound expression references a variable not present in the evaluation environment.
pub const E_BOUND_UNKNOWN_VAR: &str = "E_BOUND_UNKNOWN_VAR";
/// Denial code: domain comparison invoked with zero sample points.
pub const E_BOUND_EMPTY_DOMAIN: &str = "E_BOUND_EMPTY_DOMAIN";
/// Denial code: invalid parameter domain or sample point outside declared [`InputDomain`].
pub const E_BOUND_OUT_OF_DOMAIN: &str = "E_BOUND_OUT_OF_DOMAIN";
/// Denial code: missing or empty theorem reference on [`ProvenBound`].
pub const E_BOUND_MISSING_THEOREM_REF: &str = "E_BOUND_MISSING_THEOREM_REF";
/// Denial code: [`BoundExpr`] exceeded maximum nesting depth.
pub const E_BOUND_MAX_DEPTH: &str = "E_BOUND_MAX_DEPTH";
/// Denial code: malformed canonical JSON for [`BoundExpr`].
pub const E_BOUND_JSON_INVALID: &str = "E_BOUND_JSON_INVALID";

/// Fail-closed error returned by resource-bound construction, evaluation, serialization, or comparison.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceBoundError {
    pub code: &'static str,
    pub message: String,
}

impl ResourceBoundError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ResourceBoundError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Closed enum of resource accounting units. Bounds in different units are NEVER comparable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResourceUnit {
    InclusiveNativeInstructions,
    RegionFragments,
    SourceSteps,
    StackBytes,
}

impl ResourceUnit {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InclusiveNativeInstructions => "inclusive_native_instructions",
            Self::RegionFragments => "region_fragments",
            Self::SourceSteps => "source_steps",
            Self::StackBytes => "stack_bytes",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, ResourceBoundError> {
        match raw {
            "inclusive_native_instructions" => Ok(Self::InclusiveNativeInstructions),
            "region_fragments" => Ok(Self::RegionFragments),
            "source_steps" => Ok(Self::SourceSteps),
            "stack_bytes" => Ok(Self::StackBytes),
            other => Err(ResourceBoundError::new(
                E_BOUND_JSON_INVALID,
                format!("unknown resource unit `{other}`"),
            )),
        }
    }
}

/// Closed enum of explicit resource accounting rules paired 1-to-1 with [`ResourceUnit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccountingRule {
    InclusiveNativeInsnCount,
    RegionFragmentExecutions,
    SourceStepFuel,
    StaticPeakStackBytes,
}

impl AccountingRule {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InclusiveNativeInsnCount => "inclusive_native_insn_count",
            Self::RegionFragmentExecutions => "region_fragment_executions",
            Self::SourceStepFuel => "source_step_fuel",
            Self::StaticPeakStackBytes => "static_peak_stack_bytes",
        }
    }

    pub const fn expected_unit(self) -> ResourceUnit {
        match self {
            Self::InclusiveNativeInsnCount => ResourceUnit::InclusiveNativeInstructions,
            Self::RegionFragmentExecutions => ResourceUnit::RegionFragments,
            Self::SourceStepFuel => ResourceUnit::SourceSteps,
            Self::StaticPeakStackBytes => ResourceUnit::StackBytes,
        }
    }
}

/// Inclusive non-negative range for one named input measure in an [`InputDomain`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InputParamRange {
    pub min: u64,
    pub max: Option<u64>,
}

impl InputParamRange {
    pub fn validate(&self, param_name: &str) -> Result<(), ResourceBoundError> {
        if param_name.is_empty()
            || !param_name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err(ResourceBoundError::new(
                E_BOUND_OUT_OF_DOMAIN,
                format!("invalid parameter name `{param_name}` in InputDomain"),
            ));
        }
        if let Some(max) = self.max {
            if self.min > max {
                return Err(ResourceBoundError::new(
                    E_BOUND_OUT_OF_DOMAIN,
                    format!(
                        "invalid InputParamRange for `{param_name}`: min ({}) > max ({max})",
                        self.min
                    ),
                ));
            }
            if max == u64::MAX {
                return Err(ResourceBoundError::new(
                    E_BOUND_PLACEHOLDER_FORBIDDEN,
                    format!("parameter `{param_name}` max uses forbidden u64::MAX sentinel"),
                ));
            }
        }
        Ok(())
    }

    pub const fn contains(&self, val: u64) -> bool {
        if val < self.min {
            return false;
        }
        match self.max {
            Some(max) => val <= max,
            None => true,
        }
    }
}

/// Named input domain over which a [`ProvenBound`] holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputDomain {
    pub name: String,
    pub params: BTreeMap<String, InputParamRange>,
}

impl InputDomain {
    pub fn new(
        name: impl Into<String>,
        params: BTreeMap<String, InputParamRange>,
    ) -> Result<Self, ResourceBoundError> {
        let name = name.into();
        if name.is_empty() {
            return Err(ResourceBoundError::new(
                E_BOUND_OUT_OF_DOMAIN,
                "InputDomain name must be non-empty",
            ));
        }
        for (k, range) in &params {
            range.validate(k)?;
        }
        Ok(Self { name, params })
    }

    pub fn validate(&self) -> Result<(), ResourceBoundError> {
        if self.name.is_empty() {
            return Err(ResourceBoundError::new(
                E_BOUND_OUT_OF_DOMAIN,
                "InputDomain name must be non-empty",
            ));
        }
        for (k, range) in &self.params {
            range.validate(k)?;
        }
        Ok(())
    }

    pub fn check_point(&self, env: &BTreeMap<String, u64>) -> Result<(), ResourceBoundError> {
        for (param, range) in &self.params {
            let val = env.get(param).copied().ok_or_else(|| {
                ResourceBoundError::new(
                    E_BOUND_UNKNOWN_VAR,
                    format!("missing domain variable `{param}` in evaluation point"),
                )
            })?;
            if !range.contains(val) {
                return Err(ResourceBoundError::new(
                    E_BOUND_OUT_OF_DOMAIN,
                    format!(
                        "value {val} for `{param}` falls outside domain `{}` [{}, {:?}]",
                        self.name, range.min, range.max
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Evaluable closed arithmetic expression over named non-negative input measures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundExpr {
    Const(u64),
    Var(String),
    Linear {
        coeff: u64,
        var: String,
        offset: u64,
    },
    Affine2 {
        coeff_a: u64,
        var_a: String,
        coeff_b: u64,
        var_b: String,
        offset: u64,
    },
    Add(Box<BoundExpr>, Box<BoundExpr>),
    Sum(Vec<BoundExpr>),
    Mul(Box<BoundExpr>, Box<BoundExpr>),
    Max(Box<BoundExpr>, Box<BoundExpr>),
}

impl BoundExpr {
    /// Checks AST nesting depth and rejects `u64::MAX` placeholder sentinels anywhere in the tree.
    pub fn validate_no_placeholder(&self) -> Result<(), ResourceBoundError> {
        self.validate_recursive(0)
    }

    fn validate_recursive(&self, depth: usize) -> Result<(), ResourceBoundError> {
        if depth > MAX_BOUND_EXPR_DEPTH {
            return Err(ResourceBoundError::new(
                E_BOUND_MAX_DEPTH,
                format!("BoundExpr depth exceeds maximum {MAX_BOUND_EXPR_DEPTH}"),
            ));
        }
        match self {
            Self::Const(v) => {
                if *v == u64::MAX {
                    return Err(ResourceBoundError::new(
                        E_BOUND_PLACEHOLDER_FORBIDDEN,
                        "placeholder constant u64::MAX is forbidden in ProvenBound",
                    ));
                }
                Ok(())
            }
            Self::Var(name) => validate_var_ident(name),
            Self::Linear { coeff, var, offset } => {
                validate_var_ident(var)?;
                if *coeff == u64::MAX || *offset == u64::MAX {
                    return Err(ResourceBoundError::new(
                        E_BOUND_PLACEHOLDER_FORBIDDEN,
                        "placeholder u64::MAX coefficient/offset is forbidden in ProvenBound",
                    ));
                }
                Ok(())
            }
            Self::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => {
                validate_var_ident(var_a)?;
                validate_var_ident(var_b)?;
                if *coeff_a == u64::MAX || *coeff_b == u64::MAX || *offset == u64::MAX {
                    return Err(ResourceBoundError::new(
                        E_BOUND_PLACEHOLDER_FORBIDDEN,
                        "placeholder u64::MAX affine coefficient/offset is forbidden in ProvenBound",
                    ));
                }
                Ok(())
            }
            Self::Add(lhs, rhs) | Self::Mul(lhs, rhs) | Self::Max(lhs, rhs) => {
                lhs.validate_recursive(depth + 1)?;
                rhs.validate_recursive(depth + 1)
            }
            Self::Sum(terms) => {
                for term in terms {
                    term.validate_recursive(depth + 1)?;
                }
                Ok(())
            }
        }
    }

    /// Evaluates the bound expression using strictly checked `u64` arithmetic.
    ///
    /// Never wraps, saturates, or narrows; any overflow returns `Err(E_BOUND_OVERFLOW)`.
    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, ResourceBoundError> {
        self.eval_recursive(env, 0)
    }

    fn eval_recursive(
        &self,
        env: &BTreeMap<String, u64>,
        depth: usize,
    ) -> Result<u64, ResourceBoundError> {
        if depth > MAX_BOUND_EXPR_DEPTH {
            return Err(ResourceBoundError::new(
                E_BOUND_MAX_DEPTH,
                format!("BoundExpr depth exceeds maximum {MAX_BOUND_EXPR_DEPTH}"),
            ));
        }
        match self {
            Self::Const(v) => Ok(*v),
            Self::Var(name) => env.get(name).copied().ok_or_else(|| {
                ResourceBoundError::new(
                    E_BOUND_UNKNOWN_VAR,
                    format!("unbound variable `{name}` in BoundExpr"),
                )
            }),
            Self::Linear { coeff, var, offset } => {
                let x = env.get(var).copied().ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_UNKNOWN_VAR,
                        format!("unbound variable `{var}` in Linear BoundExpr"),
                    )
                })?;
                let prod = coeff.checked_mul(x).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing {coeff} * {var}({x})"),
                    )
                })?;
                prod.checked_add(*offset).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing ({coeff} * {var}({x})) + {offset}"),
                    )
                })
            }
            Self::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => {
                let xa = env.get(var_a).copied().ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_UNKNOWN_VAR,
                        format!("unbound variable `{var_a}` in Affine2 BoundExpr"),
                    )
                })?;
                let xb = env.get(var_b).copied().ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_UNKNOWN_VAR,
                        format!("unbound variable `{var_b}` in Affine2 BoundExpr"),
                    )
                })?;
                let pa = coeff_a.checked_mul(xa).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing {coeff_a} * {var_a}({xa})"),
                    )
                })?;
                let pb = coeff_b.checked_mul(xb).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing {coeff_b} * {var_b}({xb})"),
                    )
                })?;
                let sum_ab = pa.checked_add(pb).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing {pa} + {pb}"),
                    )
                })?;
                sum_ab.checked_add(*offset).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing {sum_ab} + {offset}"),
                    )
                })
            }
            Self::Add(lhs, rhs) => {
                let a = lhs.eval_recursive(env, depth + 1)?;
                let b = rhs.eval_recursive(env, depth + 1)?;
                a.checked_add(b).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing {a} + {b}"),
                    )
                })
            }
            Self::Sum(terms) => {
                let mut acc = 0u64;
                for term in terms {
                    let v = term.eval_recursive(env, depth + 1)?;
                    acc = acc.checked_add(v).ok_or_else(|| {
                        ResourceBoundError::new(
                            E_BOUND_OVERFLOW,
                            format!("u64 overflow computing sum {acc} + {v}"),
                        )
                    })?;
                }
                Ok(acc)
            }
            Self::Mul(lhs, rhs) => {
                let a = lhs.eval_recursive(env, depth + 1)?;
                let b = rhs.eval_recursive(env, depth + 1)?;
                a.checked_mul(b).ok_or_else(|| {
                    ResourceBoundError::new(
                        E_BOUND_OVERFLOW,
                        format!("u64 overflow computing {a} * {b}"),
                    )
                })
            }
            Self::Max(lhs, rhs) => {
                let a = lhs.eval_recursive(env, depth + 1)?;
                let b = rhs.eval_recursive(env, depth + 1)?;
                Ok(if a >= b { a } else { b })
            }
        }
    }

    /// Serializes this [`BoundExpr`] into canonical exact-integer JSON (decimal strings for u64
    /// to prevent binary64 rounding across JSON consumers).
    pub fn to_canonical_json(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out);
        out
    }

    fn write_json(&self, out: &mut String) {
        match self {
            Self::Const(v) => {
                out.push_str("{\"op\":\"const\",\"value\":");
                out.push_str(&escape_json_string(&v.to_string()));
                out.push('}');
            }
            Self::Var(name) => {
                out.push_str("{\"op\":\"var\",\"var\":");
                out.push_str(&escape_json_string(name));
                out.push('}');
            }
            Self::Linear { coeff, var, offset } => {
                out.push_str("{\"op\":\"linear\",\"coeff\":");
                out.push_str(&escape_json_string(&coeff.to_string()));
                out.push_str(",\"var\":");
                out.push_str(&escape_json_string(var));
                out.push_str(",\"offset\":");
                out.push_str(&escape_json_string(&offset.to_string()));
                out.push('}');
            }
            Self::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            } => {
                out.push_str("{\"op\":\"affine2\",\"coeff_a\":");
                out.push_str(&escape_json_string(&coeff_a.to_string()));
                out.push_str(",\"var_a\":");
                out.push_str(&escape_json_string(var_a));
                out.push_str(",\"coeff_b\":");
                out.push_str(&escape_json_string(&coeff_b.to_string()));
                out.push_str(",\"var_b\":");
                out.push_str(&escape_json_string(var_b));
                out.push_str(",\"offset\":");
                out.push_str(&escape_json_string(&offset.to_string()));
                out.push('}');
            }
            Self::Add(lhs, rhs) => {
                out.push_str("{\"op\":\"add\",\"lhs\":");
                lhs.write_json(out);
                out.push_str(",\"rhs\":");
                rhs.write_json(out);
                out.push('}');
            }
            Self::Sum(terms) => {
                out.push_str("{\"op\":\"sum\",\"terms\":[");
                for (idx, t) in terms.iter().enumerate() {
                    if idx > 0 {
                        out.push(',');
                    }
                    t.write_json(out);
                }
                out.push_str("]}");
            }
            Self::Mul(lhs, rhs) => {
                out.push_str("{\"op\":\"mul\",\"lhs\":");
                lhs.write_json(out);
                out.push_str(",\"rhs\":");
                rhs.write_json(out);
                out.push('}');
            }
            Self::Max(lhs, rhs) => {
                out.push_str("{\"op\":\"max\",\"lhs\":");
                lhs.write_json(out);
                out.push_str(",\"rhs\":");
                rhs.write_json(out);
                out.push('}');
            }
        }
    }

    /// Parses a [`BoundExpr`] from strict JSON, enforcing exact `u64` bounds.
    ///
    /// Overflowing big-int strings / numbers (`> u64::MAX`) and negative numbers fail closed
    /// with [`E_BOUND_OVERFLOW`].
    pub fn from_canonical_json(raw: &str) -> Result<Self, ResourceBoundError> {
        let root = parse_strict_json(raw).map_err(map_bound_json_err)?;
        parse_bound_expr_val(&root, 0)
    }
}

fn validate_var_ident(name: &str) -> Result<(), ResourceBoundError> {
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(ResourceBoundError::new(
            E_BOUND_UNKNOWN_VAR,
            format!("invalid variable identifier `{name}` in BoundExpr"),
        ));
    }
    Ok(())
}

fn map_bound_json_err(err: MiniJsonError) -> ResourceBoundError {
    match err {
        MiniJsonError::IntegerOverflow(msg) => ResourceBoundError::new(E_BOUND_OVERFLOW, msg),
        MiniJsonError::DepthExceeded => {
            ResourceBoundError::new(E_BOUND_MAX_DEPTH, "BoundExpr JSON exceeded max depth")
        }
        MiniJsonError::DuplicateKey(k) => ResourceBoundError::new(
            E_BOUND_JSON_INVALID,
            format!("duplicate JSON key `{k}` in BoundExpr"),
        ),
        MiniJsonError::Syntax(msg) => ResourceBoundError::new(E_BOUND_JSON_INVALID, msg),
    }
}

fn reject_unknown_bound_keys(
    obj: &BTreeMap<String, JsonValue>,
    allowed: &[&str],
    op: &str,
) -> Result<(), ResourceBoundError> {
    for k in obj.keys() {
        if !allowed.contains(&k.as_str()) {
            return Err(ResourceBoundError::new(
                E_BOUND_JSON_INVALID,
                format!("unknown field `{k}` in BoundExpr `{op}`"),
            ));
        }
    }
    Ok(())
}

fn req_bound_field<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
    op: &str,
) -> Result<&'a JsonValue, ResourceBoundError> {
    obj.get(key).ok_or_else(|| {
        ResourceBoundError::new(
            E_BOUND_JSON_INVALID,
            format!("missing field `{key}` in BoundExpr `{op}`"),
        )
    })
}

fn parse_bound_expr_val(val: &JsonValue, depth: usize) -> Result<BoundExpr, ResourceBoundError> {
    if depth > MAX_BOUND_EXPR_DEPTH {
        return Err(ResourceBoundError::new(
            E_BOUND_MAX_DEPTH,
            format!("BoundExpr depth exceeds maximum {MAX_BOUND_EXPR_DEPTH}"),
        ));
    }
    let obj = val.as_object().map_err(map_bound_json_err)?;
    let op = req_bound_field(obj, "op", "root")?
        .as_str()
        .map_err(map_bound_json_err)?;
    match op {
        "const" => {
            reject_unknown_bound_keys(obj, &["op", "value"], op)?;
            let value = req_bound_field(obj, "value", op)?
                .as_u64_strict()
                .map_err(map_bound_json_err)?;
            Ok(BoundExpr::Const(value))
        }
        "var" => {
            reject_unknown_bound_keys(obj, &["op", "var"], op)?;
            let var = req_bound_field(obj, "var", op)?
                .as_str()
                .map_err(map_bound_json_err)?
                .to_string();
            validate_var_ident(&var)?;
            Ok(BoundExpr::Var(var))
        }
        "linear" => {
            reject_unknown_bound_keys(obj, &["op", "coeff", "var", "offset"], op)?;
            let coeff = req_bound_field(obj, "coeff", op)?
                .as_u64_strict()
                .map_err(map_bound_json_err)?;
            let var = req_bound_field(obj, "var", op)?
                .as_str()
                .map_err(map_bound_json_err)?
                .to_string();
            validate_var_ident(&var)?;
            let offset = req_bound_field(obj, "offset", op)?
                .as_u64_strict()
                .map_err(map_bound_json_err)?;
            Ok(BoundExpr::Linear { coeff, var, offset })
        }
        "affine2" => {
            reject_unknown_bound_keys(
                obj,
                &["op", "coeff_a", "var_a", "coeff_b", "var_b", "offset"],
                op,
            )?;
            let coeff_a = req_bound_field(obj, "coeff_a", op)?
                .as_u64_strict()
                .map_err(map_bound_json_err)?;
            let var_a = req_bound_field(obj, "var_a", op)?
                .as_str()
                .map_err(map_bound_json_err)?
                .to_string();
            validate_var_ident(&var_a)?;
            let coeff_b = req_bound_field(obj, "coeff_b", op)?
                .as_u64_strict()
                .map_err(map_bound_json_err)?;
            let var_b = req_bound_field(obj, "var_b", op)?
                .as_str()
                .map_err(map_bound_json_err)?
                .to_string();
            validate_var_ident(&var_b)?;
            let offset = req_bound_field(obj, "offset", op)?
                .as_u64_strict()
                .map_err(map_bound_json_err)?;
            Ok(BoundExpr::Affine2 {
                coeff_a,
                var_a,
                coeff_b,
                var_b,
                offset,
            })
        }
        "add" => {
            reject_unknown_bound_keys(obj, &["op", "lhs", "rhs"], op)?;
            let lhs = parse_bound_expr_val(req_bound_field(obj, "lhs", op)?, depth + 1)?;
            let rhs = parse_bound_expr_val(req_bound_field(obj, "rhs", op)?, depth + 1)?;
            Ok(BoundExpr::Add(Box::new(lhs), Box::new(rhs)))
        }
        "sum" => {
            reject_unknown_bound_keys(obj, &["op", "terms"], op)?;
            let arr = req_bound_field(obj, "terms", op)?
                .as_array()
                .map_err(map_bound_json_err)?;
            let mut terms = Vec::with_capacity(arr.len());
            for item in arr {
                terms.push(parse_bound_expr_val(item, depth + 1)?);
            }
            Ok(BoundExpr::Sum(terms))
        }
        "mul" => {
            reject_unknown_bound_keys(obj, &["op", "lhs", "rhs"], op)?;
            let lhs = parse_bound_expr_val(req_bound_field(obj, "lhs", op)?, depth + 1)?;
            let rhs = parse_bound_expr_val(req_bound_field(obj, "rhs", op)?, depth + 1)?;
            Ok(BoundExpr::Mul(Box::new(lhs), Box::new(rhs)))
        }
        "max" => {
            reject_unknown_bound_keys(obj, &["op", "lhs", "rhs"], op)?;
            let lhs = parse_bound_expr_val(req_bound_field(obj, "lhs", op)?, depth + 1)?;
            let rhs = parse_bound_expr_val(req_bound_field(obj, "rhs", op)?, depth + 1)?;
            Ok(BoundExpr::Max(Box::new(lhs), Box::new(rhs)))
        }
        other => Err(ResourceBoundError::new(
            E_BOUND_JSON_INVALID,
            format!("unknown BoundExpr op `{other}`"),
        )),
    }
}

/// Private-constructor verified resource bound (ZERO `Deserialize`, ZERO `Default`).
///
/// Guarantees:
/// - No `u64::MAX` placeholder sentinel anywhere in `expr` or `input_domain`.
/// - `accounting_rule` matches `unit`.
/// - Non-empty `theorem_ref`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenBound {
    unit: ResourceUnit,
    input_domain: InputDomain,
    expr: BoundExpr,
    execution_model: ExecutionModel,
    accounting_rule: AccountingRule,
    theorem_ref: String,
}

impl ProvenBound {
    /// Constructs a validated [`ProvenBound`], rejecting placeholder `u64::MAX` markers,
    /// empty theorem references, invalid input domains, and unit/rule mismatches.
    pub fn new(
        unit: ResourceUnit,
        input_domain: InputDomain,
        expr: BoundExpr,
        execution_model: ExecutionModel,
        accounting_rule: AccountingRule,
        theorem_ref: impl Into<String>,
    ) -> Result<Self, ResourceBoundError> {
        let theorem_ref = theorem_ref.into();
        if theorem_ref.is_empty() {
            return Err(ResourceBoundError::new(
                E_BOUND_MISSING_THEOREM_REF,
                "ProvenBound requires a non-empty theorem_ref",
            ));
        }
        if accounting_rule.expected_unit() != unit {
            return Err(ResourceBoundError::new(
                E_BOUND_ACCOUNTING_UNIT_MISMATCH,
                format!(
                    "accounting rule `{}` requires unit `{}`, got `{}`",
                    accounting_rule.as_str(),
                    accounting_rule.expected_unit().as_str(),
                    unit.as_str()
                ),
            ));
        }
        input_domain.validate()?;
        expr.validate_no_placeholder()?;
        Ok(Self {
            unit,
            input_domain,
            expr,
            execution_model,
            accounting_rule,
            theorem_ref,
        })
    }

    pub const fn unit(&self) -> ResourceUnit {
        self.unit
    }

    pub fn input_domain(&self) -> &InputDomain {
        &self.input_domain
    }

    pub fn expr(&self) -> &BoundExpr {
        &self.expr
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn accounting_rule(&self) -> AccountingRule {
        self.accounting_rule
    }

    pub fn theorem_ref(&self) -> &str {
        &self.theorem_ref
    }

    /// Evaluates this bound at `env` after checking `env` lies inside `input_domain`.
    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, ResourceBoundError> {
        self.input_domain.check_point(env)?;
        self.expr.eval_u64(env)
    }

    /// Canonical BLAKE3 digest covering EVERY field of [`ProvenBound`] (ZERO `..` wildcards).
    pub fn digest_blake3(&self) -> [u8; 32] {
        let Self {
            unit,
            input_domain,
            expr,
            execution_model,
            accounting_rule,
            theorem_ref,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(PROVEN_BOUND_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        let unit_s = unit.as_str();
        h.update(&(unit_s.len() as u64).to_le_bytes());
        h.update(unit_s.as_bytes());
        let rule_s = accounting_rule.as_str();
        h.update(&(rule_s.len() as u64).to_le_bytes());
        h.update(rule_s.as_bytes());
        let model_digest = execution_model.digest_blake3();
        h.update(&model_digest);
        let InputDomain { name, params } = input_domain;
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&(params.len() as u64).to_le_bytes());
        for (k, InputParamRange { min, max }) in params {
            h.update(&(k.len() as u64).to_le_bytes());
            h.update(k.as_bytes());
            h.update(&min.to_le_bytes());
            match max {
                Some(m) => {
                    h.update(&[1u8]);
                    h.update(&m.to_le_bytes());
                }
                None => {
                    h.update(&[0u8]);
                }
            }
        }
        let expr_json = expr.to_canonical_json();
        h.update(&(expr_json.len() as u64).to_le_bytes());
        h.update(expr_json.as_bytes());
        h.update(&(theorem_ref.len() as u64).to_le_bytes());
        h.update(theorem_ref.as_bytes());
        *h.finalize().as_bytes()
    }
}

/// Closed enum separating unproven/absent resource bounds from a [`ProvenBound`] (ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResourceEvidence {
    NotEstablished,
    Proven(Box<ProvenBound>),
}

impl ResourceEvidence {
    /// Wraps a validated [`ProvenBound`] into [`ResourceEvidence::Proven`].
    pub fn proven(bound: ProvenBound) -> Self {
        Self::Proven(Box::new(bound))
    }

    pub fn as_proven(&self) -> Option<&ProvenBound> {
        match self {
            Self::NotEstablished => None,
            Self::Proven(b) => Some(b.as_ref()),
        }
    }
}

/// Result of comparing two [`ProvenBound`]s across a multi-point domain sample.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundOrder {
    EqualOnDomain,
    LhsStrictlyTighter,
    RhsStrictlyTighter,
    IncomparableCrossing {
        lhs_smaller_at: BTreeMap<String, u64>,
        rhs_smaller_at: BTreeMap<String, u64>,
        lhs_at_first: u64,
        rhs_at_first: u64,
        lhs_at_second: u64,
        rhs_at_second: u64,
    },
}

/// Compares two [`ProvenBound`]s across explicit `domain_points`.
///
/// - Refuses unit mismatches fail-closed with [`E_BOUND_UNIT_MISMATCH`].
/// - Refuses empty point sets with [`E_BOUND_EMPTY_DOMAIN`].
/// - Uses exact checked `u64` evaluation at every point (`E_BOUND_OVERFLOW` on overflow).
/// - Detects crossing bounds cleanly rather than collapsing to a single point scalar.
pub fn compare_bounds(
    lhs: &ProvenBound,
    rhs: &ProvenBound,
    domain_points: &[BTreeMap<String, u64>],
) -> Result<BoundOrder, ResourceBoundError> {
    if lhs.unit() != rhs.unit() {
        return Err(ResourceBoundError::new(
            E_BOUND_UNIT_MISMATCH,
            format!(
                "cannot compare bounds in different units: `{}` vs `{}`",
                lhs.unit().as_str(),
                rhs.unit().as_str()
            ),
        ));
    }
    if domain_points.is_empty() {
        return Err(ResourceBoundError::new(
            E_BOUND_EMPTY_DOMAIN,
            "compare_bounds requires at least one domain point",
        ));
    }

    let mut first_lhs_smaller: Option<(BTreeMap<String, u64>, u64, u64)> = None;
    let mut first_rhs_smaller: Option<(BTreeMap<String, u64>, u64, u64)> = None;

    for point in domain_points {
        let lv = lhs.eval_u64(point)?;
        let rv = rhs.eval_u64(point)?;
        if lv < rv && first_lhs_smaller.is_none() {
            first_lhs_smaller = Some((point.clone(), lv, rv));
        } else if rv < lv && first_rhs_smaller.is_none() {
            first_rhs_smaller = Some((point.clone(), lv, rv));
        }
    }

    match (first_lhs_smaller, first_rhs_smaller) {
        (None, None) => Ok(BoundOrder::EqualOnDomain),
        (Some(_), None) => Ok(BoundOrder::LhsStrictlyTighter),
        (None, Some(_)) => Ok(BoundOrder::RhsStrictlyTighter),
        (Some((pt1, l1, r1)), Some((pt2, l2, r2))) => Ok(BoundOrder::IncomparableCrossing {
            lhs_smaller_at: pt1,
            rhs_smaller_at: pt2,
            lhs_at_first: l1,
            rhs_at_first: r1,
            lhs_at_second: l2,
            rhs_at_second: r2,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn n_domain() -> InputDomain {
        let mut params = BTreeMap::new();
        params.insert(
            "n".to_string(),
            InputParamRange {
                min: 0,
                max: Some(1_000_000),
            },
        );
        InputDomain::new("n_len", params).expect("valid domain")
    }

    #[test]
    fn rejects_placeholder_u64_max_and_detects_overflow() {
        let err = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            n_domain(),
            BoundExpr::Const(u64::MAX),
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.bad_placeholder",
        )
        .expect_err("must reject u64::MAX placeholder");
        assert_eq!(err.code, E_BOUND_PLACEHOLDER_FORBIDDEN);

        let expr = BoundExpr::Linear {
            coeff: 20,
            var: "n".to_string(),
            offset: 100,
        };
        let mut env = BTreeMap::new();
        env.insert("n".to_string(), u64::MAX / 10);
        let overflow = expr.eval_u64(&env).expect_err("must detect mul overflow");
        assert_eq!(overflow.code, E_BOUND_OVERFLOW);

        let big_json = r#"{"op":"const","value":"18446744073709551616"}"#;
        let big_err =
            BoundExpr::from_canonical_json(big_json).expect_err("must reject u64::MAX+1 json");
        assert_eq!(big_err.code, E_BOUND_OVERFLOW);

        let neg_json = r#"{"op":"const","value":-1}"#;
        let neg_err =
            BoundExpr::from_canonical_json(neg_json).expect_err("must reject negative json");
        assert_eq!(neg_err.code, E_BOUND_OVERFLOW);
    }

    #[test]
    fn unit_mismatch_and_crossing_bounds_detected() {
        let b_insns_a = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            n_domain(),
            BoundExpr::Linear {
                coeff: 20,
                var: "n".to_string(),
                offset: 100,
            },
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.bound_a",
        )
        .expect("valid bound a");

        let b_insns_b = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            n_domain(),
            BoundExpr::Linear {
                coeff: 2,
                var: "n".to_string(),
                offset: 1000,
            },
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.bound_b",
        )
        .expect("valid bound b");

        let b_frags = ProvenBound::new(
            ResourceUnit::RegionFragments,
            n_domain(),
            BoundExpr::Linear {
                coeff: 2,
                var: "n".to_string(),
                offset: 10,
            },
            ExecutionModel::NobleRegionMachine,
            AccountingRule::RegionFragmentExecutions,
            "Noble.bound_frags",
        )
        .expect("valid fragment bound");

        let pts = vec![
            BTreeMap::from([("n".to_string(), 10u64)]),
            BTreeMap::from([("n".to_string(), 50u64)]),
            BTreeMap::from([("n".to_string(), 100u64)]),
        ];

        let unit_err =
            compare_bounds(&b_insns_a, &b_frags, &pts).expect_err("must reject mixed units");
        assert_eq!(unit_err.code, E_BOUND_UNIT_MISMATCH);

        let ord = compare_bounds(&b_insns_a, &b_insns_b, &pts).expect("same unit comparison");
        match ord {
            BoundOrder::IncomparableCrossing {
                lhs_smaller_at,
                rhs_smaller_at,
                lhs_at_first,
                rhs_at_first,
                lhs_at_second,
                rhs_at_second,
            } => {
                assert_eq!(lhs_smaller_at.get("n"), Some(&10));
                assert_eq!(rhs_smaller_at.get("n"), Some(&100));
                assert_eq!((lhs_at_first, rhs_at_first), (300, 1020));
                assert_eq!((lhs_at_second, rhs_at_second), (2100, 1200));
            }
            other => panic!("expected IncomparableCrossing, got {other:?}"),
        }
    }
}
