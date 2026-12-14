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

use noble_pcc_elf_core::admission_core::{
    checked_bound_add_u64, checked_bound_eval_affine, checked_bound_mul_u64, AdmissionCoreError,
};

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
/// Denial code: invalid parameter domain (`min > max`, `min == u64::MAX` unbounded, or bad name).
pub const E_BOUND_INVALID_DOMAIN: &str = "E_BOUND_INVALID_DOMAIN";
/// Denial code: sample point falls outside declared [`InputDomain`].
pub const E_BOUND_OUT_OF_DOMAIN: &str = "E_BOUND_OUT_OF_DOMAIN";
/// Denial code: `BoundExpr` references a variable not declared in `ProvenBound.input_domain.params`.
pub const E_BOUND_UNDECLARED_VAR: &str = "E_BOUND_UNDECLARED_VAR";
/// Denial code: attempted comparison between bounds with differing [`InputDomain`]s.
pub const E_BOUND_DOMAIN_MISMATCH: &str = "E_BOUND_DOMAIN_MISMATCH";
/// Denial code: attempted comparison between bounds with differing [`AccountingRule`]s.
pub const E_BOUND_ACCOUNTING_MISMATCH: &str = "E_BOUND_ACCOUNTING_MISMATCH";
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
                E_BOUND_INVALID_DOMAIN,
                format!("invalid parameter name `{param_name}` in InputDomain"),
            ));
        }
        if self.min == u64::MAX && self.max.is_none() {
            return Err(ResourceBoundError::new(
                E_BOUND_INVALID_DOMAIN,
                format!(
                    "invalid InputParamRange for `{param_name}`: unbounded range starting at u64::MAX is degenerate"
                ),
            ));
        }
        if let Some(max) = self.max {
            if max == u64::MAX {
                return Err(ResourceBoundError::new(
                    E_BOUND_PLACEHOLDER_FORBIDDEN,
                    format!("parameter `{param_name}` max uses forbidden u64::MAX sentinel"),
                ));
            }
            if self.min > max {
                return Err(ResourceBoundError::new(
                    E_BOUND_INVALID_DOMAIN,
                    format!(
                        "invalid InputParamRange for `{param_name}`: min ({}) > max ({max})",
                        self.min
                    ),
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

    /// Walks the AST and verifies EVERY variable referenced anywhere in `self` is declared in
    /// `input_domain.params` (failing closed with [`E_BOUND_UNDECLARED_VAR`]).
    pub fn validate_vars_declared(
        &self,
        input_domain: &InputDomain,
    ) -> Result<(), ResourceBoundError> {
        self.validate_vars_recursive(input_domain, 0)
    }

    fn validate_vars_recursive(
        &self,
        input_domain: &InputDomain,
        depth: usize,
    ) -> Result<(), ResourceBoundError> {
        if depth > MAX_BOUND_EXPR_DEPTH {
            return Err(ResourceBoundError::new(
                E_BOUND_MAX_DEPTH,
                format!("BoundExpr depth exceeds maximum {MAX_BOUND_EXPR_DEPTH}"),
            ));
        }
        let check_var = |name: &str| -> Result<(), ResourceBoundError> {
            if !input_domain.params.contains_key(name) {
                return Err(ResourceBoundError::new(
                    E_BOUND_UNDECLARED_VAR,
                    format!(
                        "BoundExpr variable `{name}` is not declared in InputDomain `{}`",
                        input_domain.name
                    ),
                ));
            }
            Ok(())
        };
        match self {
            Self::Const(_) => Ok(()),
            Self::Var(name) => check_var(name),
            Self::Linear {
                coeff: _,
                var,
                offset: _,
            } => check_var(var),
            Self::Affine2 {
                coeff_a: _,
                var_a,
                coeff_b: _,
                var_b,
                offset: _,
            } => {
                check_var(var_a)?;
                check_var(var_b)
            }
            Self::Add(lhs, rhs) | Self::Mul(lhs, rhs) | Self::Max(lhs, rhs) => {
                lhs.validate_vars_recursive(input_domain, depth + 1)?;
                rhs.validate_vars_recursive(input_domain, depth + 1)
            }
            Self::Sum(terms) => {
                for term in terms {
                    term.validate_vars_recursive(input_domain, depth + 1)?;
                }
                Ok(())
            }
        }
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
                checked_bound_eval_affine(*coeff, x, *offset).map_err(|err| {
                    map_bound_core_err(
                        err,
                        format!("affine bound evaluation failed for ({coeff} * {var}({x})) + {offset}"),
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
                let pa = checked_bound_mul_u64(*coeff_a, xa).map_err(|err| {
                    map_bound_core_err(err, format!("u64 bound mul failed computing {coeff_a} * {var_a}({xa})"))
                })?;
                let pb = checked_bound_mul_u64(*coeff_b, xb).map_err(|err| {
                    map_bound_core_err(err, format!("u64 bound mul failed computing {coeff_b} * {var_b}({xb})"))
                })?;
                let sum_ab = checked_bound_add_u64(pa, pb).map_err(|err| {
                    map_bound_core_err(err, format!("u64 bound add failed computing {pa} + {pb}"))
                })?;
                checked_bound_add_u64(sum_ab, *offset).map_err(|err| {
                    map_bound_core_err(err, format!("u64 bound add failed computing {sum_ab} + {offset}"))
                })
            }
            Self::Add(lhs, rhs) => {
                let a = lhs.eval_recursive(env, depth + 1)?;
                let b = rhs.eval_recursive(env, depth + 1)?;
                checked_bound_add_u64(a, b).map_err(|err| {
                    map_bound_core_err(err, format!("u64 bound add failed computing {a} + {b}"))
                })
            }
            Self::Sum(terms) => {
                let mut acc = 0u64;
                for term in terms {
                    let v = term.eval_recursive(env, depth + 1)?;
                    acc = checked_bound_add_u64(acc, v).map_err(|err| {
                        map_bound_core_err(err, format!("u64 bound sum failed computing {acc} + {v}"))
                    })?;
                }
                Ok(acc)
            }
            Self::Mul(lhs, rhs) => {
                let a = lhs.eval_recursive(env, depth + 1)?;
                let b = rhs.eval_recursive(env, depth + 1)?;
                checked_bound_mul_u64(a, b).map_err(|err| {
                    map_bound_core_err(err, format!("u64 bound mul failed computing {a} * {b}"))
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

fn map_bound_core_err(err: AdmissionCoreError, msg: String) -> ResourceBoundError {
    match err {
        AdmissionCoreError::PlaceholderSentinel | AdmissionCoreError::BoundPlaceholderForbidden => {
            ResourceBoundError::new(E_BOUND_PLACEHOLDER_FORBIDDEN, msg)
        }
        AdmissionCoreError::BoundOverflow
        | AdmissionCoreError::CheckerDigestRequired
        | AdmissionCoreError::StatementNotConsumerOwned
        | AdmissionCoreError::CheckerDigestMismatch
        | AdmissionCoreError::BoundedDomainRejected
        | AdmissionCoreError::ModelNotAdmitted
        | AdmissionCoreError::UntrustedBridge
        | AdmissionCoreError::BridgePropertyNotTransferred
        | AdmissionCoreError::BoundRequired
        | AdmissionCoreError::BoundModelMismatch
        | AdmissionCoreError::StackBoundModelMismatch
        | AdmissionCoreError::MissingReturnValue
        | AdmissionCoreError::MissingAccessSafety
        | AdmissionCoreError::MissingAbiRestoration
        | AdmissionCoreError::MissingTermination
        | AdmissionCoreError::MissingSpecAgreement
        | AdmissionCoreError::SpecIdMismatch
        | AdmissionCoreError::IncompleteFinalMemory
        | AdmissionCoreError::MissingLeakagePolicy
        | AdmissionCoreError::LeakageObserverMismatch
        | AdmissionCoreError::LeakagePolicyWeakened
        | AdmissionCoreError::LeakageDeclassificationEscalation => {
            ResourceBoundError::new(E_BOUND_OVERFLOW, msg)
        }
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
        expr.validate_vars_declared(&input_domain)?;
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

/// Compares two [`ProvenBound`]s across caller-supplied `domain_points` PLUS automatically
/// synthesized domain boundary points (each parameter's `min`, midpoint, `max` / upper probe)
/// and exact algebraic crossing points for linear/affine expressions.
///
/// - Refuses unit mismatches fail-closed with [`E_BOUND_UNIT_MISMATCH`].
/// - Refuses accounting-rule mismatches fail-closed with [`E_BOUND_ACCOUNTING_MISMATCH`].
/// - Refuses input-domain mismatches fail-closed with [`E_BOUND_DOMAIN_MISMATCH`].
/// - Refuses empty point sets with [`E_BOUND_EMPTY_DOMAIN`].
/// - Uses exact checked `u64` evaluation at every point (`E_BOUND_OVERFLOW` on overflow).
/// - Detects crossing bounds cleanly even if caller supplies only a single skewed point.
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
    if lhs.accounting_rule() != rhs.accounting_rule() {
        return Err(ResourceBoundError::new(
            E_BOUND_ACCOUNTING_MISMATCH,
            format!(
                "cannot compare bounds with different accounting rules: `{}` vs `{}`",
                lhs.accounting_rule().as_str(),
                rhs.accounting_rule().as_str()
            ),
        ));
    }
    if lhs.input_domain() != rhs.input_domain() {
        return Err(ResourceBoundError::new(
            E_BOUND_DOMAIN_MISMATCH,
            format!(
                "cannot compare bounds over different InputDomains: `{}` vs `{}`",
                lhs.input_domain().name,
                rhs.input_domain().name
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

    let domain = lhs.input_domain();
    let all_bounded = domain.params.values().all(|r| r.max.is_some());
    let auto_points = synthesize_boundary_and_crossing_points(domain, lhs.expr(), rhs.expr());
    for point in &auto_points {
        let eval_res = (lhs.eval_u64(point), rhs.eval_u64(point));
        let (lv, rv) = match eval_res {
            (Ok(l), Ok(r)) => (l, r),
            (Err(e), _) | (_, Err(e)) => {
                if !all_bounded && e.code == E_BOUND_OVERFLOW {
                    // Synthetic upper probes on an unbounded domain may exceed u64 for large
                    // coefficients; skip only overflowing synthetic probes on unbounded domains.
                    continue;
                }
                return Err(e);
            }
        };
        if lv < rv && first_lhs_smaller.is_none() {
            first_lhs_smaller = Some((point.clone(), lv, rv));
        } else if rv < lv && first_rhs_smaller.is_none() {
            first_rhs_smaller = Some((point.clone(), lv, rv));
        }
        if first_lhs_smaller.is_some() && first_rhs_smaller.is_some() {
            break;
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

struct AffineForm {
    coeffs: BTreeMap<String, i128>,
    offset: i128,
}

fn try_extract_affine(expr: &BoundExpr, depth: usize) -> Option<AffineForm> {
    if depth > MAX_BOUND_EXPR_DEPTH {
        return None;
    }
    match expr {
        BoundExpr::Const(v) => Some(AffineForm {
            coeffs: BTreeMap::new(),
            offset: i128::from(*v),
        }),
        BoundExpr::Var(name) => {
            let mut coeffs = BTreeMap::new();
            coeffs.insert(name.clone(), 1i128);
            Some(AffineForm { coeffs, offset: 0 })
        }
        BoundExpr::Linear { coeff, var, offset } => {
            let mut coeffs = BTreeMap::new();
            coeffs.insert(var.clone(), i128::from(*coeff));
            Some(AffineForm {
                coeffs,
                offset: i128::from(*offset),
            })
        }
        BoundExpr::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b,
            offset,
        } => {
            let mut coeffs = BTreeMap::new();
            let entry_a = coeffs.entry(var_a.clone()).or_insert(0i128);
            *entry_a = entry_a.checked_add(i128::from(*coeff_a))?;
            let entry_b = coeffs.entry(var_b.clone()).or_insert(0i128);
            *entry_b = entry_b.checked_add(i128::from(*coeff_b))?;
            Some(AffineForm {
                coeffs,
                offset: i128::from(*offset),
            })
        }
        BoundExpr::Add(lhs, rhs) => {
            let mut a = try_extract_affine(lhs, depth + 1)?;
            let b = try_extract_affine(rhs, depth + 1)?;
            a.offset = a.offset.checked_add(b.offset)?;
            for (k, v) in b.coeffs {
                let entry = a.coeffs.entry(k).or_insert(0i128);
                *entry = entry.checked_add(v)?;
            }
            Some(a)
        }
        BoundExpr::Sum(terms) => {
            let mut acc = AffineForm {
                coeffs: BTreeMap::new(),
                offset: 0,
            };
            for term in terms {
                let t = try_extract_affine(term, depth + 1)?;
                acc.offset = acc.offset.checked_add(t.offset)?;
                for (k, v) in t.coeffs {
                    let entry = acc.coeffs.entry(k).or_insert(0i128);
                    *entry = entry.checked_add(v)?;
                }
            }
            Some(acc)
        }
        BoundExpr::Mul(lhs, rhs) => {
            let a = try_extract_affine(lhs, depth + 1)?;
            let b = try_extract_affine(rhs, depth + 1)?;
            if a.coeffs.is_empty() {
                let factor = a.offset;
                let mut coeffs = BTreeMap::new();
                for (k, v) in b.coeffs {
                    coeffs.insert(k, v.checked_mul(factor)?);
                }
                Some(AffineForm {
                    coeffs,
                    offset: b.offset.checked_mul(factor)?,
                })
            } else if b.coeffs.is_empty() {
                let factor = b.offset;
                let mut coeffs = BTreeMap::new();
                for (k, v) in a.coeffs {
                    coeffs.insert(k, v.checked_mul(factor)?);
                }
                Some(AffineForm {
                    coeffs,
                    offset: a.offset.checked_mul(factor)?,
                })
            } else {
                None
            }
        }
        BoundExpr::Max(_, _) => None,
    }
}

fn param_probe_values(range: InputParamRange) -> Vec<u64> {
    let mut vals = Vec::new();
    let push_uniq = |out: &mut Vec<u64>, v: u64| {
        if range.contains(v) && !out.contains(&v) {
            out.push(v);
        }
    };
    push_uniq(&mut vals, range.min);
    match range.max {
        Some(max) => {
            let mid = range.min.saturating_add((max - range.min) / 2);
            push_uniq(&mut vals, mid);
            push_uniq(&mut vals, max);
        }
        None => {
            for delta in [1u64, 10, 100, 10_000] {
                if let Some(v) = range.min.checked_add(delta) {
                    if v < u64::MAX {
                        push_uniq(&mut vals, v);
                    }
                }
            }
        }
    }
    vals
}

fn synthesize_boundary_and_crossing_points(
    domain: &InputDomain,
    lhs: &BoundExpr,
    rhs: &BoundExpr,
) -> Vec<BTreeMap<String, u64>> {
    let mut points: Vec<BTreeMap<String, u64>> = Vec::new();
    if domain.params.is_empty() {
        points.push(BTreeMap::new());
        return points;
    }

    let mut min_pt = BTreeMap::new();
    let mut mid_pt = BTreeMap::new();
    let mut max_pt = BTreeMap::new();
    for (name, range) in &domain.params {
        let probes = param_probe_values(*range);
        let lo = probes[0];
        let hi = *probes.last().unwrap_or(&lo);
        let mid = probes[probes.len() / 2];
        min_pt.insert(name.clone(), lo);
        mid_pt.insert(name.clone(), mid);
        max_pt.insert(name.clone(), hi);
    }

    let anchors = [min_pt.clone(), mid_pt.clone(), max_pt.clone()];
    for anchor in &anchors {
        if !points.contains(anchor) {
            points.push(anchor.clone());
        }
    }

    // Sweep each parameter across its boundary/midpoint probes against each anchor.
    for (name, range) in &domain.params {
        let probes = param_probe_values(*range);
        for anchor in &anchors {
            for &val in &probes {
                let mut pt = anchor.clone();
                pt.insert(name.clone(), val);
                if !points.contains(&pt) {
                    points.push(pt);
                }
            }
        }
    }

    // Solve exact 1D algebraic crossing points for affine expressions along each parameter axis.
    if let (Some(la), Some(ra)) = (try_extract_affine(lhs, 0), try_extract_affine(rhs, 0)) {
        for (name, range) in &domain.params {
            let a_l = la.coeffs.get(name).copied().unwrap_or(0);
            let a_r = ra.coeffs.get(name).copied().unwrap_or(0);
            let delta_a = a_l - a_r;
            if delta_a == 0 {
                continue;
            }
            for anchor in &anchors {
                let mut lhs_rest = la.offset;
                let mut rhs_rest = ra.offset;
                let mut ok = true;
                for (other, &val) in anchor {
                    if other == name {
                        continue;
                    }
                    let c_l = la.coeffs.get(other).copied().unwrap_or(0);
                    let c_r = ra.coeffs.get(other).copied().unwrap_or(0);
                    match c_l.checked_mul(i128::from(val)).and_then(|p| lhs_rest.checked_add(p)) {
                        Some(v) => lhs_rest = v,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                    match c_r.checked_mul(i128::from(val)).and_then(|p| rhs_rest.checked_add(p)) {
                        Some(v) => rhs_rest = v,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                let Some(delta_b) = rhs_rest.checked_sub(lhs_rest) else {
                    continue;
                };
                // Crossing occurs at delta_a * x = delta_b; only non-negative x can lie in u64.
                let non_neg = (delta_a > 0 && delta_b >= 0) || (delta_a < 0 && delta_b <= 0);
                if !non_neg {
                    continue;
                }
                let x_floor_u128 = delta_b.unsigned_abs() / delta_a.unsigned_abs();
                if let Ok(x_floor) = u64::try_from(x_floor_u128) {
                    for cand in [
                        x_floor.saturating_sub(1),
                        x_floor,
                        x_floor.saturating_add(1),
                    ] {
                        if range.contains(cand) {
                            let mut pt = anchor.clone();
                            pt.insert(name.clone(), cand);
                            if !points.contains(&pt) {
                                points.push(pt);
                            }
                        }
                    }
                }
            }
        }
    }

    points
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

    #[test]
    fn p1_domain_validation_undeclared_var_mismatch_and_single_point_crossing() {
        // 1. min == u64::MAX with max == None rejected; min > max rejected.
        let deg_range = InputParamRange {
            min: u64::MAX,
            max: None,
        };
        assert_eq!(
            deg_range.validate("n").expect_err("degenerate u64::MAX..").code,
            E_BOUND_INVALID_DOMAIN
        );
        let inv_range = InputParamRange {
            min: 50,
            max: Some(10),
        };
        assert_eq!(
            inv_range.validate("n").expect_err("min > max").code,
            E_BOUND_INVALID_DOMAIN
        );

        // 2. ProvenBound::new rejects undeclared AST variable.
        let undecl = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            n_domain(),
            BoundExpr::Add(
                Box::new(BoundExpr::Var("n".to_string())),
                Box::new(BoundExpr::Var("undeclared_k".to_string())),
            ),
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.undecl",
        )
        .expect_err("undeclared var");
        assert_eq!(undecl.code, E_BOUND_UNDECLARED_VAR);

        // 3. Mismatched InputDomain rejected in compare_bounds.
        let dom_100 = InputDomain::new(
            "n_100",
            BTreeMap::from([(
                "n".to_string(),
                InputParamRange {
                    min: 0,
                    max: Some(100),
                },
            )]),
        )
        .expect("dom_100");
        let b1 = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom_100.clone(),
            BoundExpr::Linear {
                coeff: 20,
                var: "n".to_string(),
                offset: 100,
            },
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.b1",
        )
        .expect("b1");
        let b2 = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom_100,
            BoundExpr::Linear {
                coeff: 2,
                var: "n".to_string(),
                offset: 1000,
            },
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.b2",
        )
        .expect("b2");
        let b_other_dom = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            n_domain(),
            BoundExpr::Linear {
                coeff: 2,
                var: "n".to_string(),
                offset: 1000,
            },
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.b_other",
        )
        .expect("b_other");
        let single_zero = vec![BTreeMap::from([("n".to_string(), 0u64)])];
        assert_eq!(
            compare_bounds(&b1, &b_other_dom, &single_zero)
                .expect_err("mismatched input_domain")
                .code,
            E_BOUND_DOMAIN_MISMATCH
        );

        // 4. Single-point [0] caller input STILL detects crossing over n in [0, 100]!
        match compare_bounds(&b1, &b2, &single_zero).expect("crossing detected") {
            BoundOrder::IncomparableCrossing {
                lhs_smaller_at,
                rhs_smaller_at,
                lhs_at_first,
                rhs_at_first,
                lhs_at_second,
                rhs_at_second,
            } => {
                assert_eq!(lhs_smaller_at.get("n"), Some(&0));
                assert!(lhs_at_first < rhs_at_first);
                assert!(rhs_smaller_at.get("n").copied().unwrap_or(0) > 50);
                assert!(rhs_at_second < lhs_at_second);
            }
            other => panic!("expected IncomparableCrossing, got {other:?}"),
        }
    }

    #[test]
    fn verus_checked_bound_arithmetic_rejects_u64_max_sentinel_results() {
        let sum_to_max = BoundExpr::Add(
            Box::new(BoundExpr::Const(u64::MAX - 5)),
            Box::new(BoundExpr::Const(5)),
        );
        assert_eq!(
            sum_to_max
                .eval_u64(&BTreeMap::new())
                .expect_err("u64::MAX sum sentinel rejected")
                .code,
            E_BOUND_PLACEHOLDER_FORBIDDEN
        );

        let affine_to_max = BoundExpr::Linear {
            coeff: 1,
            var: "n".to_string(),
            offset: 1,
        };
        let env = BTreeMap::from([("n".to_string(), u64::MAX - 1)]);
        assert_eq!(
            affine_to_max
                .eval_u64(&env)
                .expect_err("u64::MAX affine sentinel rejected")
                .code,
            E_BOUND_PLACEHOLDER_FORBIDDEN
        );

        let exact_affine = BoundExpr::Linear {
            coeff: 16,
            var: "n".to_string(),
            offset: 24,
        };
        let ok_env = BTreeMap::from([("n".to_string(), 100u64)]);
        assert_eq!(exact_affine.eval_u64(&ok_env), Ok(1624));
    }
}
