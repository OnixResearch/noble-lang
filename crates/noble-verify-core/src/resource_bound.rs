#![forbid(unsafe_code)]
//! Resource Evidence & Checked Bound Arithmetic (`noble-verify-core::resource_bound`).

use alloc::{boxed::Box, collections::BTreeMap, format, string::{String, ToString}, vec::Vec};
use core::fmt::Write as _;

use noble_pcc_elf_core::admission_core::{
    checked_bound_add_u64, checked_bound_eval_affine, checked_bound_mul_u64, AdmissionCoreError,
};

use crate::evidence::ExecutionModel;
use crate::recipe::{define_coded_error, hash_domain, hash_len_str, impl_getters, is_ascii_alnum_us};
use crate::witness_envelope::mini_json::{
    escape_json_string, parse_strict_json, JsonValue, MiniJsonError,
};

pub const PROVEN_BOUND_DIGEST_DOMAIN: &str = "noble-proven-bound-digest/v1";
pub const MAX_BOUND_EXPR_DEPTH: usize = 32;

pub const E_BOUND_PLACEHOLDER_FORBIDDEN: &str = "E_BOUND_PLACEHOLDER_FORBIDDEN";
pub const E_BOUND_OVERFLOW: &str = "E_BOUND_OVERFLOW";
pub const E_BOUND_UNIT_MISMATCH: &str = "E_BOUND_UNIT_MISMATCH";
pub const E_BOUND_ACCOUNTING_UNIT_MISMATCH: &str = "E_BOUND_ACCOUNTING_UNIT_MISMATCH";
pub const E_BOUND_UNKNOWN_VAR: &str = "E_BOUND_UNKNOWN_VAR";
pub const E_BOUND_EMPTY_DOMAIN: &str = "E_BOUND_EMPTY_DOMAIN";
pub const E_BOUND_INVALID_DOMAIN: &str = "E_BOUND_INVALID_DOMAIN";
pub const E_BOUND_OUT_OF_DOMAIN: &str = "E_BOUND_OUT_OF_DOMAIN";
pub const E_BOUND_UNDECLARED_VAR: &str = "E_BOUND_UNDECLARED_VAR";
pub const E_BOUND_DOMAIN_MISMATCH: &str = "E_BOUND_DOMAIN_MISMATCH";
pub const E_BOUND_ACCOUNTING_MISMATCH: &str = "E_BOUND_ACCOUNTING_MISMATCH";
pub const E_BOUND_MISSING_THEOREM_REF: &str = "E_BOUND_MISSING_THEOREM_REF";
pub const E_BOUND_MAX_DEPTH: &str = "E_BOUND_MAX_DEPTH";
pub const E_BOUND_JSON_INVALID: &str = "E_BOUND_JSON_INVALID";

define_coded_error!(ResourceBoundError);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResourceUnit { InclusiveNativeInstructions, RegionFragments, SourceSteps, StackBytes }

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
            other => Err(ResourceBoundError::new(E_BOUND_JSON_INVALID, format!("unknown resource unit `{other}`"))),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccountingRule { InclusiveNativeInsnCount, RegionFragmentExecutions, SourceStepFuel, StaticPeakStackBytes }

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InputParamRange { pub min: u64, pub max: Option<u64> }

impl InputParamRange {
    pub fn validate(&self, param_name: &str) -> Result<(), ResourceBoundError> {
        if !is_ascii_alnum_us(param_name) {
            return Err(ResourceBoundError::new(E_BOUND_INVALID_DOMAIN, format!("invalid parameter name `{param_name}` in InputDomain")));
        }
        if self.min == u64::MAX && self.max.is_none() {
            return Err(ResourceBoundError::new(E_BOUND_INVALID_DOMAIN, format!("invalid InputParamRange for `{param_name}`: unbounded range starting at u64::MAX is degenerate")));
        }
        if let Some(max) = self.max {
            if max == u64::MAX {
                return Err(ResourceBoundError::new(E_BOUND_PLACEHOLDER_FORBIDDEN, format!("parameter `{param_name}` max uses forbidden u64::MAX sentinel")));
            }
            if self.min > max {
                return Err(ResourceBoundError::new(E_BOUND_INVALID_DOMAIN, format!("invalid InputParamRange for `{param_name}`: min ({}) > max ({max})", self.min)));
            }
        }
        Ok(())
    }

    pub const fn contains(&self, val: u64) -> bool {
        val >= self.min && match self.max { Some(max) => val <= max, None => true }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputDomain { pub name: String, pub params: BTreeMap<String, InputParamRange> }

impl InputDomain {
    pub fn new(name: impl Into<String>, params: BTreeMap<String, InputParamRange>) -> Result<Self, ResourceBoundError> {
        let dom = Self { name: name.into(), params };
        dom.validate()?;
        Ok(dom)
    }

    pub fn validate(&self) -> Result<(), ResourceBoundError> {
        if self.name.is_empty() {
            return Err(ResourceBoundError::new(E_BOUND_OUT_OF_DOMAIN, "InputDomain name must be non-empty"));
        }
        for (k, range) in &self.params { range.validate(k)?; }
        Ok(())
    }

    pub fn check_point(&self, env: &BTreeMap<String, u64>) -> Result<(), ResourceBoundError> {
        for (param, range) in &self.params {
            let val = env.get(param).copied()
                .ok_or_else(|| ResourceBoundError::new(E_BOUND_UNKNOWN_VAR, format!("missing domain variable `{param}` in evaluation point")))?;
            if !range.contains(val) {
                return Err(ResourceBoundError::new(E_BOUND_OUT_OF_DOMAIN, format!("value {val} for `{param}` falls outside domain `{}` [{}, {:?}]", self.name, range.min, range.max)));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundExpr {
    Const(u64),
    Var(String),
    Linear { coeff: u64, var: String, offset: u64 },
    Affine2 { coeff_a: u64, var_a: String, coeff_b: u64, var_b: String, offset: u64 },
    Add(Box<BoundExpr>, Box<BoundExpr>),
    Sum(Vec<BoundExpr>),
    Mul(Box<BoundExpr>, Box<BoundExpr>),
    Max(Box<BoundExpr>, Box<BoundExpr>),
}

fn check_depth(depth: usize) -> Result<(), ResourceBoundError> {
    if depth > MAX_BOUND_EXPR_DEPTH {
        Err(ResourceBoundError::new(E_BOUND_MAX_DEPTH, format!("BoundExpr depth exceeds maximum {MAX_BOUND_EXPR_DEPTH}")))
    } else { Ok(()) }
}

fn reject_placeholder_u64(vals: &[u64], msg: &'static str) -> Result<(), ResourceBoundError> {
    if vals.contains(&u64::MAX) { Err(ResourceBoundError::new(E_BOUND_PLACEHOLDER_FORBIDDEN, msg)) } else { Ok(()) }
}

fn lookup_var(env: &BTreeMap<String, u64>, name: &str) -> Result<u64, ResourceBoundError> {
    env.get(name).copied().ok_or_else(|| ResourceBoundError::new(E_BOUND_UNKNOWN_VAR, format!("unbound variable `{name}` in BoundExpr")))
}

impl BoundExpr {
    pub fn validate_no_placeholder(&self) -> Result<(), ResourceBoundError> { self.validate_recursive(0) }
    pub fn validate_vars_declared(&self, input_domain: &InputDomain) -> Result<(), ResourceBoundError> { self.validate_vars_recursive(input_domain, 0) }
    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, ResourceBoundError> { self.eval_recursive(env, 0) }
    pub fn to_canonical_json(&self) -> String { let mut out = String::new(); self.write_json(&mut out); out }
    pub fn from_canonical_json(raw: &str) -> Result<Self, ResourceBoundError> { parse_bound_expr_val(&parse_strict_json(raw).map_err(map_bound_json_err)?, 0) }

    fn validate_vars_recursive(&self, domain: &InputDomain, depth: usize) -> Result<(), ResourceBoundError> {
        check_depth(depth)?;
        let check = |name: &str| {
            if !domain.params.contains_key(name) {
                Err(ResourceBoundError::new(E_BOUND_UNDECLARED_VAR, format!("BoundExpr variable `{name}` is not declared in InputDomain `{}`", domain.name)))
            } else { Ok(()) }
        };
        match self {
            Self::Const(_) => Ok(()),
            Self::Var(v) | Self::Linear { coeff: _, var: v, offset: _ } => check(v),
            Self::Affine2 { coeff_a: _, var_a, coeff_b: _, var_b, offset: _ } => { check(var_a)?; check(var_b) }
            Self::Add(l, r) | Self::Mul(l, r) | Self::Max(l, r) => { l.validate_vars_recursive(domain, depth + 1)?; r.validate_vars_recursive(domain, depth + 1) }
            Self::Sum(terms) => { for t in terms { t.validate_vars_recursive(domain, depth + 1)?; } Ok(()) }
        }
    }

    fn validate_recursive(&self, depth: usize) -> Result<(), ResourceBoundError> {
        check_depth(depth)?;
        match self {
            Self::Const(v) => reject_placeholder_u64(&[*v], "placeholder constant u64::MAX is forbidden in ProvenBound"),
            Self::Var(name) => validate_var_ident(name),
            Self::Linear { coeff, var, offset } => {
                validate_var_ident(var)?;
                reject_placeholder_u64(&[*coeff, *offset], "placeholder u64::MAX coefficient/offset is forbidden in ProvenBound")
            }
            Self::Affine2 { coeff_a, var_a, coeff_b, var_b, offset } => {
                validate_var_ident(var_a)?;
                validate_var_ident(var_b)?;
                reject_placeholder_u64(&[*coeff_a, *coeff_b, *offset], "placeholder u64::MAX affine coefficient/offset is forbidden in ProvenBound")
            }
            Self::Add(l, r) | Self::Mul(l, r) | Self::Max(l, r) => { l.validate_recursive(depth + 1)?; r.validate_recursive(depth + 1) }
            Self::Sum(terms) => { for t in terms { t.validate_recursive(depth + 1)?; } Ok(()) }
        }
    }

    fn eval_recursive(&self, env: &BTreeMap<String, u64>, depth: usize) -> Result<u64, ResourceBoundError> {
        check_depth(depth)?;
        match self {
            Self::Const(v) => Ok(*v),
            Self::Var(name) => lookup_var(env, name),
            Self::Linear { coeff, var, offset } => {
                let x = lookup_var(env, var)?;
                checked_bound_eval_affine(*coeff, x, *offset)
                    .map_err(|e| map_bound_core_err(e, format!("affine bound evaluation failed for ({coeff} * {var}({x})) + {offset}")))
            }
            Self::Affine2 { coeff_a, var_a, coeff_b, var_b, offset } => {
                let (xa, xb) = (lookup_var(env, var_a)?, lookup_var(env, var_b)?);
                let pa = checked_bound_mul_u64(*coeff_a, xa).map_err(|e| map_bound_core_err(e, format!("u64 bound mul failed computing {coeff_a} * {var_a}({xa})")))?;
                let pb = checked_bound_mul_u64(*coeff_b, xb).map_err(|e| map_bound_core_err(e, format!("u64 bound mul failed computing {coeff_b} * {var_b}({xb})")))?;
                let ab = checked_bound_add_u64(pa, pb).map_err(|e| map_bound_core_err(e, format!("u64 bound add failed computing {pa} + {pb}")))?;
                checked_bound_add_u64(ab, *offset).map_err(|e| map_bound_core_err(e, format!("u64 bound add failed computing {ab} + {offset}")))
            }
            Self::Add(l, r) => {
                let (a, b) = (l.eval_recursive(env, depth + 1)?, r.eval_recursive(env, depth + 1)?);
                checked_bound_add_u64(a, b).map_err(|e| map_bound_core_err(e, format!("u64 bound add failed computing {a} + {b}")))
            }
            Self::Sum(terms) => {
                let mut acc = 0u64;
                for t in terms {
                    let v = t.eval_recursive(env, depth + 1)?;
                    acc = checked_bound_add_u64(acc, v).map_err(|e| map_bound_core_err(e, format!("u64 bound sum failed computing {acc} + {v}")))?;
                }
                Ok(acc)
            }
            Self::Mul(l, r) => {
                let (a, b) = (l.eval_recursive(env, depth + 1)?, r.eval_recursive(env, depth + 1)?);
                checked_bound_mul_u64(a, b).map_err(|e| map_bound_core_err(e, format!("u64 bound mul failed computing {a} * {b}")))
            }
            Self::Max(l, r) => Ok(l.eval_recursive(env, depth + 1)?.max(r.eval_recursive(env, depth + 1)?)),
        }
    }

    fn write_json(&self, out: &mut String) {
        let write_bin = |op: &str, lhs: &Self, rhs: &Self, out: &mut String| {
            let _ = write!(out, "{{\"op\":\"{op}\",\"lhs\":");
            lhs.write_json(out);
            out.push_str(",\"rhs\":");
            rhs.write_json(out);
            out.push('}');
        };
        match self {
            Self::Const(v) => { let _ = write!(out, "{{\"op\":\"const\",\"value\":\"{v}\"}}"); }
            Self::Var(name) => { let _ = write!(out, "{{\"op\":\"var\",\"var\":{}}}", escape_json_string(name)); }
            Self::Linear { coeff, var, offset } => {
                let _ = write!(out, "{{\"op\":\"linear\",\"coeff\":\"{coeff}\",\"var\":{},\"offset\":\"{offset}\"}}", escape_json_string(var));
            }
            Self::Affine2 { coeff_a, var_a, coeff_b, var_b, offset } => {
                let _ = write!(out, "{{\"op\":\"affine2\",\"coeff_a\":\"{coeff_a}\",\"var_a\":{},\"coeff_b\":\"{coeff_b}\",\"var_b\":{},\"offset\":\"{offset}\"}}", escape_json_string(var_a), escape_json_string(var_b));
            }
            Self::Add(l, r) => write_bin("add", l, r, out),
            Self::Mul(l, r) => write_bin("mul", l, r, out),
            Self::Max(l, r) => write_bin("max", l, r, out),
            Self::Sum(terms) => {
                out.push_str("{\"op\":\"sum\",\"terms\":[");
                for (i, t) in terms.iter().enumerate() { if i > 0 { out.push(','); } t.write_json(out); }
                out.push_str("]}");
            }
        }
    }
}

fn map_bound_core_err(err: AdmissionCoreError, msg: String) -> ResourceBoundError {
    match err {
        AdmissionCoreError::PlaceholderSentinel | AdmissionCoreError::BoundPlaceholderForbidden => ResourceBoundError::new(E_BOUND_PLACEHOLDER_FORBIDDEN, msg),
        AdmissionCoreError::BoundOverflow | AdmissionCoreError::CheckerDigestRequired
        | AdmissionCoreError::StatementNotConsumerOwned | AdmissionCoreError::CheckerDigestMismatch
        | AdmissionCoreError::BoundedDomainRejected | AdmissionCoreError::ModelNotAdmitted
        | AdmissionCoreError::UntrustedBridge | AdmissionCoreError::BridgePropertyNotTransferred
        | AdmissionCoreError::BoundRequired | AdmissionCoreError::BoundModelMismatch
        | AdmissionCoreError::StackBoundModelMismatch | AdmissionCoreError::MissingReturnValue
        | AdmissionCoreError::MissingAccessSafety | AdmissionCoreError::MissingAbiRestoration
        | AdmissionCoreError::MissingTermination | AdmissionCoreError::MissingSpecAgreement
        | AdmissionCoreError::SpecIdMismatch | AdmissionCoreError::IncompleteFinalMemory
        | AdmissionCoreError::MissingLeakagePolicy | AdmissionCoreError::LeakageObserverMismatch
        | AdmissionCoreError::LeakagePolicyWeakened | AdmissionCoreError::LeakageDeclassificationEscalation => {
            ResourceBoundError::new(E_BOUND_OVERFLOW, msg)
        }
    }
}

fn validate_var_ident(name: &str) -> Result<(), ResourceBoundError> {
    if !is_ascii_alnum_us(name) {
        Err(ResourceBoundError::new(E_BOUND_UNKNOWN_VAR, format!("invalid variable identifier `{name}` in BoundExpr")))
    } else { Ok(()) }
}

fn map_bound_json_err(err: MiniJsonError) -> ResourceBoundError {
    match err {
        MiniJsonError::IntegerOverflow(msg) => ResourceBoundError::new(E_BOUND_OVERFLOW, msg),
        MiniJsonError::DepthExceeded => ResourceBoundError::new(E_BOUND_MAX_DEPTH, "BoundExpr JSON exceeded max depth"),
        MiniJsonError::DuplicateKey(k) => ResourceBoundError::new(E_BOUND_JSON_INVALID, format!("duplicate JSON key `{k}` in BoundExpr")),
        MiniJsonError::Syntax(msg) => ResourceBoundError::new(E_BOUND_JSON_INVALID, msg),
    }
}

fn check_bound_keys(obj: &BTreeMap<String, JsonValue>, allowed: &[&str], op: &str) -> Result<(), ResourceBoundError> {
    for k in obj.keys() {
        if !allowed.contains(&k.as_str()) {
            return Err(ResourceBoundError::new(E_BOUND_JSON_INVALID, format!("unknown field `{k}` in BoundExpr `{op}`")));
        }
    }
    Ok(())
}
fn req_field<'a>(obj: &'a BTreeMap<String, JsonValue>, key: &str, op: &str) -> Result<&'a JsonValue, ResourceBoundError> {
    obj.get(key).ok_or_else(|| ResourceBoundError::new(E_BOUND_JSON_INVALID, format!("missing field `{key}` in BoundExpr `{op}`")))
}
fn req_u64(obj: &BTreeMap<String, JsonValue>, key: &str, op: &str) -> Result<u64, ResourceBoundError> {
    req_field(obj, key, op)?.as_u64_strict().map_err(map_bound_json_err)
}
fn req_var(obj: &BTreeMap<String, JsonValue>, key: &str, op: &str) -> Result<String, ResourceBoundError> {
    let v = req_field(obj, key, op)?.as_str().map_err(map_bound_json_err)?.to_string();
    validate_var_ident(&v)?;
    Ok(v)
}

fn parse_bound_expr_val(val: &JsonValue, depth: usize) -> Result<BoundExpr, ResourceBoundError> {
    check_depth(depth)?;
    let obj = val.as_object().map_err(map_bound_json_err)?;
    let op = req_field(obj, "op", "root")?.as_str().map_err(map_bound_json_err)?;
    match op {
        "const" => { check_bound_keys(obj, &["op", "value"], op)?; Ok(BoundExpr::Const(req_u64(obj, "value", op)?)) }
        "var" => { check_bound_keys(obj, &["op", "var"], op)?; Ok(BoundExpr::Var(req_var(obj, "var", op)?)) }
        "linear" => {
            check_bound_keys(obj, &["op", "coeff", "var", "offset"], op)?;
            Ok(BoundExpr::Linear { coeff: req_u64(obj, "coeff", op)?, var: req_var(obj, "var", op)?, offset: req_u64(obj, "offset", op)? })
        }
        "affine2" => {
            check_bound_keys(obj, &["op", "coeff_a", "var_a", "coeff_b", "var_b", "offset"], op)?;
            Ok(BoundExpr::Affine2 {
                coeff_a: req_u64(obj, "coeff_a", op)?, var_a: req_var(obj, "var_a", op)?,
                coeff_b: req_u64(obj, "coeff_b", op)?, var_b: req_var(obj, "var_b", op)?,
                offset: req_u64(obj, "offset", op)?,
            })
        }
        "add" | "mul" | "max" => {
            check_bound_keys(obj, &["op", "lhs", "rhs"], op)?;
            let lhs = Box::new(parse_bound_expr_val(req_field(obj, "lhs", op)?, depth + 1)?);
            let rhs = Box::new(parse_bound_expr_val(req_field(obj, "rhs", op)?, depth + 1)?);
            Ok(match op { "add" => BoundExpr::Add(lhs, rhs), "mul" => BoundExpr::Mul(lhs, rhs), _ => BoundExpr::Max(lhs, rhs) })
        }
        "sum" => {
            check_bound_keys(obj, &["op", "terms"], op)?;
            let arr = req_field(obj, "terms", op)?.as_array().map_err(map_bound_json_err)?;
            Ok(BoundExpr::Sum(arr.iter().map(|i| parse_bound_expr_val(i, depth + 1)).collect::<Result<Vec<_>, _>>()?))
        }
        other => Err(ResourceBoundError::new(E_BOUND_JSON_INVALID, format!("unknown BoundExpr op `{other}`"))),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenBound {
    unit: ResourceUnit,
    input_domain: InputDomain,
    expr: BoundExpr,
    execution_model: ExecutionModel,
    accounting_rule: AccountingRule,
    theorem_ref: String,
}

impl_getters!(ProvenBound {
    copy unit: ResourceUnit, ref input_domain: InputDomain, ref expr: BoundExpr,
    ref execution_model: ExecutionModel, copy accounting_rule: AccountingRule, ref theorem_ref: str,
});

impl ProvenBound {
    pub fn new(
        unit: ResourceUnit, input_domain: InputDomain, expr: BoundExpr,
        execution_model: ExecutionModel, accounting_rule: AccountingRule, theorem_ref: impl Into<String>,
    ) -> Result<Self, ResourceBoundError> {
        let theorem_ref = theorem_ref.into();
        if theorem_ref.is_empty() {
            return Err(ResourceBoundError::new(E_BOUND_MISSING_THEOREM_REF, "ProvenBound requires a non-empty theorem_ref"));
        }
        if accounting_rule.expected_unit() != unit {
            return Err(ResourceBoundError::new(
                E_BOUND_ACCOUNTING_UNIT_MISMATCH,
                format!("accounting rule `{}` requires unit `{}`, got `{}`", accounting_rule.as_str(), accounting_rule.expected_unit().as_str(), unit.as_str()),
            ));
        }
        input_domain.validate()?;
        expr.validate_no_placeholder()?;
        expr.validate_vars_declared(&input_domain)?;
        Ok(Self { unit, input_domain, expr, execution_model, accounting_rule, theorem_ref })
    }

    pub fn eval_u64(&self, env: &BTreeMap<String, u64>) -> Result<u64, ResourceBoundError> {
        self.input_domain.check_point(env)?;
        self.expr.eval_u64(env)
    }

    pub fn digest_blake3(&self) -> [u8; 32] {
        let Self { unit, input_domain: InputDomain { name, params }, expr, execution_model, accounting_rule, theorem_ref } = self;
        let mut h = hash_domain(PROVEN_BOUND_DIGEST_DOMAIN);
        hash_len_str(&mut h, unit.as_str());
        hash_len_str(&mut h, accounting_rule.as_str());
        h.update(&execution_model.digest_blake3());
        hash_len_str(&mut h, name);
        h.update(&(params.len() as u64).to_le_bytes());
        for (k, InputParamRange { min, max }) in params {
            hash_len_str(&mut h, k);
            h.update(&min.to_le_bytes());
            match max {
                Some(m) => { h.update(&[1u8]); h.update(&m.to_le_bytes()); }
                None => { h.update(&[0u8]); }
            }
        }
        hash_len_str(&mut h, &expr.to_canonical_json());
        hash_len_str(&mut h, theorem_ref);
        *h.finalize().as_bytes()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResourceEvidence { NotEstablished, Proven(Box<ProvenBound>) }
impl ResourceEvidence {
    pub fn proven(bound: ProvenBound) -> Self { Self::Proven(Box::new(bound)) }
    pub fn as_proven(&self) -> Option<&ProvenBound> { match self { Self::NotEstablished => None, Self::Proven(b) => Some(b) } }
}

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

pub fn compare_bounds(lhs: &ProvenBound, rhs: &ProvenBound, domain_points: &[BTreeMap<String, u64>]) -> Result<BoundOrder, ResourceBoundError> {
    if lhs.unit() != rhs.unit() {
        return Err(ResourceBoundError::new(E_BOUND_UNIT_MISMATCH, format!("cannot compare bounds in different units: `{}` vs `{}`", lhs.unit().as_str(), rhs.unit().as_str())));
    }
    if lhs.accounting_rule() != rhs.accounting_rule() {
        return Err(ResourceBoundError::new(E_BOUND_ACCOUNTING_MISMATCH, format!("cannot compare bounds with different accounting rules: `{}` vs `{}`", lhs.accounting_rule().as_str(), rhs.accounting_rule().as_str())));
    }
    if lhs.input_domain() != rhs.input_domain() {
        return Err(ResourceBoundError::new(E_BOUND_DOMAIN_MISMATCH, format!("cannot compare bounds over different InputDomains: `{}` vs `{}`", lhs.input_domain().name, rhs.input_domain().name)));
    }
    if domain_points.is_empty() {
        return Err(ResourceBoundError::new(E_BOUND_EMPTY_DOMAIN, "compare_bounds requires at least one domain point"));
    }

    let (mut first_lhs, mut first_rhs) = (None, None);
    let mut record = |pt: &BTreeMap<String, u64>, lv: u64, rv: u64| -> bool {
        if lv < rv && first_lhs.is_none() { first_lhs = Some((pt.clone(), lv, rv)); }
        else if rv < lv && first_rhs.is_none() { first_rhs = Some((pt.clone(), lv, rv)); }
        first_lhs.is_some() && first_rhs.is_some()
    };
    for pt in domain_points { let _ = record(pt, lhs.eval_u64(pt)?, rhs.eval_u64(pt)?); }

    let domain = lhs.input_domain();
    let all_bounded = domain.params.values().all(|r| r.max.is_some());
    for pt in &synthesize_boundary_and_crossing_points(domain, lhs.expr(), rhs.expr()) {
        match (lhs.eval_u64(pt), rhs.eval_u64(pt)) {
            (Ok(lv), Ok(rv)) => if record(pt, lv, rv) { break; },
            (Err(e), _) | (_, Err(e)) if !all_bounded && e.code == E_BOUND_OVERFLOW => continue,
            (Err(e), _) | (_, Err(e)) => return Err(e),
        }
    }
    Ok(match (first_lhs, first_rhs) {
        (None, None) => BoundOrder::EqualOnDomain,
        (Some(_), None) => BoundOrder::LhsStrictlyTighter,
        (None, Some(_)) => BoundOrder::RhsStrictlyTighter,
        (Some((pt1, l1, r1)), Some((pt2, l2, r2))) => BoundOrder::IncomparableCrossing {
            lhs_smaller_at: pt1, rhs_smaller_at: pt2, lhs_at_first: l1, rhs_at_first: r1, lhs_at_second: l2, rhs_at_second: r2,
        },
    })
}

struct AffineForm { coeffs: BTreeMap<String, i128>, offset: i128 }

fn add_affine(dst: &mut AffineForm, src: AffineForm) -> Option<()> {
    dst.offset = dst.offset.checked_add(src.offset)?;
    for (k, v) in src.coeffs {
        let e = dst.coeffs.entry(k).or_insert(0);
        *e = e.checked_add(v)?;
    }
    Some(())
}

fn scale_affine(src: AffineForm, factor: i128) -> Option<AffineForm> {
    let mut coeffs = BTreeMap::new();
    for (k, v) in src.coeffs { coeffs.insert(k, v.checked_mul(factor)?); }
    Some(AffineForm { coeffs, offset: src.offset.checked_mul(factor)? })
}

fn try_extract_affine(expr: &BoundExpr, depth: usize) -> Option<AffineForm> {
    if depth > MAX_BOUND_EXPR_DEPTH { return None; }
    let mut acc = AffineForm { coeffs: BTreeMap::new(), offset: 0 };
    match expr {
        BoundExpr::Const(v) => { acc.offset = i128::from(*v); Some(acc) }
        BoundExpr::Var(n) => { acc.coeffs.insert(n.clone(), 1); Some(acc) }
        BoundExpr::Linear { coeff, var, offset } => { acc.coeffs.insert(var.clone(), i128::from(*coeff)); acc.offset = i128::from(*offset); Some(acc) }
        BoundExpr::Affine2 { coeff_a, var_a, coeff_b, var_b, offset } => {
            acc.offset = i128::from(*offset);
            for (v, c) in [(var_a, *coeff_a), (var_b, *coeff_b)] {
                let e = acc.coeffs.entry(v.clone()).or_insert(0);
                *e = e.checked_add(i128::from(c))?;
            }
            Some(acc)
        }
        BoundExpr::Add(l, r) => {
            let mut a = try_extract_affine(l, depth + 1)?;
            add_affine(&mut a, try_extract_affine(r, depth + 1)?)?;
            Some(a)
        }
        BoundExpr::Sum(terms) => {
            for t in terms { add_affine(&mut acc, try_extract_affine(t, depth + 1)?)?; }
            Some(acc)
        }
        BoundExpr::Mul(l, r) => {
            let (a, b) = (try_extract_affine(l, depth + 1)?, try_extract_affine(r, depth + 1)?);
            if a.coeffs.is_empty() { scale_affine(b, a.offset) }
            else if b.coeffs.is_empty() { scale_affine(a, b.offset) }
            else { None }
        }
        BoundExpr::Max(_, _) => None,
    }
}

fn param_probe_values(range: InputParamRange) -> Vec<u64> {
    let mut vals = Vec::new();
    let mut push = |v: u64| { if range.contains(v) && !vals.contains(&v) { vals.push(v); } };
    push(range.min);
    match range.max {
        Some(max) => { push(range.min.saturating_add((max - range.min) / 2)); push(max); }
        None => { for d in [1u64, 10, 100, 10_000] { if let Some(v) = range.min.checked_add(d).filter(|&v| v < u64::MAX) { push(v); } } }
    }
    vals
}

fn synthesize_boundary_and_crossing_points(domain: &InputDomain, lhs: &BoundExpr, rhs: &BoundExpr) -> Vec<BTreeMap<String, u64>> {
    let mut points = Vec::new();
    if domain.params.is_empty() { points.push(BTreeMap::new()); return points; }
    let (mut min_pt, mut mid_pt, mut max_pt) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for (name, range) in &domain.params {
        let p = param_probe_values(*range);
        min_pt.insert(name.clone(), p[0]);
        mid_pt.insert(name.clone(), p[p.len() / 2]);
        max_pt.insert(name.clone(), *p.last().unwrap_or(&p[0]));
    }
    let anchors = [min_pt, mid_pt, max_pt];
    let mut push_pt = |pt: BTreeMap<String, u64>| { if !points.contains(&pt) { points.push(pt); } };
    for a in &anchors { push_pt(a.clone()); }
    for (name, range) in &domain.params {
        let probes = param_probe_values(*range);
        for a in &anchors {
            for &val in &probes { let mut pt = a.clone(); pt.insert(name.clone(), val); push_pt(pt); }
        }
    }
    if let (Some(la), Some(ra)) = (try_extract_affine(lhs, 0), try_extract_affine(rhs, 0)) {
        for (name, range) in &domain.params {
            let delta_a = la.coeffs.get(name).copied().unwrap_or(0) - ra.coeffs.get(name).copied().unwrap_or(0);
            if delta_a == 0 { continue; }
            for a in &anchors {
                let eval_rest = |f: &AffineForm| -> Option<i128> {
                    a.iter().filter(|&(o, _)| o != name).try_fold(f.offset, |acc, (o, &v)| {
                        f.coeffs.get(o).copied().unwrap_or(0).checked_mul(i128::from(v))?.checked_add(acc)
                    })
                };
                let (Some(lr), Some(rr)) = (eval_rest(&la), eval_rest(&ra)) else { continue };
                let Some(delta_b) = rr.checked_sub(lr) else { continue };
                if !((delta_a > 0 && delta_b >= 0) || (delta_a < 0 && delta_b <= 0)) { continue; }
                if let Ok(x_floor) = u64::try_from(delta_b.unsigned_abs() / delta_a.unsigned_abs()) {
                    for cand in [x_floor.saturating_sub(1), x_floor, x_floor.saturating_add(1)] {
                        if range.contains(cand) { let mut pt = a.clone(); pt.insert(name.clone(), cand); push_pt(pt); }
                    }
                }
            }
        }
    }
    points
}
