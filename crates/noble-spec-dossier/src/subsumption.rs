//! M1 Structured Precondition Implication Lattice (`precondition_implies`),
//! Directional Contract/ABI Subsumption (`check_subsumption`), and
//! Spec/Impl Write Separation Guard (`enforce_spec_write_separation`).

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc_core::dossier_gate_core::{
    check_float_mode_subsumption, check_sparse_grade_subsumption,
    check_upper_bound_grade_subsumption, DossierGateError, FloatPrecisionMode, SparseGradeProfile,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::canon::{blake3_domain, canonicalize_serde_value, CanonValue, Hex64};
use crate::identity::{
    classify_target_fabric, make_diagnostic, normalize_sparse_grades,
    sorted_unique_nonempty_strings, Diagnostic, DiagnosticCode,
};

pub const DOMAIN_SUBSUMPTION: &str = "noble-subsumption/v1";

const UPPER_BOUND_GRADES: &[&str] = &[
    "max_steps",
    "exact_cycles_wcet",
    "initiation_interval_cycles",
    "lut_budget",
    "bram_bytes",
    "max_heap_alloc_bytes",
    "max_scratch_bytes",
];

const PRECONDITION_FIELDS: &[&str] = &[
    "min_buffer_bytes",
    "max_input_bytes",
    "required_alignment_bytes",
    "required_isa",
    "disjoint_buffers",
    "custom_predicates",
];

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Violation {
    pub dimension: String,
    pub code: Option<DiagnosticCode>,
    pub reason: String,
    pub new_val: Value,
    pub old_val: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PreconditionImpliesResult {
    pub ok: bool,
    pub implies: bool,
    pub code: Option<DiagnosticCode>,
    pub violations: Vec<Violation>,
    pub checked_dimensions: Vec<String>,
    pub diagnostic: Option<Diagnostic>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ValidatedPreconditions {
    pub min_buffer_bytes: BTreeMap<String, u64>,
    pub max_input_bytes: Option<u64>,
    pub required_alignment_bytes: u64,
    pub required_isa: Vec<String>,
    pub disjoint_buffers: bool,
    pub custom_predicates: Vec<String>,
}

/// Validates a raw JSON preconditions object strictly (fail-closed on missing, empty,
/// unknown fields, or invalid field types).
pub fn validate_structured_preconditions(
    pre: Option<&Value>,
    role_label: &str,
) -> Result<ValidatedPreconditions, String> {
    let Some(Value::Object(map)) = pre else {
        return Err(format!(
            "{role_label}.preconditions is missing or not a structured object"
        ));
    };
    if map.is_empty() {
        return Err(format!(
            "{role_label}.preconditions is empty; explicit structured preconditions are mandatory"
        ));
    }
    for key in map.keys() {
        if !PRECONDITION_FIELDS.contains(&key.as_str()) {
            return Err(format!(
                "{role_label}.preconditions contains unrecognized field \"{key}\" (fail-closed)"
            ));
        }
    }

    let mut min_buffer_bytes = BTreeMap::new();
    if let Some(v) = map.get("min_buffer_bytes") {
        let Some(buf_map) = v.as_object() else {
            return Err(format!(
                "{role_label}.preconditions.min_buffer_bytes must be a plain object"
            ));
        };
        for (buf, bytes) in buf_map {
            let Some(n) = bytes.as_u64() else {
                return Err(format!(
                    "{role_label}.preconditions.min_buffer_bytes.{buf} must be a non-negative integer"
                ));
            };
            min_buffer_bytes.insert(buf.clone(), n);
        }
    }

    let mut max_input_bytes = None;
    if let Some(v) = map.get("max_input_bytes") {
        if !v.is_null() {
            let Some(n) = v.as_u64() else {
                return Err(format!(
                    "{role_label}.preconditions.max_input_bytes must be null (unbounded) or a non-negative integer"
                ));
            };
            max_input_bytes = Some(n);
        }
    }

    let mut required_alignment_bytes = 1u64;
    if let Some(v) = map.get("required_alignment_bytes") {
        match v.as_u64() {
            Some(n) if n >= 1 => required_alignment_bytes = n,
            _ => {
                return Err(format!(
                    "{role_label}.preconditions.required_alignment_bytes must be a positive integer >= 1"
                ));
            }
        }
    }

    let mut required_isa = Vec::new();
    if let Some(v) = map.get("required_isa") {
        let Some(arr) = v.as_array() else {
            return Err(format!(
                "{role_label}.preconditions.required_isa must be an array of non-empty strings"
            ));
        };
        let mut raw = Vec::with_capacity(arr.len());
        for item in arr {
            match item.as_str() {
                Some(s) if !s.is_empty() => raw.push(s.to_string()),
                _ => {
                    return Err(format!(
                        "{role_label}.preconditions.required_isa must be an array of non-empty strings"
                    ));
                }
            }
        }
        required_isa = sorted_unique_nonempty_strings(&raw).map_err(|e| e.message)?;
    }

    let mut disjoint_buffers = false;
    if let Some(v) = map.get("disjoint_buffers") {
        let Some(b) = v.as_bool() else {
            return Err(format!(
                "{role_label}.preconditions.disjoint_buffers must be a boolean"
            ));
        };
        disjoint_buffers = b;
    }

    let mut custom_predicates = Vec::new();
    if let Some(v) = map.get("custom_predicates") {
        let Some(arr) = v.as_array() else {
            return Err(format!(
                "{role_label}.preconditions.custom_predicates must be an array of non-empty strings"
            ));
        };
        let mut raw = Vec::with_capacity(arr.len());
        for item in arr {
            match item.as_str() {
                Some(s) if !s.is_empty() => raw.push(s.to_string()),
                _ => {
                    return Err(format!(
                        "{role_label}.preconditions.custom_predicates must be an array of non-empty strings"
                    ));
                }
            }
        }
        custom_predicates = sorted_unique_nonempty_strings(&raw).map_err(|e| e.message)?;
    }

    Ok(ValidatedPreconditions {
        min_buffer_bytes,
        max_input_bytes,
        required_alignment_bytes,
        required_isa,
        disjoint_buffers,
        custom_predicates,
    })
}

fn unwrap_preconditions_input(obj: &Value) -> Option<&Value> {
    let map = obj.as_object()?;
    if let Some(pre) = map.get("preconditions") {
        return Some(pre);
    }
    if map.contains_key("spec_id")
        || map.contains_key("contract_id")
        || map.contains_key("abi_id")
        || map.contains_key("capabilities")
        || map.contains_key("precondition_strength")
    {
        return None;
    }
    Some(obj)
}

/// Checks `baseline.preconditions => candidate.preconditions` over the structured M1 lattice.
pub fn precondition_implies(baseline: &Value, candidate: &Value) -> PreconditionImpliesResult {
    let base_raw = unwrap_preconditions_input(baseline);
    let cand_raw = unwrap_preconditions_input(candidate);
    let base_check = validate_structured_preconditions(base_raw, "baseline");
    let cand_check = validate_structured_preconditions(cand_raw, "candidate");

    let (base_pre, cand_pre) = match (base_check, cand_check) {
        (Ok(b), Ok(c)) => (b, c),
        (b_res, c_res) => {
            let mut missing_violations = Vec::new();
            if let Err(reason) = b_res {
                missing_violations.push(Violation {
                    dimension: "preconditions".to_string(),
                    code: Some(DiagnosticCode::ESubsumptionMissingPrecondition),
                    reason,
                    new_val: cand_raw.cloned().unwrap_or(Value::Null),
                    old_val: base_raw.cloned().unwrap_or(Value::Null),
                });
            }
            if let Err(reason) = c_res {
                missing_violations.push(Violation {
                    dimension: "preconditions".to_string(),
                    code: Some(DiagnosticCode::ESubsumptionMissingPrecondition),
                    reason,
                    new_val: cand_raw.cloned().unwrap_or(Value::Null),
                    old_val: base_raw.cloned().unwrap_or(Value::Null),
                });
            }
            let msg = missing_violations
                .iter()
                .map(|v| v.reason.as_str())
                .collect::<Vec<_>>()
                .join("; ");
            let diag = make_diagnostic(
                DiagnosticCode::ESubsumptionMissingPrecondition,
                msg,
                json!({ "violations": missing_violations }),
            );
            return PreconditionImpliesResult {
                ok: false,
                implies: false,
                code: Some(DiagnosticCode::ESubsumptionMissingPrecondition),
                violations: missing_violations,
                checked_dimensions: Vec::new(),
                diagnostic: Some(diag),
            };
        }
    };

    let mut violations = Vec::new();
    let mut checked_dimensions = Vec::new();

    // 1. Required alignment: candAlign <= baseAlign AND (baseAlign % candAlign == 0)
    if cand_pre.required_alignment_bytes > base_pre.required_alignment_bytes
        || base_pre.required_alignment_bytes % cand_pre.required_alignment_bytes != 0
    {
        violations.push(Violation {
            dimension: "preconditions.required_alignment_bytes".to_string(),
            code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
            reason: format!(
                "Candidate requires stricter or non-dividing alignment ({} B) than baseline ({} B)",
                cand_pre.required_alignment_bytes, base_pre.required_alignment_bytes
            ),
            new_val: json!(cand_pre.required_alignment_bytes),
            old_val: json!(base_pre.required_alignment_bytes),
        });
    } else {
        checked_dimensions.push(format!(
            "preconditions.required_alignment_bytes:{}|{}",
            cand_pre.required_alignment_bytes, base_pre.required_alignment_bytes
        ));
    }

    // 2. Minimum buffer byte floors
    for (buf, &cand_min) in &cand_pre.min_buffer_bytes {
        let base_min = base_pre.min_buffer_bytes.get(buf).copied().unwrap_or(0);
        if cand_min > base_min {
            violations.push(Violation {
                dimension: format!("preconditions.min_buffer_bytes.{buf}"),
                code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
                reason: format!(
                    "Candidate requires larger minimum buffer \"{buf}\" ({cand_min} B) than baseline ({base_min} B)"
                ),
                new_val: json!(cand_min),
                old_val: json!(base_min),
            });
        } else {
            checked_dimensions.push(format!(
                "preconditions.min_buffer_bytes.{buf}:{cand_min}<={base_min}"
            ));
        }
    }

    // 3. Max input bytes (None = unbounded)
    match (cand_pre.max_input_bytes, base_pre.max_input_bytes) {
        (Some(cand_max), None) => {
            violations.push(Violation {
                dimension: "preconditions.max_input_bytes".to_string(),
                code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
                reason: format!(
                    "Candidate caps input length at {cand_max} B where baseline accepts unbounded input"
                ),
                new_val: json!(cand_max),
                old_val: Value::Null,
            });
        }
        (Some(cand_max), Some(base_max)) if cand_max < base_max => {
            violations.push(Violation {
                dimension: "preconditions.max_input_bytes".to_string(),
                code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
                reason: format!(
                    "Candidate max_input_bytes ({cand_max}) is smaller than baseline ({base_max})"
                ),
                new_val: json!(cand_max),
                old_val: json!(base_max),
            });
        }
        (Some(cand_max), Some(base_max)) => {
            checked_dimensions.push(format!("preconditions.max_input_bytes:{cand_max}>={base_max}"));
        }
        (None, Some(base_max)) => {
            checked_dimensions.push(format!("preconditions.max_input_bytes:unbounded>={base_max}"));
        }
        (None, None) => {
            checked_dimensions.push("preconditions.max_input_bytes:unbounded>=unbounded".to_string());
        }
    }

    // 4. Required ISA subset
    let base_isa_set: BTreeSet<&str> = base_pre.required_isa.iter().map(String::as_str).collect();
    let extra_isa: Vec<String> = cand_pre
        .required_isa
        .iter()
        .filter(|x| !base_isa_set.contains(x.as_str()))
        .cloned()
        .collect();
    if !extra_isa.is_empty() {
        violations.push(Violation {
            dimension: "preconditions.required_isa".to_string(),
            code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
            reason: format!(
                "Candidate requires ISA feature(s) not required by baseline: {}",
                extra_isa.join(", ")
            ),
            new_val: json!(cand_pre.required_isa),
            old_val: json!(base_pre.required_isa),
        });
    } else {
        checked_dimensions.push("preconditions.required_isa:subset".to_string());
    }

    // 5. Disjoint buffers implication
    if cand_pre.disjoint_buffers && !base_pre.disjoint_buffers {
        violations.push(Violation {
            dimension: "preconditions.disjoint_buffers".to_string(),
            code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
            reason: "Candidate requires disjoint_buffers=true whereas baseline allows aliased buffers (disjoint_buffers=false)".to_string(),
            new_val: json!(true),
            old_val: json!(false),
        });
    } else {
        checked_dimensions.push(format!(
            "preconditions.disjoint_buffers:{}=>{}",
            cand_pre.disjoint_buffers, base_pre.disjoint_buffers
        ));
    }

    // 6. Custom predicates subset
    let base_pred_set: BTreeSet<&str> = base_pre
        .custom_predicates
        .iter()
        .map(String::as_str)
        .collect();
    let extra_preds: Vec<String> = cand_pre
        .custom_predicates
        .iter()
        .filter(|p| !base_pred_set.contains(p.as_str()))
        .cloned()
        .collect();
    if !extra_preds.is_empty() {
        violations.push(Violation {
            dimension: "preconditions.custom_predicates".to_string(),
            code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
            reason: format!(
                "Candidate introduces extra precondition predicate(s) not assumed by baseline: {}",
                extra_preds.join(", ")
            ),
            new_val: json!(cand_pre.custom_predicates),
            old_val: json!(base_pre.custom_predicates),
        });
    } else {
        checked_dimensions.push("preconditions.custom_predicates:subset".to_string());
    }

    if !violations.is_empty() {
        let dims = violations
            .iter()
            .map(|v| v.dimension.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let diag = make_diagnostic(
            DiagnosticCode::ESubsumptionStrongerPrecondition,
            format!(
                "Candidate imposes stronger precondition(s) than baseline on {} dimension(s): {dims}",
                violations.len()
            ),
            json!({ "violations": violations }),
        );
        return PreconditionImpliesResult {
            ok: false,
            implies: false,
            code: Some(DiagnosticCode::ESubsumptionStrongerPrecondition),
            violations,
            checked_dimensions,
            diagnostic: Some(diag),
        };
    }

    PreconditionImpliesResult {
        ok: true,
        implies: true,
        code: None,
        violations: Vec::new(),
        checked_dimensions,
        diagnostic: None,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SubsumptionWitness {
    pub subsumption_blake3: Hex64,
    pub from_new: String,
    pub to_old: String,
    pub spec_id: String,
    pub checked_dimensions: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SubsumptionFailure {
    pub code: DiagnosticCode,
    pub violations: Vec<Violation>,
    pub checked_dimensions: Vec<String>,
    pub diagnostic: Diagnostic,
}

fn extract_string_array_strict(obj: &Value, field: &str) -> Result<Vec<String>, String> {
    let Some(raw_val) = obj.get(field) else {
        return Ok(Vec::new());
    };
    if raw_val.is_null() {
        return Ok(Vec::new());
    }
    let Some(arr) = raw_val.as_array() else {
        return Err(format!("field `{field}` must be an array of non-empty strings"));
    };
    let mut set = BTreeSet::new();
    for (idx, item) in arr.iter().enumerate() {
        let Some(s) = item.as_str() else {
            return Err(format!(
                "field `{field}[{idx}]` must be a string, got non-string JSON value"
            ));
        };
        if s.is_empty() {
            return Err(format!("field `{field}[{idx}]` must be a non-empty string"));
        }
        set.insert(s.to_string());
    }
    Ok(set.into_iter().collect())
}

fn parse_float_precision_mode(mode: &str) -> Option<FloatPrecisionMode> {
    match mode {
        "exact" => Some(FloatPrecisionMode::Exact),
        "approx" => Some(FloatPrecisionMode::Approx),
        _ => None,
    }
}

fn extract_sparse_grade_profile(map: &BTreeMap<String, CanonValue>) -> SparseGradeProfile {
    let int_grade = |k: &str| match map.get(k) {
        Some(CanonValue::Int(v)) => Some(*v),
        _ => None,
    };
    let float_mode = match map.get("float_mode") {
        Some(CanonValue::Str(s)) => parse_float_precision_mode(s),
        _ => None,
    };
    SparseGradeProfile {
        max_steps: int_grade("max_steps"),
        exact_cycles_wcet: int_grade("exact_cycles_wcet"),
        initiation_interval_cycles: int_grade("initiation_interval_cycles"),
        lut_budget: int_grade("lut_budget"),
        bram_bytes: int_grade("bram_bytes"),
        max_heap_alloc_bytes: int_grade("max_heap_alloc_bytes"),
        max_scratch_bytes: int_grade("max_scratch_bytes"),
        float_mode,
    }
}

/// Checks directional subsumption `c_new ⊑ c_old`.
pub fn check_subsumption(
    c_new: &Value,
    c_old: &Value,
) -> Result<SubsumptionWitness, Box<SubsumptionFailure>> {
    let mut violations = Vec::new();
    let mut checked_dimensions = Vec::new();

    // 1. Behavioral spec_id match
    let new_spec_id = c_new.get("spec_id").and_then(Value::as_str);
    let old_spec_id = c_old.get("spec_id").and_then(Value::as_str);
    if new_spec_id != old_spec_id || new_spec_id.is_none() {
        violations.push(Violation {
            dimension: "spec_id".to_string(),
            code: None,
            reason: "Behavioral spec_id mismatch".to_string(),
            new_val: c_new.get("spec_id").cloned().unwrap_or(Value::Null),
            old_val: c_old.get("spec_id").cloned().unwrap_or(Value::Null),
        });
    } else {
        checked_dimensions.push("spec_id:equal".to_string());
    }

    // 2. Structured precondition implication lattice
    let pre_res = precondition_implies(c_old, c_new);
    if !pre_res.ok {
        violations.extend(pre_res.violations);
    } else {
        checked_dimensions.extend(pre_res.checked_dimensions);
    }

    // 3. Capabilities subset (fail-closed on malformed/non-string arrays)
    match (
        extract_string_array_strict(c_new, "capabilities"),
        extract_string_array_strict(c_old, "capabilities"),
    ) {
        (Ok(caps_new), Ok(caps_old)) => {
            let caps_old_set: BTreeSet<&str> = caps_old.iter().map(String::as_str).collect();
            let extra_caps: Vec<&str> = caps_new
                .iter()
                .map(String::as_str)
                .filter(|c| !caps_old_set.contains(c))
                .collect();
            if !extra_caps.is_empty() {
                violations.push(Violation {
                    dimension: "capabilities".to_string(),
                    code: None,
                    reason: "New contract requests capabilities not permitted by old contract"
                        .to_string(),
                    new_val: json!(caps_new),
                    old_val: json!(caps_old),
                });
            } else {
                checked_dimensions.push("capabilities:subset".to_string());
            }
        }
        (Err(err), _) => {
            violations.push(Violation {
                dimension: "capabilities".to_string(),
                code: None,
                reason: format!("Malformed new contract capabilities: {err}"),
                new_val: c_new.get("capabilities").cloned().unwrap_or(Value::Null),
                old_val: c_old.get("capabilities").cloned().unwrap_or(Value::Null),
            });
        }
        (_, Err(err)) => {
            violations.push(Violation {
                dimension: "capabilities".to_string(),
                code: None,
                reason: format!("Malformed old contract capabilities: {err}"),
                new_val: c_new.get("capabilities").cloned().unwrap_or(Value::Null),
                old_val: c_old.get("capabilities").cloned().unwrap_or(Value::Null),
            });
        }
    }

    // 4. Stack bound
    if let Some(old_stack) = c_old.get("max_stack_bytes").and_then(Value::as_i64) {
        match c_new.get("max_stack_bytes").and_then(Value::as_i64) {
            None => {
                violations.push(Violation {
                    dimension: "max_stack_bytes".to_string(),
                    code: None,
                    reason: "Old ABI bounds stack usage but new ABI omits max_stack_bytes"
                        .to_string(),
                    new_val: Value::Null,
                    old_val: json!(old_stack),
                });
            }
            Some(new_stack) if new_stack > old_stack => {
                violations.push(Violation {
                    dimension: "max_stack_bytes".to_string(),
                    code: None,
                    reason: "New ABI stack bound exceeds old ABI stack bound".to_string(),
                    new_val: json!(new_stack),
                    old_val: json!(old_stack),
                });
            }
            Some(new_stack) => {
                checked_dimensions.push(format!("max_stack_bytes:{new_stack}<={old_stack}"));
            }
        }
    }

    // 5. Allowed clobbers subset (fail-closed on malformed/non-string arrays)
    if c_old
        .get("allowed_clobbers")
        .is_some_and(|v| !v.is_null())
        || c_new
            .get("allowed_clobbers")
            .is_some_and(|v| !v.is_null())
    {
        match (
            extract_string_array_strict(c_new, "allowed_clobbers"),
            extract_string_array_strict(c_old, "allowed_clobbers"),
        ) {
            (Ok(clob_new), Ok(clob_old)) => {
                if c_old.get("allowed_clobbers").is_some_and(|v| !v.is_null()) {
                    let clob_old_set: BTreeSet<&str> =
                        clob_old.iter().map(String::as_str).collect();
                    let extra_clobbers: Vec<&str> = clob_new
                        .iter()
                        .map(String::as_str)
                        .filter(|r| !clob_old_set.contains(r))
                        .collect();
                    if !extra_clobbers.is_empty() {
                        violations.push(Violation {
                            dimension: "allowed_clobbers".to_string(),
                            code: None,
                            reason: "New ABI clobbers registers/resources forbidden by old ABI"
                                .to_string(),
                            new_val: json!(clob_new),
                            old_val: json!(clob_old),
                        });
                    } else {
                        checked_dimensions.push("allowed_clobbers:subset".to_string());
                    }
                }
            }
            (Err(err), _) => {
                violations.push(Violation {
                    dimension: "allowed_clobbers".to_string(),
                    code: None,
                    reason: format!("Malformed new ABI allowed_clobbers: {err}"),
                    new_val: c_new.get("allowed_clobbers").cloned().unwrap_or(Value::Null),
                    old_val: c_old.get("allowed_clobbers").cloned().unwrap_or(Value::Null),
                });
            }
            (_, Err(err)) => {
                violations.push(Violation {
                    dimension: "allowed_clobbers".to_string(),
                    code: None,
                    reason: format!("Malformed old ABI allowed_clobbers: {err}"),
                    new_val: c_new.get("allowed_clobbers").cloned().unwrap_or(Value::Null),
                    old_val: c_old.get("allowed_clobbers").cloned().unwrap_or(Value::Null),
                });
            }
        }
    }

    // 6. Sparse grades pointwise ordering (fail-closed on malformed sparse_grades)
    let g_new_val = c_new.get("sparse_grades").unwrap_or(&Value::Null);
    let g_old_val = c_old.get("sparse_grades").unwrap_or(&Value::Null);
    let g_new_map = match normalize_sparse_grades(g_new_val) {
        Ok(CanonValue::Object(m)) => m,
        Ok(_) => {
            violations.push(Violation {
                dimension: "sparse_grades".to_string(),
                code: None,
                reason: "New contract sparse_grades did not normalize to a JSON object".to_string(),
                new_val: g_new_val.clone(),
                old_val: g_old_val.clone(),
            });
            BTreeMap::new()
        }
        Err(err) => {
            violations.push(Violation {
                dimension: "sparse_grades".to_string(),
                code: None,
                reason: format!("Malformed new contract sparse_grades: {err}"),
                new_val: g_new_val.clone(),
                old_val: g_old_val.clone(),
            });
            BTreeMap::new()
        }
    };
    let g_old_map = match normalize_sparse_grades(g_old_val) {
        Ok(CanonValue::Object(m)) => m,
        Ok(_) => {
            violations.push(Violation {
                dimension: "sparse_grades".to_string(),
                code: None,
                reason: "Old contract sparse_grades did not normalize to a JSON object".to_string(),
                new_val: g_new_val.clone(),
                old_val: g_old_val.clone(),
            });
            BTreeMap::new()
        }
        Err(err) => {
            violations.push(Violation {
                dimension: "sparse_grades".to_string(),
                code: None,
                reason: format!("Malformed old contract sparse_grades: {err}"),
                new_val: g_new_val.clone(),
                old_val: g_old_val.clone(),
            });
            BTreeMap::new()
        }
    };

    if let Some(target_str) = c_new.get("target").and_then(Value::as_str) {
        let fabric = classify_target_fabric(target_str);
        if !fabric.deterministic_cycles && g_new_map.contains_key("exact_cycles_wcet") {
            violations.push(Violation {
                dimension: "sparse_grades.exact_cycles_wcet".to_string(),
                code: None,
                reason: format!(
                    "Target \"{target_str}\" ({}) forbids exact_cycles_wcet claims",
                    fabric.fabric.as_str()
                ),
                new_val: g_new_map
                    .get("exact_cycles_wcet")
                    .map(CanonValue::to_serde_value)
                    .unwrap_or(Value::Null),
                old_val: g_old_map
                    .get("exact_cycles_wcet")
                    .map(CanonValue::to_serde_value)
                    .unwrap_or(Value::Null),
            });
        }
    }

    let mut grade_violation_recorded = false;
    for (role, map) in [("Old", &g_old_map), ("New", &g_new_map)] {
        for (k, v) in map {
            if UPPER_BOUND_GRADES.contains(&k.as_str()) {
                if !matches!(v, CanonValue::Int(_)) {
                    grade_violation_recorded = true;
                    violations.push(Violation {
                        dimension: format!("sparse_grades.{k}"),
                        code: None,
                        reason: format!(
                            "{role} contract sparse_grades.{k} must be an integer (fail-closed)"
                        ),
                        new_val: g_new_map
                            .get(k)
                            .map(CanonValue::to_serde_value)
                            .unwrap_or(Value::Null),
                        old_val: g_old_map
                            .get(k)
                            .map(CanonValue::to_serde_value)
                            .unwrap_or(Value::Null),
                    });
                }
            } else if k == "float_mode" {
                let valid_mode = matches!(
                    v,
                    CanonValue::Str(s) if parse_float_precision_mode(s).is_some()
                );
                if !valid_mode {
                    grade_violation_recorded = true;
                    violations.push(Violation {
                        dimension: "sparse_grades.float_mode".to_string(),
                        code: None,
                        reason: format!(
                            "{role} contract sparse_grades.float_mode has unrecognized or non-string precision mode (fail-closed)"
                        ),
                        new_val: g_new_map
                            .get("float_mode")
                            .map(CanonValue::to_serde_value)
                            .unwrap_or(Value::Null),
                        old_val: g_old_map
                            .get("float_mode")
                            .map(CanonValue::to_serde_value)
                            .unwrap_or(Value::Null),
                    });
                }
            } else {
                grade_violation_recorded = true;
                violations.push(Violation {
                    dimension: format!("sparse_grades.{k}"),
                    code: None,
                    reason: format!(
                        "{role} contract sparse_grades contains unrecognized key \"{k}\" (fail-closed)"
                    ),
                    new_val: g_new_map
                        .get(k)
                        .map(CanonValue::to_serde_value)
                        .unwrap_or(Value::Null),
                    old_val: g_old_map
                        .get(k)
                        .map(CanonValue::to_serde_value)
                        .unwrap_or(Value::Null),
                });
            }
        }
    }
    for &grade_key in UPPER_BOUND_GRADES {
        if let Some(CanonValue::Int(old_bound)) = g_old_map.get(grade_key) {
            match g_new_map.get(grade_key) {
                None => {
                    let _ = check_upper_bound_grade_subsumption(Some(*old_bound), None);
                    grade_violation_recorded = true;
                    violations.push(Violation {
                        dimension: format!("sparse_grades.{grade_key}"),
                        code: None,
                        reason: format!(
                            "Old contract requires upper-bound grade \"{grade_key}\" which new contract omits"
                        ),
                        new_val: Value::Null,
                        old_val: json!(old_bound),
                    });
                }
                Some(CanonValue::Int(new_bound)) => {
                    match check_upper_bound_grade_subsumption(Some(*old_bound), Some(*new_bound)) {
                        Ok(()) => {
                            checked_dimensions
                                .push(format!("grade.{grade_key}:{new_bound}<={old_bound}"));
                        }
                        Err(
                            DossierGateError::GradeBoundExceeded
                            | DossierGateError::MissingRequiredGrade
                            | DossierGateError::FloatPrecisionWeakened
                            | DossierGateError::EmptyMutationResults
                            | DossierGateError::NonZeroSurvivedCount
                            | DossierGateError::MutantSurvived
                            | DossierGateError::DeclaredTotalMismatch
                            | DossierGateError::DeclaredKilledMismatch,
                        ) => {
                            grade_violation_recorded = true;
                            violations.push(Violation {
                                dimension: format!("sparse_grades.{grade_key}"),
                                code: None,
                                reason: format!(
                                    "New grade \"{grade_key}\" ({new_bound}) exceeds old bound ({old_bound})"
                                ),
                                new_val: json!(new_bound),
                                old_val: json!(old_bound),
                            });
                        }
                    }
                }
                Some(other) => {
                    grade_violation_recorded = true;
                    violations.push(Violation {
                        dimension: format!("sparse_grades.{grade_key}"),
                        code: None,
                        reason: format!("Grade \"{grade_key}\" must be an integer"),
                        new_val: other.to_serde_value(),
                        old_val: json!(old_bound),
                    });
                }
            }
        }
    }

    if let Some(CanonValue::Str(old_mode)) = g_old_map.get("float_mode") {
        let new_mode_opt = match g_new_map.get("float_mode") {
            Some(CanonValue::Str(s)) => Some(s.as_str()),
            _ => None,
        };
        let parsed_old = parse_float_precision_mode(old_mode);
        let parsed_new = new_mode_opt.and_then(parse_float_precision_mode);
        let ok = parsed_old.is_some()
            && check_float_mode_subsumption(parsed_old, parsed_new).is_ok();
        if !ok {
            grade_violation_recorded = true;
            violations.push(Violation {
                dimension: "sparse_grades.float_mode".to_string(),
                code: None,
                reason: format!(
                    "Float precision \"{}\" does not subsume \"{old_mode}\"",
                    new_mode_opt.unwrap_or("omitted")
                ),
                new_val: new_mode_opt
                    .map(|s| Value::String(s.to_string()))
                    .unwrap_or(Value::Null),
                old_val: Value::String(old_mode.clone()),
            });
        } else if let Some(nm) = new_mode_opt {
            checked_dimensions.push(format!("grade.float_mode:{nm}<={old_mode}"));
        }
    }

    // Authoritative Verus-verified whole-profile sparse-grade subsumption cross-check.
    let old_profile = extract_sparse_grade_profile(&g_old_map);
    let new_profile = extract_sparse_grade_profile(&g_new_map);
    if !grade_violation_recorded {
        if let Err(err) = check_sparse_grade_subsumption(&old_profile, &new_profile) {
            violations.push(Violation {
                dimension: "sparse_grades".to_string(),
                code: None,
                reason: format!("Verus sparse-grade subsumption gate rejected profile: {err:?}"),
                new_val: g_new_val.clone(),
                old_val: g_old_val.clone(),
            });
        }
    }

    // 7. OOM Success Region
    if let Some(oom_old) = c_old.get("oom_success_region").and_then(Value::as_object) {
        match c_new.get("oom_success_region").and_then(Value::as_object) {
            None => {
                violations.push(Violation {
                    dimension: "oom_success_region".to_string(),
                    code: None,
                    reason: "Old contract guarantees an OOM success region that new contract drops"
                        .to_string(),
                    new_val: Value::Null,
                    old_val: Value::Object(oom_old.clone()),
                });
            }
            Some(oom_new) => {
                if let Some(old_cap) = oom_old.get("min_guaranteed_capacity").and_then(Value::as_i64)
                {
                    match oom_new
                        .get("min_guaranteed_capacity")
                        .and_then(Value::as_i64)
                    {
                        Some(new_cap) if new_cap >= old_cap => {
                            checked_dimensions.push(format!(
                                "oom.min_guaranteed_capacity:{new_cap}>={old_cap}"
                            ));
                        }
                        other => {
                            violations.push(Violation {
                                dimension: "oom_success_region.min_guaranteed_capacity".to_string(),
                                code: None,
                                reason: "New OOM success region narrows guaranteed capacity"
                                    .to_string(),
                                new_val: other.map(|n| json!(n)).unwrap_or(Value::Null),
                                old_val: json!(old_cap),
                            });
                        }
                    }
                }
                if let Some(old_entry) = oom_old.get("max_entry_bytes").and_then(Value::as_i64) {
                    match oom_new.get("max_entry_bytes").and_then(Value::as_i64) {
                        Some(new_entry) if new_entry >= old_entry => {
                            checked_dimensions
                                .push(format!("oom.max_entry_bytes:{new_entry}>={old_entry}"));
                        }
                        other => {
                            violations.push(Violation {
                                dimension: "oom_success_region.max_entry_bytes".to_string(),
                                code: None,
                                reason: "New OOM success region shrinks max guaranteed entry size"
                                    .to_string(),
                                new_val: other.map(|n| json!(n)).unwrap_or(Value::Null),
                                old_val: json!(old_entry),
                            });
                        }
                    }
                }
                if let Some(old_free) = oom_old
                    .get("min_free_arena_bytes")
                    .and_then(Value::as_i64)
                {
                    match oom_new.get("min_free_arena_bytes").and_then(Value::as_i64) {
                        Some(new_free) if new_free <= old_free => {
                            checked_dimensions.push(format!(
                                "oom.min_free_arena_bytes:{new_free}<={old_free}"
                            ));
                        }
                        other => {
                            violations.push(Violation {
                                dimension: "oom_success_region.min_free_arena_bytes".to_string(),
                                code: None,
                                reason: "New OOM success region requires MORE free arena memory to guarantee success (narrower region)".to_string(),
                                new_val: other.map(|n| json!(n)).unwrap_or(Value::Null),
                                old_val: json!(old_free),
                            });
                        }
                    }
                }
            }
        }
    }

    if !violations.is_empty() {
        let has_missing_pre = violations
            .iter()
            .any(|v| v.code == Some(DiagnosticCode::ESubsumptionMissingPrecondition));
        let has_stronger_pre = violations
            .iter()
            .any(|v| v.code == Some(DiagnosticCode::ESubsumptionStrongerPrecondition));
        let has_spec_mismatch = violations.iter().any(|v| v.dimension == "spec_id");
        let diag_code = if has_missing_pre {
            DiagnosticCode::ESubsumptionMissingPrecondition
        } else if has_stronger_pre && !has_spec_mismatch {
            DiagnosticCode::ESubsumptionStrongerPrecondition
        } else {
            DiagnosticCode::ESubsumptionViolated
        };
        let dims = violations
            .iter()
            .map(|v| v.dimension.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let diag = make_diagnostic(
            diag_code,
            format!(
                "Candidate fails directional subsumption on {} dimension(s): {dims}",
                violations.len()
            ),
            json!({
                "new_id": c_new.get("abi_id").or_else(|| c_new.get("contract_id")).cloned().unwrap_or(Value::Null),
                "old_id": c_old.get("abi_id").or_else(|| c_old.get("contract_id")).cloned().unwrap_or(Value::Null),
                "violations": violations,
            }),
        );
        return Err(Box::new(SubsumptionFailure {
            code: diag_code,
            violations,
            checked_dimensions,
            diagnostic: diag,
        }));
    }

    checked_dimensions.sort();
    let from_new = c_new
        .get("abi_id")
        .or_else(|| c_new.get("contract_id"))
        .and_then(Value::as_str)
        .map(str::to_string)
        .unwrap_or_else(|| {
            let bytes = canonicalize_serde_value(c_new)
                .map(|c| c.into_inner().into_bytes())
                .unwrap_or_default();
            blake3_domain("noble-anon/v1", &bytes)
                .map(Hex64::into_inner)
                .unwrap_or_default()
        });
    let to_old = c_old
        .get("abi_id")
        .or_else(|| c_old.get("contract_id"))
        .and_then(Value::as_str)
        .map(str::to_string)
        .unwrap_or_else(|| {
            let bytes = canonicalize_serde_value(c_old)
                .map(|c| c.into_inner().into_bytes())
                .unwrap_or_default();
            blake3_domain("noble-anon/v1", &bytes)
                .map(Hex64::into_inner)
                .unwrap_or_default()
        });
    let spec_id = new_spec_id.unwrap_or_default().to_string();

    let edge_payload = json!({
        "checked_dimensions": checked_dimensions,
        "from_new": from_new,
        "spec_id": spec_id,
        "to_old": to_old,
    });
    let edge_canon = canonicalize_serde_value(&edge_payload)
        .map(|c| c.into_inner().into_bytes())
        .unwrap_or_default();
    let subsumption_blake3 = blake3_domain(DOMAIN_SUBSUMPTION, &edge_canon)
        .unwrap_or_else(|_| crate::canon::blake3_hex(&edge_canon));

    Ok(SubsumptionWitness {
        subsumption_blake3,
        from_new,
        to_old,
        spec_id,
        checked_dimensions,
    })
}

// ---------------------------------------------------------------------------
// Spec/Impl Separation of Duties Guard
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ActorRole {
    #[serde(rename = "spec_author")]
    SpecAuthor,
    #[serde(rename = "impl_agent")]
    ImplAgent,
    #[serde(rename = "human_reviewer")]
    HumanReviewer,
}

impl ActorRole {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SpecAuthor => "spec_author",
            Self::ImplAgent => "impl_agent",
            Self::HumanReviewer => "human_reviewer",
        }
    }
}

const PROTECTED_FROZEN_FIELDS: &[&str] = &[
    "spec_id",
    "pure_spec_ast",
    "spec_sem_id",
    "behavioral_spec_binding",
    "dossier",
    "oom_success_region",
    "decision_table",
];

pub fn enforce_spec_write_separation(
    actor_role: ActorRole,
    target_field: &str,
    dossier_frozen: bool,
    frozen_spec_id: &str,
) -> Result<(), Box<Diagnostic>> {
    if dossier_frozen
        && actor_role == ActorRole::ImplAgent
        && PROTECTED_FROZEN_FIELDS.contains(&target_field)
    {
        return Err(Box::new(make_diagnostic(
            DiagnosticCode::ESpecWriteForbidden,
            format!(
                "Actor \"{}\" is forbidden from modifying frozen spec field \"{target_field}\" (spec_id={frozen_spec_id}).",
                actor_role.as_str()
            ),
            json!({
                "actor_role": actor_role.as_str(),
                "dossier_frozen": dossier_frozen,
                "frozen_spec_id": frozen_spec_id,
                "target_field": target_field,
            }),
        )));
    }
    Ok(())
}
