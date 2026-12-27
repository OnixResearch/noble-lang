//! Noble Untrusted AND-OR Linkset Dependency Solver & Independent Validator (`linkset`).
//!
//! Direct Rust port of `tools/noble-linkset/solve.mjs` + `verify-linkset-solve.mjs` interop suite:
//! - Exact wire compatibility with `NobleLinksetSem.lean` and `noble-verify-core::linked_admission`.
//! - Exact canonical `noble-linkset/v1` BLAKE3 digest (`linkset_blake3` strictly immutable).
//! - Exact `noble-repr/v1` computation via `noble_spec_dossier::canon`.
//! - Exact caller-vs-callee fabric equality (`E_LINKSET_CROSS_FABRIC_CALL`).
//! - Honest `structural_policy_ok: true` vs `admitted: false` distinction in `authorize_now`.
//! - Deterministic AND-OR branch-and-bound solver with rollback-capable `ReprUnionFind`,
//!   min-stack DP prepass, cycle detection, and structured `NeedPin` on search-budget exhaustion.
//! - Heterogeneous multi-fabric `system_linkset` connected strictly via POD `PackedLayout` wire ports.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;

use noble_spec_dossier::canon::{blake3_domain, canonicalize_serde_value};
use noble_verify_core::evidence::{LeakagePolicyEvidence, LeakagePolicyKind, TheoremRef};
use noble_verify_core::linked_admission::{
    check_call_site_leakage_compatibility, BuiltinCalleeKind, CalleeLeakageContract,
    CallerLeakageContext, ObserverModel, SecrecyLabel, E_LINKED_LEAKAGE_OBSERVER_MISMATCH,
    E_LINKED_LEAKAGE_SECRET_TO_PUBLIC,
};
use serde_json::{json, Map, Value};

pub const SOLVER_ID: &str = "noble-linkset-solver/v1";
pub const DOMAIN_LINKSET: &str = "noble-linkset/v1";
pub const DOMAIN_RESOLUTION: &str = "noble-resolution/v1";
pub const DOMAIN_SYSTEM_LINKSET: &str = "noble-system-linkset/v1";
pub const DOMAIN_REGISTRY_ROOT: &str = "noble-registry-root/v1";
pub const DOMAIN_POLICY: &str = "noble-policy/v1";
pub const DOMAIN_SUBSUMPTION: &str = "noble-subsumption/v1";
pub const DOMAIN_IMPL_CERT: &str = "noble-impl-cert/v1";
pub const DOMAIN_REPR: &str = "noble-repr/v1";

pub const DEFAULT_RX_PAGE_SIZE: u64 = 4096;
pub const DEFAULT_CALL_OVERHEAD_BYTES: u64 = 8;
pub const DEFAULT_MAX_INSTANCES: usize = 256;
pub const DEFAULT_SEARCH_BUDGET_STEPS: usize = 50_000;

fn canon_json_str(v: &Value) -> Result<String, String> {
    canonicalize_serde_value(v)
        .map(|c| c.as_str().to_string())
        .map_err(|e| e.to_string())
}

fn canon_value(v: &Value) -> Value {
    match v {
        Value::Object(map) => {
            let mut out = Map::new();
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            for k in keys {
                out.insert(k.clone(), canon_value(&map[k]));
            }
            Value::Object(out)
        }
        Value::Array(arr) => Value::Array(arr.iter().map(canon_value).collect()),
        other => other.clone(),
    }
}

pub fn domain_hash_str(domain: &str, payload: &str) -> Result<String, String> {
    blake3_domain(domain, payload.as_bytes())
        .map(|h| h.to_string())
        .map_err(|e| e.to_string())
}

pub fn domain_hash_json(domain: &str, val: &Value) -> Result<String, String> {
    let s = canon_json_str(val)?;
    domain_hash_str(domain, &s)
}

pub fn normalize_fabric(fabric: &str) -> String {
    fabric.trim().to_ascii_lowercase()
}

pub fn normalize_tier(tier: &str) -> Option<&'static str> {
    match tier {
        "T1_NATIVE_BYTES" | "T1_NATIVE_PROVED" => Some("T1_NATIVE_BYTES"),
        "T1_RTL_HARDWARE" | "T1_RTL_PROVED" => Some("T1_RTL_HARDWARE"),
        "T2_PORTABLE_BYTECODE" | "T2_WASM_BYTECODE" | "T2_WASM_T2" => Some("T2_PORTABLE_BYTECODE"),
        "T3_ACCEL_IR" | "T3_GPU_IR" => Some("T3_ACCEL_IR"),
        _ => None,
    }
}

pub fn canonical_page_id(page: &Value) -> Result<u64, String> {
    if let Some(n) = page.as_u64() {
        return Ok(n);
    }
    let s = match page {
        Value::String(st) => st.clone(),
        other => other.to_string(),
    };
    let hex = domain_hash_str("noble-rx-page/v1", &s)?;
    u64::from_str_radix(&hex[..13], 16).map_err(|e| e.to_string())
}

pub fn canonical_state_token(tok: &Value) -> Result<Option<u64>, String> {
    if tok.is_null() {
        return Ok(None);
    }
    if let Some(n) = tok.as_u64() {
        return Ok(Some(n));
    }
    let s = match tok {
        Value::String(st) => st.clone(),
        other => other.to_string(),
    };
    let hex = domain_hash_str("noble-state-origin/v1", &s)?;
    let n = u64::from_str_radix(&hex[..13], 16).map_err(|e| e.to_string())?;
    Ok(Some(n))
}

pub fn compute_repr_id(repr_spec: &Value) -> Result<(String, Value), String> {
    let layout = repr_spec
        .get("layout")
        .ok_or("compute_repr_id: missing layout")?;
    let abstraction_relation = repr_spec
        .get("abstraction_relation")
        .or_else(|| repr_spec.get("abstractionRelation"))
        .ok_or("compute_repr_id: missing abstraction_relation")?;
    let dict_ops = repr_spec
        .get("dict_op_spec_ids")
        .or_else(|| repr_spec.get("dictOpSpecIds"))
        .cloned()
        .unwrap_or_else(|| json!({}));

    let norm_spec = canon_value(&json!({
        "layout": layout,
        "abstraction_relation": abstraction_relation,
        "dict_op_spec_ids": dict_ops,
    }));
    let repr_id = domain_hash_json(DOMAIN_REPR, &norm_spec)?;
    Ok((repr_id, norm_spec))
}

fn sorted_unique_strings(val: Option<&Value>) -> Result<Vec<String>, String> {
    let Some(arr) = val.and_then(Value::as_array) else {
        return Ok(Vec::new());
    };
    let mut set = BTreeSet::new();
    for item in arr {
        let Some(s) = item.as_str().filter(|s| !s.is_empty()) else {
            return Err(format!("Expected non-empty string element, got: {item}"));
        };
        set.insert(s.to_string());
    }
    Ok(set.into_iter().collect())
}

fn is_strictly_sorted_unique_strings(arr: &[Value]) -> bool {
    let mut prev: Option<&str> = None;
    for item in arr {
        let Some(s) = item.as_str().filter(|s| !s.is_empty()) else {
            return false;
        };
        if let Some(p) = prev {
            if p >= s {
                return false;
            }
        }
        prev = Some(s);
    }
    true
}

fn is_strictly_sorted_unique_u64(arr: &[Value]) -> bool {
    let mut prev: Option<u64> = None;
    for item in arr {
        let Some(n) = item.as_u64() else {
            return false;
        };
        if let Some(p) = prev {
            if p >= n {
                return false;
            }
        }
        prev = Some(n);
    }
    true
}

fn canonicalize_oom_for_wire(oom: Option<&Value>) -> Value {
    let Some(v) = oom else {
        return json!(0);
    };
    if v.is_null() {
        return json!(0);
    }
    if let Some(n) = v.as_u64() {
        return json!(n);
    }
    if let Some(obj) = v.as_object() {
        let mut out = Map::new();
        for key in [
            "max_entry_bytes",
            "min_free_arena_bytes",
            "min_guaranteed_capacity",
        ] {
            if let Some(val) = obj.get(key).filter(|x| !x.is_null()) {
                out.insert(key.to_string(), val.clone());
            }
        }
        if out.is_empty() {
            return json!(0);
        }
        return Value::Object(out);
    }
    json!(0)
}

fn canonicalize_site_for_wire(s: &Value) -> Value {
    let mut out = Map::new();
    out.insert("site_id".to_string(), s["site_id"].clone());
    out.insert(
        "expected_contract_id".to_string(),
        s["expected_contract_id"].clone(),
    );
    out.insert("target_fabric".to_string(), s["target_fabric"].clone());
    out.insert("max_stack_bytes".to_string(), s["max_stack_bytes"].clone());
    out.insert(
        "allowed_clobbers".to_string(),
        s.get("allowed_clobbers")
            .cloned()
            .unwrap_or_else(|| json!([])),
    );
    out.insert(
        "caps".to_string(),
        s.get("caps").cloned().unwrap_or_else(|| json!([])),
    );
    out.insert(
        "oom_success_region".to_string(),
        canonicalize_oom_for_wire(s.get("oom_success_region")),
    );
    out.insert(
        "caller_live_stack".to_string(),
        s.get("caller_live_stack")
            .cloned()
            .unwrap_or_else(|| json!(0)),
    );
    out.insert(
        "call_overhead".to_string(),
        s.get("call_overhead").cloned().unwrap_or_else(|| json!(0)),
    );
    for opt in [
        "expected_spec_id",
        "assumed_abi_id",
        "step_grade",
        "expected_repr_id",
    ] {
        if let Some(v) = s.get(opt).filter(|v| !v.is_null()) {
            out.insert(opt.to_string(), v.clone());
        }
    }
    canon_value(&Value::Object(out))
}

fn canonicalize_node_for_wire(n: &Value) -> Value {
    let sites = n
        .get("callee_assumptions")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(canonicalize_site_for_wire)
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let mut out = Map::new();
    out.insert("impl_id".to_string(), n["impl_id"].clone());
    out.insert("contract_id".to_string(), n["contract_id"].clone());
    out.insert("abi_id".to_string(), n["abi_id"].clone());
    out.insert("target_fabric".to_string(), n["target_fabric"].clone());
    out.insert("tier".to_string(), n["tier"].clone());
    out.insert(
        "isa_required".to_string(),
        n.get("isa_required").cloned().unwrap_or_else(|| json!([])),
    );
    out.insert("checker_id".to_string(), n["checker_id"].clone());
    out.insert("max_stack_bytes".to_string(), n["max_stack_bytes"].clone());
    out.insert(
        "live_stack_bytes".to_string(),
        n.get("live_stack_bytes")
            .cloned()
            .unwrap_or_else(|| json!(0)),
    );
    out.insert(
        "clobbers".to_string(),
        n.get("clobbers").cloned().unwrap_or_else(|| json!([])),
    );
    out.insert(
        "caps".to_string(),
        n.get("caps").cloned().unwrap_or_else(|| json!([])),
    );
    out.insert(
        "oom_success_region".to_string(),
        canonicalize_oom_for_wire(n.get("oom_success_region")),
    );
    out.insert(
        "rx_pages".to_string(),
        n.get("rx_pages").cloned().unwrap_or_else(|| json!([])),
    );
    out.insert(
        "arena_bytes".to_string(),
        n.get("arena_bytes").cloned().unwrap_or_else(|| json!(0)),
    );
    out.insert("rank".to_string(), n["rank"].clone());
    out.insert("callee_assumptions".to_string(), Value::Array(sites));
    for opt in [
        "spec_id",
        "artifact_blake3",
        "receipt_blake3",
        "step_grade",
        "repr_id",
    ] {
        if let Some(v) = n.get(opt).filter(|v| !v.is_null()) {
            out.insert(opt.to_string(), v.clone());
        }
    }
    if let Some(rd) = n.get("repr_descriptor").filter(|v| !v.is_null()) {
        out.insert("repr_descriptor".to_string(), canon_value(rd));
    }
    if let Some(rx_b) = n.get("rx_bytes").and_then(Value::as_u64) {
        if rx_b != 0 {
            out.insert("rx_bytes".to_string(), json!(rx_b));
        }
    }
    canon_value(&Value::Object(out))
}

fn canonicalize_edge_for_wire(e: &Value) -> Value {
    let mut out = Map::new();
    out.insert("caller_idx".to_string(), e["caller_idx"].clone());
    out.insert("site_id".to_string(), e["site_id"].clone());
    out.insert("callee_idx".to_string(), e["callee_idx"].clone());
    for opt in ["state_token", "subsumption_blake3"] {
        if let Some(v) = e.get(opt).filter(|v| !v.is_null()) {
            out.insert(opt.to_string(), v.clone());
        }
    }
    canon_value(&Value::Object(out))
}

pub fn extract_immutable_manifest_core(manifest: &Value) -> Result<Value, String> {
    if !manifest.is_object() {
        return Err("extract_immutable_manifest_core requires manifest object".to_string());
    }
    let nodes = manifest
        .get("nodes")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(canonicalize_node_for_wire)
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let edges = manifest
        .get("edges")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(canonicalize_edge_for_wire)
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();

    let mut out = Map::new();
    out.insert("schema".to_string(), manifest["schema"].clone());
    out.insert("root_idx".to_string(), manifest["root_idx"].clone());
    out.insert("nodes".to_string(), Value::Array(nodes));
    out.insert("edges".to_string(), Value::Array(edges));
    out.insert(
        "rx_page_budget".to_string(),
        manifest["rx_page_budget"].clone(),
    );
    out.insert("heap_budget".to_string(), manifest["heap_budget"].clone());
    out.insert(
        "max_instances".to_string(),
        manifest["max_instances"].clone(),
    );
    for opt in ["rx_page_size", "rx_byte_budget", "root_max_stack_bytes"] {
        if let Some(v) = manifest.get(opt).filter(|v| !v.is_null()) {
            out.insert(opt.to_string(), v.clone());
        }
    }
    if let Some(aliases) = manifest
        .get("state_token_aliases")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
    {
        out.insert(
            "state_token_aliases".to_string(),
            Value::Array(aliases.clone()),
        );
    }
    Ok(canon_value(&Value::Object(out)))
}

pub fn compute_linkset_blake3(manifest: &Value) -> Result<(String, String), String> {
    let core = extract_immutable_manifest_core(manifest)?;
    let canonical_json = canon_json_str(&core)?;
    let hash = domain_hash_str(DOMAIN_LINKSET, &canonical_json)?;
    Ok((hash, canonical_json))
}

pub fn to_admit_policy_json(
    live_policy: &Value,
    target_profile: Option<&Value>,
) -> Result<Value, String> {
    let raw_tiers = live_policy
        .get("allowed_tiers")
        .or_else(|| live_policy.get("allowedTiers"));
    let tier_list: Vec<String> = match raw_tiers.and_then(Value::as_array) {
        Some(arr) => {
            let mut set = BTreeSet::new();
            for item in arr {
                let s = item.as_str().ok_or("tier must be string")?;
                let ct = normalize_tier(s)
                    .ok_or_else(|| format!("Unknown verification tier in policy: {s}"))?;
                set.insert(ct.to_string());
            }
            set.into_iter().collect()
        }
        None => vec!["T1_NATIVE_BYTES".to_string()],
    };
    let banned_checkers = sorted_unique_strings(
        live_policy
            .get("banned_checkers")
            .or_else(|| live_policy.get("bannedCheckers")),
    )?;
    let revoked_impls = sorted_unique_strings(
        live_policy
            .get("revoked_impls")
            .or_else(|| live_policy.get("revokedCerts"))
            .or_else(|| live_policy.get("revoked_certs")),
    )?;
    let raw_isa = live_policy.get("isa_profile").or_else(|| {
        target_profile.and_then(|tp| tp.get("isaFeatures").or_else(|| tp.get("isa_features")))
    });
    let isa_profile = sorted_unique_strings(raw_isa)?;
    Ok(canon_value(&json!({
        "allowed_tiers": tier_list,
        "banned_checkers": banned_checkers,
        "revoked_impls": revoked_impls,
        "isa_profile": isa_profile,
    })))
}

pub fn compute_policy_blake3(
    live_policy: &Value,
    target_profile: Option<&Value>,
) -> Result<String, String> {
    let admit_pol = to_admit_policy_json(live_policy, target_profile)?;
    domain_hash_json(DOMAIN_POLICY, &admit_pol)
}

fn check_oom_subsumption(
    callee_oom: Option<&Value>,
    assumed_oom: Option<&Value>,
) -> Result<(), String> {
    let c = canonicalize_oom_for_wire(callee_oom);
    let a = canonicalize_oom_for_wire(assumed_oom);
    match (&c, &a) {
        (Value::Number(cn), Value::Number(an)) => {
            if cn.as_u64().unwrap_or(0) >= an.as_u64().unwrap_or(0) {
                Ok(())
            } else {
                Err(format!("callee oom_success_region ({cn}) < assumed ({an})"))
            }
        }
        (Value::Object(co), Value::Number(an)) => {
            let av = an.as_u64().unwrap_or(0);
            if av == 0 {
                return Ok(());
            }
            if co
                .get("min_guaranteed_capacity")
                .and_then(Value::as_u64)
                .unwrap_or(0)
                >= av
            {
                Ok(())
            } else {
                Err(format!(
                    "callee structured oom_success_region does not cover scalar {av}"
                ))
            }
        }
        (Value::Number(_), Value::Object(_)) => {
            Err("callee drops assumed structured OOM success region".to_string())
        }
        (Value::Object(co), Value::Object(ao)) => {
            if let Some(a_cap) = ao.get("min_guaranteed_capacity").and_then(Value::as_u64) {
                let c_cap = co.get("min_guaranteed_capacity").and_then(Value::as_u64);
                if c_cap.is_none_or(|v| v < a_cap) {
                    return Err(format!(
                        "callee min_guaranteed_capacity ({c_cap:?}) < assumed ({a_cap})"
                    ));
                }
            }
            if let Some(a_max) = ao.get("max_entry_bytes").and_then(Value::as_u64) {
                let c_max = co.get("max_entry_bytes").and_then(Value::as_u64);
                if c_max.is_none_or(|v| v < a_max) {
                    return Err(format!(
                        "callee max_entry_bytes ({c_max:?}) < assumed ({a_max})"
                    ));
                }
            }
            if let Some(a_free) = ao.get("min_free_arena_bytes").and_then(Value::as_u64) {
                let c_free = co.get("min_free_arena_bytes").and_then(Value::as_u64);
                if c_free.is_none_or(|v| v > a_free) {
                    return Err(format!(
                        "callee min_free_arena_bytes ({c_free:?}) > assumed ({a_free})"
                    ));
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

#[derive(Clone, Debug)]
pub struct SubsumptionError {
    pub code: &'static str,
    pub reason: String,
    pub detail: Value,
}

/// Rule C2: Edge subsumption `abi(callee) ⊑ assumed` + caller/callee fabric equality + delegated caps.
pub fn check_edge_subsumption(
    callee: &Value,
    assumed: &Value,
    caller: Option<&Value>,
) -> Result<String, SubsumptionError> {
    let callee_fabric = normalize_fabric(callee["target_fabric"].as_str().unwrap_or(""));
    let assumed_fabric = assumed["target_fabric"]
        .as_str()
        .map(normalize_fabric)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| callee_fabric.clone());
    let caller_fabric = caller
        .and_then(|c| c["target_fabric"].as_str())
        .map(normalize_fabric)
        .unwrap_or_else(|| assumed_fabric.clone());

    if callee_fabric != caller_fabric || callee_fabric != assumed_fabric {
        return Err(SubsumptionError {
            code: "E_LINKSET_CROSS_FABRIC_CALL",
            reason: format!(
                "Cross-fabric raw call rejected: caller={caller_fabric}, assumed={assumed_fabric}, callee={callee_fabric}"
            ),
            detail: json!({
                "caller_fabric": caller_fabric,
                "assumed_fabric": assumed_fabric,
                "callee_fabric": callee_fabric,
            }),
        });
    }

    let exp_spec = assumed
        .get("expected_spec_id")
        .or_else(|| assumed.get("spec_id"))
        .and_then(Value::as_str);
    if let Some(es) = exp_spec {
        if callee["spec_id"].as_str() != Some(es) {
            return Err(SubsumptionError {
                code: "E_LINKSET_CONTRACT_MISMATCH",
                reason: format!(
                    "spec_id mismatch: callee={:?} != assumed={es}",
                    callee["spec_id"]
                ),
                detail: json!({ "callee_spec_id": callee["spec_id"], "assumed_spec_id": es }),
            });
        }
    } else if let Some(ec) = assumed.get("expected_contract_id").and_then(Value::as_str) {
        if callee["contract_id"].as_str() != Some(ec) {
            return Err(SubsumptionError {
                code: "E_LINKSET_CONTRACT_MISMATCH",
                reason: format!(
                    "contract_id mismatch: callee={:?} != assumed={ec}",
                    callee["contract_id"]
                ),
                detail: json!({ "callee_contract_id": callee["contract_id"], "assumed_contract_id": ec }),
            });
        }
    }

    if let Some(assumed_stack) = assumed.get("max_stack_bytes").and_then(Value::as_u64) {
        let callee_stack = callee["max_stack_bytes"].as_u64().unwrap_or(0);
        if callee_stack > assumed_stack {
            return Err(SubsumptionError {
                code: "E_LINKSET_STACK_EXCEEDED",
                reason: format!("Callee stack {callee_stack} B > assumed {assumed_stack} B"),
                detail: json!({ "callee_stack": callee_stack, "assumed_stack": assumed_stack }),
            });
        }
    }

    let assumed_clobbers: BTreeSet<&str> = assumed
        .get("allowed_clobbers")
        .or_else(|| assumed.get("clobbers"))
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let callee_clobbers: Vec<&str> = callee
        .get("clobbers")
        .or_else(|| callee.get("allowed_clobbers"))
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let extra_clobbers: Vec<&str> = callee_clobbers
        .into_iter()
        .filter(|r| !assumed_clobbers.contains(r))
        .collect();
    if !extra_clobbers.is_empty() {
        return Err(SubsumptionError {
            code: "E_LINKSET_EXTRA_CLOBBER",
            reason: format!(
                "Callee clobbers forbidden register(s): {}",
                extra_clobbers.join(", ")
            ),
            detail: json!({ "extra_clobbers": extra_clobbers }),
        });
    }

    if let Some(assumed_step) = assumed.get("step_grade").and_then(Value::as_u64) {
        match callee.get("step_grade").and_then(Value::as_u64) {
            None => {
                return Err(SubsumptionError {
                    code: "E_LINKSET_ABSENT_STEP_GRADE",
                    reason: format!(
                        "Assumed ABI requires step_grade <= {assumed_step}, but callee supplies none (unconstrained top)"
                    ),
                    detail: json!({
                        "assumed_step_grade": assumed_step,
                        "callee_step_grade": null,
                        "kind": "absent_step_grade",
                    }),
                });
            }
            Some(cs) if cs > assumed_step => {
                return Err(SubsumptionError {
                    code: "E_LINKSET_STEP_GRADE_EXCEEDED",
                    reason: format!("Callee step_grade {cs} > assumed {assumed_step}"),
                    detail: json!({
                        "assumed_step_grade": assumed_step,
                        "callee_step_grade": cs,
                        "kind": "step_grade_exceeded",
                    }),
                });
            }
            Some(_) => {}
        }
    }

    let assumed_caps_vec: Vec<&str> = assumed
        .get("caps")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let assumed_caps: BTreeSet<&str> = assumed_caps_vec.iter().copied().collect();
    let callee_caps: Vec<&str> = callee
        .get("caps")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let extra_callee_caps: Vec<&str> = callee_caps
        .iter()
        .copied()
        .filter(|c| !assumed_caps.contains(c))
        .collect();
    if !extra_callee_caps.is_empty() {
        return Err(SubsumptionError {
            code: "E_LINKSET_CAP_LEAK",
            reason: format!(
                "Callee requires undelegated capability(ies): {}",
                extra_callee_caps.join(", ")
            ),
            detail: json!({ "extra_caps": extra_callee_caps }),
        });
    }
    if let Some(c) = caller {
        if let Some(caller_caps_arr) = c.get("caps").and_then(Value::as_array) {
            let caller_caps: BTreeSet<&str> =
                caller_caps_arr.iter().filter_map(Value::as_str).collect();
            let undelegated: Vec<&str> = assumed_caps_vec
                .iter()
                .copied()
                .filter(|cap| !caller_caps.contains(cap))
                .collect();
            if !undelegated.is_empty() {
                return Err(SubsumptionError {
                    code: "E_LINKSET_CAP_LEAK",
                    reason: format!(
                        "Call site attempts to delegate capability(ies) not held by caller: {}",
                        undelegated.join(", ")
                    ),
                    detail: json!({ "undelegated_caps": undelegated }),
                });
            }
        }
    }

    if let Err(reason) = check_oom_subsumption(
        callee.get("oom_success_region"),
        assumed.get("oom_success_region"),
    ) {
        return Err(SubsumptionError {
            code: "E_LINKSET_OOM_REGION_SHRUNK",
            reason,
            detail: json!({
                "callee_oom": callee.get("oom_success_region"),
                "assumed_oom": assumed.get("oom_success_region"),
            }),
        });
    }

    if let Some(exp_repr) = assumed
        .get("expected_repr_id")
        .or_else(|| assumed.get("repr_id"))
        .and_then(Value::as_str)
    {
        if callee.get("repr_id").and_then(Value::as_str) != Some(exp_repr) {
            return Err(SubsumptionError {
                code: "E_LINKSET_REPR_MISMATCH",
                reason: format!(
                    "Callee repr_id {:?} != assumed repr_id {exp_repr}",
                    callee.get("repr_id")
                ),
                detail: json!({
                    "callee_repr_id": callee.get("repr_id"),
                    "assumed_repr_id": exp_repr,
                }),
            });
        }
    }

    let edge_witness = canon_value(&json!({
        "assumed_abi_id": assumed.get("assumed_abi_id").or_else(|| assumed.get("abi_id")).cloned().unwrap_or(Value::Null),
        "callee_abi_id": callee["abi_id"],
        "callee_impl_id": callee["impl_id"],
        "spec_id": callee.get("spec_id").cloned().unwrap_or(Value::Null),
        "target_fabric": callee_fabric,
    }));
    let sub_hash =
        domain_hash_json(DOMAIN_SUBSUMPTION, &edge_witness).map_err(|e| SubsumptionError {
            code: "E_LINKSET_SCHEMA",
            reason: e,
            detail: json!({}),
        })?;
    Ok(sub_hash)
}

#[derive(Clone, Debug)]
struct ReprBinding {
    repr_id: String,
    chain: Value,
}

#[derive(Clone, Debug)]
enum UndoOp {
    AddNode(String),
    SetParent(String, String),
    SetRank(String, u32),
    SetBound(String, Option<ReprBinding>),
}

#[derive(Clone, Debug, Default)]
pub struct ReprUnionFind {
    parent: BTreeMap<String, String>,
    rank: BTreeMap<String, u32>,
    bound: BTreeMap<String, Option<ReprBinding>>,
    undo_log: Vec<UndoOp>,
}

impl ReprUnionFind {
    pub fn mark(&self) -> usize {
        self.undo_log.len()
    }

    pub fn rollback(&mut self, mark: usize) {
        while self.undo_log.len() > mark {
            match self.undo_log.pop().expect("len > mark") {
                UndoOp::AddNode(tok) => {
                    self.parent.remove(&tok);
                    self.rank.remove(&tok);
                    self.bound.remove(&tok);
                }
                UndoOp::SetParent(tok, prev) => {
                    self.parent.insert(tok, prev);
                }
                UndoOp::SetRank(tok, prev) => {
                    self.rank.insert(tok, prev);
                }
                UndoOp::SetBound(root, prev) => {
                    self.bound.insert(root, prev);
                }
            }
        }
    }

    fn ensure(&mut self, token: &str) {
        if !self.parent.contains_key(token) {
            self.parent.insert(token.to_string(), token.to_string());
            self.rank.insert(token.to_string(), 0);
            self.bound.insert(token.to_string(), None);
            self.undo_log.push(UndoOp::AddNode(token.to_string()));
        }
    }

    pub fn find(&mut self, token: &str) -> String {
        self.ensure(token);
        let mut cur = token.to_string();
        while let Some(p) = self.parent.get(&cur) {
            if p == &cur {
                break;
            }
            cur = p.clone();
        }
        cur
    }

    pub fn bind_repr(
        &mut self,
        token: &str,
        repr_id: Option<&str>,
        chain_entry: Value,
    ) -> Result<(), Value> {
        let Some(rid) = repr_id else {
            return Err(json!({
                "ok": false,
                "code": "E_LINKSET_REPR_MISMATCH",
                "reason": "stateful_missing_repr_id",
                "state_token": token,
                "repr_id_a": null,
                "repr_id_b": null,
                "chain_b": chain_entry,
            }));
        };
        let root = self.find(token);
        let existing = self.bound.get(&root).and_then(|o| o.clone());
        match existing {
            None => {
                self.undo_log.push(UndoOp::SetBound(root.clone(), None));
                self.bound.insert(
                    root,
                    Some(ReprBinding {
                        repr_id: rid.to_string(),
                        chain: chain_entry,
                    }),
                );
                Ok(())
            }
            Some(ex) if ex.repr_id == rid => Ok(()),
            Some(ex) => {
                let reason = classify_repr_mismatch(&ex.chain, &chain_entry);
                Err(json!({
                    "ok": false,
                    "code": "E_LINKSET_REPR_MISMATCH",
                    "reason": reason,
                    "state_token": token,
                    "repr_id_a": ex.repr_id,
                    "chain_a": ex.chain,
                    "repr_id_b": rid,
                    "chain_b": chain_entry,
                }))
            }
        }
    }

    pub fn union(&mut self, token_a: &str, token_b: &str) -> Result<(), Value> {
        let ra = self.find(token_a);
        let rb = self.find(token_b);
        if ra == rb {
            return Ok(());
        }
        let ba = self.bound.get(&ra).and_then(|o| o.clone());
        let bb = self.bound.get(&rb).and_then(|o| o.clone());
        if let (Some(a), Some(b)) = (&ba, &bb) {
            if a.repr_id != b.repr_id {
                return Err(json!({
                    "ok": false,
                    "code": "E_LINKSET_REPR_MISMATCH",
                    "reason": classify_repr_mismatch(&a.chain, &b.chain),
                    "state_token": format!("{token_a}=={token_b}"),
                    "repr_id_a": a.repr_id,
                    "repr_id_b": b.repr_id,
                }));
            }
        }
        let rank_a = *self.rank.get(&ra).unwrap_or(&0);
        let rank_b = *self.rank.get(&rb).unwrap_or(&0);
        let (new_root, child) = if rank_a < rank_b { (rb, ra) } else { (ra, rb) };
        let prev_parent = self.parent.get(&child).cloned().unwrap_or_default();
        self.undo_log
            .push(UndoOp::SetParent(child.clone(), prev_parent));
        self.parent.insert(child, new_root.clone());
        if rank_a == rank_b {
            self.undo_log
                .push(UndoOp::SetRank(new_root.clone(), rank_a));
            self.rank.insert(new_root.clone(), rank_a + 1);
        }
        let prev_bound = self.bound.get(&new_root).and_then(|o| o.clone());
        self.undo_log
            .push(UndoOp::SetBound(new_root.clone(), prev_bound));
        self.bound.insert(new_root, ba.or(bb));
        Ok(())
    }
}

fn classify_repr_mismatch(chain_a: &Value, chain_b: &Value) -> &'static str {
    let spec_a = chain_a.get("repr_spec");
    let spec_b = chain_b.get("repr_spec");
    if let (Some(sa), Some(sb)) = (spec_a, spec_b) {
        if sa.is_object() && sb.is_object() {
            let same_layout =
                canon_json_str(&sa["layout"]).ok() == canon_json_str(&sb["layout"]).ok();
            let same_dict = canon_json_str(&sa["dict_op_spec_ids"]).ok()
                == canon_json_str(&sb["dict_op_spec_ids"]).ok();
            if same_layout && !same_dict {
                return "dict_incoherence";
            }
            if !same_layout {
                return "repr_layout_mismatch";
            }
        }
    }
    "repr_id_mismatch"
}

fn compute_rx_usage(nodes: &[Value], rx_page_size: u64) -> Result<(u64, u64), String> {
    let mut distinct_pages = BTreeSet::new();
    let mut unpaged_rx_bytes = 0u64;
    let mut total_rx_bytes = 0u64;
    for n in nodes {
        let rx_bytes = n.get("rx_bytes").and_then(Value::as_u64).unwrap_or(0);
        total_rx_bytes += rx_bytes;
        let pages = n
            .get("rx_pages")
            .or_else(|| n.get("rx_page_ids"))
            .and_then(Value::as_array);
        if let Some(arr) = pages.filter(|a| !a.is_empty()) {
            for p in arr {
                distinct_pages.insert(canonical_page_id(p)?);
            }
        } else {
            unpaged_rx_bytes += rx_bytes;
        }
    }
    let unpaged_pages = if unpaged_rx_bytes == 0 {
        0
    } else {
        unpaged_rx_bytes.div_ceil(rx_page_size)
    };
    Ok((distinct_pages.len() as u64 + unpaged_pages, total_rx_bytes))
}

fn fail_check(code: &str, message: impl Into<String>, detail: Value) -> Value {
    json!({
        "ok": false,
        "code": code,
        "message": message.into(),
        "detail": canon_value(&detail),
    })
}

/// Independent structural & proof-level linkset checker (C1–C4, C6–C7 + hash integrity).
pub fn check_locked(manifest: &Value) -> Value {
    let Some(obj) = manifest.as_object() else {
        return fail_check("E_LINKSET_SCHEMA", "Manifest must be an object", json!({}));
    };
    if obj.get("schema").and_then(Value::as_str) != Some(DOMAIN_LINKSET) {
        return fail_check(
            "E_LINKSET_SCHEMA",
            format!("Expected schema {DOMAIN_LINKSET}"),
            json!({}),
        );
    }
    for forbidden in [
        "policy_epoch",
        "revocations",
        "revoked_certs",
        "revoked_impls",
    ] {
        if obj.contains_key(forbidden) {
            return fail_check(
                "E_LINKSET_SCHEMA",
                "Immutable linkset manifest must NOT contain live policy_epoch or revocations",
                json!({}),
            );
        }
    }
    let rx_page_size = match obj.get("rx_page_size") {
        None | Some(Value::Null) => DEFAULT_RX_PAGE_SIZE,
        Some(v) => match v.as_u64() {
            Some(n) if n > 0 => n,
            _ => return fail_check("E_LINKSET_SCHEMA", "Invalid rx_page_size", json!({})),
        },
    };

    let expected_hash = match compute_linkset_blake3(manifest) {
        Ok((h, _)) => h,
        Err(e) => return fail_check("E_LINKSET_SCHEMA", e, json!({})),
    };
    if let Some(declared) = obj.get("linkset_blake3").and_then(Value::as_str) {
        if declared != expected_hash {
            return fail_check(
                "E_LINKSET_HASH_MISMATCH",
                "Manifest linkset_blake3 does not match canonical payload",
                json!({ "declared": declared, "expected": expected_hash }),
            );
        }
    }

    let (Some(nodes), Some(edges)) = (
        obj.get("nodes").and_then(Value::as_array),
        obj.get("edges").and_then(Value::as_array),
    ) else {
        return fail_check(
            "E_LINKSET_SCHEMA",
            "Manifest missing nodes or edges arrays",
            json!({}),
        );
    };

    for (i, n) in nodes.iter().enumerate() {
        if let Some(rd) = n.get("repr_descriptor").filter(|v| !v.is_null()) {
            match compute_repr_id(rd) {
                Ok((recomputed, _)) => {
                    if n.get("repr_id").and_then(Value::as_str) != Some(recomputed.as_str()) {
                        return fail_check(
                            "E_LINKSET_REPR_HASH_MISMATCH",
                            format!("Node[{i}] repr_id does not match repr_descriptor"),
                            json!({
                                "node_idx": i,
                                "impl_id": n["impl_id"],
                                "declared_repr_id": n["repr_id"],
                                "expected_repr_id": recomputed,
                            }),
                        );
                    }
                }
                Err(e) => return fail_check("E_LINKSET_SCHEMA", e, json!({})),
            }
        }
    }

    // C7: Strictly sorted unique nodes
    for (i, n) in nodes.iter().enumerate() {
        let Some(id) = n
            .get("impl_id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        else {
            return fail_check(
                "E_LINKSET_SCHEMA",
                format!("Invalid node at index {i}"),
                json!({}),
            );
        };
        if i > 0 {
            let prev = nodes[i - 1]["impl_id"].as_str().unwrap_or("");
            if prev >= id {
                return fail_check(
                    "E_LINKSET_UNSORTED_NODES",
                    format!("Nodes not strictly sorted/unique by impl_id at index {i}"),
                    json!({ "prev_impl_id": prev, "impl_id": id }),
                );
            }
        }
    }

    // C7: Strictly sorted unique edges
    for (i, e) in edges.iter().enumerate() {
        let (Some(c_idx), Some(s_id), Some(_cal_idx)) = (
            e.get("caller_idx").and_then(Value::as_u64),
            e.get("site_id").and_then(Value::as_u64),
            e.get("callee_idx").and_then(Value::as_u64),
        ) else {
            return fail_check(
                "E_LINKSET_SCHEMA",
                format!("Invalid edge at index {i}"),
                json!({}),
            );
        };
        if i > 0 {
            let p_c = edges[i - 1]["caller_idx"].as_u64().unwrap_or(0);
            let p_s = edges[i - 1]["site_id"].as_u64().unwrap_or(0);
            if (p_c, p_s) >= (c_idx, s_id) {
                return fail_check(
                    "E_LINKSET_UNSORTED_EDGES",
                    format!("Edges not strictly sorted/unique at index {i}"),
                    json!({ "prev_edge": edges[i - 1], "edge": e }),
                );
            }
        }
    }

    for n in nodes {
        let impl_id = n["impl_id"].as_str().unwrap_or("");
        let Some(sites) = n.get("callee_assumptions").and_then(Value::as_array) else {
            return fail_check(
                "E_LINKSET_SCHEMA",
                format!("Invalid callee_assumptions on node {impl_id}"),
                json!({}),
            );
        };
        for (j, s) in sites.iter().enumerate() {
            let Some(sid) = s.get("site_id").and_then(Value::as_u64) else {
                return fail_check(
                    "E_LINKSET_SCHEMA",
                    format!("Invalid site_id on node {impl_id}"),
                    json!({}),
                );
            };
            if j > 0 && sites[j - 1]["site_id"].as_u64().unwrap_or(0) >= sid {
                return fail_check(
                    "E_LINKSET_UNSORTED_SITES",
                    format!("callee_assumptions not strictly sorted on node {impl_id}"),
                    json!({ "impl_id": impl_id, "site_id": sid }),
                );
            }
        }
        let empty = Vec::new();
        let clobbers = n
            .get("clobbers")
            .and_then(Value::as_array)
            .unwrap_or(&empty);
        let caps = n.get("caps").and_then(Value::as_array).unwrap_or(&empty);
        let isa = n
            .get("isa_required")
            .and_then(Value::as_array)
            .unwrap_or(&empty);
        let rxp = n
            .get("rx_pages")
            .and_then(Value::as_array)
            .unwrap_or(&empty);
        if !is_strictly_sorted_unique_strings(clobbers)
            || !is_strictly_sorted_unique_strings(caps)
            || !is_strictly_sorted_unique_strings(isa)
            || !is_strictly_sorted_unique_u64(rxp)
        {
            return fail_check(
                "E_LINKSET_NON_CANONICAL",
                format!("Unsorted or duplicate set field on node {impl_id}"),
                json!({ "impl_id": impl_id }),
            );
        }
        for site in sites {
            let sc = site
                .get("allowed_clobbers")
                .and_then(Value::as_array)
                .unwrap_or(&empty);
            let sp = site.get("caps").and_then(Value::as_array).unwrap_or(&empty);
            if !is_strictly_sorted_unique_strings(sc) || !is_strictly_sorted_unique_strings(sp) {
                return fail_check(
                    "E_LINKSET_NON_CANONICAL",
                    format!("Unsorted allowed_clobbers/caps on node {impl_id}"),
                    json!({ "impl_id": impl_id }),
                );
            }
        }
    }

    // C1a: Root bounds & 1-to-1 site-to-edge closure
    let Some(root_idx) = obj
        .get("root_idx")
        .and_then(Value::as_u64)
        .map(|n| n as usize)
    else {
        return fail_check("E_LINKSET_INVALID_ROOT", "invalid root_idx", json!({}));
    };
    if nodes.is_empty() || root_idx >= nodes.len() {
        return fail_check(
            "E_LINKSET_INVALID_ROOT",
            format!("root_idx {root_idx} out of range for {} nodes", nodes.len()),
            json!({}),
        );
    }

    let mut edge_by_site: BTreeMap<(usize, u64), &Value> = BTreeMap::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for e in edges {
        let caller_idx = e["caller_idx"].as_u64().unwrap_or(u64::MAX) as usize;
        let callee_idx = e["callee_idx"].as_u64().unwrap_or(u64::MAX) as usize;
        let site_id = e["site_id"].as_u64().unwrap_or(0);
        if caller_idx >= nodes.len() || callee_idx >= nodes.len() {
            return fail_check(
                "E_LINKSET_DANGLING_EDGE",
                "Edge references out-of-range node index",
                json!({}),
            );
        }
        let has_site = nodes[caller_idx]["callee_assumptions"]
            .as_array()
            .is_some_and(|a| a.iter().any(|s| s["site_id"].as_u64() == Some(site_id)));
        if !has_site {
            return fail_check(
                "E_LINKSET_DANGLING_EDGE",
                format!("Edge ({caller_idx}, site={site_id}) has no matching call site"),
                json!({}),
            );
        }
        if edge_by_site.insert((caller_idx, site_id), e).is_some() {
            return fail_check(
                "E_LINKSET_UNSORTED_EDGES",
                format!("Duplicate edge for {caller_idx}::{site_id}"),
                json!({}),
            );
        }
        adj[caller_idx].push(callee_idx);
    }

    for (u, node) in nodes.iter().enumerate() {
        if let Some(sites) = node["callee_assumptions"].as_array() {
            for s in sites {
                let sid = s["site_id"].as_u64().unwrap_or(0);
                if !edge_by_site.contains_key(&(u, sid)) {
                    return fail_check(
                        "E_LINKSET_UNBOUND_SITE",
                        format!("Node[{u}] site {sid} has no outgoing edge"),
                        json!({}),
                    );
                }
            }
        }
    }

    // C1b: Reachability
    let mut visited = vec![false; nodes.len()];
    visited[root_idx] = true;
    let mut q = VecDeque::new();
    q.push_back(root_idx);
    while let Some(u) = q.pop_front() {
        for &v in &adj[u] {
            if !visited[v] {
                visited[v] = true;
                q.push_back(v);
            }
        }
    }
    for (i, &vis) in visited.iter().enumerate() {
        if !vis {
            return fail_check(
                "E_LINKSET_UNREACHABLE_NODE",
                format!("Node[{i}] is unreachable from root_idx {root_idx}"),
                json!({ "unreachable_idx": i, "impl_id": nodes[i]["impl_id"] }),
            );
        }
    }

    // C2, C3, C4
    let mut uf = ReprUnionFind::default();
    if let Some(aliases) = obj.get("state_token_aliases").and_then(Value::as_array) {
        for pair in aliases {
            if let Some(arr) = pair.as_array() {
                if arr.len() == 2 {
                    let _ = uf.union(&arr[0].to_string(), &arr[1].to_string());
                }
            }
        }
    }

    for e in edges {
        let caller_idx = e["caller_idx"].as_u64().unwrap_or(0) as usize;
        let callee_idx = e["callee_idx"].as_u64().unwrap_or(0) as usize;
        let site_id = e["site_id"].as_u64().unwrap_or(0);
        let caller = &nodes[caller_idx];
        let callee = &nodes[callee_idx];
        let assumed = caller["callee_assumptions"]
            .as_array()
            .and_then(|a| a.iter().find(|s| s["site_id"].as_u64() == Some(site_id)))
            .expect("verified above");

        let (Some(cr), Some(er)) = (caller["rank"].as_u64(), callee["rank"].as_u64()) else {
            return fail_check("E_LINKSET_CYCLE", "Missing integer rank", json!({}));
        };
        if er >= cr {
            return fail_check(
                "E_LINKSET_CYCLE",
                format!("Strict rank violated: caller rank {cr} -> callee rank {er}"),
                json!({
                    "caller_impl_id": caller["impl_id"],
                    "caller_rank": cr,
                    "callee_impl_id": callee["impl_id"],
                    "callee_rank": er,
                    "site_id": site_id,
                }),
            );
        }

        if let Err(sub_err) = check_edge_subsumption(callee, assumed, Some(caller)) {
            return fail_check(
                sub_err.code,
                format!(
                    "Edge {}[site {site_id}] -> {}: {}",
                    caller["impl_id"].as_str().unwrap_or(""),
                    callee["impl_id"].as_str().unwrap_or(""),
                    sub_err.reason
                ),
                sub_err.detail,
            );
        }

        if let Some(st) = e.get("state_token").filter(|v| !v.is_null()) {
            let tok = st.to_string();
            let bind_res = uf.bind_repr(
                &tok,
                callee.get("repr_id").and_then(Value::as_str),
                json!({
                    "caller_impl_id": caller["impl_id"],
                    "site_id": site_id,
                    "callee_impl_id": callee["impl_id"],
                    "repr_id": callee["repr_id"],
                    "repr_spec": callee.get("repr_descriptor"),
                }),
            );
            if let Err(detail) = bind_res {
                return fail_check(
                    "E_LINKSET_REPR_MISMATCH",
                    format!("Stateful coherence violation on StateOrigin {tok}"),
                    detail,
                );
            }
        }
    }

    // C6: Budgets & exact bottom-up peak stack
    let max_instances = obj["max_instances"].as_u64().unwrap_or(0) as usize;
    if nodes.len() > max_instances {
        return fail_check(
            "E_LINKSET_INSTANCE_LIMIT_EXCEEDED",
            format!(
                "Node count {} exceeds max_instances {max_instances}",
                nodes.len()
            ),
            json!({}),
        );
    }

    let (distinct_rx_pages, total_rx_bytes) = match compute_rx_usage(nodes, rx_page_size) {
        Ok(u) => u,
        Err(e) => return fail_check("E_LINKSET_SCHEMA", e, json!({})),
    };
    let rx_page_budget = obj["rx_page_budget"].as_u64().unwrap_or(0);
    if distinct_rx_pages > rx_page_budget {
        return fail_check(
            "E_LINKSET_RX_BUDGET_EXCEEDED",
            format!(
                "Distinct RX pages {distinct_rx_pages} exceeds rx_page_budget {rx_page_budget}"
            ),
            json!({ "distinct_rx_pages": distinct_rx_pages, "rx_page_budget": rx_page_budget }),
        );
    }
    if let Some(rx_byte_budget) = obj.get("rx_byte_budget").and_then(Value::as_u64) {
        if total_rx_bytes > rx_byte_budget {
            return fail_check(
                "E_LINKSET_RX_BUDGET_EXCEEDED",
                format!("Total RX bytes {total_rx_bytes} exceeds rx_byte_budget {rx_byte_budget}"),
                json!({ "total_distinct_rx_bytes": total_rx_bytes, "rx_byte_budget": rx_byte_budget }),
            );
        }
    }

    let total_arena: u64 = nodes
        .iter()
        .map(|n| n.get("arena_bytes").and_then(Value::as_u64).unwrap_or(0))
        .sum();
    let heap_budget = obj["heap_budget"].as_u64().unwrap_or(0);
    if total_arena > heap_budget {
        return fail_check(
            "E_LINKSET_HEAP_BUDGET_EXCEEDED",
            format!("Total arena bytes {total_arena} exceeds heap_budget {heap_budget}"),
            json!({ "total_arena_bytes": total_arena, "heap_budget": heap_budget }),
        );
    }

    let mut order: Vec<usize> = (0..nodes.len()).collect();
    order.sort_by_key(|&i| nodes[i]["rank"].as_u64().unwrap_or(0));
    let mut peak_stack = vec![0u64; nodes.len()];
    for u in order {
        let node = &nodes[u];
        let mut peak = node
            .get("live_stack_bytes")
            .and_then(Value::as_u64)
            .unwrap_or(0);
        if let Some(sites) = node["callee_assumptions"].as_array() {
            for site in sites {
                let sid = site["site_id"].as_u64().unwrap_or(0);
                let edge = edge_by_site[&(u, sid)];
                let callee_idx = edge["callee_idx"].as_u64().unwrap_or(0) as usize;
                let call_total = site
                    .get("caller_live_stack")
                    .and_then(Value::as_u64)
                    .unwrap_or(0)
                    + site
                        .get("call_overhead")
                        .and_then(Value::as_u64)
                        .unwrap_or(0)
                    + peak_stack[callee_idx];
                if call_total > peak {
                    peak = call_total;
                }
            }
        }
        let max_s = node["max_stack_bytes"].as_u64().unwrap_or(0);
        if peak > max_s {
            return fail_check(
                "E_LINKSET_STACK_EXCEEDED",
                format!(
                    "Node {} peak stack {peak} B exceeds max_stack_bytes {max_s} B",
                    node["impl_id"]
                ),
                json!({ "impl_id": node["impl_id"], "peak_stack": peak, "max_stack_bytes": max_s }),
            );
        }
        peak_stack[u] = peak;
    }

    let root_peak = peak_stack[root_idx];
    let root_node_max = nodes[root_idx]["max_stack_bytes"].as_u64().unwrap_or(0);
    let root_max = obj
        .get("root_max_stack_bytes")
        .and_then(Value::as_u64)
        .map_or(root_node_max, |r| r.min(root_node_max));
    if root_peak > root_max {
        return fail_check(
            "E_LINKSET_STACK_EXCEEDED",
            format!("Root peak stack {root_peak} B exceeds root max_stack_bytes {root_max} B"),
            json!({ "root_idx": root_idx, "root_peak_stack": root_peak, "root_max_stack_bytes": root_max }),
        );
    }

    json!({
        "ok": true,
        "linkset_blake3": expected_hash,
        "metrics": {
            "node_count": nodes.len(),
            "edge_count": edges.len(),
            "root_rank": nodes[root_idx]["rank"],
            "root_peak_stack": root_peak,
            "distinct_rx_pages": distinct_rx_pages,
            "total_distinct_rx_bytes": total_rx_bytes,
            "total_arena_bytes": total_arena,
        }
    })
}

/// Independent live admission checker (Rule C5).
/// Preserves the honest `structural_policy_ok: true` vs `admitted: false` distinction!
pub fn authorize_now(
    manifest: &Value,
    live_policy: &Value,
    target_profile: Option<&Value>,
) -> Value {
    let locked = check_locked(manifest);
    if locked["ok"].as_bool() != Some(true) {
        return json!({
            "ok": false,
            "code": locked["code"],
            "message": locked["message"],
            "linkset_blake3": manifest.get("linkset_blake3").cloned().unwrap_or(Value::Null),
            "detail": locked["detail"],
        });
    }

    let admit_pol = match to_admit_policy_json(live_policy, target_profile) {
        Ok(p) => p,
        Err(e) => {
            return json!({
                "ok": false,
                "code": "E_LINKSET_SCHEMA",
                "message": e,
                "linkset_blake3": locked["linkset_blake3"],
                "detail": {},
            });
        }
    };

    let allowed_tiers: BTreeSet<&str> = admit_pol["allowed_tiers"]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let banned_checkers: BTreeSet<&str> = admit_pol["banned_checkers"]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let revoked_impls: BTreeSet<&str> = admit_pol["revoked_impls"]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let prof_isa: BTreeSet<&str> = admit_pol["isa_profile"]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();

    let nodes = manifest["nodes"].as_array().expect("checked");
    let root_idx = manifest["root_idx"].as_u64().expect("checked") as usize;

    if let Some(tp) = target_profile {
        let prof_fab = tp
            .get("fabric")
            .or_else(|| tp.get("target_fabric"))
            .or_else(|| tp.get("target"))
            .and_then(Value::as_str)
            .map(normalize_fabric)
            .unwrap_or_default();
        let root_fab = normalize_fabric(nodes[root_idx]["target_fabric"].as_str().unwrap_or(""));
        if !prof_fab.is_empty() && root_fab != prof_fab {
            return json!({
                "ok": false,
                "code": "E_LINKSET_CROSS_FABRIC_CALL",
                "message": format!("Manifest fabric \"{root_fab}\" incompatible with target profile \"{prof_fab}\""),
                "linkset_blake3": locked["linkset_blake3"],
                "detail": { "manifest_fabric": root_fab, "profile_fabric": prof_fab },
            });
        }
    }

    for n in nodes {
        let impl_id = n["impl_id"].as_str().unwrap_or("");
        let tier_raw = n["tier"].as_str().unwrap_or("");
        let tier = normalize_tier(tier_raw);
        if tier.is_none_or(|t| !allowed_tiers.contains(t)) {
            return json!({
                "ok": false,
                "code": "E_LINKSET_TIER_DISALLOWED",
                "message": format!("Node {impl_id} tier \"{tier_raw}\" disallowed by policy"),
                "linkset_blake3": locked["linkset_blake3"],
                "detail": { "impl_id": impl_id, "tier": tier_raw, "allowed_tiers": admit_pol["allowed_tiers"] },
            });
        }
        let checker = n["checker_id"].as_str().unwrap_or("");
        if banned_checkers.contains(checker) {
            return json!({
                "ok": false,
                "code": "E_LINKSET_BANNED_CHECKER",
                "message": format!("Node {impl_id} checker_id \"{checker}\" is banned under live policy"),
                "linkset_blake3": locked["linkset_blake3"],
                "detail": { "impl_id": impl_id, "checker_id": checker },
            });
        }
        if revoked_impls.contains(impl_id) {
            return json!({
                "ok": false,
                "code": "E_LINKSET_REVOKED_CERT",
                "message": format!("Node {impl_id} impl_id is revoked under live policy"),
                "linkset_blake3": locked["linkset_blake3"],
                "detail": { "impl_id": impl_id },
            });
        }
        let missing_isa: Vec<&str> = n["isa_required"]
            .as_array()
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .filter(|f| !prof_isa.contains(f))
                    .collect()
            })
            .unwrap_or_default();
        if !missing_isa.is_empty() {
            return json!({
                "ok": false,
                "code": "E_LINKSET_ISA_UNSUPPORTED",
                "message": format!("Node {impl_id} requires ISA feature(s) absent from target profile: {}", missing_isa.join(", ")),
                "linkset_blake3": locked["linkset_blake3"],
                "detail": { "impl_id": impl_id, "missing_isa": missing_isa, "profile_isa": admit_pol["isa_profile"] },
            });
        }
    }

    let policy_blake3 = compute_policy_blake3(&admit_pol, None).unwrap_or_default();
    json!({
        "ok": true,
        "status": "structural_policy_ok",
        "structural_policy_ok": true,
        "admitted": false,
        "certificate_bundles_verified": false,
        "linkset_blake3": locked["linkset_blake3"],
        "policy_blake3": policy_blake3,
        "policy_id": policy_blake3,
        "admit_policy": admit_pol,
        "admitted_nodes": nodes.len(),
    })
}

/// Deterministic AND-OR Linkset Solver for single-fabric registries.
#[derive(Clone, Debug)]
struct NormSite {
    site_id: String,
    assumed_abi_id: Option<String>,
    assumed_abi: Value,
    state_token: Option<String>,
    call_overhead_bytes: u64,
}

#[derive(Clone, Debug)]
struct NormImpl {
    impl_id: String,
    abi_id: String,
    contract_id: String,
    spec_id: String,
    artifact_blake3: Option<String>,
    target_fabric: String,
    tier: String,
    isa_required: Vec<String>,
    checker_id: String,
    max_stack_bytes: u64,
    frame_live_bytes: u64,
    clobbers: Vec<String>,
    step_grade: Option<u64>,
    caps: Vec<String>,
    oom_success_region: Value,
    repr_id: Option<String>,
    repr_spec: Option<Value>,
    rx_bytes: u64,
    rx_page_ids: Vec<String>,
    arena_bytes: u64,
    latency_score: u64,
    callee_assumptions: Vec<NormSite>,
    as_value: Value,
}

#[derive(Clone, Debug)]
struct NormPolicy {
    allowed_tiers: BTreeSet<String>,
    banned_checkers: BTreeSet<String>,
    revoked_certs: BTreeSet<String>,
    rx_page_size: u64,
    rx_page_budget: u64,
    rx_byte_budget: Option<u64>,
    heap_budget: u64,
    max_instances: usize,
    max_generic_depth: u64,
    search_budget_steps: usize,
    call_overhead_bytes: u64,
    objective: String,
    preferred_impl_order: Vec<String>,
    pins: Map<String, Value>,
    require_explicit_subsumption: bool,
}

fn parse_policy(policy: &Value) -> Result<NormPolicy, String> {
    let raw_tiers = policy
        .get("allowedTiers")
        .or_else(|| policy.get("allowed_tiers"));
    let allowed_tiers: BTreeSet<String> = match raw_tiers.and_then(Value::as_array) {
        Some(arr) => {
            let mut s = BTreeSet::new();
            for item in arr {
                let raw = item.as_str().ok_or("tier must be string")?;
                let ct = normalize_tier(raw)
                    .ok_or_else(|| format!("Unknown verification tier in policy: {raw}"))?;
                s.insert(ct.to_string());
            }
            s
        }
        None => BTreeSet::from(["T1_NATIVE_BYTES".to_string()]),
    };
    let banned_checkers: BTreeSet<String> = sorted_unique_strings(
        policy
            .get("bannedCheckers")
            .or_else(|| policy.get("banned_checkers")),
    )?
    .into_iter()
    .collect();
    let revoked_certs: BTreeSet<String> = sorted_unique_strings(
        policy
            .get("revokedCerts")
            .or_else(|| policy.get("revoked_certs"))
            .or_else(|| policy.get("revoked_impls")),
    )?
    .into_iter()
    .collect();
    let rx_page_size = policy
        .get("rxPageSize")
        .or_else(|| policy.get("rx_page_size"))
        .and_then(Value::as_u64)
        .unwrap_or(DEFAULT_RX_PAGE_SIZE);
    let rx_page_budget = policy
        .get("rxPageBudget")
        .or_else(|| policy.get("rx_page_budget"))
        .and_then(Value::as_u64)
        .unwrap_or(1024);
    let rx_byte_budget = policy
        .get("rxByteBudget")
        .or_else(|| policy.get("rx_byte_budget"))
        .and_then(Value::as_u64);
    let heap_budget = policy
        .get("heapBudget")
        .or_else(|| policy.get("heap_budget"))
        .and_then(Value::as_u64)
        .unwrap_or(1024 * 1024);
    let max_instances = policy
        .get("maxInstances")
        .or_else(|| policy.get("max_instances"))
        .and_then(Value::as_u64)
        .map(|n| n as usize)
        .unwrap_or(DEFAULT_MAX_INSTANCES);
    let max_generic_depth = policy
        .get("maxGenericDepth")
        .or_else(|| policy.get("max_generic_depth"))
        .and_then(Value::as_u64)
        .unwrap_or(max_instances as u64);
    let search_budget_steps = policy
        .get("searchBudgetSteps")
        .or_else(|| policy.get("search_budget_steps"))
        .and_then(Value::as_u64)
        .map(|n| n as usize)
        .unwrap_or(DEFAULT_SEARCH_BUDGET_STEPS);
    let call_overhead_bytes = policy
        .get("callOverheadBytes")
        .or_else(|| policy.get("call_overhead_bytes"))
        .and_then(Value::as_u64)
        .unwrap_or(DEFAULT_CALL_OVERHEAD_BYTES);
    let objective = policy
        .get("objective")
        .and_then(Value::as_str)
        .unwrap_or("fastest")
        .to_string();
    let preferred_impl_order = policy
        .get("preferredImplOrder")
        .or_else(|| policy.get("preferred_impl_order"))
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default();
    let pins = policy
        .get("pins")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();
    let require_explicit_subsumption = policy
        .get("requireExplicitSubsumption")
        .or_else(|| policy.get("require_explicit_subsumption"))
        .and_then(Value::as_bool)
        .unwrap_or(false);

    Ok(NormPolicy {
        allowed_tiers,
        banned_checkers,
        revoked_certs,
        rx_page_size,
        rx_page_budget,
        rx_byte_budget,
        heap_budget,
        max_instances,
        max_generic_depth,
        search_budget_steps,
        call_overhead_bytes,
        objective,
        preferred_impl_order,
        pins,
        require_explicit_subsumption,
    })
}

fn compare_impls_by_policy(a: &NormImpl, b: &NormImpl, pol: &NormPolicy) -> std::cmp::Ordering {
    let sa = a.step_grade.unwrap_or(u64::MAX);
    let sb = b.step_grade.unwrap_or(u64::MAX);
    match pol.objective.as_str() {
        "smallest" => a
            .rx_bytes
            .cmp(&b.rx_bytes)
            .then_with(|| a.rx_page_ids.len().cmp(&b.rx_page_ids.len()))
            .then_with(|| a.arena_bytes.cmp(&b.arena_bytes))
            .then_with(|| sa.cmp(&sb))
            .then_with(|| a.max_stack_bytes.cmp(&b.max_stack_bytes))
            .then_with(|| a.impl_id.cmp(&b.impl_id)),
        "min_stack" => a
            .max_stack_bytes
            .cmp(&b.max_stack_bytes)
            .then_with(|| sa.cmp(&sb))
            .then_with(|| a.rx_bytes.cmp(&b.rx_bytes))
            .then_with(|| a.impl_id.cmp(&b.impl_id)),
        "preferred" => {
            let ra = pol
                .preferred_impl_order
                .iter()
                .position(|x| x == &a.impl_id)
                .unwrap_or(usize::MAX);
            let rb = pol
                .preferred_impl_order
                .iter()
                .position(|x| x == &b.impl_id)
                .unwrap_or(usize::MAX);
            ra.cmp(&rb)
                .then_with(|| sa.cmp(&sb))
                .then_with(|| a.latency_score.cmp(&b.latency_score))
                .then_with(|| a.rx_bytes.cmp(&b.rx_bytes))
                .then_with(|| a.impl_id.cmp(&b.impl_id))
        }
        _ => sa
            .cmp(&sb)
            .then_with(|| a.latency_score.cmp(&b.latency_score))
            .then_with(|| a.rx_bytes.cmp(&b.rx_bytes))
            .then_with(|| a.max_stack_bytes.cmp(&b.max_stack_bytes))
            .then_with(|| a.impl_id.cmp(&b.impl_id)),
    }
}

fn normalize_assumed_abi(
    raw_site: &Value,
    abi_map: &BTreeMap<String, Value>,
) -> Result<Value, String> {
    let abi_id = raw_site
        .get("assumed_abi_id")
        .or_else(|| raw_site.get("assumedAbiId"))
        .or_else(|| raw_site.get("assumed_abi").and_then(|x| x.get("abi_id")))
        .and_then(Value::as_str);
    let from_map = abi_id.and_then(|id| abi_map.get(id));
    let src = raw_site
        .get("assumed_abi")
        .or_else(|| raw_site.get("assumedAbi"))
        .or(from_map)
        .ok_or_else(|| format!("Call site \"{}\" missing assumed_abi", raw_site["site_id"]))?;
    let mut merged = Map::new();
    if let Some(m) = from_map.and_then(Value::as_object) {
        for (k, v) in m {
            merged.insert(k.clone(), v.clone());
        }
    }
    if let Some(s) = src.as_object() {
        for (k, v) in s {
            merged.insert(k.clone(), v.clone());
        }
    }
    let mv = Value::Object(merged);
    let target_fabric = mv
        .get("target_fabric")
        .and_then(Value::as_str)
        .map(normalize_fabric)
        .filter(|s| !s.is_empty());
    let clobbers =
        sorted_unique_strings(mv.get("clobbers").or_else(|| mv.get("allowed_clobbers")))?;
    let caps = sorted_unique_strings(mv.get("caps"))?;
    Ok(canon_value(&json!({
        "abi_id": mv.get("abi_id").and_then(Value::as_str).or(abi_id),
        "contract_id": mv.get("contract_id").cloned().unwrap_or(Value::Null),
        "spec_id": mv.get("spec_id").cloned().unwrap_or(Value::Null),
        "target_fabric": target_fabric,
        "max_stack_bytes": mv.get("max_stack_bytes").cloned().unwrap_or(Value::Null),
        "clobbers": clobbers,
        "step_grade": mv.get("step_grade").cloned().unwrap_or(Value::Null),
        "caps": caps,
        "oom_success_region": mv.get("oom_success_region").map(canon_value).unwrap_or(Value::Null),
        "repr_id": mv.get("repr_id").cloned().unwrap_or(Value::Null),
        "generic_template": mv.get("generic_template").cloned().unwrap_or(Value::Null),
        "generic_depth": mv.get("generic_depth").and_then(Value::as_u64).unwrap_or(0),
    })))
}

fn normalize_impl_entry(
    raw: &Value,
    abi_map: &BTreeMap<String, Value>,
    default_call_overhead: u64,
) -> Result<NormImpl, String> {
    let target_fabric = normalize_fabric(
        raw.get("target_fabric")
            .or_else(|| raw.get("targetFabric"))
            .or_else(|| raw.get("target"))
            .and_then(Value::as_str)
            .unwrap_or(""),
    );
    let tier_raw = raw
        .get("tier")
        .or_else(|| raw.get("verification_tier"))
        .and_then(Value::as_str)
        .unwrap_or("T1_NATIVE_BYTES");
    let tier = normalize_tier(tier_raw)
        .ok_or_else(|| format!("Invalid tier on impl: {tier_raw}"))?
        .to_string();

    let mut repr_id = raw
        .get("repr_id")
        .and_then(Value::as_str)
        .map(str::to_string);
    let mut repr_spec = raw.get("repr_spec").filter(|v| !v.is_null()).cloned();
    if let Some(ref rs) = repr_spec {
        let (computed_id, computed_spec) = compute_repr_id(rs)?;
        if let Some(ref declared) = repr_id {
            if declared != &computed_id {
                return Err(format!(
                    "Impl {:?} repr_id mismatch against repr_spec",
                    raw["impl_id"]
                ));
            }
        }
        repr_id = Some(computed_id);
        repr_spec = Some(computed_spec);
    }

    let raw_sites = raw
        .get("callee_assumptions")
        .or_else(|| raw.get("calleeAssumptions"))
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let mut sites = Vec::with_capacity(raw_sites.len());
    for s in &raw_sites {
        let site_id = s
            .get("site_id")
            .or_else(|| s.get("siteId"))
            .map(|v| match v {
                Value::String(st) => st.clone(),
                other => other.to_string(),
            })
            .unwrap_or_default();
        let assumed_abi_id = s
            .get("assumed_abi_id")
            .or_else(|| s.get("assumedAbiId"))
            .or_else(|| s.get("assumed_abi").and_then(|x| x.get("abi_id")))
            .and_then(Value::as_str)
            .map(str::to_string);
        let assumed_abi = normalize_assumed_abi(s, abi_map)?;
        let state_token = s
            .get("state_token")
            .or_else(|| s.get("stateToken"))
            .filter(|v| !v.is_null())
            .map(|v| match v {
                Value::String(st) => st.clone(),
                other => other.to_string(),
            });
        let call_overhead_bytes = s
            .get("call_overhead_bytes")
            .or_else(|| s.get("callOverheadBytes"))
            .and_then(Value::as_u64)
            .unwrap_or(default_call_overhead);
        sites.push(NormSite {
            site_id,
            assumed_abi_id,
            assumed_abi,
            state_token,
            call_overhead_bytes,
        });
    }
    sites.sort_by(|a, b| a.site_id.cmp(&b.site_id));
    for w in sites.windows(2) {
        if w[0].site_id == w[1].site_id {
            return Err(format!("Duplicate site_id \"{}\" on impl", w[0].site_id));
        }
    }

    let abi_id = raw["abi_id"].as_str().unwrap_or("").to_string();
    let contract_id = raw
        .get("contract_id")
        .and_then(Value::as_str)
        .unwrap_or(&abi_id)
        .to_string();
    let spec_id = raw["spec_id"].as_str().unwrap_or("").to_string();
    let artifact_blake3 = raw
        .get("artifact_blake3")
        .and_then(Value::as_str)
        .map(str::to_string);
    let isa_required =
        sorted_unique_strings(raw.get("isa_required").or_else(|| raw.get("isaRequired")))?;
    let checker_id = raw
        .get("checker_id")
        .or_else(|| raw.get("checkerId"))
        .and_then(Value::as_str)
        .unwrap_or("lean4.35+nanoda")
        .to_string();
    let max_stack_bytes = raw
        .get("max_stack_bytes")
        .or_else(|| raw.get("maxStackBytes"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let frame_live_bytes = raw
        .get("frame_live_bytes")
        .or_else(|| raw.get("frameLiveBytes"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let clobbers =
        sorted_unique_strings(raw.get("clobbers").or_else(|| raw.get("allowed_clobbers")))?;
    let step_grade = raw.get("step_grade").and_then(Value::as_u64);
    let caps = sorted_unique_strings(raw.get("caps"))?;
    let oom_success_region = raw
        .get("oom_success_region")
        .map(canon_value)
        .unwrap_or(Value::Null);
    let rx_bytes = raw
        .get("rx_bytes")
        .or_else(|| raw.get("rxBytes"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let rx_page_ids =
        sorted_unique_strings(raw.get("rx_page_ids").or_else(|| raw.get("rxPageIds")))?;
    let arena_bytes = raw
        .get("arena_bytes")
        .or_else(|| raw.get("arenaBytes"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let latency_score = raw
        .get("latency_score")
        .or_else(|| raw.get("latencyScore"))
        .and_then(Value::as_u64)
        .unwrap_or(0);

    let base_val = canon_value(&json!({
        "abi_id": abi_id,
        "contract_id": contract_id,
        "spec_id": spec_id,
        "artifact_blake3": artifact_blake3,
        "target_fabric": target_fabric,
        "tier": tier,
        "isa_required": isa_required,
        "checker_id": checker_id,
        "max_stack_bytes": max_stack_bytes,
        "frame_live_bytes": frame_live_bytes,
        "clobbers": clobbers,
        "step_grade": step_grade,
        "caps": caps,
        "oom_success_region": oom_success_region,
        "repr_id": repr_id,
        "repr_spec": repr_spec,
        "rx_bytes": rx_bytes,
        "rx_page_ids": rx_page_ids,
        "arena_bytes": arena_bytes,
        "latency_score": latency_score,
        "generic_template": raw.get("generic_template").cloned().unwrap_or(Value::Null),
        "generic_depth": raw.get("generic_depth").and_then(Value::as_u64).unwrap_or(0),
        "label": raw.get("label").cloned().unwrap_or(Value::Null),
    }));

    let impl_id = match raw
        .get("impl_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    {
        Some(id) => id.to_string(),
        None => domain_hash_json(DOMAIN_IMPL_CERT, &base_val)?,
    };

    let mut as_value = base_val;
    if let Some(m) = as_value.as_object_mut() {
        m.insert("impl_id".to_string(), json!(impl_id));
    }

    Ok(NormImpl {
        impl_id,
        abi_id,
        contract_id,
        spec_id,
        artifact_blake3,
        target_fabric,
        tier,
        isa_required,
        checker_id,
        max_stack_bytes,
        frame_live_bytes,
        clobbers,
        step_grade,
        caps,
        oom_success_region,
        repr_id,
        repr_spec,
        rx_bytes,
        rx_page_ids,
        arena_bytes,
        latency_score,
        callee_assumptions: sites,
        as_value,
    })
}

pub fn solve_linkset(
    root_abi_id: &str,
    registry_snapshot: &Value,
    target_profile: &Value,
    policy: &Value,
) -> Value {
    match solve_linkset_inner(root_abi_id, registry_snapshot, target_profile, policy) {
        Ok(v) => v,
        Err(e) => json!({
            "ok": false,
            "status": "UNSAT",
            "code": "E_LINKSET_SCHEMA",
            "message": e,
        }),
    }
}

fn solve_linkset_inner(
    root_abi_id: &str,
    registry_snapshot: &Value,
    target_profile: &Value,
    policy: &Value,
) -> Result<Value, String> {
    let pol = parse_policy(policy)?;
    let prof_fabric = normalize_fabric(
        target_profile
            .get("fabric")
            .or_else(|| target_profile.get("target_fabric"))
            .or_else(|| target_profile.get("target"))
            .and_then(Value::as_str)
            .ok_or("targetProfile requires non-empty fabric")?,
    );
    if prof_fabric.is_empty() {
        return Err("targetProfile requires non-empty fabric".to_string());
    }
    let prof_isa: BTreeSet<String> = sorted_unique_strings(
        target_profile
            .get("isaFeatures")
            .or_else(|| target_profile.get("isa_features")),
    )?
    .into_iter()
    .collect();

    // Canonicalize ABIs
    let raw_abis: Vec<Value> = match registry_snapshot
        .get("abis")
        .or_else(|| registry_snapshot.get("contracts"))
    {
        Some(Value::Array(arr)) => arr.clone(),
        Some(Value::Object(map)) => map.values().cloned().collect(),
        _ => Vec::new(),
    };
    let mut abi_map: BTreeMap<String, Value> = BTreeMap::new();
    for raw_abi in &raw_abis {
        let id = raw_abi["abi_id"].as_str().unwrap_or("").to_string();
        let norm = canon_value(&json!({
            "abi_id": id,
            "contract_id": raw_abi.get("contract_id").and_then(Value::as_str).unwrap_or(&id),
            "spec_id": raw_abi["spec_id"].as_str().unwrap_or(""),
            "target_fabric": normalize_fabric(raw_abi.get("target_fabric").or_else(|| raw_abi.get("targetFabric")).or_else(|| raw_abi.get("target")).and_then(Value::as_str).unwrap_or("")),
            "max_stack_bytes": raw_abi.get("max_stack_bytes").or_else(|| raw_abi.get("maxStackBytes")).and_then(Value::as_u64).unwrap_or(0),
            "clobbers": sorted_unique_strings(raw_abi.get("clobbers").or_else(|| raw_abi.get("allowed_clobbers")))?,
            "step_grade": raw_abi.get("step_grade").cloned().unwrap_or(Value::Null),
            "caps": sorted_unique_strings(raw_abi.get("caps"))?,
            "oom_success_region": raw_abi.get("oom_success_region").map(canon_value).unwrap_or(Value::Null),
            "repr_id": raw_abi.get("repr_id").cloned().unwrap_or(Value::Null),
            "generic_template": raw_abi.get("generic_template").cloned().unwrap_or(Value::Null),
            "generic_depth": raw_abi.get("generic_depth").and_then(Value::as_u64).unwrap_or(0),
        }));
        abi_map.insert(id, norm);
    }

    // Canonicalize impls
    let raw_impls: Vec<Value> = match registry_snapshot.get("impls") {
        Some(Value::Array(arr)) => arr.clone(),
        Some(Value::Object(map)) => map.values().cloned().collect(),
        _ => Vec::new(),
    };
    let mut impl_map: BTreeMap<String, NormImpl> = BTreeMap::new();
    for raw in &raw_impls {
        let norm = normalize_impl_entry(raw, &abi_map, pol.call_overhead_bytes)?;
        impl_map.insert(norm.impl_id.clone(), norm);
    }
    let impls_sorted: Vec<NormImpl> = impl_map.values().cloned().collect();

    let mut sub_edge_set: BTreeSet<String> = BTreeSet::new();
    if let Some(arr) = registry_snapshot
        .get("subsumptionEdges")
        .or_else(|| registry_snapshot.get("subsumption_edges"))
        .and_then(Value::as_array)
    {
        for e in arr {
            let from = e
                .get("from_abi_id")
                .or_else(|| e.get("from"))
                .or_else(|| e.get("c_new"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let to = e
                .get("to_abi_id")
                .or_else(|| e.get("to"))
                .or_else(|| e.get("c_old"))
                .and_then(Value::as_str)
                .unwrap_or("");
            sub_edge_set.insert(format!("{from}=>{to}"));
        }
    }

    let mut aliases: Vec<(String, String)> = Vec::new();
    if let Some(arr) = registry_snapshot
        .get("stateTokenAliases")
        .or_else(|| registry_snapshot.get("state_token_aliases"))
        .and_then(Value::as_array)
    {
        let mut seen = BTreeSet::new();
        for pair in arr {
            let (x, y) = if let Some(a) = pair.as_array() {
                if a.len() == 2 {
                    (
                        a[0].as_str()
                            .map(str::to_string)
                            .unwrap_or_else(|| a[0].to_string()),
                        a[1].as_str()
                            .map(str::to_string)
                            .unwrap_or_else(|| a[1].to_string()),
                    )
                } else {
                    continue;
                }
            } else {
                continue;
            };
            let (a, b) = if x <= y { (x, y) } else { (y, x) };
            if a != b && seen.insert((a.clone(), b.clone())) {
                aliases.push((a, b));
            }
        }
        aliases.sort();
    }

    let registry_root = domain_hash_json(
        DOMAIN_REGISTRY_ROOT,
        &json!({
            "abis": abi_map.values().cloned().collect::<Vec<_>>(),
            "impls": impls_sorted.iter().map(|i| i.as_value.clone()).collect::<Vec<_>>(),
            "state_token_aliases": aliases.iter().map(|(a, b)| json!([a, b])).collect::<Vec<_>>(),
        }),
    )?;
    let policy_id = compute_policy_blake3(policy, Some(target_profile))?;

    let Some(root_abi) = abi_map.get(root_abi_id) else {
        return Ok(json!({
            "ok": false,
            "status": "UNSAT",
            "code": "E_LINKSET_SCHEMA_INVALID",
            "message": format!("Root ABI \"{root_abi_id}\" not found in registrySnapshot"),
            "registry_root": registry_root,
            "policy_id": policy_id,
        }));
    };
    let root_fab = root_abi["target_fabric"].as_str().unwrap_or("");
    if !root_fab.is_empty() && root_fab != prof_fabric {
        return Ok(json!({
            "ok": false,
            "status": "UNSAT",
            "code": "E_LINKSET_CROSS_FABRIC_CALL",
            "message": format!("Root ABI \"{root_abi_id}\" fabric \"{root_fab}\" != target profile \"{prof_fabric}\""),
            "registry_root": registry_root,
            "policy_id": policy_id,
        }));
    }

    // Phase 1: C5 admission pre-filter
    let mut admitted_impls: Vec<NormImpl> = Vec::new();
    let mut rejected_c5: BTreeMap<String, (&'static str, String)> = BTreeMap::new();
    for im in &impls_sorted {
        if im.target_fabric != prof_fabric {
            rejected_c5.insert(
                im.impl_id.clone(),
                (
                    "E_LINKSET_CROSS_FABRIC_CALL",
                    format!("fabric {} != {prof_fabric}", im.target_fabric),
                ),
            );
        } else if !pol.allowed_tiers.contains(&im.tier) {
            rejected_c5.insert(
                im.impl_id.clone(),
                (
                    "E_LINKSET_TIER_DISALLOWED",
                    format!("tier {} disallowed", im.tier),
                ),
            );
        } else if pol.banned_checkers.contains(&im.checker_id) {
            rejected_c5.insert(
                im.impl_id.clone(),
                (
                    "E_LINKSET_BANNED_CHECKER",
                    format!("checker {} banned", im.checker_id),
                ),
            );
        } else if pol.revoked_certs.contains(&im.impl_id) {
            rejected_c5.insert(
                im.impl_id.clone(),
                (
                    "E_LINKSET_REVOKED_CERT",
                    format!("impl {} revoked", im.impl_id),
                ),
            );
        } else {
            let missing: Vec<&str> = im
                .isa_required
                .iter()
                .map(String::as_str)
                .filter(|f| !prof_isa.contains(*f))
                .collect();
            if !missing.is_empty() {
                rejected_c5.insert(
                    im.impl_id.clone(),
                    (
                        "E_LINKSET_ISA_UNSUPPORTED",
                        format!("missing ISA: {}", missing.join(", ")),
                    ),
                );
            } else {
                admitted_impls.push(im.clone());
            }
        }
    }

    type CandidateResult = (Vec<(NormImpl, String)>, Vec<(&'static str, String)>);
    type CandidateFn<'a> = dyn Fn(&Value, Option<&NormImpl>, Option<&str>) -> CandidateResult + 'a;

    let get_candidates = |assumed_abi: &Value,
                          caller: Option<&NormImpl>,
                          site_id: Option<&str>|
     -> CandidateResult {
        let pin_id = [
            site_id.and_then(|sid| caller.map(|c| format!("{}::{sid}", c.impl_id))),
            site_id.map(str::to_string),
            assumed_abi
                .get("abi_id")
                .and_then(Value::as_str)
                .map(str::to_string),
            assumed_abi
                .get("contract_id")
                .and_then(Value::as_str)
                .map(str::to_string),
            assumed_abi
                .get("spec_id")
                .and_then(Value::as_str)
                .map(str::to_string),
        ]
        .into_iter()
        .flatten()
        .find_map(|k| pol.pins.get(&k).and_then(Value::as_str).map(str::to_string));

        let mut cands = Vec::new();
        let mut rejects = Vec::new();

        if let Some(c) = caller {
            if let Some(af) = assumed_abi
                .get("target_fabric")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                if af != c.target_fabric {
                    rejects.push((
                        "E_LINKSET_CROSS_FABRIC_CALL",
                        format!(
                            "Call site targets fabric \"{af}\" from caller fabric \"{}\"",
                            c.target_fabric
                        ),
                    ));
                    return (cands, rejects);
                }
            }
        }

        for im in &admitted_impls {
            if let Some(ref pid) = pin_id {
                if &im.impl_id != pid {
                    continue;
                }
            }
            if pol.require_explicit_subsumption {
                if let Some(aid) = assumed_abi.get("abi_id").and_then(Value::as_str) {
                    if im.abi_id != aid && !sub_edge_set.contains(&format!("{}=>{aid}", im.abi_id))
                    {
                        continue;
                    }
                }
            }
            match check_edge_subsumption(&im.as_value, assumed_abi, caller.map(|c| &c.as_value)) {
                Ok(sub_hash) => cands.push((im.clone(), sub_hash)),
                Err(err) => {
                    let same_spec = assumed_abi.get("spec_id").and_then(Value::as_str)
                        == Some(im.spec_id.as_str());
                    let same_abi = assumed_abi.get("abi_id").and_then(Value::as_str)
                        == Some(im.abi_id.as_str());
                    if same_spec || same_abi {
                        rejects.push((err.code, err.reason));
                    }
                }
            }
        }

        if cands.is_empty() {
            for im in &impls_sorted {
                if let Some(rej) = rejected_c5.get(&im.impl_id) {
                    let same_spec = assumed_abi.get("spec_id").and_then(Value::as_str)
                        == Some(im.spec_id.as_str());
                    let same_abi = assumed_abi.get("abi_id").and_then(Value::as_str)
                        == Some(im.abi_id.as_str());
                    if same_spec || same_abi {
                        rejects.push((rej.0, rej.1.clone()));
                    }
                }
            }
        }

        cands.sort_by(|a, b| compare_impls_by_policy(&a.0, &b.0, &pol));
        (cands, rejects)
    };

    // Phase 2: Acyclicity & min-stack DP fixed-point
    let mut has_acyclic: BTreeSet<String> = BTreeSet::new();
    for im in &admitted_impls {
        if im.callee_assumptions.is_empty() {
            has_acyclic.insert(im.impl_id.clone());
        }
    }
    for _ in 0..admitted_impls.len() + 2 {
        let mut changed = false;
        for im in &admitted_impls {
            if has_acyclic.contains(&im.impl_id) {
                continue;
            }
            let all_ok = im.callee_assumptions.iter().all(|s| {
                let (cands, _) = get_candidates(&s.assumed_abi, Some(im), Some(&s.site_id));
                cands
                    .iter()
                    .any(|(c, _)| c.impl_id != im.impl_id && has_acyclic.contains(&c.impl_id))
            });
            if all_ok {
                has_acyclic.insert(im.impl_id.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut min_stack: BTreeMap<String, u64> = BTreeMap::new();
    for im in &admitted_impls {
        if im.callee_assumptions.is_empty() {
            let leaf_peak = im.frame_live_bytes.max(im.max_stack_bytes);
            if leaf_peak <= im.max_stack_bytes {
                min_stack.insert(im.impl_id.clone(), leaf_peak);
            }
        }
    }
    for _ in 0..admitted_impls.len() + 2 {
        let mut changed = false;
        for im in &admitted_impls {
            if im.callee_assumptions.is_empty() {
                continue;
            }
            let mut peak = im.frame_live_bytes;
            let mut all_ok = true;
            for s in &im.callee_assumptions {
                let (cands, _) = get_candidates(&s.assumed_abi, Some(im), Some(&s.site_id));
                let best = cands
                    .iter()
                    .filter(|(c, _)| c.impl_id != im.impl_id)
                    .filter_map(|(c, _)| min_stack.get(&c.impl_id).copied())
                    .min();
                match best {
                    None => {
                        all_ok = false;
                        break;
                    }
                    Some(cs) => {
                        peak = peak.max(im.frame_live_bytes + s.call_overhead_bytes + cs);
                    }
                }
            }
            if all_ok
                && peak <= im.max_stack_bytes
                && min_stack.get(&im.impl_id).is_none_or(|&prev| peak < prev)
            {
                min_stack.insert(im.impl_id.clone(), peak);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Phase 3: Branch-and-Bound AND-OR Search
    let (root_cands, root_rejects) = get_candidates(root_abi, None, None);
    if root_cands.is_empty() {
        let code = root_rejects
            .first()
            .map(|r| r.0)
            .unwrap_or("E_LINKSET_UNSAT");
        return Ok(json!({
            "ok": false,
            "status": "UNSAT",
            "code": code,
            "message": format!("No admissible implementation satisfies root ABI \"{root_abi_id}\""),
            "registry_root": registry_root,
            "policy_id": policy_id,
        }));
    }

    #[derive(Clone)]
    struct BoundEdge {
        caller_id: String,
        site_id: String,
        callee_id: String,
        state_token: Option<String>,
        subsumption_blake3: String,
    }

    #[derive(Clone)]
    struct OpenSite {
        caller_id: String,
        site: NormSite,
    }

    struct SearchCtx<'a> {
        pol: &'a NormPolicy,
        root_abi_max_stack: Option<u64>,
        has_acyclic: &'a BTreeSet<String>,
        min_stack: &'a BTreeMap<String, u64>,
        get_cands: &'a CandidateFn<'a>,
        steps_used: usize,
        budget_exhausted: bool,
        pruned_rx: usize,
        pruned_heap: usize,
        pruned_stack: usize,
        pruned_cycle: usize,
        pruned_coherence: usize,
        pruned_expansion: usize,
        pruned_no_cands: usize,
        last_site_reject: Option<&'static str>,
        selected_nodes: BTreeMap<String, NormImpl>,
        bound_edges: BTreeMap<(String, String), BoundEdge>,
        out_adj: BTreeMap<String, BTreeSet<String>>,
        uf: ReprUnionFind,
        solution: Option<(String, BTreeMap<String, NormImpl>, Vec<BoundEdge>)>,
    }

    impl<'a> SearchCtx<'a> {
        fn is_reachable(&self, start: &str, target: &str) -> bool {
            if start == target {
                return true;
            }
            let mut visited = BTreeSet::new();
            visited.insert(start.to_string());
            let mut stack = vec![start.to_string()];
            while let Some(u) = stack.pop() {
                if let Some(nexts) = self.out_adj.get(&u) {
                    for v in nexts {
                        if v == target {
                            return true;
                        }
                        if visited.insert(v.clone()) {
                            stack.push(v.clone());
                        }
                    }
                }
            }
            false
        }

        fn check_partial_budgets(&self) -> Result<(), &'static str> {
            if self.selected_nodes.len() > self.pol.max_instances {
                return Err("E_LINKSET_EXPANSION_LIMIT");
            }
            let arena_sum: u64 = self.selected_nodes.values().map(|n| n.arena_bytes).sum();
            if arena_sum > self.pol.heap_budget {
                return Err("E_LINKSET_HEAP_BUDGET_EXCEEDED");
            }
            let vals: Vec<Value> = self
                .selected_nodes
                .values()
                .map(|n| n.as_value.clone())
                .collect();
            let (pages, bytes) =
                compute_rx_usage(&vals, self.pol.rx_page_size).map_err(|_| "E_LINKSET_SCHEMA")?;
            if pages > self.pol.rx_page_budget || self.pol.rx_byte_budget.is_some_and(|b| bytes > b)
            {
                return Err("E_LINKSET_RX_BUDGET_EXCEEDED");
            }
            Ok(())
        }

        fn lb_stack(&self, node_id: &str, memo: &mut BTreeMap<String, u64>) -> Option<u64> {
            if let Some(&v) = memo.get(node_id) {
                return Some(v);
            }
            let im = self.selected_nodes.get(node_id)?;
            let peak = if im.callee_assumptions.is_empty() {
                im.frame_live_bytes.max(im.max_stack_bytes)
            } else {
                let mut p = im.frame_live_bytes;
                for site in &im.callee_assumptions {
                    if let Some(edge) = self
                        .bound_edges
                        .get(&(node_id.to_string(), site.site_id.clone()))
                    {
                        let cs = self.lb_stack(&edge.callee_id, memo)?;
                        p = p.max(im.frame_live_bytes + site.call_overhead_bytes + cs);
                    } else {
                        let (cands, _) =
                            (self.get_cands)(&site.assumed_abi, Some(im), Some(&site.site_id));
                        let cs = cands
                            .iter()
                            .filter_map(|(c, _)| self.min_stack.get(&c.impl_id).copied())
                            .min()?;
                        p = p.max(im.frame_live_bytes + site.call_overhead_bytes + cs);
                    }
                }
                p
            };
            memo.insert(node_id.to_string(), peak);
            Some(peak)
        }

        fn check_partial_stack(&self, root_id: &str) -> bool {
            let mut memo = BTreeMap::new();
            for (nid, im) in &self.selected_nodes {
                let Some(lb) = self.lb_stack(nid, &mut memo) else {
                    return false;
                };
                if lb > im.max_stack_bytes {
                    return false;
                }
            }
            if let Some(limit) = self.root_abi_max_stack {
                if self
                    .lb_stack(root_id, &mut memo)
                    .is_none_or(|lb| lb > limit)
                {
                    return false;
                }
            }
            true
        }

        fn search(&mut self, root_id: &str, open_sites: &[OpenSite]) -> bool {
            if self.solution.is_some() {
                return true;
            }
            if open_sites.is_empty() {
                self.solution = Some((
                    root_id.to_string(),
                    self.selected_nodes.clone(),
                    self.bound_edges.values().cloned().collect(),
                ));
                return true;
            }
            if self.steps_used >= self.pol.search_budget_steps {
                self.budget_exhausted = true;
                return false;
            }
            let current = &open_sites[0];
            let remaining = &open_sites[1..];
            let caller = self.selected_nodes[&current.caller_id].clone();
            let site = &current.site;

            if site
                .assumed_abi
                .get("generic_depth")
                .and_then(Value::as_u64)
                .unwrap_or(0)
                >= self.pol.max_generic_depth
            {
                self.pruned_expansion += 1;
                return false;
            }

            let (cands, rejects) =
                (self.get_cands)(&site.assumed_abi, Some(&caller), Some(&site.site_id));
            if cands.is_empty() {
                self.pruned_no_cands += 1;
                if let Some((code, _)) = rejects.first() {
                    self.last_site_reject = Some(code);
                }
                return false;
            }

            for (cand, sub_hash) in cands {
                if self.steps_used >= self.pol.search_budget_steps {
                    self.budget_exhausted = true;
                    return false;
                }
                self.steps_used += 1;

                if !self.min_stack.contains_key(&cand.impl_id) {
                    if !self.has_acyclic.contains(&cand.impl_id)
                        || cand.impl_id == caller.impl_id
                        || self.is_reachable(&cand.impl_id, &caller.impl_id)
                    {
                        self.pruned_cycle += 1;
                    } else {
                        self.pruned_stack += 1;
                    }
                    continue;
                }

                if self.is_reachable(&cand.impl_id, &caller.impl_id) {
                    self.pruned_cycle += 1;
                    continue;
                }

                let uf_mark = self.uf.mark();
                if let Some(ref st) = site.state_token {
                    let chain = json!({
                        "caller_impl_id": caller.impl_id,
                        "site_id": site.site_id,
                        "callee_impl_id": cand.impl_id,
                        "repr_id": cand.repr_id,
                        "repr_spec": cand.repr_spec,
                    });
                    if self
                        .uf
                        .bind_repr(st, cand.repr_id.as_deref(), chain)
                        .is_err()
                    {
                        self.uf.rollback(uf_mark);
                        self.pruned_coherence += 1;
                        continue;
                    }
                }

                let is_new = !self.selected_nodes.contains_key(&cand.impl_id);
                if is_new {
                    if self.selected_nodes.len() + 1 > self.pol.max_instances {
                        self.uf.rollback(uf_mark);
                        self.pruned_expansion += 1;
                        continue;
                    }
                    self.selected_nodes
                        .insert(cand.impl_id.clone(), cand.clone());
                    self.out_adj.insert(cand.impl_id.clone(), BTreeSet::new());
                }

                let edge_key = (caller.impl_id.clone(), site.site_id.clone());
                self.bound_edges.insert(
                    edge_key.clone(),
                    BoundEdge {
                        caller_id: caller.impl_id.clone(),
                        site_id: site.site_id.clone(),
                        callee_id: cand.impl_id.clone(),
                        state_token: site.state_token.clone(),
                        subsumption_blake3: sub_hash,
                    },
                );
                let added_adj = self
                    .out_adj
                    .entry(caller.impl_id.clone())
                    .or_default()
                    .insert(cand.impl_id.clone());

                let mut next_open: Vec<OpenSite> = remaining.to_vec();
                if is_new {
                    for s in &cand.callee_assumptions {
                        next_open.push(OpenSite {
                            caller_id: cand.impl_id.clone(),
                            site: s.clone(),
                        });
                    }
                }

                let ok_budget = match self.check_partial_budgets() {
                    Ok(()) => true,
                    Err(code) => {
                        match code {
                            "E_LINKSET_RX_BUDGET_EXCEEDED" => self.pruned_rx += 1,
                            "E_LINKSET_HEAP_BUDGET_EXCEEDED" => self.pruned_heap += 1,
                            _ => self.pruned_expansion += 1,
                        }
                        false
                    }
                };
                let ok_stack = ok_budget && self.check_partial_stack(root_id);
                if ok_budget && !ok_stack {
                    self.pruned_stack += 1;
                }

                if ok_stack && self.search(root_id, &next_open) {
                    return true;
                }

                self.bound_edges.remove(&edge_key);
                if added_adj {
                    if let Some(adj) = self.out_adj.get_mut(&caller.impl_id) {
                        adj.remove(&cand.impl_id);
                    }
                }
                if is_new {
                    self.selected_nodes.remove(&cand.impl_id);
                    self.out_adj.remove(&cand.impl_id);
                }
                self.uf.rollback(uf_mark);

                if self.budget_exhausted {
                    return false;
                }
            }
            false
        }
    }

    let mut uf_init = ReprUnionFind::default();
    for (ta, tb) in &aliases {
        let _ = uf_init.union(ta, tb);
    }

    let mut ctx = SearchCtx {
        pol: &pol,
        root_abi_max_stack: root_abi.get("max_stack_bytes").and_then(Value::as_u64),
        has_acyclic: &has_acyclic,
        min_stack: &min_stack,
        get_cands: &get_candidates,
        steps_used: 0,
        budget_exhausted: false,
        pruned_rx: 0,
        pruned_heap: 0,
        pruned_stack: 0,
        pruned_cycle: 0,
        pruned_coherence: 0,
        pruned_expansion: 0,
        pruned_no_cands: 0,
        last_site_reject: None,
        selected_nodes: BTreeMap::new(),
        bound_edges: BTreeMap::new(),
        out_adj: BTreeMap::new(),
        uf: uf_init,
        solution: None,
    };

    for (root_cand, _) in root_cands {
        if ctx.steps_used >= pol.search_budget_steps {
            ctx.budget_exhausted = true;
            break;
        }
        ctx.steps_used += 1;
        if !min_stack.contains_key(&root_cand.impl_id) {
            if !has_acyclic.contains(&root_cand.impl_id) {
                ctx.pruned_cycle += 1;
            } else {
                ctx.pruned_stack += 1;
            }
            continue;
        }
        ctx.selected_nodes.clear();
        ctx.bound_edges.clear();
        ctx.out_adj.clear();
        ctx.selected_nodes
            .insert(root_cand.impl_id.clone(), root_cand.clone());
        ctx.out_adj
            .insert(root_cand.impl_id.clone(), BTreeSet::new());
        let init_open: Vec<OpenSite> = root_cand
            .callee_assumptions
            .iter()
            .map(|s| OpenSite {
                caller_id: root_cand.impl_id.clone(),
                site: s.clone(),
            })
            .collect();
        if ctx.check_partial_budgets().is_err() {
            ctx.pruned_rx += 1;
            continue;
        }
        if !ctx.check_partial_stack(&root_cand.impl_id) {
            ctx.pruned_stack += 1;
            continue;
        }
        if ctx.search(&root_cand.impl_id, &init_open) {
            break;
        }
        if ctx.budget_exhausted {
            break;
        }
    }

    let Some((sol_root_id, sol_nodes, sol_edges)) = ctx.solution else {
        if ctx.budget_exhausted {
            return Ok(json!({
                "ok": false,
                "status": "NeedPin",
                "code": "E_LINKSET_SEARCH_BUDGET",
                "message": format!("Search budget ({}) exhausted before proving UNSAT", pol.search_budget_steps),
                "registry_root": registry_root,
                "policy_id": policy_id,
            }));
        }
        let code = if ctx.pruned_expansion > 0 {
            "E_LINKSET_EXPANSION_LIMIT"
        } else if ctx.pruned_coherence > 0 && ctx.pruned_rx == 0 && ctx.pruned_heap == 0 {
            "E_LINKSET_REPR_MISMATCH"
        } else if let Some(sc) = ctx.last_site_reject.filter(|_| {
            ctx.pruned_no_cands > 0
                && ctx.pruned_rx == 0
                && ctx.pruned_stack == 0
                && ctx.pruned_cycle == 0
        }) {
            sc
        } else if ctx.pruned_cycle > 0
            && ctx.pruned_rx == 0
            && ctx.pruned_coherence == 0
            && ctx.pruned_heap == 0
        {
            "E_LINKSET_CYCLE"
        } else if ctx.pruned_rx > 0
            && ctx.pruned_coherence == 0
            && ctx.pruned_heap == 0
            && ctx.pruned_stack == 0
            && ctx.pruned_cycle == 0
        {
            "E_LINKSET_RX_BUDGET_EXCEEDED"
        } else if ctx.pruned_heap > 0
            && ctx.pruned_rx == 0
            && ctx.pruned_coherence == 0
            && ctx.pruned_stack == 0
            && ctx.pruned_cycle == 0
        {
            "E_LINKSET_HEAP_BUDGET_EXCEEDED"
        } else if ctx.pruned_stack > 0
            && ctx.pruned_rx == 0
            && ctx.pruned_coherence == 0
            && ctx.pruned_heap == 0
            && ctx.pruned_cycle == 0
        {
            "E_LINKSET_STACK_EXCEEDED"
        } else {
            "E_LINKSET_UNSAT"
        };
        return Ok(json!({
            "ok": false,
            "status": "UNSAT",
            "code": code,
            "message": format!("Linkset unsatisfiable ({code}) after exhausting {} search steps", ctx.steps_used),
            "registry_root": registry_root,
            "policy_id": policy_id,
        }));
    };

    // Phase 5: Canonical rank assignment & wire manifest emission
    let mut out_map: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for id in sol_nodes.keys() {
        out_map.insert(id.as_str(), Vec::new());
    }
    for e in &sol_edges {
        out_map
            .entry(e.caller_id.as_str())
            .or_default()
            .push(e.callee_id.as_str());
    }
    fn compute_rank<'a>(
        id: &'a str,
        out_map: &BTreeMap<&'a str, Vec<&'a str>>,
        memo: &mut BTreeMap<&'a str, u64>,
    ) -> u64 {
        if let Some(&r) = memo.get(id) {
            return r;
        }
        let mut r = 0u64;
        if let Some(children) = out_map.get(id) {
            for &c in children {
                r = r.max(compute_rank(c, out_map, memo) + 1);
            }
        }
        memo.insert(id, r);
        r
    }
    let mut rank_map = BTreeMap::new();
    for id in sol_nodes.keys() {
        compute_rank(id.as_str(), &out_map, &mut rank_map);
    }

    let sorted_sol_nodes: Vec<&NormImpl> = sol_nodes.values().collect();
    let mut idx_by_impl: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, n) in sorted_sol_nodes.iter().enumerate() {
        idx_by_impl.insert(n.impl_id.as_str(), i);
    }
    let root_idx = idx_by_impl[sol_root_id.as_str()];

    let mut site_id_map: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut manifest_nodes = Vec::with_capacity(sorted_sol_nodes.len());

    for n in &sorted_sol_nodes {
        let is_leaf = n.callee_assumptions.is_empty();
        let live_stack = if is_leaf {
            n.frame_live_bytes.max(n.max_stack_bytes)
        } else {
            n.frame_live_bytes
        };
        let mut rx_pages_set = BTreeSet::new();
        for p in &n.rx_page_ids {
            rx_pages_set.insert(canonical_page_id(&json!(p))?);
        }
        let rx_pages: Vec<u64> = rx_pages_set.into_iter().collect();

        let mut canonical_sites: Vec<Value> = Vec::with_capacity(n.callee_assumptions.len());
        for (s_idx, s) in n.callee_assumptions.iter().enumerate() {
            let num_id = s.site_id.parse::<u64>().unwrap_or(s_idx as u64);
            site_id_map.insert((n.impl_id.clone(), s.site_id.clone()), num_id);
            let a = &s.assumed_abi;
            let mut site_obj = Map::new();
            site_obj.insert("site_id".to_string(), json!(num_id));
            site_obj.insert(
                "expected_contract_id".to_string(),
                json!(a
                    .get("contract_id")
                    .or_else(|| a.get("abi_id"))
                    .or_else(|| a.get("spec_id"))
                    .and_then(Value::as_str)
                    .unwrap_or("")),
            );
            site_obj.insert(
                "target_fabric".to_string(),
                json!(a
                    .get("target_fabric")
                    .and_then(Value::as_str)
                    .filter(|f| !f.is_empty())
                    .unwrap_or(&n.target_fabric)),
            );
            site_obj.insert(
                "max_stack_bytes".to_string(),
                json!(a
                    .get("max_stack_bytes")
                    .and_then(Value::as_u64)
                    .unwrap_or(n.max_stack_bytes)),
            );
            site_obj.insert(
                "allowed_clobbers".to_string(),
                json!(sorted_unique_strings(
                    a.get("clobbers").or_else(|| a.get("allowed_clobbers"))
                )?),
            );
            site_obj.insert(
                "caps".to_string(),
                json!(sorted_unique_strings(a.get("caps"))?),
            );
            site_obj.insert(
                "oom_success_region".to_string(),
                canonicalize_oom_for_wire(a.get("oom_success_region")),
            );
            site_obj.insert("caller_live_stack".to_string(), json!(live_stack));
            site_obj.insert("call_overhead".to_string(), json!(s.call_overhead_bytes));
            if let Some(es) = a
                .get("spec_id")
                .and_then(Value::as_str)
                .filter(|x| !x.is_empty())
            {
                site_obj.insert("expected_spec_id".to_string(), json!(es));
            }
            if let Some(aid) = s
                .assumed_abi_id
                .as_deref()
                .or_else(|| a.get("abi_id").and_then(Value::as_str))
            {
                site_obj.insert("assumed_abi_id".to_string(), json!(aid));
            }
            if let Some(sg) = a.get("step_grade").and_then(Value::as_u64) {
                site_obj.insert("step_grade".to_string(), json!(sg));
            }
            if let Some(er) = a.get("repr_id").and_then(Value::as_str) {
                site_obj.insert("expected_repr_id".to_string(), json!(er));
            }
            canonical_sites.push(Value::Object(site_obj));
        }

        let ordered = canonical_sites
            .windows(2)
            .all(|w| w[0]["site_id"].as_u64().unwrap_or(0) < w[1]["site_id"].as_u64().unwrap_or(0));
        if !ordered {
            for (j, site_obj) in canonical_sites.iter_mut().enumerate() {
                site_obj["site_id"] = json!(j as u64);
                site_id_map.insert(
                    (n.impl_id.clone(), n.callee_assumptions[j].site_id.clone()),
                    j as u64,
                );
            }
        }

        let mut node_obj = Map::new();
        node_obj.insert("impl_id".to_string(), json!(n.impl_id));
        node_obj.insert("spec_id".to_string(), json!(n.spec_id));
        node_obj.insert("contract_id".to_string(), json!(n.contract_id));
        node_obj.insert("abi_id".to_string(), json!(n.abi_id));
        node_obj.insert("target_fabric".to_string(), json!(n.target_fabric));
        node_obj.insert("tier".to_string(), json!(n.tier));
        node_obj.insert("isa_required".to_string(), json!(n.isa_required));
        node_obj.insert("checker_id".to_string(), json!(n.checker_id));
        node_obj.insert("max_stack_bytes".to_string(), json!(n.max_stack_bytes));
        node_obj.insert("live_stack_bytes".to_string(), json!(live_stack));
        node_obj.insert("clobbers".to_string(), json!(n.clobbers));
        node_obj.insert("caps".to_string(), json!(n.caps));
        node_obj.insert(
            "oom_success_region".to_string(),
            canonicalize_oom_for_wire(Some(&n.oom_success_region)),
        );
        node_obj.insert("rx_pages".to_string(), json!(rx_pages));
        node_obj.insert("arena_bytes".to_string(), json!(n.arena_bytes));
        node_obj.insert("rank".to_string(), json!(rank_map[n.impl_id.as_str()]));
        node_obj.insert(
            "callee_assumptions".to_string(),
            Value::Array(canonical_sites),
        );
        if let Some(ref ab) = n.artifact_blake3 {
            node_obj.insert("artifact_blake3".to_string(), json!(ab));
        }
        if let Some(sg) = n.step_grade {
            node_obj.insert("step_grade".to_string(), json!(sg));
        }
        if let Some(ref rid) = n.repr_id {
            node_obj.insert("repr_id".to_string(), json!(rid));
        }
        if let Some(ref rs) = n.repr_spec {
            if rs.get("dict_op_spec_ids").is_some_and(Value::is_object) {
                node_obj.insert("repr_descriptor".to_string(), canon_value(rs));
            }
        }
        if n.rx_bytes > 0 {
            node_obj.insert("rx_bytes".to_string(), json!(n.rx_bytes));
        }
        manifest_nodes.push(canonicalize_node_for_wire(&Value::Object(node_obj)));
    }

    let mut manifest_edges: Vec<Value> = Vec::with_capacity(sol_edges.len());
    for e in &sol_edges {
        let caller_idx = idx_by_impl[e.caller_id.as_str()];
        let callee_idx = idx_by_impl[e.callee_id.as_str()];
        let site_id = site_id_map[&(e.caller_id.clone(), e.site_id.clone())];
        let mut eo = Map::new();
        eo.insert("caller_idx".to_string(), json!(caller_idx));
        eo.insert("site_id".to_string(), json!(site_id));
        eo.insert("callee_idx".to_string(), json!(callee_idx));
        if let Some(ref raw_tok) = e.state_token {
            if let Some(tok) = canonical_state_token(&json!(raw_tok))? {
                eo.insert("state_token".to_string(), json!(tok));
            }
        }
        eo.insert(
            "subsumption_blake3".to_string(),
            json!(e.subsumption_blake3),
        );
        manifest_edges.push(canonicalize_edge_for_wire(&Value::Object(eo)));
    }
    manifest_edges.sort_by_key(|e| {
        (
            e["caller_idx"].as_u64().unwrap_or(0),
            e["site_id"].as_u64().unwrap_or(0),
        )
    });

    let mut draft = Map::new();
    draft.insert("schema".to_string(), json!(DOMAIN_LINKSET));
    draft.insert("root_idx".to_string(), json!(root_idx));
    draft.insert("nodes".to_string(), Value::Array(manifest_nodes));
    draft.insert("edges".to_string(), Value::Array(manifest_edges));
    draft.insert("rx_page_budget".to_string(), json!(pol.rx_page_budget));
    draft.insert("heap_budget".to_string(), json!(pol.heap_budget));
    draft.insert("max_instances".to_string(), json!(pol.max_instances));
    if pol.rx_page_size != DEFAULT_RX_PAGE_SIZE {
        draft.insert("rx_page_size".to_string(), json!(pol.rx_page_size));
    }
    if let Some(rb) = pol.rx_byte_budget {
        draft.insert("rx_byte_budget".to_string(), json!(rb));
    }
    if let Some(rms) = root_abi.get("max_stack_bytes").and_then(Value::as_u64) {
        draft.insert("root_max_stack_bytes".to_string(), json!(rms));
    }

    let core = extract_immutable_manifest_core(&Value::Object(draft))?;
    let (linkset_blake3, canonical_json) = compute_linkset_blake3(&core)?;
    let mut manifest = core;
    if let Some(m) = manifest.as_object_mut() {
        m.insert("linkset_blake3".to_string(), json!(linkset_blake3));
    }

    let locked = check_locked(&manifest);
    if locked["ok"].as_bool() != Some(true) {
        return Err(format!(
            "INTERNAL SOLVER INVARIANT VIOLATION: emitted manifest failed check_locked: {locked}"
        ));
    }
    let auth = authorize_now(&manifest, policy, Some(target_profile));
    if auth["ok"].as_bool() != Some(true) {
        return Err(format!(
            "INTERNAL SOLVER INVARIANT VIOLATION: emitted manifest failed authorize_now: {auth}"
        ));
    }

    let res_core = canon_value(&json!({
        "schema": DOMAIN_RESOLUTION,
        "root": root_abi_id,
        "registry_root": registry_root,
        "policy_id": policy_id,
        "solver_id": SOLVER_ID,
        "linkset_blake3": linkset_blake3,
    }));
    let res_hash = domain_hash_json(DOMAIN_RESOLUTION, &res_core)?;
    let mut resolution_record = res_core;
    if let Some(m) = resolution_record.as_object_mut() {
        m.insert("resolution_blake3".to_string(), json!(res_hash));
    }

    Ok(json!({
        "ok": true,
        "status": "SAT",
        "manifest": manifest,
        "canonical_manifest_json": canonical_json,
        "linkset_blake3": linkset_blake3,
        "resolution_record": resolution_record,
        "check_locked": locked,
        "authorize_now": auth,
    }))
}

/// Offline CI verification suite exercising `noble-tools`'s D2 AND-OR linkset solver,
/// `check_locked`, `authorize_now`, cross-fabric refusal, repr coherence, revoked-cert refusal,
/// and `#![no_std]` `noble-verify-core::linked_admission` leakage & callee admission checks.
pub fn run_verify_suite(_repo_root: &Path) -> Result<Value, String> {
    let make_spec =
        |name: &str| domain_hash_json("noble-spec/v1", &json!({ "name": name })).expect("hash");
    let make_abi =
        |name: &str| domain_hash_json("noble-abi/v1", &json!({ "name": name })).expect("hash");
    let make_art = |name: &str| domain_hash_str("noble-artifact/v1", name).expect("hash");
    let make_impl = |name: &str| domain_hash_str("noble-impl-cert/v1", name).expect("hash");

    // 1. Valid multi-node graph + offline check_locked + authorize_now verification
    let root_spec = make_spec("d2_root");
    let leaf_spec = make_spec("d2_leaf");
    let root_abi = make_abi("d2_root_x86");
    let leaf_abi = make_abi("d2_leaf_x86");
    let (repr_id, repr_spec) = compute_repr_id(&json!({
        "layout": { "kind": "soa_ring", "slots": 64 },
        "abstraction_relation": "ring_equiv_v1",
        "dict_op_spec_ids": { "hash": make_spec("fnv1a") },
    }))?;

    let registry = json!({
        "abis": [
            {
                "abi_id": root_abi,
                "contract_id": root_abi,
                "spec_id": root_spec,
                "target_fabric": "x86_64",
                "max_stack_bytes": 512,
                "clobbers": ["rax", "rcx"],
                "caps": ["net_rx"]
            },
            {
                "abi_id": leaf_abi,
                "contract_id": leaf_abi,
                "spec_id": leaf_spec,
                "target_fabric": "x86_64",
                "max_stack_bytes": 128,
                "clobbers": ["rax"],
                "step_grade": 100,
                "caps": ["net_rx"],
                "oom_success_region": 16
            }
        ],
        "impls": [
            {
                "impl_id": make_impl("root_v1"),
                "abi_id": root_abi,
                "contract_id": root_abi,
                "spec_id": root_spec,
                "artifact_blake3": make_art("root_v1"),
                "target_fabric": "x86_64",
                "tier": "T1_NATIVE_BYTES",
                "isa_required": ["avx2"],
                "checker_id": "lean4.35+nanoda",
                "max_stack_bytes": 512,
                "frame_live_bytes": 64,
                "clobbers": ["rax"],
                "caps": ["net_rx"],
                "rx_bytes": 512,
                "rx_page_ids": ["page_0"],
                "arena_bytes": 1024,
                "callee_assumptions": [{
                    "site_id": "0",
                    "assumed_abi_id": leaf_abi,
                    "state_token": "tok_ring_0",
                    "call_overhead_bytes": 8
                }]
            },
            {
                "impl_id": make_impl("leaf_fast"),
                "abi_id": leaf_abi,
                "contract_id": leaf_abi,
                "spec_id": leaf_spec,
                "artifact_blake3": make_art("leaf_fast"),
                "target_fabric": "x86_64",
                "tier": "T1_NATIVE_BYTES",
                "isa_required": ["avx2"],
                "checker_id": "lean4.35+nanoda",
                "max_stack_bytes": 64,
                "frame_live_bytes": 64,
                "clobbers": ["rax"],
                "step_grade": 40,
                "caps": ["net_rx"],
                "oom_success_region": 32,
                "repr_id": repr_id,
                "repr_spec": repr_spec,
                "rx_bytes": 256,
                "rx_page_ids": ["page_0"],
                "arena_bytes": 512,
                "callee_assumptions": []
            }
        ]
    });

    let target_profile = json!({ "fabric": "x86_64", "isa_features": ["avx2"] });
    let policy = json!({
        "allowed_tiers": ["T1_NATIVE_BYTES"],
        "rx_page_budget": 4,
        "heap_budget": 4096,
        "max_instances": 16
    });

    let solved = solve_linkset(&root_abi, &registry, &target_profile, &policy);
    if solved["ok"].as_bool() != Some(true) {
        return Err(format!("baseline solve_linkset failed: {solved}"));
    }
    if solved["authorize_now"]["structural_policy_ok"].as_bool() != Some(true)
        || solved["authorize_now"]["admitted"].as_bool() != Some(false)
    {
        return Err(format!(
            "authorize_now must preserve structural_policy_ok=true & admitted=false: {}",
            solved["authorize_now"]
        ));
    }

    let chk_ok = check_locked(&solved["manifest"]);
    if chk_ok["ok"].as_bool() != Some(true) || chk_ok["linkset_blake3"] != solved["linkset_blake3"]
    {
        return Err(format!(
            "offline check_locked failed on solved manifest: {chk_ok}"
        ));
    }

    let admit_pol = to_admit_policy_json(&policy, Some(&target_profile))?;
    let adm_ok = authorize_now(&solved["manifest"], &admit_pol, Some(&target_profile));
    if adm_ok["ok"].as_bool() != Some(true)
        || adm_ok["structural_policy_ok"].as_bool() != Some(true)
        || adm_ok["admitted"].as_bool() != Some(false)
        || adm_ok["policy_blake3"] != solved["authorize_now"]["policy_blake3"]
    {
        return Err(format!("offline authorize_now drift: {adm_ok}"));
    }

    // Negative control 1: Cross-fabric raw call rejected fail-closed
    let mut cross_fab_manifest = solved["manifest"].clone();
    cross_fab_manifest["nodes"][0]["target_fabric"] = json!("wasm32");
    let (cf_hash, _) = compute_linkset_blake3(&cross_fab_manifest)?;
    cross_fab_manifest["linkset_blake3"] = json!(cf_hash);
    let cf_local = check_locked(&cross_fab_manifest);
    if cf_local["ok"].as_bool() != Some(false)
        || cf_local["code"].as_str() != Some("E_LINKSET_CROSS_FABRIC_CALL")
    {
        return Err(format!(
            "expected E_LINKSET_CROSS_FABRIC_CALL locally, got {cf_local}"
        ));
    }

    // Negative control 2: Revoked cert refused fail-closed by authorize_now
    let revoked_pol = to_admit_policy_json(
        &json!({
            "allowed_tiers": ["T1_NATIVE_BYTES"],
            "revoked_impls": [make_impl("leaf_fast")],
        }),
        Some(&target_profile),
    )?;
    let rev_local = authorize_now(&solved["manifest"], &revoked_pol, Some(&target_profile));
    if rev_local["ok"].as_bool() != Some(false)
        || rev_local["code"].as_str() != Some("E_LINKSET_REVOKED_CERT")
    {
        return Err(format!(
            "expected E_LINKSET_REVOKED_CERT locally, got {rev_local}"
        ));
    }

    // 2. Live #![no_std] noble-verify-core::linked_admission verification (positive + negative)
    if BuiltinCalleeKind::Fnv1aHashU8.canonical_name() != "fnv1a_hash_u8" {
        return Err(
            "noble-verify-core BuiltinCalleeKind::Fnv1aHashU8 canonical_name mismatch".to_string(),
        );
    }
    let thm_ref = TheoremRef::new(
        "NobleCtComposition",
        "ct_call_return_non_evasion",
        [0x42u8; 32],
    )
    .map_err(|e| format!("TheoremRef::new failed: {e}"))?;
    let caller_ctx = CallerLeakageContext {
        observer_model: ObserverModel::ControlFlowAndAddress,
        required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
        allow_callee_declassification: false,
    };
    let callee_contract = CalleeLeakageContract {
        arg_labels: vec![SecrecyLabel::Secret, SecrecyLabel::Public],
        output_label: SecrecyLabel::Secret,
        permitted_declassification: false,
        observer_model: ObserverModel::ControlFlowAndAddress,
        policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
        non_evasion_theorem: thm_ref.clone(),
    };
    let proven_leakage = LeakagePolicyEvidence {
        policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
        theorem_ref: thm_ref,
    };
    let out_label = check_call_site_leakage_compatibility(
        &caller_ctx,
        &[SecrecyLabel::Secret, SecrecyLabel::Public],
        &callee_contract,
        Some(&proven_leakage),
    )
    .map_err(|e| format!("expected valid CT linked call compatibility, got {e}"))?;
    if out_label != SecrecyLabel::Secret {
        return Err(format!("unexpected output secrecy label: {out_label:?}"));
    }

    // Negative control 3: Secret caller arg into Public callee arg rejected fail-closed
    let public_callee_contract = CalleeLeakageContract {
        arg_labels: vec![SecrecyLabel::Public, SecrecyLabel::Public],
        ..callee_contract.clone()
    };
    let sec_err = check_call_site_leakage_compatibility(
        &caller_ctx,
        &[SecrecyLabel::Secret, SecrecyLabel::Public],
        &public_callee_contract,
        Some(&proven_leakage),
    )
    .expect_err("passing Secret into Public callee arg MUST fail closed");
    if sec_err.code != E_LINKED_LEAKAGE_SECRET_TO_PUBLIC {
        return Err(format!(
            "expected {E_LINKED_LEAKAGE_SECRET_TO_PUBLIC}, got {}",
            sec_err.code
        ));
    }

    // Negative control 4: Observer model mismatch rejected fail-closed
    let mismatched_obs_contract = CalleeLeakageContract {
        observer_model: ObserverModel::PublicOnly,
        ..callee_contract
    };
    let obs_err = check_call_site_leakage_compatibility(
        &caller_ctx,
        &[SecrecyLabel::Secret, SecrecyLabel::Public],
        &mismatched_obs_contract,
        Some(&proven_leakage),
    )
    .expect_err("observer model mismatch MUST fail closed");
    if obs_err.code != E_LINKED_LEAKAGE_OBSERVER_MISMATCH {
        return Err(format!(
            "expected {E_LINKED_LEAKAGE_OBSERVER_MISMATCH}, got {}",
            obs_err.code
        ));
    }

    Ok(json!({
        "schema": "noble-linkset-verify-suite/v1",
        "passed": true,
        "linkset_blake3": solved["linkset_blake3"],
        "policy_blake3": solved["authorize_now"]["policy_blake3"],
        "offline_linkset_verified": true,
        "linked_admission_core_verified": true,
        "cross_fabric_rejected": true,
        "revoked_cert_rejected": true,
        "secret_to_public_rejected": true,
        "observer_mismatch_rejected": true,
    }))
}

pub fn run_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let sub = args.first().map(String::as_str).unwrap_or("verify-suite");
    match sub {
        "verify-suite" | "--verify-suite" => {
            let report = run_verify_suite(repo_root)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
            );
            Ok(())
        }
        "check" => {
            let path = args
                .get(1)
                .ok_or("usage: noble-tools linkset check <MANIFEST.json>")?;
            let val: Value = serde_json::from_str(
                &fs::read_to_string(path).map_err(|e| format!("failed reading {path}: {e}"))?,
            )
            .map_err(|e| format!("invalid JSON: {e}"))?;
            let res = check_locked(&val);
            println!("{}", serde_json::to_string_pretty(&res).unwrap_or_default());
            if res["ok"].as_bool() == Some(true) {
                Ok(())
            } else {
                Err(format!("linkset check failed: {}", res["code"]))
            }
        }
        "authorize" => {
            let m_path = args
                .get(1)
                .ok_or("usage: noble-tools linkset authorize <MANIFEST.json> <POLICY.json>")?;
            let p_path = args
                .get(2)
                .ok_or("usage: noble-tools linkset authorize <MANIFEST.json> <POLICY.json>")?;
            let manifest: Value = serde_json::from_str(
                &fs::read_to_string(m_path).map_err(|e| format!("failed reading {m_path}: {e}"))?,
            )
            .map_err(|e| format!("invalid manifest JSON: {e}"))?;
            let policy: Value = serde_json::from_str(
                &fs::read_to_string(p_path).map_err(|e| format!("failed reading {p_path}: {e}"))?,
            )
            .map_err(|e| format!("invalid policy JSON: {e}"))?;
            let res = authorize_now(&manifest, &policy, None);
            println!("{}", serde_json::to_string_pretty(&res).unwrap_or_default());
            if res["ok"].as_bool() == Some(true) {
                Ok(())
            } else {
                Err(format!("linkset authorize failed: {}", res["code"]))
            }
        }
        "solve" => {
            let input_path = args
                .get(1)
                .ok_or("usage: noble-tools linkset solve <INPUT.json>")?;
            let input: Value = serde_json::from_str(
                &fs::read_to_string(input_path)
                    .map_err(|e| format!("failed reading {input_path}: {e}"))?,
            )
            .map_err(|e| format!("invalid solver input JSON: {e}"))?;
            let root_abi = input["rootAbiId"]
                .as_str()
                .or_else(|| input["root_abi_id"].as_str())
                .ok_or("solve input missing rootAbiId")?;
            let res = solve_linkset(
                root_abi,
                &input["registrySnapshot"],
                &input["targetProfile"],
                &input["policy"],
            );
            println!("{}", serde_json::to_string_pretty(&res).unwrap_or_default());
            if res["ok"].as_bool() == Some(true) {
                Ok(())
            } else {
                Err(format!("linkset solve failed: {}", res["code"]))
            }
        }
        other => Err(format!(
            "unknown linkset subcommand '{other}' (expected: verify-suite, check, authorize, solve)"
        )),
    }
}
