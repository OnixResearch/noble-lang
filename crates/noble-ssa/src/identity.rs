#![forbid(unsafe_code)]
//! Canonical 4-Layer Content-Addressed Identity & Representation Hashing
//! (`noble-spec/v1`, `noble-contract/v1`, `noble-abi/v1`, `noble-repr/v1`, `noble-impl-cert/v1`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), zero external dependencies beyond workspace
//! `blake3`, `serde`, and `serde_json`.
//!
//! Produces bit-for-bit identical canonical JSON and BLAKE3 digests as
//! `tools/noble-spec-dossier/dossier.mjs` and `tools/noble-linkset/solve.mjs`.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::ir::blake3_domain;

pub const DOMAIN_SPEC: &str = "noble-spec/v1";
pub const DOMAIN_CONTRACT: &str = "noble-contract/v1";
pub const DOMAIN_ABI: &str = "noble-abi/v1";
pub const DOMAIN_REPR: &str = "noble-repr/v1";
pub const DOMAIN_IMPL_CERT: &str = "noble-impl-cert/v1";

pub const E_IDENTITY_INVALID: &str = "E_IDENTITY_INVALID";
pub const E_CERT_RESIDUAL_REQUIRED: &str = "E_CERT_INVALID_STEP";
pub const E_TIMING_GRADE_FORBIDDEN: &str = "E_SUBSUMPTION_VIOLATED";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IdentityError {
    pub code: String,
    pub message: String,
}

impl IdentityError {
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

impl std::fmt::Display for IdentityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for IdentityError {}

// ---------------------------------------------------------------------------
// Deterministic Sorted-Key Canonical JSON (Bit-for-Bit Identical to JS!)
// ---------------------------------------------------------------------------

/// Recursively canonicalizes a `serde_json::Value` by sorting all object keys
/// lexicographically and normalizing integral floats (`-0.0`, `0.0`, `1.0`, ...) to exact integers
/// matching JS `JSON.stringify` within IEEE-754 safe integer range (`|f| <= 2^53 - 1`).
pub fn canonicalize_json_value(value: &Value) -> Value {
    const MAX_SAFE_INT_F64: f64 = 9_007_199_254_740_991.0; // 2^53 - 1
    match value {
        Value::Null => Value::Null,
        Value::Bool(b) => Value::Bool(*b),
        Value::Number(n) => {
            if n.is_u64() || n.is_i64() {
                return Value::Number(n.clone());
            }
            if let Some(f) = n.as_f64() {
                if f == 0.0 {
                    return Value::from(0u64);
                }
                if f.is_finite() && f.fract() == 0.0 && f.abs() <= MAX_SAFE_INT_F64 {
                    if f >= 0.0 {
                        return Value::from(f as u64);
                    }
                    return Value::from(f as i64);
                }
            }
            Value::Number(n.clone())
        }
        Value::String(s) => Value::String(s.clone()),
        Value::Array(arr) => Value::Array(arr.iter().map(canonicalize_json_value).collect()),
        Value::Object(obj) => {
            let sorted: BTreeMap<String, Value> = obj
                .iter()
                .map(|(k, v)| (k.clone(), canonicalize_json_value(v)))
                .collect();
            let mut out = Map::with_capacity(sorted.len());
            for (k, v) in sorted {
                out.insert(k, v);
            }
            Value::Object(out)
        }
    }
}

/// Serializes any `Serialize` value into compact sorted-key canonical JSON string.
pub fn canonical_json_string<T: Serialize>(value: &T) -> Result<String, IdentityError> {
    let raw = serde_json::to_value(value).map_err(|e| {
        IdentityError::new(
            E_IDENTITY_INVALID,
            format!("failed to convert value to JSON: {e}"),
        )
    })?;
    let canon = canonicalize_json_value(&raw);
    serde_json::to_string(&canon).map_err(|e| {
        IdentityError::new(
            E_IDENTITY_INVALID,
            format!("failed to serialize canonical JSON: {e}"),
        )
    })
}

/// Serializes any `Serialize` value into compact sorted-key canonical JSON bytes.
pub fn canonical_json_bytes<T: Serialize>(value: &T) -> Result<Vec<u8>, IdentityError> {
    Ok(canonical_json_string(value)?.into_bytes())
}

/// Computes `BLAKE3(domain || 0x00 || canonical_json_bytes(value))`.
pub fn canonical_blake3_domain<T: Serialize>(
    domain: &str,
    value: &T,
) -> Result<String, IdentityError> {
    if domain.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "domain must be non-empty",
        ));
    }
    let bytes = canonical_json_bytes(value)?;
    Ok(blake3_domain(domain, &bytes))
}

fn is_hex_64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn sorted_unique_strings(items: &[String]) -> Result<Vec<String>, IdentityError> {
    let mut set = BTreeSet::new();
    for item in items {
        if item.is_empty() {
            return Err(IdentityError::new(
                E_IDENTITY_INVALID,
                "expected non-empty string element",
            ));
        }
        set.insert(item.clone());
    }
    Ok(set.into_iter().collect())
}

// ---------------------------------------------------------------------------
// Pluggable Verification Tiers & Target Timing-Grade Honesty
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VerificationTier {
    #[serde(rename = "T1_NATIVE_BYTES")]
    T1NativeBytes,
    #[serde(rename = "T1_RTL_HARDWARE")]
    T1RtlHardware,
    #[serde(rename = "T2_PORTABLE_BYTECODE", alias = "T2_WASM_BYTECODE")]
    T2PortableBytecode,
    #[serde(rename = "T3_ACCEL_IR", alias = "T3_GPU_IR")]
    T3AccelIr,
}

impl VerificationTier {
    pub fn canonical_name(self) -> &'static str {
        match self {
            Self::T1NativeBytes => "T1_NATIVE_BYTES",
            Self::T1RtlHardware => "T1_RTL_HARDWARE",
            Self::T2PortableBytecode => "T2_PORTABLE_BYTECODE",
            Self::T3AccelIr => "T3_ACCEL_IR",
        }
    }

    pub fn requires_residual_assumptions(self) -> bool {
        matches!(self, Self::T2PortableBytecode | Self::T3AccelIr)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FabricTimingPolicy {
    pub fabric: &'static str,
    pub deterministic_cycles: bool,
    pub allows_hw_resources: bool,
}

/// Classifies execution fabric timing honesty matching `dossier.mjs:classifyTargetFabric`.
pub fn classify_target_fabric(target: &str) -> FabricTimingPolicy {
    let t = target.to_ascii_lowercase();
    if t.contains("fpga") || t.contains("rtl") || t.contains("asic") {
        return FabricTimingPolicy {
            fabric: "fpga_rtl",
            deterministic_cycles: true,
            allows_hw_resources: true,
        };
    }
    if t.contains("riscv")
        || t.contains("rv32")
        || t.contains("rv64")
        || t.contains("vliw")
        || t.contains("dsp")
        || t.contains("inorder")
    {
        return FabricTimingPolicy {
            fabric: "inorder_cpu_dsp",
            deterministic_cycles: true,
            allows_hw_resources: false,
        };
    }
    if t.contains("x86_64")
        || t.contains("x86-64")
        || t.contains("amd64")
        || t.contains("aarch64")
        || t.contains("arm64")
    {
        return FabricTimingPolicy {
            fabric: "ooo_cpu",
            deterministic_cycles: false,
            allows_hw_resources: false,
        };
    }
    if t.contains("wasm") {
        return FabricTimingPolicy {
            fabric: "portable_bytecode",
            deterministic_cycles: false,
            allows_hw_resources: false,
        };
    }
    if t.contains("ptx")
        || t.contains("spirv")
        || t.contains("gpu")
        || t.contains("tpu")
        || t.contains("systolic")
    {
        return FabricTimingPolicy {
            fabric: "accelerator_ir",
            deterministic_cycles: false,
            allows_hw_resources: false,
        };
    }
    if t.contains("inet") || t.contains("dataflow") {
        return FabricTimingPolicy {
            fabric: "dataflow_inet",
            deterministic_cycles: false,
            allows_hw_resources: false,
        };
    }
    FabricTimingPolicy {
        fabric: "generic_target",
        deterministic_cycles: false,
        allows_hw_resources: false,
    }
}

// ---------------------------------------------------------------------------
// Layer 1: `spec_id` (`noble-spec/v1`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecIdentity {
    pub spec_id: String,
    pub spec_sem_id: String,
    pub canonical_json: String,
}

/// Layer 1: `spec_id = BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})`.
pub fn compute_spec_id(
    pure_spec_ast: &Value,
    spec_sem_id: &str,
) -> Result<SpecIdentity, IdentityError> {
    if !pure_spec_ast.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id requires pure_spec_ast JSON object",
        ));
    }
    if spec_sem_id.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id requires non-empty spec_sem_id",
        ));
    }
    let mut payload = Map::new();
    payload.insert("pure_spec_ast".to_string(), canonicalize_json_value(pure_spec_ast));
    payload.insert("spec_sem_id".to_string(), Value::String(spec_sem_id.to_string()));
    let canonical_json = serde_json::to_string(&Value::Object(payload)).map_err(|e| {
        IdentityError::new(E_IDENTITY_INVALID, format!("spec JSON error: {e}"))
    })?;
    let spec_id = blake3_domain(DOMAIN_SPEC, canonical_json.as_bytes());
    Ok(SpecIdentity {
        spec_id,
        spec_sem_id: spec_sem_id.to_string(),
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Layer 2: `contract_id` (`noble-contract/v1`) with Sparse-Grade Invariance
// ---------------------------------------------------------------------------

fn prune_sparse_grade_value(v: &Value) -> Option<Value> {
    match v {
        Value::Null => None,
        Value::Object(obj) => {
            let sorted: BTreeMap<String, Value> = obj
                .iter()
                .filter_map(|(k, child)| {
                    prune_sparse_grade_value(child).map(|pruned| (k.clone(), pruned))
                })
                .collect();
            if sorted.is_empty() {
                None
            } else {
                let mut out = Map::with_capacity(sorted.len());
                for (k, val) in sorted {
                    out.insert(k, val);
                }
                Some(Value::Object(out))
            }
        }
        Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => {
            Some(canonicalize_json_value(v))
        }
    }
}

/// Recursively strips `null` values and empty `{}` objects from `sparse_grades` so omitting a
/// grade dimension (at any nesting depth) yields the EXACT same canonical bytes and `contract_id`.
pub fn normalize_sparse_grades(grades: &Value) -> Result<Value, IdentityError> {
    match grades {
        Value::Null => Ok(Value::Object(Map::new())),
        Value::Object(_) => Ok(
            prune_sparse_grade_value(grades).unwrap_or_else(|| Value::Object(Map::new())),
        ),
        Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "sparse_grades must be a JSON object or null",
        )),
    }
}

fn default_json_null() -> Value {
    Value::Null
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractInput {
    pub spec_id: String,
    pub types: Value,
    pub ownership: Value,
    #[serde(default = "crate::serde_default_vec")]
    pub capabilities: Vec<String>,
    #[serde(default = "default_empty_object")]
    pub sparse_grades: Value,
    #[serde(default = "default_json_null")]
    pub oom_success_region: Value,
}

fn default_empty_object() -> Value {
    Value::Object(Map::new())
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractIdentity {
    pub contract_id: String,
    pub spec_id: String,
    pub capabilities: Vec<String>,
    pub sparse_grades: Value,
    pub oom_success_region: Value,
    pub canonical_json: String,
}

/// Layer 2: `contract_id = BLAKE3("noble-contract/v1", canon{capabilities, oom_success_region, ownership, sparse_grades, spec_id, types})`.
pub fn compute_contract_id(input: &ContractInput) -> Result<ContractIdentity, IdentityError> {
    if !is_hex_64(&input.spec_id) {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_contract_id requires a 64-hex-char spec_id",
        ));
    }
    if !input.types.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_contract_id requires types JSON object",
        ));
    }
    if !input.ownership.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_contract_id requires ownership JSON object",
        ));
    }
    let norm_caps = sorted_unique_strings(&input.capabilities)?;
    let norm_grades = normalize_sparse_grades(&input.sparse_grades)?;
    let norm_oom = canonicalize_json_value(&input.oom_success_region);

    let mut payload = Map::new();
    payload.insert(
        "capabilities".to_string(),
        Value::Array(norm_caps.iter().cloned().map(Value::String).collect()),
    );
    payload.insert("oom_success_region".to_string(), norm_oom.clone());
    payload.insert("ownership".to_string(), canonicalize_json_value(&input.ownership));
    payload.insert("sparse_grades".to_string(), norm_grades.clone());
    payload.insert("spec_id".to_string(), Value::String(input.spec_id.clone()));
    payload.insert("types".to_string(), canonicalize_json_value(&input.types));

    let canonical_json = serde_json::to_string(&Value::Object(payload)).map_err(|e| {
        IdentityError::new(E_IDENTITY_INVALID, format!("contract JSON error: {e}"))
    })?;
    let contract_id = blake3_domain(DOMAIN_CONTRACT, canonical_json.as_bytes());
    Ok(ContractIdentity {
        contract_id,
        spec_id: input.spec_id.clone(),
        capabilities: norm_caps,
        sparse_grades: norm_grades,
        oom_success_region: norm_oom,
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Layer 3: `abi_id` (`noble-abi/v1`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbiInput {
    pub contract_id: String,
    pub target: String,
    pub calling_conv: String,
    pub max_stack_bytes: u64,
    #[serde(default = "crate::serde_default_vec")]
    pub allowed_clobbers: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbiIdentity {
    pub abi_id: String,
    pub contract_id: String,
    pub target: String,
    pub calling_conv: String,
    pub max_stack_bytes: u64,
    pub allowed_clobbers: Vec<String>,
    pub canonical_json: String,
}

/// Layer 3: `abi_id = BLAKE3("noble-abi/v1", canon{allowed_clobbers, calling_conv, contract_id, max_stack_bytes, target})`.
pub fn compute_abi_id(input: &AbiInput) -> Result<AbiIdentity, IdentityError> {
    if !is_hex_64(&input.contract_id) {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_abi_id requires a 64-hex-char contract_id",
        ));
    }
    if input.target.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_abi_id requires non-empty target",
        ));
    }
    if input.calling_conv.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_abi_id requires non-empty calling_conv",
        ));
    }
    let norm_clobbers = sorted_unique_strings(&input.allowed_clobbers)?;

    let mut payload = Map::new();
    payload.insert(
        "allowed_clobbers".to_string(),
        Value::Array(norm_clobbers.iter().cloned().map(Value::String).collect()),
    );
    payload.insert(
        "calling_conv".to_string(),
        Value::String(input.calling_conv.clone()),
    );
    payload.insert(
        "contract_id".to_string(),
        Value::String(input.contract_id.clone()),
    );
    payload.insert(
        "max_stack_bytes".to_string(),
        Value::from(input.max_stack_bytes),
    );
    payload.insert("target".to_string(), Value::String(input.target.clone()));

    let canonical_json = serde_json::to_string(&Value::Object(payload)).map_err(|e| {
        IdentityError::new(E_IDENTITY_INVALID, format!("abi JSON error: {e}"))
    })?;
    let abi_id = blake3_domain(DOMAIN_ABI, canonical_json.as_bytes());
    Ok(AbiIdentity {
        abi_id,
        contract_id: input.contract_id.clone(),
        target: input.target.clone(),
        calling_conv: input.calling_conv.clone(),
        max_stack_bytes: input.max_stack_bytes,
        allowed_clobbers: norm_clobbers,
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Representation & Dictionary Coherence Identity (`noble-repr/v1`)
// ---------------------------------------------------------------------------

/// Canonical representation descriptor hashed into `repr_id` (`noble-repr/v1`).
///
/// Matches `tools/noble-spec-dossier/dossier.mjs:computeReprId` AND
/// `tools/noble-linkset/solve.mjs:computeReprId` bit-for-bit:
///   `repr_id = BLAKE3("noble-repr/v1", canon{abstraction_relation, dict_op_spec_ids, layout})`
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReprDescriptor {
    pub layout: Value,
    pub abstraction_relation: String,
    #[serde(default = "crate::serde_default_btreemap")]
    pub dict_op_spec_ids: BTreeMap<String, String>,
}

/// Computes canonical domain-separated BLAKE3 `noble-repr/v1` identity.
pub fn compute_repr_id(desc: &ReprDescriptor) -> Result<String, IdentityError> {
    if !(desc.layout.is_object() || desc.layout.is_string()) {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_repr_id requires layout to be a JSON object or string",
        ));
    }
    if desc.abstraction_relation.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_repr_id requires non-empty abstraction_relation",
        ));
    }
    let mut dict_obj = Map::with_capacity(desc.dict_op_spec_ids.len());
    for (k, v) in &desc.dict_op_spec_ids {
        dict_obj.insert(k.clone(), Value::String(v.clone()));
    }
    let mut payload = Map::new();
    payload.insert(
        "abstraction_relation".to_string(),
        Value::String(desc.abstraction_relation.clone()),
    );
    payload.insert("dict_op_spec_ids".to_string(), Value::Object(dict_obj));
    payload.insert("layout".to_string(), canonicalize_json_value(&desc.layout));
    let canonical_json = serde_json::to_string(&Value::Object(payload)).map_err(|e| {
        IdentityError::new(E_IDENTITY_INVALID, format!("repr JSON error: {e}"))
    })?;
    Ok(blake3_domain(DOMAIN_REPR, canonical_json.as_bytes()))
}

// ---------------------------------------------------------------------------
// Layer 4: `impl_cert` (`noble-impl-cert/v1`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImplCertInput {
    pub abi_id: String,
    pub artifact_blake3: String,
    pub core_sem_id: String,
    pub target_sem_id: String,
    pub checker_id: String,
    pub verification_tier: VerificationTier,
    #[serde(default = "crate::serde_default_vec")]
    pub residual_assumptions: Vec<String>,
    #[serde(default = "crate::serde_default_vec")]
    pub isa_required: Vec<String>,
    #[serde(default = "crate::serde_default_none")]
    pub target: Option<String>,
    #[serde(default = "crate::serde_default_none")]
    pub sparse_grades: Option<Value>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImplCert {
    pub abi_id: String,
    pub artifact_blake3: String,
    pub canonical_tier: String,
    pub checker_id: String,
    pub core_sem_id: String,
    pub isa_required: Vec<String>,
    pub residual_assumptions: Vec<String>,
    pub target_sem_id: String,
    pub verification_tier: VerificationTier,
    pub impl_cert_blake3: String,
    pub canonical_json: String,
}

/// Layer 4: Builds and validates a canonical `impl_cert` with honest T1/T2/T3 disclosures.
pub fn build_impl_cert(input: &ImplCertInput) -> Result<ImplCert, IdentityError> {
    if !is_hex_64(&input.abi_id) {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "build_impl_cert requires a 64-hex-char abi_id",
        ));
    }
    if !is_hex_64(&input.artifact_blake3) {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "build_impl_cert requires a 64-hex-char artifact_blake3",
        ));
    }
    if input.core_sem_id.is_empty()
        || input.target_sem_id.is_empty()
        || input.checker_id.is_empty()
    {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "build_impl_cert requires non-empty core_sem_id, target_sem_id, and checker_id",
        ));
    }

    let norm_assumptions = sorted_unique_strings(&input.residual_assumptions)?;
    if input.verification_tier.requires_residual_assumptions() && norm_assumptions.is_empty() {
        return Err(IdentityError::new(
            E_CERT_RESIDUAL_REQUIRED,
            format!(
                "verification tier {:?} MUST disclose non-empty residual_assumptions",
                input.verification_tier
            ),
        ));
    }

    if let (Some(target), Some(grades)) = (&input.target, &input.sparse_grades) {
        let policy = classify_target_fabric(target);
        let norm_grades = normalize_sparse_grades(grades)?;
        if let Some(obj) = norm_grades.as_object() {
            if !policy.deterministic_cycles && obj.contains_key("exact_cycles_wcet") {
                return Err(IdentityError::new(
                    E_TIMING_GRADE_FORBIDDEN,
                    format!(
                        "target `{target}` ({}) is not cycle-deterministic; exact_cycles_wcet is forbidden",
                        policy.fabric
                    ),
                ));
            }
            if !policy.allows_hw_resources
                && (obj.contains_key("lut_budget") || obj.contains_key("bram_bytes"))
            {
                return Err(IdentityError::new(
                    E_TIMING_GRADE_FORBIDDEN,
                    format!(
                        "target `{target}` ({}) cannot attach FPGA LUT/BRAM grades",
                        policy.fabric
                    ),
                ));
            }
        }
    }

    let norm_isa = sorted_unique_strings(&input.isa_required)?;
    let canonical_tier = input.verification_tier.canonical_name().to_string();

    let mut cert_core = Map::new();
    cert_core.insert("abi_id".to_string(), Value::String(input.abi_id.clone()));
    cert_core.insert(
        "artifact_blake3".to_string(),
        Value::String(input.artifact_blake3.clone()),
    );
    cert_core.insert(
        "canonical_tier".to_string(),
        Value::String(canonical_tier.clone()),
    );
    cert_core.insert(
        "checker_id".to_string(),
        Value::String(input.checker_id.clone()),
    );
    cert_core.insert(
        "core_sem_id".to_string(),
        Value::String(input.core_sem_id.clone()),
    );
    cert_core.insert(
        "isa_required".to_string(),
        Value::Array(norm_isa.iter().cloned().map(Value::String).collect()),
    );
    cert_core.insert(
        "residual_assumptions".to_string(),
        Value::Array(
            norm_assumptions
                .iter()
                .cloned()
                .map(Value::String)
                .collect(),
        ),
    );
    cert_core.insert(
        "target_sem_id".to_string(),
        Value::String(input.target_sem_id.clone()),
    );
    cert_core.insert(
        "verification_tier".to_string(),
        Value::String(canonical_tier.clone()),
    );

    let canonical_json = serde_json::to_string(&Value::Object(cert_core)).map_err(|e| {
        IdentityError::new(E_IDENTITY_INVALID, format!("impl_cert JSON error: {e}"))
    })?;
    let impl_cert_blake3 = blake3_domain(DOMAIN_IMPL_CERT, canonical_json.as_bytes());

    Ok(ImplCert {
        abi_id: input.abi_id.clone(),
        artifact_blake3: input.artifact_blake3.clone(),
        canonical_tier,
        checker_id: input.checker_id.clone(),
        core_sem_id: input.core_sem_id.clone(),
        isa_required: norm_isa,
        residual_assumptions: norm_assumptions,
        target_sem_id: input.target_sem_id.clone(),
        verification_tier: input.verification_tier,
        impl_cert_blake3,
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Cross-Language Golden Vector Unit Tests (Bit-for-Bit Parity with JS!)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn cross_language_golden_4layer_and_repr_vectors() {
        // Exact golden inputs mirrored in `tools/noble-spec-dossier/verify-spec-dossier.mjs`!
        let pure_spec_ast = json!({
            "name": "golden_fnv1a_u8",
            "params": [{"name": "buf", "type": "Slice<u8, ro>"}],
            "returns": "u64"
        });
        let spec = compute_spec_id(&pure_spec_ast, "noble-spec-sem/v1:total-step-transition")
            .expect("spec_id");
        assert_eq!(
            spec.canonical_json,
            r#"{"pure_spec_ast":{"name":"golden_fnv1a_u8","params":[{"name":"buf","type":"Slice<u8, ro>"}],"returns":"u64"},"spec_sem_id":"noble-spec-sem/v1:total-step-transition"}"#
        );

        let contract = compute_contract_id(&ContractInput {
            spec_id: spec.spec_id.clone(),
            types: json!({"buf": "Slice<u8>", "ret": "u64"}),
            ownership: json!({"buf": "ro"}),
            capabilities: vec!["mem.region.ro".to_string()],
            sparse_grades: json!({"max_steps": 512}),
            oom_success_region: json!({"min_guaranteed_capacity": 8, "max_entry_bytes": 32, "min_free_arena_bytes": 256}),
        })
        .expect("contract_id");

        // Sparse-grade invariance: null/empty absent grade keys MUST produce identical contract_id
        let contract_sparse = compute_contract_id(&ContractInput {
            spec_id: spec.spec_id.clone(),
            types: json!({"ret": "u64", "buf": "Slice<u8>"}),
            ownership: json!({"buf": "ro"}),
            capabilities: vec!["mem.region.ro".to_string(), "mem.region.ro".to_string()],
            sparse_grades: json!({
                "max_steps": 512,
                "exact_cycles_wcet": null,
                "lut_budget": null,
                "unused_nested": {}
            }),
            oom_success_region: json!({"min_free_arena_bytes": 256, "max_entry_bytes": 32, "min_guaranteed_capacity": 8}),
        })
        .expect("contract_sparse");
        assert_eq!(contract.contract_id, contract_sparse.contract_id);

        let abi = compute_abi_id(&AbiInput {
            contract_id: contract.contract_id.clone(),
            target: "x86_64-linux-sysv".to_string(),
            calling_conv: "sysv64".to_string(),
            max_stack_bytes: 64,
            allowed_clobbers: vec!["rcx".to_string(), "rax".to_string(), "rax".to_string()],
        })
        .expect("abi_id");

        let mut dict_ops = BTreeMap::new();
        dict_ops.insert("hash".to_string(), spec.spec_id.clone());
        dict_ops.insert("eq".to_string(), "e".repeat(64));
        let repr_desc = ReprDescriptor {
            layout: json!({"kind": "open_addr_pod_v1", "cap": 1024, "slot_bytes": 32}),
            abstraction_relation: "OpenAddrMapRel_v1".to_string(),
            dict_op_spec_ids: dict_ops,
        };
        let repr_id = compute_repr_id(&repr_desc).expect("repr_id");

        let cert = build_impl_cert(&ImplCertInput {
            abi_id: abi.abi_id.clone(),
            artifact_blake3: blake3_domain("noble-artifact-x86/v1", b"golden-bytes"),
            core_sem_id: "noble-core-sem/v1".to_string(),
            target_sem_id: "noble-x86_64-sem/v1".to_string(),
            checker_id: "lean-4.35.0+nanoda_bin+leanchecker-paranoid".to_string(),
            verification_tier: VerificationTier::T1NativeBytes,
            residual_assumptions: vec!["x86_64 silicon matches Lean model".to_string()],
            isa_required: vec!["avx2".to_string(), "x86_64".to_string()],
            target: Some("x86_64-linux-sysv".to_string()),
            sparse_grades: Some(json!({"max_steps": 400})),
        })
        .expect("impl_cert");

        // Exact pinned golden digests (cross-checked identically in `verify-spec-dossier.mjs`!)
        assert_eq!(
            spec.spec_id,
            "b716363e9339858eb457f5079692d627e05c05e448bb36ccf25534421a31e0e6"
        );
        assert_eq!(
            contract.contract_id,
            "875b3acad666098577d788621ac099cdc5ea8a5f6cbccf43eac0aa9725978292"
        );
        assert_eq!(
            abi.abi_id,
            "530f3595dbdc5ab5de4a7bf0f35878537a1f6b0e9a309a7d581e50c40ca5a558"
        );
        assert_eq!(
            repr_id,
            "cdd88331e4f809e08325234487769a7355069cc8d2fcc15b98eb33e76c795a5d"
        );
        assert_eq!(
            cert.impl_cert_blake3,
            "e8a2101bd8c195a93c070b3605220e40abe6b30482ac5c361c6bc123718360a0"
        );
    }

    #[test]
    fn impl_cert_enforces_t2_assumptions_and_ooo_cycle_honesty() {
        let abi_id = "a".repeat(64);
        let art = "b".repeat(64);

        let err_t2 = build_impl_cert(&ImplCertInput {
            abi_id: abi_id.clone(),
            artifact_blake3: art.clone(),
            core_sem_id: "noble-core-sem/v1".to_string(),
            target_sem_id: "noble-wasm32-t2-sem/v1".to_string(),
            checker_id: "lean4.35+nanoda".to_string(),
            verification_tier: VerificationTier::T2PortableBytecode,
            residual_assumptions: vec![],
            isa_required: vec!["wasm32-1.0".to_string()],
            target: Some("wasm32-unknown".to_string()),
            sparse_grades: None,
        })
        .unwrap_err();
        assert_eq!(err_t2.code, E_CERT_RESIDUAL_REQUIRED);

        let err_ooo = build_impl_cert(&ImplCertInput {
            abi_id,
            artifact_blake3: art,
            core_sem_id: "noble-core-sem/v1".to_string(),
            target_sem_id: "noble-x86_64-sem/v1".to_string(),
            checker_id: "lean4.35+nanoda".to_string(),
            verification_tier: VerificationTier::T1NativeBytes,
            residual_assumptions: vec!["x86 silicon".to_string()],
            isa_required: vec!["avx2".to_string()],
            target: Some("x86_64-linux-sysv".to_string()),
            sparse_grades: Some(json!({"exact_cycles_wcet": 42})),
        })
        .unwrap_err();
        assert_eq!(err_ooo.code, E_TIMING_GRADE_FORBIDDEN);
    }

    #[test]
    fn p3_16_integral_f64_and_recursive_sparse_grades_canonicalization() {
        // Integral f64 values canonicalize identically to integers (JS JSON.stringify parity).
        let v_float = canonicalize_json_value(&json!({"a": 0.0, "b": -0.0, "c": 1.0, "d": -42.0, "e": 1.5}));
        let v_int = canonicalize_json_value(&json!({"a": 0, "b": 0, "c": 1, "d": -42, "e": 1.5}));
        assert_eq!(
            serde_json::to_string(&v_float).unwrap(),
            serde_json::to_string(&v_int).unwrap()
        );

        // Nested empty/null sparse_grades prune recursively.
        let nested = normalize_sparse_grades(&json!({
            "max_steps": 512,
            "deep": { "a": null, "b": { "c": null, "d": {} } },
            "keep": { "x": 1, "drop_me": null, "empty_sub": {} }
        }))
        .expect("normalize");
        assert_eq!(nested, json!({"keep": {"x": 1}, "max_steps": 512}));
    }
}
