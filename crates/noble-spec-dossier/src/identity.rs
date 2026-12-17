//! Canonical 4-Layer Content-Addressed Identity (`noble-spec/v1`, `noble-spec/v2`,
//! `noble-contract/v1`, `noble-abi/v1`, `noble-repr/v1`, `noble-impl-cert/v1`)
//! and Structured 3-Way AI Repair Diagnostics (`noble-diag/v1`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::canon::{
    blake3_domain, canonicalize_serde_value, parse_canon_json, CanonError, CanonValue,
    CanonicalJson, Hex64, MAX_SAFE_INT,
};
use crate::lean_spec::{
    canonicalize_lean_source, extract_canonical_lean_behavioral_spec, DOMAIN_BEHAVIORAL_SPEC,
};

pub const DOMAIN_SPEC_V1: &str = "noble-spec/v1";
pub const DOMAIN_SPEC_V2: &str = "noble-spec/v2";
pub const DOMAIN_CONTRACT: &str = "noble-contract/v1";
pub const DOMAIN_ABI: &str = "noble-abi/v1";
pub const DOMAIN_REPR: &str = "noble-repr/v1";
pub const DOMAIN_IMPL_CERT: &str = "noble-impl-cert/v1";
pub const DOMAIN_DIAG: &str = "noble-diag/v1";

pub const E_IDENTITY_INVALID: &str = "E_IDENTITY_INVALID";
pub const E_IDENTITY_UNKNOWN_FIELD: &str = "E_IDENTITY_UNKNOWN_FIELD";
pub const E_CERT_INVALID_STEP: &str = "E_CERT_INVALID_STEP";
pub const E_SUBSUMPTION_VIOLATED: &str = "E_SUBSUMPTION_VIOLATED";
pub const E_SPEC_MISSING_BEHAVIORAL_BINDING: &str = "E_SPEC_MISSING_BEHAVIORAL_BINDING";
pub const E_DOSSIER_STANDARD_SPEC_UNPROVED: &str = "E_DOSSIER_STANDARD_SPEC_UNPROVED";

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct IdentityError {
    pub code: String,
    pub message: String,
}

impl IdentityError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }
}

impl From<CanonError> for IdentityError {
    fn from(err: CanonError) -> Self {
        Self::new(err.code.as_str(), err.message)
    }
}

impl fmt::Display for IdentityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for IdentityError {}

/// Parses a raw JSON string strictly under `noble-canon-json/v1`, then deserializes into a
/// `#[serde(deny_unknown_fields)]` typed input envelope, mapping unknown fields to
/// `E_IDENTITY_UNKNOWN_FIELD`.
pub fn parse_typed_envelope<T: DeserializeOwned>(raw_json: &str) -> Result<T, IdentityError> {
    let canon = parse_canon_json(raw_json)?;
    let serde_val = canon.to_serde_value();
    serde_json::from_value(serde_val).map_err(|e| {
        let msg = e.to_string();
        if msg.contains("unknown field") {
            IdentityError::new(E_IDENTITY_UNKNOWN_FIELD, msg)
        } else {
            IdentityError::new(E_IDENTITY_INVALID, msg)
        }
    })
}

pub fn sorted_unique_nonempty_strings(items: &[String]) -> Result<Vec<String>, IdentityError> {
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
// Structured 3-Way AI Repair Diagnostics (`noble-diag/v1`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum DiagnosticCode {
    #[serde(rename = "E_REFUTED")]
    ERefuted,
    #[serde(rename = "E_NOT_INDUCTIVE")]
    ENotInductive,
    #[serde(rename = "E_CERT_INVALID_STEP")]
    ECertInvalidStep,
    #[serde(rename = "E_SPEC_MUTANT_SURVIVED")]
    ESpecMutantSurvived,
    #[serde(rename = "E_SPEC_MISSING_BEHAVIORAL_BINDING")]
    ESpecMissingBehavioralBinding,
    #[serde(rename = "E_SUBSUMPTION_VIOLATED")]
    ESubsumptionViolated,
    #[serde(rename = "E_SUBSUMPTION_MISSING_PRECONDITION")]
    ESubsumptionMissingPrecondition,
    #[serde(rename = "E_SUBSUMPTION_STRONGER_PRECONDITION")]
    ESubsumptionStrongerPrecondition,
    #[serde(rename = "E_SPEC_WRITE_FORBIDDEN")]
    ESpecWriteForbidden,
    #[serde(rename = "E_DOSSIER_STANDARD_SPEC_UNPROVED")]
    EDossierStandardSpecUnproved,
}

impl DiagnosticCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ERefuted => "E_REFUTED",
            Self::ENotInductive => "E_NOT_INDUCTIVE",
            Self::ECertInvalidStep => "E_CERT_INVALID_STEP",
            Self::ESpecMutantSurvived => "E_SPEC_MUTANT_SURVIVED",
            Self::ESpecMissingBehavioralBinding => "E_SPEC_MISSING_BEHAVIORAL_BINDING",
            Self::ESubsumptionViolated => "E_SUBSUMPTION_VIOLATED",
            Self::ESubsumptionMissingPrecondition => "E_SUBSUMPTION_MISSING_PRECONDITION",
            Self::ESubsumptionStrongerPrecondition => "E_SUBSUMPTION_STRONGER_PRECONDITION",
            Self::ESpecWriteForbidden => "E_SPEC_WRITE_FORBIDDEN",
            Self::EDossierStandardSpecUnproved => "E_DOSSIER_STANDARD_SPEC_UNPROVED",
        }
    }

    pub const fn repair_class(self) -> &'static str {
        match self {
            Self::ERefuted => "refuted",
            Self::ENotInductive => "not_inductive",
            Self::ECertInvalidStep => "cert_invalid",
            Self::ESpecMutantSurvived
            | Self::ESpecMissingBehavioralBinding
            | Self::EDossierStandardSpecUnproved => "spec_weak",
            Self::ESubsumptionViolated
            | Self::ESubsumptionMissingPrecondition
            | Self::ESubsumptionStrongerPrecondition => "subsumption_failed",
            Self::ESpecWriteForbidden => "separation_violation",
        }
    }

    pub const fn repair_hint(self) -> &'static str {
        match self {
            Self::ERefuted => {
                "Concrete counterexample found; fix logic or adjudicate requirement discrepancy."
            }
            Self::ENotInductive => {
                "Invariant is not preserved across step (CTI); strengthen loop/state invariant."
            }
            Self::ECertInvalidStep => {
                "Proof certificate/witness failed deterministic check at step; regenerate valid witness."
            }
            Self::ESpecMutantSurvived => {
                "One or more deliberately broken mutants survived; strengthen spec predicates or OOM success region."
            }
            Self::ESpecMissingBehavioralBinding => {
                "v2 behavioral spec dossiers MUST include a valid behavioral_spec_binding whose canonical_behavioral_spec_blake3 matches the on-disk canonical Lean spec definitions."
            }
            Self::ESubsumptionViolated => {
                "Candidate contract/ABI violates pointwise grade, effect, clobber, stack, timing, or OOM subsumption."
            }
            Self::ESubsumptionMissingPrecondition => {
                "Both baseline and candidate contracts MUST declare a non-empty structured preconditions object; omitting preconditions fails closed."
            }
            Self::ESubsumptionStrongerPrecondition => {
                "Candidate contract imposes a stricter precondition than baseline (alignment, buffer floor, input limit, ISA, disjointness, or custom predicate); weaken candidate preconditions or retain baseline."
            }
            Self::ESpecWriteForbidden => {
                "Spec/impl separation of duties violated; implementation agents cannot modify a frozen spec_id/dossier."
            }
            Self::EDossierStandardSpecUnproved => {
                "Release crypto/parser dossiers MUST bind a verified Lean 4.35 correspondence theorem from verification/gpu-lower/proofs/NobleStandardsSpecLib.lean (mutation testing alone is insufficient)."
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Diagnostic {
    pub schema: &'static str,
    pub code: DiagnosticCode,
    pub repair_class: &'static str,
    pub repair_hint: &'static str,
    pub message: String,
    pub payload: Value,
    pub diag_blake3: Hex64,
}

pub fn make_diagnostic(
    code: DiagnosticCode,
    message: impl Into<String>,
    payload: Value,
) -> Diagnostic {
    let message = message.into();
    let canonical_payload = CanonValue::from_serde_value(&payload)
        .map(|c| c.to_serde_value())
        .unwrap_or(payload);

    let mut core = Map::new();
    core.insert("code".to_string(), Value::String(code.as_str().to_string()));
    core.insert("message".to_string(), Value::String(message.clone()));
    core.insert("payload".to_string(), canonical_payload.clone());
    core.insert(
        "repair_class".to_string(),
        Value::String(code.repair_class().to_string()),
    );
    core.insert(
        "repair_hint".to_string(),
        Value::String(code.repair_hint().to_string()),
    );
    core.insert("schema".to_string(), Value::String(DOMAIN_DIAG.to_string()));

    let core_val = Value::Object(core);
    let canon_bytes = canonicalize_serde_value(&core_val)
        .map(|c| c.into_inner().into_bytes())
        .unwrap_or_else(|_| {
            serde_json::to_string(&core_val)
                .unwrap_or_default()
                .into_bytes()
        });
    let diag_blake3 =
        blake3_domain(DOMAIN_DIAG, &canon_bytes).unwrap_or_else(|_| crate::canon::blake3_hex(&canon_bytes));

    Diagnostic {
        schema: DOMAIN_DIAG,
        code,
        repair_class: code.repair_class(),
        repair_hint: code.repair_hint(),
        message,
        payload: canonical_payload,
        diag_blake3,
    }
}

// ---------------------------------------------------------------------------
// Pluggable Verification Tiers & Target Fabric Timing Policy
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
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::T1NativeBytes => "T1_NATIVE_BYTES",
            Self::T1RtlHardware => "T1_RTL_HARDWARE",
            Self::T2PortableBytecode => "T2_PORTABLE_BYTECODE",
            Self::T3AccelIr => "T3_ACCEL_IR",
        }
    }

    pub const fn requires_residual_assumptions(self) -> bool {
        matches!(self, Self::T2PortableBytecode | Self::T3AccelIr)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum TargetFabric {
    #[serde(rename = "fpga_rtl")]
    FpgaRtl,
    #[serde(rename = "inorder_cpu_dsp")]
    InorderCpuDsp,
    #[serde(rename = "ooo_cpu")]
    OooCpu,
    #[serde(rename = "portable_bytecode")]
    PortableBytecode,
    #[serde(rename = "accelerator_ir")]
    AcceleratorIr,
    #[serde(rename = "dataflow_inet")]
    DataflowInet,
    #[serde(rename = "generic_target")]
    GenericTarget,
}

impl TargetFabric {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FpgaRtl => "fpga_rtl",
            Self::InorderCpuDsp => "inorder_cpu_dsp",
            Self::OooCpu => "ooo_cpu",
            Self::PortableBytecode => "portable_bytecode",
            Self::AcceleratorIr => "accelerator_ir",
            Self::DataflowInet => "dataflow_inet",
            Self::GenericTarget => "generic_target",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct FabricTimingPolicy {
    pub fabric: TargetFabric,
    pub deterministic_cycles: bool,
    pub allows_hw_resources: bool,
}

pub fn classify_target_fabric(target: &str) -> FabricTimingPolicy {
    let t = target.to_ascii_lowercase();
    if t.contains("fpga") || t.contains("rtl") || t.contains("asic") {
        return FabricTimingPolicy {
            fabric: TargetFabric::FpgaRtl,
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
            fabric: TargetFabric::InorderCpuDsp,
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
            fabric: TargetFabric::OooCpu,
            deterministic_cycles: false,
            allows_hw_resources: false,
        };
    }
    if t.contains("wasm") {
        return FabricTimingPolicy {
            fabric: TargetFabric::PortableBytecode,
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
            fabric: TargetFabric::AcceleratorIr,
            deterministic_cycles: false,
            allows_hw_resources: false,
        };
    }
    if t.contains("inet") || t.contains("dataflow") {
        return FabricTimingPolicy {
            fabric: TargetFabric::DataflowInet,
            deterministic_cycles: false,
            allows_hw_resources: false,
        };
    }
    FabricTimingPolicy {
        fabric: TargetFabric::GenericTarget,
        deterministic_cycles: false,
        allows_hw_resources: false,
    }
}

// ---------------------------------------------------------------------------
// Layer 1: `spec_id` (`noble-spec/v1` and `noble-spec/v2`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum SpecBindingKind {
    #[serde(rename = "legacy_v1_config_only")]
    LegacyV1ConfigOnly,
    #[serde(rename = "behavioral_lean_v2")]
    BehavioralLeanV2,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BehavioralSpecBinding {
    pub canonical_behavioral_spec_blake3: String,
    pub lean_defs: Vec<String>,
    pub lean_module: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecV1Input {
    pub pure_spec_ast: Value,
    pub spec_sem_id: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecV2InlineInput {
    pub pure_spec_ast: Value,
    pub spec_sem_id: String,
    pub behavioral_spec_source: String,
    #[serde(default)]
    pub expected_behavioral_blake3: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecV2ModuleInput {
    pub pure_spec_ast: Value,
    pub spec_sem_id: String,
    pub lean_module: String,
    pub lean_defs: Vec<String>,
    #[serde(default)]
    pub expected_behavioral_blake3: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpecIdentity {
    pub layer: u8,
    pub domain: &'static str,
    pub spec_version: &'static str,
    pub spec_binding_kind: SpecBindingKind,
    pub behavioral_spec_binding: Option<BehavioralSpecBinding>,
    pub canonical_behavioral_spec_source: Option<String>,
    pub spec_id: Hex64,
    pub spec_sem_id: String,
    pub canonical_json: CanonicalJson,
}

/// Layer 1 (legacy v1): `spec_id = BLAKE3("noble-spec/v1", canon{pure_spec_ast, spec_sem_id})`.
pub fn compute_spec_id_v1(input: &SpecV1Input) -> Result<SpecIdentity, IdentityError> {
    let SpecV1Input {
        pure_spec_ast,
        spec_sem_id,
    } = input;

    if !pure_spec_ast.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id_v1 requires pure_spec_ast JSON object",
        ));
    }
    if spec_sem_id.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id_v1 requires non-empty spec_sem_id",
        ));
    }

    let canon_ast = CanonValue::from_serde_value(pure_spec_ast)?;
    let mut payload = BTreeMap::new();
    payload.insert("pure_spec_ast".to_string(), canon_ast);
    payload.insert(
        "spec_sem_id".to_string(),
        CanonValue::Str(spec_sem_id.clone()),
    );
    let canonical_json = CanonValue::Object(payload).to_canonical_json();
    let spec_id = blake3_domain(DOMAIN_SPEC_V1, canonical_json.as_bytes())?;

    Ok(SpecIdentity {
        layer: 1,
        domain: DOMAIN_SPEC_V1,
        spec_version: "v1",
        spec_binding_kind: SpecBindingKind::LegacyV1ConfigOnly,
        behavioral_spec_binding: None,
        canonical_behavioral_spec_source: None,
        spec_id,
        spec_sem_id: spec_sem_id.clone(),
        canonical_json,
    })
}

/// Layer 1 (behavioral v2 inline): binds canonicalized inline Lean source into `noble-spec/v2`.
pub fn compute_spec_id_v2_inline(input: &SpecV2InlineInput) -> Result<SpecIdentity, IdentityError> {
    let SpecV2InlineInput {
        pure_spec_ast,
        spec_sem_id,
        behavioral_spec_source,
        expected_behavioral_blake3,
    } = input;

    if !pure_spec_ast.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id_v2_inline requires pure_spec_ast JSON object",
        ));
    }
    if spec_sem_id.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id_v2_inline requires non-empty spec_sem_id",
        ));
    }

    let canonical_source = canonicalize_lean_source(behavioral_spec_source);
    if canonical_source.is_empty() {
        return Err(IdentityError::new(
            E_SPEC_MISSING_BEHAVIORAL_BINDING,
            "behavioral_spec_source is empty after stripping comments and whitespace",
        ));
    }
    let canonical_hash = blake3_domain(DOMAIN_BEHAVIORAL_SPEC, canonical_source.as_bytes())?;
    if let Some(expected) = expected_behavioral_blake3 {
        if expected != canonical_hash.as_str() {
            return Err(IdentityError::new(
                E_SPEC_MISSING_BEHAVIORAL_BINDING,
                format!(
                    "provided canonical_behavioral_spec_blake3 ({expected}) does not match behavioral_spec_source ({canonical_hash})"
                ),
            ));
        }
    }

    let binding = BehavioralSpecBinding {
        canonical_behavioral_spec_blake3: canonical_hash.into_inner(),
        lean_defs: Vec::new(),
        lean_module: None,
    };

    build_spec_v2_identity(pure_spec_ast, spec_sem_id, binding, canonical_source)
}

/// Layer 1 (behavioral v2 module): extracts and hashes canonical Lean definitions from disk.
pub fn compute_spec_id_v2_module(
    input: &SpecV2ModuleInput,
    repo_root: &Path,
) -> Result<SpecIdentity, IdentityError> {
    let SpecV2ModuleInput {
        pure_spec_ast,
        spec_sem_id,
        lean_module,
        lean_defs,
        expected_behavioral_blake3,
    } = input;

    if !pure_spec_ast.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id_v2_module requires pure_spec_ast JSON object",
        ));
    }
    if spec_sem_id.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_spec_id_v2_module requires non-empty spec_sem_id",
        ));
    }
    if lean_module.is_empty() || lean_defs.is_empty() {
        return Err(IdentityError::new(
            E_SPEC_MISSING_BEHAVIORAL_BINDING,
            "v2 behavioral spec requires both non-empty lean_module and non-empty lean_defs",
        ));
    }

    let extracted =
        extract_canonical_lean_behavioral_spec(lean_module, lean_defs, repo_root).map_err(|e| {
            IdentityError::new(E_SPEC_MISSING_BEHAVIORAL_BINDING, e.message)
        })?;

    if let Some(expected) = expected_behavioral_blake3 {
        if expected != extracted.canonical_behavioral_spec_blake3.as_str() {
            return Err(IdentityError::new(
                E_SPEC_MISSING_BEHAVIORAL_BINDING,
                format!(
                    "provided canonical_behavioral_spec_blake3 ({expected}) does not match on-disk Lean definitions ({})",
                    extracted.canonical_behavioral_spec_blake3
                ),
            ));
        }
    }

    let binding = BehavioralSpecBinding {
        canonical_behavioral_spec_blake3: extracted.canonical_behavioral_spec_blake3.into_inner(),
        lean_defs: extracted.lean_defs,
        lean_module: Some(extracted.lean_module),
    };

    build_spec_v2_identity(
        pure_spec_ast,
        spec_sem_id,
        binding,
        extracted.canonical_behavioral_spec_source,
    )
}

fn build_spec_v2_identity(
    pure_spec_ast: &Value,
    spec_sem_id: &str,
    binding: BehavioralSpecBinding,
    canonical_behavioral_spec_source: String,
) -> Result<SpecIdentity, IdentityError> {
    let canon_ast = CanonValue::from_serde_value(pure_spec_ast)?;
    let mut binding_map = BTreeMap::new();
    binding_map.insert(
        "canonical_behavioral_spec_blake3".to_string(),
        CanonValue::Str(binding.canonical_behavioral_spec_blake3.clone()),
    );
    binding_map.insert(
        "lean_defs".to_string(),
        CanonValue::Array(
            binding
                .lean_defs
                .iter()
                .cloned()
                .map(CanonValue::Str)
                .collect(),
        ),
    );
    binding_map.insert(
        "lean_module".to_string(),
        match &binding.lean_module {
            Some(m) => CanonValue::Str(m.clone()),
            None => CanonValue::Null,
        },
    );

    let mut payload = BTreeMap::new();
    payload.insert(
        "behavioral_spec_binding".to_string(),
        CanonValue::Object(binding_map),
    );
    payload.insert(
        "canonical_behavioral_spec_source".to_string(),
        CanonValue::Str(canonical_behavioral_spec_source.clone()),
    );
    payload.insert("pure_spec_ast".to_string(), canon_ast);
    payload.insert(
        "spec_sem_id".to_string(),
        CanonValue::Str(spec_sem_id.to_string()),
    );

    let canonical_json = CanonValue::Object(payload).to_canonical_json();
    let spec_id = blake3_domain(DOMAIN_SPEC_V2, canonical_json.as_bytes())?;

    Ok(SpecIdentity {
        layer: 1,
        domain: DOMAIN_SPEC_V2,
        spec_version: "v2",
        spec_binding_kind: SpecBindingKind::BehavioralLeanV2,
        behavioral_spec_binding: Some(binding),
        canonical_behavioral_spec_source: Some(canonical_behavioral_spec_source),
        spec_id,
        spec_sem_id: spec_sem_id.to_string(),
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Layer 2: `contract_id` (`noble-contract/v1`) with Sparse-Grade Invariance
// ---------------------------------------------------------------------------

fn default_empty_object() -> Value {
    Value::Object(Map::new())
}

fn default_json_null() -> Value {
    Value::Null
}

/// Strips top-level `null` and empty `{}` entries from `sparse_grades`.
pub fn normalize_sparse_grades(grades: &Value) -> Result<CanonValue, IdentityError> {
    match grades {
        Value::Null => Ok(CanonValue::Object(BTreeMap::new())),
        Value::Object(obj) => {
            let mut out = BTreeMap::new();
            for (k, v) in obj {
                crate::canon::validate_object_key(k)?;
                if v.is_null() {
                    continue;
                }
                if let Value::Object(inner) = v {
                    if inner.is_empty() {
                        continue;
                    }
                }
                out.insert(k.clone(), CanonValue::from_serde_value(v)?);
            }
            Ok(CanonValue::Object(out))
        }
        Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => Err(
            IdentityError::new(E_IDENTITY_INVALID, "sparse_grades must be a JSON object or null"),
        ),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractInput {
    pub spec_id: String,
    pub types: Value,
    pub ownership: Value,
    #[serde(default)]
    pub capabilities: Vec<String>,
    #[serde(default = "default_empty_object")]
    pub sparse_grades: Value,
    #[serde(default = "default_json_null")]
    pub oom_success_region: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ContractIdentity {
    pub layer: u8,
    pub domain: &'static str,
    pub contract_id: Hex64,
    pub spec_id: Hex64,
    pub capabilities: Vec<String>,
    pub sparse_grades: Value,
    pub oom_success_region: Value,
    pub canonical_json: CanonicalJson,
}

pub fn compute_contract_id(input: &ContractInput) -> Result<ContractIdentity, IdentityError> {
    let ContractInput {
        spec_id,
        types,
        ownership,
        capabilities,
        sparse_grades,
        oom_success_region,
    } = input;

    let valid_spec_id = Hex64::parse(spec_id).map_err(|_| {
        IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_contract_id requires a 64-lowercase-hex spec_id",
        )
    })?;
    if !types.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_contract_id requires types JSON object",
        ));
    }
    if !ownership.is_object() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_contract_id requires ownership JSON object",
        ));
    }

    let norm_caps = sorted_unique_nonempty_strings(capabilities)?;
    let norm_grades = normalize_sparse_grades(sparse_grades)?;
    let norm_oom = CanonValue::from_serde_value(oom_success_region)?;
    let canon_types = CanonValue::from_serde_value(types)?;
    let canon_ownership = CanonValue::from_serde_value(ownership)?;

    let mut payload = BTreeMap::new();
    payload.insert(
        "capabilities".to_string(),
        CanonValue::Array(norm_caps.iter().cloned().map(CanonValue::Str).collect()),
    );
    payload.insert("oom_success_region".to_string(), norm_oom.clone());
    payload.insert("ownership".to_string(), canon_ownership);
    payload.insert("sparse_grades".to_string(), norm_grades.clone());
    payload.insert(
        "spec_id".to_string(),
        CanonValue::Str(valid_spec_id.as_str().to_string()),
    );
    payload.insert("types".to_string(), canon_types);

    let canonical_json = CanonValue::Object(payload).to_canonical_json();
    let contract_id = blake3_domain(DOMAIN_CONTRACT, canonical_json.as_bytes())?;

    Ok(ContractIdentity {
        layer: 2,
        domain: DOMAIN_CONTRACT,
        contract_id,
        spec_id: valid_spec_id,
        capabilities: norm_caps,
        sparse_grades: norm_grades.to_serde_value(),
        oom_success_region: norm_oom.to_serde_value(),
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Layer 3: `abi_id` (`noble-abi/v1`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbiInput {
    pub contract_id: String,
    pub target: String,
    pub calling_conv: String,
    pub max_stack_bytes: u64,
    #[serde(default)]
    pub allowed_clobbers: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AbiIdentity {
    pub layer: u8,
    pub domain: &'static str,
    pub abi_id: Hex64,
    pub contract_id: Hex64,
    pub target: String,
    pub calling_conv: String,
    pub max_stack_bytes: u64,
    pub allowed_clobbers: Vec<String>,
    pub fabric: FabricTimingPolicy,
    pub canonical_json: CanonicalJson,
}

pub fn compute_abi_id(input: &AbiInput) -> Result<AbiIdentity, IdentityError> {
    let AbiInput {
        contract_id,
        target,
        calling_conv,
        max_stack_bytes,
        allowed_clobbers,
    } = input;

    let valid_contract_id = Hex64::parse(contract_id).map_err(|_| {
        IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_abi_id requires a 64-lowercase-hex contract_id",
        )
    })?;
    if target.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_abi_id requires non-empty target",
        ));
    }
    if calling_conv.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_abi_id requires non-empty calling_conv",
        ));
    }
    if *max_stack_bytes > MAX_SAFE_INT as u64 {
        return Err(IdentityError::new(
            "E_CANON_UNSAFE_INTEGER",
            format!("max_stack_bytes ({max_stack_bytes}) exceeds IEEE-754 safe integer range"),
        ));
    }
    let norm_clobbers = sorted_unique_nonempty_strings(allowed_clobbers)?;

    let mut payload = BTreeMap::new();
    payload.insert(
        "allowed_clobbers".to_string(),
        CanonValue::Array(
            norm_clobbers
                .iter()
                .cloned()
                .map(CanonValue::Str)
                .collect(),
        ),
    );
    payload.insert(
        "calling_conv".to_string(),
        CanonValue::Str(calling_conv.clone()),
    );
    payload.insert(
        "contract_id".to_string(),
        CanonValue::Str(valid_contract_id.as_str().to_string()),
    );
    payload.insert(
        "max_stack_bytes".to_string(),
        CanonValue::Int(*max_stack_bytes as i64),
    );
    payload.insert("target".to_string(), CanonValue::Str(target.clone()));

    let canonical_json = CanonValue::Object(payload).to_canonical_json();
    let abi_id = blake3_domain(DOMAIN_ABI, canonical_json.as_bytes())?;

    Ok(AbiIdentity {
        layer: 3,
        domain: DOMAIN_ABI,
        abi_id,
        contract_id: valid_contract_id,
        target: target.clone(),
        calling_conv: calling_conv.clone(),
        max_stack_bytes: *max_stack_bytes,
        allowed_clobbers: norm_clobbers,
        fabric: classify_target_fabric(target),
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Representation Identity (`noble-repr/v1`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum DictOpSpecIds {
    Map(BTreeMap<String, String>),
    List(Vec<String>),
}

impl Default for DictOpSpecIds {
    fn default() -> Self {
        Self::Map(BTreeMap::new())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReprDescriptor {
    pub layout: Value,
    pub abstraction_relation: String,
    #[serde(default)]
    pub dict_op_spec_ids: DictOpSpecIds,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReprIdentity {
    pub domain: &'static str,
    pub repr_id: Hex64,
    pub canonical_json: CanonicalJson,
}

pub fn compute_repr_id(desc: &ReprDescriptor) -> Result<ReprIdentity, IdentityError> {
    let ReprDescriptor {
        layout,
        abstraction_relation,
        dict_op_spec_ids,
    } = desc;

    let layout_valid = layout.is_object()
        || matches!(layout, Value::String(s) if !s.is_empty());
    if !layout_valid {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_repr_id requires layout to be a JSON object or non-empty string",
        ));
    }
    if abstraction_relation.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "compute_repr_id requires non-empty abstraction_relation",
        ));
    }

    let canon_dict_ops = match dict_op_spec_ids {
        DictOpSpecIds::Map(map) => {
            let mut out = BTreeMap::new();
            for (k, v) in map {
                crate::canon::validate_object_key(k)?;
                out.insert(k.clone(), CanonValue::Str(v.clone()));
            }
            CanonValue::Object(out)
        }
        DictOpSpecIds::List(list) => {
            let norm = sorted_unique_nonempty_strings(list)?;
            CanonValue::Array(norm.into_iter().map(CanonValue::Str).collect())
        }
    };

    let canon_layout = CanonValue::from_serde_value(layout)?;
    let mut payload = BTreeMap::new();
    payload.insert(
        "abstraction_relation".to_string(),
        CanonValue::Str(abstraction_relation.clone()),
    );
    payload.insert("dict_op_spec_ids".to_string(), canon_dict_ops);
    payload.insert("layout".to_string(), canon_layout);

    let canonical_json = CanonValue::Object(payload).to_canonical_json();
    let repr_id = blake3_domain(DOMAIN_REPR, canonical_json.as_bytes())?;

    Ok(ReprIdentity {
        domain: DOMAIN_REPR,
        repr_id,
        canonical_json,
    })
}

// ---------------------------------------------------------------------------
// Layer 4: `impl_cert` (`noble-impl-cert/v1`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ImplCertInput {
    pub abi_id: String,
    pub artifact_blake3: String,
    pub core_sem_id: String,
    pub target_sem_id: String,
    pub checker_id: String,
    pub verification_tier: VerificationTier,
    #[serde(default)]
    pub residual_assumptions: Vec<String>,
    #[serde(default)]
    pub isa_required: Vec<String>,
    #[serde(default)]
    pub target: Option<String>,
    #[serde(default)]
    pub sparse_grades: Option<Value>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ImplCert {
    pub abi_id: Hex64,
    pub artifact_blake3: Hex64,
    pub canonical_tier: &'static str,
    pub checker_id: String,
    pub core_sem_id: String,
    pub isa_required: Vec<String>,
    pub residual_assumptions: Vec<String>,
    pub target_sem_id: String,
    pub verification_tier: VerificationTier,
    pub impl_cert_blake3: Hex64,
    pub canonical_json: CanonicalJson,
}

pub fn build_impl_cert(input: &ImplCertInput) -> Result<ImplCert, IdentityError> {
    let ImplCertInput {
        abi_id,
        artifact_blake3,
        core_sem_id,
        target_sem_id,
        checker_id,
        verification_tier,
        residual_assumptions,
        isa_required,
        target,
        sparse_grades,
    } = input;

    let valid_abi_id = Hex64::parse(abi_id).map_err(|_| {
        IdentityError::new(
            E_IDENTITY_INVALID,
            "build_impl_cert requires a 64-lowercase-hex abi_id",
        )
    })?;
    let valid_artifact_b3 = Hex64::parse(artifact_blake3).map_err(|_| {
        IdentityError::new(
            E_IDENTITY_INVALID,
            "build_impl_cert requires a 64-lowercase-hex artifact_blake3",
        )
    })?;
    if core_sem_id.is_empty() || target_sem_id.is_empty() || checker_id.is_empty() {
        return Err(IdentityError::new(
            E_IDENTITY_INVALID,
            "build_impl_cert requires non-empty core_sem_id, target_sem_id, and checker_id",
        ));
    }

    let norm_assumptions = sorted_unique_nonempty_strings(residual_assumptions)?;
    if verification_tier.requires_residual_assumptions() && norm_assumptions.is_empty() {
        return Err(IdentityError::new(
            E_CERT_INVALID_STEP,
            format!(
                "Verification tier {} MUST explicitly disclose non-empty residual_assumptions",
                verification_tier.canonical_name()
            ),
        ));
    }

    if let (Some(target_str), Some(grades)) = (target, sparse_grades) {
        let policy = classify_target_fabric(target_str);
        let norm_grades = normalize_sparse_grades(grades)?;
        if let CanonValue::Object(map) = &norm_grades {
            if !policy.deterministic_cycles && map.contains_key("exact_cycles_wcet") {
                return Err(IdentityError::new(
                    E_SUBSUMPTION_VIOLATED,
                    format!(
                        "Target \"{target_str}\" ({}) is not cycle-deterministic; exact_cycles_wcet is forbidden",
                        policy.fabric.as_str()
                    ),
                ));
            }
            if !policy.allows_hw_resources
                && (map.contains_key("lut_budget") || map.contains_key("bram_bytes"))
            {
                return Err(IdentityError::new(
                    E_SUBSUMPTION_VIOLATED,
                    format!(
                        "Target \"{target_str}\" ({}) cannot attach FPGA LUT/BRAM grades",
                        policy.fabric.as_str()
                    ),
                ));
            }
        }
    }

    let norm_isa = sorted_unique_nonempty_strings(isa_required)?;
    let canonical_tier = verification_tier.canonical_name();

    let mut cert_core = BTreeMap::new();
    cert_core.insert(
        "abi_id".to_string(),
        CanonValue::Str(valid_abi_id.as_str().to_string()),
    );
    cert_core.insert(
        "artifact_blake3".to_string(),
        CanonValue::Str(valid_artifact_b3.as_str().to_string()),
    );
    cert_core.insert(
        "canonical_tier".to_string(),
        CanonValue::Str(canonical_tier.to_string()),
    );
    cert_core.insert("checker_id".to_string(), CanonValue::Str(checker_id.clone()));
    cert_core.insert(
        "core_sem_id".to_string(),
        CanonValue::Str(core_sem_id.clone()),
    );
    cert_core.insert(
        "isa_required".to_string(),
        CanonValue::Array(norm_isa.iter().cloned().map(CanonValue::Str).collect()),
    );
    cert_core.insert(
        "residual_assumptions".to_string(),
        CanonValue::Array(
            norm_assumptions
                .iter()
                .cloned()
                .map(CanonValue::Str)
                .collect(),
        ),
    );
    cert_core.insert(
        "target_sem_id".to_string(),
        CanonValue::Str(target_sem_id.clone()),
    );
    cert_core.insert(
        "verification_tier".to_string(),
        CanonValue::Str(canonical_tier.to_string()),
    );

    let canonical_json = CanonValue::Object(cert_core).to_canonical_json();
    let impl_cert_blake3 = blake3_domain(DOMAIN_IMPL_CERT, canonical_json.as_bytes())?;

    Ok(ImplCert {
        abi_id: valid_abi_id,
        artifact_blake3: valid_artifact_b3,
        canonical_tier,
        checker_id: checker_id.clone(),
        core_sem_id: core_sem_id.clone(),
        isa_required: norm_isa,
        residual_assumptions: norm_assumptions,
        target_sem_id: target_sem_id.clone(),
        verification_tier: *verification_tier,
        impl_cert_blake3,
        canonical_json,
    })
}
