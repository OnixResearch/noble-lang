#![forbid(unsafe_code)]
//! Dossier-to-Foundry Frozen Contract Bridge (`noble-spec-dossier`).
//!
//! Loads and fail-closed verifies all 11 canonical RFC / FIPS / SP-800 standards dossiers
//! (`tools/noble-spec-dossier/standards/*.standard.json`) into immutable, sealed
//! [`FrozenFoundrySpec`] records binding:
//! - `(spec_id, contract_id, abi_id, dossier_blake3)`
//! - `(standard_id, lean_module, lean_theorem_name, standard_spec_theorem_blake3, standards_lib_blake3)`
//! - Verus-verified 100% mutation-kill gate (`mutation_kill_rate_bps == 10_000`, `survived_count == 0`)
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Private-constructor validated tokens ([`FrozenFoundrySpec`], [`FrozenFoundrySpecRegistry`])
//!   with ZERO `Deserialize` and ZERO `Default` so unverified/forged specs are unrepresentable.
//! - Single-read in-memory verification (zero disk TOCTOU) + symlink/size guard.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::Path;

use noble_pcc_core::dossier_gate_core::{check_mutation_kill_gate, DossierGateError};
use noble_verify_core::pqc_lms::decode_hex;
use serde::Serialize;
use serde_json::Value;

use crate::canon::{blake3_domain, canonical_json_of, parse_canon_json, Hex64};
use crate::dossier::{verify_dossier_str, VerifyDossierOptions};
use crate::identity::SpecBindingKind;
use crate::standards::{StandardCategory, StandardSpecId, STANDARDS_SPEC_LIB_REL_PATH};

/// Relative directory containing all 11 canonical RFC/FIPS/SP-800 standard dossiers.
pub const CANONICAL_STANDARDS_DIR_REL: &str = "tools/noble-spec-dossier/standards";

/// Exact number of canonical shipped RFC/FIPS/SP-800 standards.
pub const CANONICAL_STANDARDS_COUNT: usize = 11;

/// Exact 100.00% mutation-kill rate in basis points (`10_000 bps == 100%`).
pub const REQUIRED_MUTATION_KILL_RATE_BPS: u16 = 10_000;

/// Hard upper bound on a single standard dossier JSON file (1 MiB, zero unbounded reads).
pub const MAX_FOUNDRY_DOSSIER_BYTES: u64 = 1024 * 1024;

/// Domain separator for immutable [`FrozenFoundrySpec`] record commitments.
pub const DOMAIN_FROZEN_FOUNDRY_SPEC: &str = "noble-foundry-frozen-spec/v1";

/// Domain separator for the complete 11-standard [`FrozenFoundrySpecRegistry`] root commitment.
pub const DOMAIN_FROZEN_FOUNDRY_REGISTRY: &str = "noble-foundry-registry/v1";

/// Fail-closed error codes emitted by the Dossier-to-Foundry Frozen Contract Bridge.
pub const E_SPEC_MUTANT_SURVIVED: &str = "E_SPEC_MUTANT_SURVIVED";
pub const E_FOUNDRY_THEOREM_PIN_INVALID: &str = "E_FOUNDRY_THEOREM_PIN_INVALID";
pub const E_FOUNDRY_DOSSIER_TAMPERED: &str = "E_FOUNDRY_DOSSIER_TAMPERED";
pub const E_FOUNDRY_DOSSIER_UNFROZEN: &str = "E_FOUNDRY_DOSSIER_UNFROZEN";
pub const E_FOUNDRY_ABI_MISSING: &str = "E_FOUNDRY_ABI_MISSING";
pub const E_FOUNDRY_STANDARD_MISMATCH: &str = "E_FOUNDRY_STANDARD_MISMATCH";
pub const E_FOUNDRY_REGISTRY_INCOMPLETE: &str = "E_FOUNDRY_REGISTRY_INCOMPLETE";
pub const E_FOUNDRY_IO_REJECTED: &str = "E_FOUNDRY_IO_REJECTED";

/// Closed machine-readable error kind for [`FrozenFoundrySpec`] loading and verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoundryBridgeErrorKind {
    MutantSurvived,
    TheoremPinInvalid,
    DossierTampered,
    DossierUnfrozen,
    AbiMissing,
    StandardMismatch,
    RegistryIncomplete,
    IoRejected,
}

impl FoundryBridgeErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::MutantSurvived => E_SPEC_MUTANT_SURVIVED,
            Self::TheoremPinInvalid => E_FOUNDRY_THEOREM_PIN_INVALID,
            Self::DossierTampered => E_FOUNDRY_DOSSIER_TAMPERED,
            Self::DossierUnfrozen => E_FOUNDRY_DOSSIER_UNFROZEN,
            Self::AbiMissing => E_FOUNDRY_ABI_MISSING,
            Self::StandardMismatch => E_FOUNDRY_STANDARD_MISMATCH,
            Self::RegistryIncomplete => E_FOUNDRY_REGISTRY_INCOMPLETE,
            Self::IoRejected => E_FOUNDRY_IO_REJECTED,
        }
    }
}

/// Fail-closed structured error returned by the Dossier-to-Foundry bridge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryBridgeError {
    pub kind: FoundryBridgeErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl FoundryBridgeError {
    pub fn new(kind: FoundryBridgeErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for FoundryBridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for FoundryBridgeError {}

/// Immutable, sealed frozen foundry specification record verified from a canonical
/// Dual-Spec Dossier and on-disk `NobleStandardsSpecLib.lean`.
///
/// Intentionally has PRIVATE fields, ZERO `Deserialize`, and ZERO `Default` so an untrusted
/// implementation agent or wire payload can NEVER forge or mutate a frozen foundry spec.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FrozenFoundrySpec {
    spec_id: Hex64,
    contract_id: Hex64,
    abi_id: Hex64,
    dossier_blake3: Hex64,
    standard_id: StandardSpecId,
    standard_ref: &'static str,
    category: StandardCategory,
    lean_module: String,
    lean_theorem_name: String,
    standard_spec_theorem_blake3: Hex64,
    standards_lib_blake3: Hex64,
    mutation_kill_rate_bps: u16,
    total_mutants: u64,
    killed_count: u64,
    survived_count: u64,
    max_stack_bytes: u64,
    frozen_record_blake3: Hex64,
    #[serde(skip)]
    _sealed: (),
}

impl FrozenFoundrySpec {
    pub fn spec_id(&self) -> &Hex64 {
        &self.spec_id
    }

    pub fn spec_id_bytes(&self) -> [u8; 32] {
        hex64_to_bytes32(&self.spec_id)
    }

    pub fn contract_id(&self) -> &Hex64 {
        &self.contract_id
    }

    pub fn contract_id_bytes(&self) -> [u8; 32] {
        hex64_to_bytes32(&self.contract_id)
    }

    pub fn abi_id(&self) -> &Hex64 {
        &self.abi_id
    }

    pub fn abi_id_bytes(&self) -> [u8; 32] {
        hex64_to_bytes32(&self.abi_id)
    }

    pub fn dossier_blake3(&self) -> &Hex64 {
        &self.dossier_blake3
    }

    pub const fn standard_id(&self) -> StandardSpecId {
        self.standard_id
    }

    pub const fn standard_ref(&self) -> &'static str {
        self.standard_ref
    }

    pub const fn category(&self) -> StandardCategory {
        self.category
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn lean_theorem_name(&self) -> &str {
        &self.lean_theorem_name
    }

    pub fn standard_spec_theorem_blake3(&self) -> &Hex64 {
        &self.standard_spec_theorem_blake3
    }

    pub fn standards_lib_blake3(&self) -> &Hex64 {
        &self.standards_lib_blake3
    }

    pub const fn mutation_kill_rate_bps(&self) -> u16 {
        self.mutation_kill_rate_bps
    }

    pub const fn total_mutants(&self) -> u64 {
        self.total_mutants
    }

    pub const fn killed_count(&self) -> u64 {
        self.killed_count
    }

    pub const fn survived_count(&self) -> u64 {
        self.survived_count
    }

    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    pub fn frozen_record_blake3(&self) -> &Hex64 {
        &self.frozen_record_blake3
    }
}

/// Sealed, complete registry of all 11 verified canonical RFC/FIPS/SP-800 [`FrozenFoundrySpec`]s.
///
/// Intentionally has PRIVATE fields, ZERO `Deserialize`, and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FrozenFoundrySpecRegistry {
    standards_lib_module: String,
    standards_lib_blake3: Hex64,
    specs: BTreeMap<StandardSpecId, FrozenFoundrySpec>,
    registry_blake3: Hex64,
    #[serde(skip)]
    _sealed: (),
}

impl FrozenFoundrySpecRegistry {
    pub fn standards_lib_module(&self) -> &str {
        &self.standards_lib_module
    }

    pub fn standards_lib_blake3(&self) -> &Hex64 {
        &self.standards_lib_blake3
    }

    pub fn registry_blake3(&self) -> &Hex64 {
        &self.registry_blake3
    }

    pub fn len(&self) -> usize {
        self.specs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.specs.is_empty()
    }

    pub fn get(&self, id: StandardSpecId) -> Option<&FrozenFoundrySpec> {
        self.specs.get(&id)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&StandardSpecId, &FrozenFoundrySpec)> {
        self.specs.iter()
    }

    /// Look up a frozen standard spec by its 32-byte `spec_id`.
    pub fn find_by_spec_id(&self, spec_id_hex: &str) -> Option<&FrozenFoundrySpec> {
        self.specs
            .values()
            .find(|rec| rec.spec_id.as_str() == spec_id_hex)
    }
}

#[derive(Serialize)]
struct FrozenFoundryRecordDigestPayload<'a> {
    abi_id: &'a str,
    category: &'a str,
    contract_id: &'a str,
    dossier_blake3: &'a str,
    killed_count: u64,
    lean_module: &'a str,
    lean_theorem_name: &'a str,
    max_stack_bytes: u64,
    mutation_kill_rate_bps: u16,
    spec_id: &'a str,
    standard_id: &'a str,
    standard_spec_theorem_blake3: &'a str,
    standards_lib_blake3: &'a str,
    survived_count: u64,
    total_mutants: u64,
}

#[derive(Serialize)]
struct RegistryDigestPayload<'a> {
    record_digests: Vec<(&'a str, &'a str)>,
    standards_lib_blake3: &'a str,
    standards_lib_module: &'a str,
}

fn hex64_to_bytes32(hex: &Hex64) -> [u8; 32] {
    let decoded = decode_hex(hex.as_str());
    let mut out = [0u8; 32];
    if let Ok(bytes) = decoded {
        if bytes.len() == 32 {
            out.copy_from_slice(&bytes);
        }
    }
    out
}

fn read_bounded_regular_dossier_string(path: &Path) -> Result<String, FoundryBridgeError> {
    let lmeta = fs::symlink_metadata(path).map_err(|e| {
        FoundryBridgeError::new(
            FoundryBridgeErrorKind::IoRejected,
            format!("stat dossier `{}`: {e}", path.display()),
        )
    })?;
    if lmeta.file_type().is_symlink() {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::IoRejected,
            format!("refusing symlink dossier `{}`", path.display()),
        ));
    }
    if !lmeta.file_type().is_file() {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::IoRejected,
            format!("refusing non-regular dossier `{}`", path.display()),
        ));
    }
    if lmeta.len() > MAX_FOUNDRY_DOSSIER_BYTES {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::IoRejected,
            format!(
                "dossier `{}` size {} exceeds hard cap {} bytes",
                path.display(),
                lmeta.len(),
                MAX_FOUNDRY_DOSSIER_BYTES
            ),
        ));
    }
    let raw = fs::read_to_string(path).map_err(|e| {
        FoundryBridgeError::new(
            FoundryBridgeErrorKind::IoRejected,
            format!("read dossier `{}`: {e}", path.display()),
        )
    })?;
    if (raw.len() as u64) > MAX_FOUNDRY_DOSSIER_BYTES {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::IoRejected,
            format!(
                "dossier `{}` read size {} exceeds hard cap {} bytes",
                path.display(),
                raw.len(),
                MAX_FOUNDRY_DOSSIER_BYTES
            ),
        ));
    }
    Ok(raw)
}

fn extract_verified_mutation_kill_metrics(
    inner: &serde_json::Map<String, Value>,
) -> Result<(u64, u64, u64, u16), FoundryBridgeError> {
    let Some(summary) = inner
        .get("mutation_kill_summary")
        .and_then(Value::as_object)
    else {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::MutantSurvived,
            "dossier missing required `mutation_kill_summary` object",
        ));
    };

    let declared_total = summary
        .get("total_mutants")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            FoundryBridgeError::new(
                FoundryBridgeErrorKind::MutantSurvived,
                "mutation_kill_summary.total_mutants must be a non-negative integer",
            )
        })?;
    let declared_killed = summary
        .get("killed_count")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            FoundryBridgeError::new(
                FoundryBridgeErrorKind::MutantSurvived,
                "mutation_kill_summary.killed_count must be a non-negative integer",
            )
        })?;
    let declared_survived = summary
        .get("survived_count")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            FoundryBridgeError::new(
                FoundryBridgeErrorKind::MutantSurvived,
                "mutation_kill_summary.survived_count must be a non-negative integer",
            )
        })?;

    let results_arr = summary
        .get("results")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            FoundryBridgeError::new(
                FoundryBridgeErrorKind::MutantSurvived,
                "mutation_kill_summary.results must be an array",
            )
        })?;

    let mut killed_flags = Vec::with_capacity(results_arr.len());
    for (idx, entry) in results_arr.iter().enumerate() {
        let Some(killed) = entry.get("killed").and_then(Value::as_bool) else {
            return Err(FoundryBridgeError::new(
                FoundryBridgeErrorKind::MutantSurvived,
                format!("mutation_kill_summary.results[{idx}] missing boolean `killed` field"),
            ));
        };
        killed_flags.push(killed);
    }

    // Invoke Verus-verified `#![no_std]` biconditional mutation-kill gate.
    check_mutation_kill_gate(
        declared_total,
        declared_killed,
        declared_survived,
        &killed_flags,
    )
    .map_err(|gate_err| {
        let detail = match gate_err {
            DossierGateError::EmptyMutationResults => "mutation_kill_summary.results is empty",
            DossierGateError::NonZeroSurvivedCount => "mutation_kill_summary.survived_count > 0",
            DossierGateError::MutantSurvived => "one or more specification mutants survived",
            DossierGateError::DeclaredTotalMismatch => {
                "mutation_kill_summary.total_mutants != results.len()"
            }
            DossierGateError::DeclaredKilledMismatch => {
                "mutation_kill_summary.killed_count != results.len()"
            }
            DossierGateError::MissingRequiredGrade
            | DossierGateError::GradeBoundExceeded
            | DossierGateError::FloatPrecisionWeakened => "unexpected sparse-grade gate error",
        };
        FoundryBridgeError::new(FoundryBridgeErrorKind::MutantSurvived, detail)
    })?;

    let bps_u128 = (u128::from(declared_killed) * 10_000u128) / u128::from(declared_total);
    let mutation_kill_rate_bps = u16::try_from(bps_u128).map_err(|_| {
        FoundryBridgeError::new(
            FoundryBridgeErrorKind::MutantSurvived,
            "mutation_kill_rate_bps overflow",
        )
    })?;
    if mutation_kill_rate_bps != REQUIRED_MUTATION_KILL_RATE_BPS {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::MutantSurvived,
            format!(
                "mutation_kill_rate_bps ({mutation_kill_rate_bps}) < required {REQUIRED_MUTATION_KILL_RATE_BPS}"
            ),
        ));
    }

    Ok((
        declared_total,
        declared_killed,
        declared_survived,
        mutation_kill_rate_bps,
    ))
}

fn extract_max_stack_bytes(inner: &serde_json::Map<String, Value>) -> Result<u64, FoundryBridgeError> {
    if let Some(stack) = inner
        .get("identity")
        .and_then(|v| v.get("abi_ids"))
        .and_then(Value::as_array)
        .and_then(|arr| arr.first())
        .and_then(|abi| abi.get("max_stack_bytes"))
        .and_then(Value::as_u64)
    {
        if stack > 0 {
            return Ok(stack);
        }
    }
    if let Some(stack) = inner
        .get("oom_success_region")
        .and_then(|v| v.get("stack_only_bytes_max"))
        .and_then(Value::as_u64)
    {
        if stack > 0 {
            return Ok(stack);
        }
    }
    Err(FoundryBridgeError::new(
        FoundryBridgeErrorKind::AbiMissing,
        "frozen standard dossier missing positive `max_stack_bytes` bound",
    ))
}

/// Fail-closed verify a single standard dossier JSON string against `repo_root` and produce an
/// immutable [`FrozenFoundrySpec`].
///
/// Checks in strict order:
/// 1. Strict `noble-canon-json/v1` parsing (rejects duplicate keys, floats, BOM, surrogates);
/// 2. Explicit `frozen == true` and `release_profile == true` flags;
/// 3. Verus-verified `check_mutation_kill_gate` (`mutation_kill_rate_bps == 10_000`, `survived_count == 0`);
/// 4. Full `verify_dossier_str` cryptographic integrity, `BehavioralLeanV2` binding, and on-disk
///    `NobleStandardsSpecLib.lean` correspondence theorem digest verification;
/// 5. Exact `expected_standard` match (when provided) + non-missing `abi_id` + canonical
///    `frozen_record_blake3` commitment.
pub fn verify_frozen_foundry_spec_str(
    raw_json: &str,
    repo_root: &Path,
    expected_standard: Option<StandardSpecId>,
) -> Result<FrozenFoundrySpec, FoundryBridgeError> {
    let canon_val = parse_canon_json(raw_json).map_err(|e| {
        FoundryBridgeError::new(
            FoundryBridgeErrorKind::DossierTampered,
            format!("canonical JSON parse failed: {e}"),
        )
    })?;
    let root = canon_val.to_serde_value();
    let inner = root
        .get("dossier")
        .and_then(Value::as_object)
        .or_else(|| root.as_object())
        .ok_or_else(|| {
            FoundryBridgeError::new(
                FoundryBridgeErrorKind::DossierTampered,
                "dossier JSON root must be an object",
            )
        })?;

    if inner.get("frozen").and_then(Value::as_bool) != Some(true) {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::DossierUnfrozen,
            "dossier is not frozen (`frozen != true`); foundry refuses mutable specs",
        ));
    }
    if inner.get("release_profile").and_then(Value::as_bool) != Some(true) {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::DossierUnfrozen,
            "dossier is missing `release_profile: true`",
        ));
    }

    // Check mutation-kill gate early so mutant survival ALWAYS surfaces `E_SPEC_MUTANT_SURVIVED`
    // even if a mutant edit did not update `dossier_blake3`.
    let (total_mutants, killed_count, survived_count, mutation_kill_rate_bps) =
        extract_verified_mutation_kill_metrics(inner)?;

    // Full cryptographic dossier + Lean behavioral + standard-spec theorem verification.
    let opts = VerifyDossierOptions {
        repo_root,
        allow_legacy_v1: false,
        approval_record: None,
    };
    let verified = verify_dossier_str(raw_json, &opts).map_err(|fail| {
        let kind = if fail.code == E_SPEC_MUTANT_SURVIVED {
            FoundryBridgeErrorKind::MutantSurvived
        } else if fail.code == crate::standards::E_DOSSIER_STANDARD_SPEC_UNPROVED {
            FoundryBridgeErrorKind::TheoremPinInvalid
        } else {
            FoundryBridgeErrorKind::DossierTampered
        };
        FoundryBridgeError::new(kind, format!("{} ({})", fail.diagnostic.message, fail.code))
    })?;

    if verified.spec_binding_kind() != SpecBindingKind::BehavioralLeanV2
        || !verified.behavioral_spec_verified()
    {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::TheoremPinInvalid,
            "foundry requires verified `behavioral_lean_v2` Lean specification binding",
        ));
    }
    if !verified.corpus_mutation_kill_rate_100() {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::MutantSurvived,
            "verify_dossier did not certify 100% corpus mutation kill rate",
        ));
    }

    let Some(std_binding) = verified.standard_spec_binding() else {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::TheoremPinInvalid,
            "dossier missing verified `standard_spec_binding` theorem pin",
        ));
    };

    if let Some(expected) = expected_standard {
        if std_binding.standard_id() != expected {
            return Err(FoundryBridgeError::new(
                FoundryBridgeErrorKind::StandardMismatch,
                format!(
                    "expected standard `{}` but dossier binds `{}`",
                    expected.as_str(),
                    std_binding.standard_id().as_str()
                ),
            ));
        }
    }

    if std_binding.standards_lib_module() != STANDARDS_SPEC_LIB_REL_PATH {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::TheoremPinInvalid,
            format!(
                "unexpected standards_lib_module `{}` (expected `{STANDARDS_SPEC_LIB_REL_PATH}`)",
                std_binding.standards_lib_module()
            ),
        ));
    }
    if std_binding.standard_spec_theorem() != std_binding.standard_id().canonical_theorem_name() {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::TheoremPinInvalid,
            format!(
                "theorem `{}` != canonical `{}`",
                std_binding.standard_spec_theorem(),
                std_binding.standard_id().canonical_theorem_name()
            ),
        ));
    }

    let Some(abi_id) = verified.abi_id().cloned() else {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::AbiMissing,
            "verified standard dossier missing pinned `abi_id`",
        ));
    };

    let max_stack_bytes = extract_max_stack_bytes(inner)?;
    let spec_id = verified.spec_id().clone();
    let contract_id = verified.contract_id().clone();
    let dossier_blake3 = verified.dossier_blake3().clone();
    let standard_id = std_binding.standard_id();
    let standard_ref = std_binding.standard_ref();
    let category = std_binding.category();
    let lean_module = std_binding.standards_lib_module().to_string();
    let lean_theorem_name = std_binding.standard_spec_theorem().to_string();
    let standard_spec_theorem_blake3 = std_binding.standard_spec_theorem_blake3().clone();
    let standards_lib_blake3 = std_binding.standards_lib_blake3().clone();

    let digest_payload = FrozenFoundryRecordDigestPayload {
        abi_id: abi_id.as_str(),
        category: category.as_str(),
        contract_id: contract_id.as_str(),
        dossier_blake3: dossier_blake3.as_str(),
        killed_count,
        lean_module: lean_module.as_str(),
        lean_theorem_name: lean_theorem_name.as_str(),
        max_stack_bytes,
        mutation_kill_rate_bps,
        spec_id: spec_id.as_str(),
        standard_id: standard_id.as_str(),
        standard_spec_theorem_blake3: standard_spec_theorem_blake3.as_str(),
        standards_lib_blake3: standards_lib_blake3.as_str(),
        survived_count,
        total_mutants,
    };
    let canon_record = canonical_json_of(&digest_payload).map_err(|e| {
        FoundryBridgeError::new(
            FoundryBridgeErrorKind::DossierTampered,
            format!("canonicalize FrozenFoundrySpec record: {e}"),
        )
    })?;
    let frozen_record_blake3 = blake3_domain(DOMAIN_FROZEN_FOUNDRY_SPEC, canon_record.as_bytes())
        .map_err(|e| {
            FoundryBridgeError::new(
                FoundryBridgeErrorKind::DossierTampered,
                format!("hash FrozenFoundrySpec record: {e}"),
            )
        })?;

    Ok(FrozenFoundrySpec {
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3,
        standard_id,
        standard_ref,
        category,
        lean_module,
        lean_theorem_name,
        standard_spec_theorem_blake3,
        standards_lib_blake3,
        mutation_kill_rate_bps,
        total_mutants,
        killed_count,
        survived_count,
        max_stack_bytes,
        frozen_record_blake3,
        _sealed: (),
    })
}

/// Single-read fail-closed loader for one canonical standard dossier file on disk.
pub fn load_frozen_foundry_spec_file(
    dossier_path: &Path,
    repo_root: &Path,
    expected_standard: Option<StandardSpecId>,
) -> Result<FrozenFoundrySpec, FoundryBridgeError> {
    let raw = read_bounded_regular_dossier_string(dossier_path)?;
    verify_frozen_foundry_spec_str(&raw, repo_root, expected_standard)
}

/// Load and fail-closed verify ALL 11 canonical RFC/FIPS/SP-800 standard dossiers under
/// `repo_root/tools/noble-spec-dossier/standards/*.standard.json` against
/// `repo_root/verification/gpu-lower/proofs/NobleStandardsSpecLib.lean`.
pub fn load_all_canonical_frozen_foundry_specs(
    repo_root: &Path,
) -> Result<FrozenFoundrySpecRegistry, FoundryBridgeError> {
    if StandardSpecId::ALL.len() != CANONICAL_STANDARDS_COUNT {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::RegistryIncomplete,
            format!(
                "expected {CANONICAL_STANDARDS_COUNT} canonical standards, found {}",
                StandardSpecId::ALL.len()
            ),
        ));
    }

    let standards_dir = repo_root.join(CANONICAL_STANDARDS_DIR_REL);
    let mut specs = BTreeMap::new();
    let mut seen_spec_ids = BTreeSet::new();
    let mut seen_contract_ids = BTreeSet::new();
    let mut seen_abi_ids = BTreeSet::new();
    let mut common_lib_b3: Option<Hex64> = None;

    for &std_id in StandardSpecId::ALL {
        let dossier_path = standards_dir.join(std_id.default_dossier_filename());
        let record = load_frozen_foundry_spec_file(&dossier_path, repo_root, Some(std_id))?;

        if let Some(ref existing_lib) = common_lib_b3 {
            if existing_lib != record.standards_lib_blake3() {
                return Err(FoundryBridgeError::new(
                    FoundryBridgeErrorKind::TheoremPinInvalid,
                    format!(
                        "standards_lib_blake3 diverged for `{}`",
                        std_id.as_str()
                    ),
                ));
            }
        } else {
            common_lib_b3 = Some(record.standards_lib_blake3().clone());
        }

        if !seen_spec_ids.insert(record.spec_id().as_str().to_string()) {
            return Err(FoundryBridgeError::new(
                FoundryBridgeErrorKind::RegistryIncomplete,
                format!("duplicate spec_id `{}` across standards registry", record.spec_id()),
            ));
        }
        if !seen_contract_ids.insert(record.contract_id().as_str().to_string()) {
            return Err(FoundryBridgeError::new(
                FoundryBridgeErrorKind::RegistryIncomplete,
                format!(
                    "duplicate contract_id `{}` across standards registry",
                    record.contract_id()
                ),
            ));
        }
        if !seen_abi_ids.insert(record.abi_id().as_str().to_string()) {
            return Err(FoundryBridgeError::new(
                FoundryBridgeErrorKind::RegistryIncomplete,
                format!("duplicate abi_id `{}` across standards registry", record.abi_id()),
            ));
        }

        specs.insert(std_id, record);
    }

    if specs.len() != CANONICAL_STANDARDS_COUNT {
        return Err(FoundryBridgeError::new(
            FoundryBridgeErrorKind::RegistryIncomplete,
            format!(
                "loaded {} standards, expected {CANONICAL_STANDARDS_COUNT}",
                specs.len()
            ),
        ));
    }

    let standards_lib_blake3 = common_lib_b3.ok_or_else(|| {
        FoundryBridgeError::new(
            FoundryBridgeErrorKind::RegistryIncomplete,
            "no standards loaded into registry",
        )
    })?;

    let mut record_digests = Vec::with_capacity(specs.len());
    for (&std_id, rec) in &specs {
        record_digests.push((std_id.as_str(), rec.frozen_record_blake3().as_str()));
    }
    let reg_payload = RegistryDigestPayload {
        record_digests,
        standards_lib_blake3: standards_lib_blake3.as_str(),
        standards_lib_module: STANDARDS_SPEC_LIB_REL_PATH,
    };
    let canon_reg = canonical_json_of(&reg_payload).map_err(|e| {
        FoundryBridgeError::new(
            FoundryBridgeErrorKind::RegistryIncomplete,
            format!("canonicalize FrozenFoundrySpecRegistry: {e}"),
        )
    })?;
    let registry_blake3 = blake3_domain(DOMAIN_FROZEN_FOUNDRY_REGISTRY, canon_reg.as_bytes())
        .map_err(|e| {
            FoundryBridgeError::new(
                FoundryBridgeErrorKind::RegistryIncomplete,
                format!("hash FrozenFoundrySpecRegistry: {e}"),
            )
        })?;

    Ok(FrozenFoundrySpecRegistry {
        standards_lib_module: STANDARDS_SPEC_LIB_REL_PATH.to_string(),
        standards_lib_blake3,
        specs,
        registry_blake3,
        _sealed: (),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .canonicalize()
            .expect("canonical repo root")
    }

    #[test]
    fn loads_and_verifies_all_11_canonical_rfc_fips_sp800_standards_dossiers() {
        let root = repo_root();
        let registry =
            load_all_canonical_frozen_foundry_specs(&root).expect("all 11 canonical standards verify");

        assert_eq!(registry.len(), CANONICAL_STANDARDS_COUNT);
        assert_eq!(registry.standards_lib_module(), STANDARDS_SPEC_LIB_REL_PATH);

        let mut crypto_count = 0usize;
        let mut parser_count = 0usize;

        for &std_id in StandardSpecId::ALL {
            let rec = registry
                .get(std_id)
                .expect("every StandardSpecId must be present in registry");
            assert_eq!(rec.standard_id(), std_id);
            assert_eq!(rec.lean_module(), STANDARDS_SPEC_LIB_REL_PATH);
            assert_eq!(rec.lean_theorem_name(), std_id.canonical_theorem_name());
            assert_eq!(rec.mutation_kill_rate_bps(), REQUIRED_MUTATION_KILL_RATE_BPS);
            assert_eq!(rec.survived_count(), 0);
            assert!(rec.total_mutants() > 0);
            assert_eq!(rec.killed_count(), rec.total_mutants());
            assert_eq!(rec.standards_lib_blake3(), registry.standards_lib_blake3());
            assert!(rec.max_stack_bytes() > 0);
            assert_ne!(rec.spec_id_bytes(), [0u8; 32]);
            assert_ne!(rec.contract_id_bytes(), [0u8; 32]);
            assert_ne!(rec.abi_id_bytes(), [0u8; 32]);
            assert_eq!(
                registry.find_by_spec_id(rec.spec_id().as_str()),
                Some(rec)
            );
            match rec.category() {
                StandardCategory::Crypto => crypto_count += 1,
                StandardCategory::Parser => parser_count += 1,
            }
        }

        assert_eq!(crypto_count, 6);
        assert_eq!(parser_count, 5);

        // Determinism check: second load yields identical registry_blake3.
        let registry2 =
            load_all_canonical_frozen_foundry_specs(&root).expect("second load deterministic");
        assert_eq!(registry.registry_blake3(), registry2.registry_blake3());
    }

    #[test]
    fn fails_closed_on_mutant_survival_missing_theorem_pin_tamper_unfrozen_and_mismatch() {
        let root = repo_root();
        let blake3_path = root
            .join(CANONICAL_STANDARDS_DIR_REL)
            .join(StandardSpecId::Blake3.default_dossier_filename());
        let raw_valid = fs::read_to_string(&blake3_path).expect("read blake3 standard dossier");

        // Sanity check valid load succeeds
        let ok = verify_frozen_foundry_spec_str(&raw_valid, &root, Some(StandardSpecId::Blake3))
            .expect("valid blake3 standard must verify");
        assert_eq!(ok.mutation_kill_rate_bps(), 10_000);

        // 1. Mutant survival (< 100% kill rate) MUST fail closed with E_SPEC_MUTANT_SURVIVED
        let mut v_mutant: Value = serde_json::from_str(&raw_valid).expect("parse");
        v_mutant["dossier"]["mutation_kill_summary"]["survived_count"] = Value::from(1);
        v_mutant["dossier"]["mutation_kill_summary"]["killed_count"] = Value::from(2);
        v_mutant["dossier"]["mutation_kill_summary"]["results"][0]["killed"] = Value::from(false);
        let err_mut = verify_frozen_foundry_spec_str(
            &serde_json::to_string(&v_mutant).expect("ser"),
            &root,
            Some(StandardSpecId::Blake3),
        )
        .expect_err("mutant survival must fail closed");
        assert_eq!(err_mut.kind, FoundryBridgeErrorKind::MutantSurvived);
        assert_eq!(err_mut.code, E_SPEC_MUTANT_SURVIVED);

        // 2. Missing theorem pin (`standard_spec_binding` stripped) MUST fail closed
        let mut v_nopin: Value = serde_json::from_str(&raw_valid).expect("parse");
        v_nopin["dossier"]
            .as_object_mut()
            .expect("dossier obj")
            .remove("standard_spec_binding");
        let err_nopin = verify_frozen_foundry_spec_str(
            &serde_json::to_string(&v_nopin).expect("ser"),
            &root,
            Some(StandardSpecId::Blake3),
        )
        .expect_err("missing standard_spec_binding must fail closed");
        assert!(
            matches!(
                err_nopin.kind,
                FoundryBridgeErrorKind::TheoremPinInvalid | FoundryBridgeErrorKind::DossierTampered
            ),
            "unexpected error: {err_nopin}"
        );

        // 3. Tampered `standard_spec_theorem_blake3` MUST fail closed
        let mut v_badthm: Value = serde_json::from_str(&raw_valid).expect("parse");
        v_badthm["dossier"]["standard_spec_binding"]["standard_spec_theorem_blake3"] = Value::String(
            "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".to_string(),
        );
        let err_badthm = verify_frozen_foundry_spec_str(
            &serde_json::to_string(&v_badthm).expect("ser"),
            &root,
            Some(StandardSpecId::Blake3),
        )
        .expect_err("tampered theorem digest must fail closed");
        assert!(
            matches!(
                err_badthm.kind,
                FoundryBridgeErrorKind::TheoremPinInvalid | FoundryBridgeErrorKind::DossierTampered
            ),
            "unexpected error: {err_badthm}"
        );

        // 4. Tampered dossier payload MUST fail closed
        let mut v_tampered: Value = serde_json::from_str(&raw_valid).expect("parse");
        v_tampered["dossier"]["title"] = Value::String("Tampered Title".to_string());
        let err_tampered = verify_frozen_foundry_spec_str(
            &serde_json::to_string(&v_tampered).expect("ser"),
            &root,
            Some(StandardSpecId::Blake3),
        )
        .expect_err("tampered dossier must fail closed");
        assert_eq!(err_tampered.kind, FoundryBridgeErrorKind::DossierTampered);
        assert_eq!(err_tampered.code, E_FOUNDRY_DOSSIER_TAMPERED);

        // 5. Unfrozen dossier (`frozen: false`) MUST fail closed
        let mut v_unfrozen: Value = serde_json::from_str(&raw_valid).expect("parse");
        v_unfrozen["dossier"]["frozen"] = Value::Bool(false);
        let err_unfrozen = verify_frozen_foundry_spec_str(
            &serde_json::to_string(&v_unfrozen).expect("ser"),
            &root,
            Some(StandardSpecId::Blake3),
        )
        .expect_err("unfrozen dossier must fail closed");
        assert_eq!(err_unfrozen.kind, FoundryBridgeErrorKind::DossierUnfrozen);
        assert_eq!(err_unfrozen.code, E_FOUNDRY_DOSSIER_UNFROZEN);

        // 6. Standard ID mismatch MUST fail closed
        let err_mismatch = verify_frozen_foundry_spec_str(
            &raw_valid,
            &root,
            Some(StandardSpecId::Rfc3629Utf8),
        )
        .expect_err("standard mismatch must fail closed");
        assert_eq!(err_mismatch.kind, FoundryBridgeErrorKind::StandardMismatch);
        assert_eq!(err_mismatch.code, E_FOUNDRY_STANDARD_MISMATCH);
    }

    #[cfg(unix)]
    #[test]
    fn fails_closed_on_symlink_dossier_input() {
        let root = repo_root();
        let blake3_path = root
            .join(CANONICAL_STANDARDS_DIR_REL)
            .join(StandardSpecId::Blake3.default_dossier_filename());
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-foundry-bridge-symlink-test-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).expect("mkdir");
        let link_path = tmp_dir.join("blake3-link.standard.json");
        std::os::unix::fs::symlink(&blake3_path, &link_path).expect("symlink");

        let err = load_frozen_foundry_spec_file(&link_path, &root, Some(StandardSpecId::Blake3))
            .expect_err("symlink dossier must be rejected fail-closed");
        assert_eq!(err.kind, FoundryBridgeErrorKind::IoRejected);
        assert_eq!(err.code, E_FOUNDRY_IO_REJECTED);

        let _ = fs::remove_dir_all(&tmp_dir);
    }
}
