#![forbid(unsafe_code)]
//! Closed Non-Dischargeable Residual TCB Assumption Taxonomy (`ResidualAssumption`)
//! and Mechanized Lean Specification Theorem Binding (`MechanizedSpecBinding`).
//!
//! Enforces fail-closed validation (zero `..` struct wildcards, `#![forbid(unsafe_code)]`,
//! zero `#[allow(...)]`, private-constructor validated newtypes with zero `Deserialize`/`Default`):
//! - Rejects empty `residual_assumptions` on release dossiers (`E_RESIDUAL_ASSUMPTIONS_EMPTY`).
//! - Rejects unknown/unrecognized residual assumption tokens (`E_RESIDUAL_ASSUMPTION_UNKNOWN`).
//! - Rejects malformed `MechanizedSpecBinding` module/theorem identifiers or non-64-hex /
//!   all-zero `merkle_pin_hex` pins (`E_MECHANIZED_SPEC_BINDING_INVALID`).

use std::collections::BTreeSet;
use std::fmt;

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::canon::Hex64;
use crate::identity::{IdentityError, VerificationTier};

pub const E_RESIDUAL_ASSUMPTIONS_EMPTY: &str = "E_RESIDUAL_ASSUMPTIONS_EMPTY";
pub const E_RESIDUAL_ASSUMPTION_UNKNOWN: &str = "E_RESIDUAL_ASSUMPTION_UNKNOWN";
pub const E_MECHANIZED_SPEC_BINDING_INVALID: &str = "E_MECHANIZED_SPEC_BINDING_INVALID";

const ALL_ZERO_HEX64: &str = "0000000000000000000000000000000000000000000000000000000000000000";

/// Closed taxonomy of inherently non-dischargeable physical/external TCB assumptions.
///
/// Every release dossier and receipt MUST declare an explicit, non-empty
/// `BTreeSet<ResidualAssumption>` drawn strictly from this closed enum so no external
/// hardware, OS, JIT, or verifier assumption can be silently omitted or hidden in prose.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ResidualAssumption {
    #[serde(rename = "physical_cpu_silicon", alias = "PhysicalCpuSilicon")]
    PhysicalCpuSilicon,
    #[serde(
        rename = "microarchitectural_side_channels",
        alias = "MicroarchitecturalSideChannels"
    )]
    MicroarchitecturalSideChannels,
    #[serde(
        rename = "host_linux_kernel_and_sandbox",
        alias = "HostLinuxKernelAndSandbox"
    )]
    HostLinuxKernelAndSandbox,
    #[serde(
        rename = "pinned_external_verifier_binaries",
        alias = "PinnedExternalVerifierBinaries"
    )]
    PinnedExternalVerifierBinaries,
    #[serde(
        rename = "host_wasm_jit_outside_lean_tcb",
        alias = "HostWasmJitOutsideLeanTcb"
    )]
    HostWasmJitOutsideLeanTcb,
    #[serde(
        rename = "fpga_place_route_bitstream_tooling",
        alias = "FpgaPlaceRouteBitstreamTooling"
    )]
    FpgaPlaceRouteBitstreamTooling,
    #[serde(
        rename = "pvh_loader_and_mmu_hardware",
        alias = "PvhLoaderAndMmuHardware"
    )]
    PvhLoaderAndMmuHardware,
}

impl ResidualAssumption {
    /// Complete closed list of all 7 canonical residual assumptions.
    pub const ALL: &'static [Self] = &[
        Self::PhysicalCpuSilicon,
        Self::MicroarchitecturalSideChannels,
        Self::HostLinuxKernelAndSandbox,
        Self::PinnedExternalVerifierBinaries,
        Self::HostWasmJitOutsideLeanTcb,
        Self::FpgaPlaceRouteBitstreamTooling,
        Self::PvhLoaderAndMmuHardware,
    ];

    /// Canonical snake_case identifier serialized into content-addressed dossiers and receipts.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PhysicalCpuSilicon => "physical_cpu_silicon",
            Self::MicroarchitecturalSideChannels => "microarchitectural_side_channels",
            Self::HostLinuxKernelAndSandbox => "host_linux_kernel_and_sandbox",
            Self::PinnedExternalVerifierBinaries => "pinned_external_verifier_binaries",
            Self::HostWasmJitOutsideLeanTcb => "host_wasm_jit_outside_lean_tcb",
            Self::FpgaPlaceRouteBitstreamTooling => "fpga_place_route_bitstream_tooling",
            Self::PvhLoaderAndMmuHardware => "pvh_loader_and_mmu_hardware",
        }
    }

    /// Strict parser accepting canonical `snake_case` or exact `PascalCase` variant names only.
    pub fn parse_str(raw: &str) -> Result<Self, IdentityError> {
        match raw {
            "physical_cpu_silicon" | "PhysicalCpuSilicon" => Ok(Self::PhysicalCpuSilicon),
            "microarchitectural_side_channels" | "MicroarchitecturalSideChannels" => {
                Ok(Self::MicroarchitecturalSideChannels)
            }
            "host_linux_kernel_and_sandbox" | "HostLinuxKernelAndSandbox" => {
                Ok(Self::HostLinuxKernelAndSandbox)
            }
            "pinned_external_verifier_binaries" | "PinnedExternalVerifierBinaries" => {
                Ok(Self::PinnedExternalVerifierBinaries)
            }
            "host_wasm_jit_outside_lean_tcb" | "HostWasmJitOutsideLeanTcb" => {
                Ok(Self::HostWasmJitOutsideLeanTcb)
            }
            "fpga_place_route_bitstream_tooling" | "FpgaPlaceRouteBitstreamTooling" => {
                Ok(Self::FpgaPlaceRouteBitstreamTooling)
            }
            "pvh_loader_and_mmu_hardware" | "PvhLoaderAndMmuHardware" => {
                Ok(Self::PvhLoaderAndMmuHardware)
            }
            other => Err(IdentityError::new(
                E_RESIDUAL_ASSUMPTION_UNKNOWN,
                format!("unrecognized ResidualAssumption token `{other}`"),
            )),
        }
    }

    /// Minimum mandatory residual assumptions implied by a given [`VerificationTier`].
    pub fn minimum_for_tier(tier: VerificationTier) -> BTreeSet<Self> {
        let mut set = BTreeSet::new();
        set.insert(Self::PinnedExternalVerifierBinaries);
        match tier {
            VerificationTier::T1NativeBytes => {
                set.insert(Self::PhysicalCpuSilicon);
                set.insert(Self::MicroarchitecturalSideChannels);
            }
            VerificationTier::T1RtlHardware => {
                set.insert(Self::FpgaPlaceRouteBitstreamTooling);
            }
            VerificationTier::T2PortableBytecode => {
                set.insert(Self::HostWasmJitOutsideLeanTcb);
                set.insert(Self::PhysicalCpuSilicon);
            }
            VerificationTier::T3AccelIr => {
                set.insert(Self::PhysicalCpuSilicon);
                set.insert(Self::HostLinuxKernelAndSandbox);
            }
        }
        set
    }
}

impl fmt::Display for ResidualAssumption {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Private-constructor validated non-empty set of [`ResidualAssumption`]s.
/// Intentionally omits `Deserialize` and `Default` so callers cannot construct an empty set.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ValidatedResidualAssumptions {
    assumptions: BTreeSet<ResidualAssumption>,
    #[serde(skip)]
    _sealed: (),
}

impl ValidatedResidualAssumptions {
    /// Construct a validated non-empty set of residual assumptions, failing closed if empty.
    pub fn new(assumptions: BTreeSet<ResidualAssumption>) -> Result<Self, IdentityError> {
        if assumptions.is_empty() {
            return Err(IdentityError::new(
                E_RESIDUAL_ASSUMPTIONS_EMPTY,
                "release dossiers MUST declare a non-empty BTreeSet<ResidualAssumption>",
            ));
        }
        Ok(Self {
            assumptions,
            _sealed: (),
        })
    }

    pub fn assumptions(&self) -> &BTreeSet<ResidualAssumption> {
        &self.assumptions
    }

    pub fn contains(&self, assumption: ResidualAssumption) -> bool {
        self.assumptions.contains(&assumption)
    }

    pub fn to_canonical_json_array(&self) -> Vec<Value> {
        self.assumptions
            .iter()
            .map(|a| Value::String(a.as_str().to_string()))
            .collect()
    }
}

/// Optional mechanized Lean 4.35 specification theorem binding (`MechanizedSpecBinding`)
/// linking a frozen `spec_id` dossier to a pure Lean RFC/math specification theorem pinned
/// by its 64-lowercase-hex `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle hash.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MechanizedSpecBinding {
    pub module: String,
    pub theorem: String,
    pub merkle_pin_hex: String,
}

/// Private-constructor validated [`MechanizedSpecBinding`] (zero `Deserialize`, zero `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ValidatedMechanizedSpecBinding {
    module: String,
    theorem: String,
    merkle_pin_hex: Hex64,
    #[serde(skip)]
    _sealed: (),
}

impl ValidatedMechanizedSpecBinding {
    pub fn module(&self) -> &str {
        &self.module
    }

    pub fn theorem(&self) -> &str {
        &self.theorem
    }

    pub fn merkle_pin_hex(&self) -> &Hex64 {
        &self.merkle_pin_hex
    }

    pub fn to_json_value(&self) -> Value {
        let mut map = Map::new();
        map.insert("merkle_pin_hex".to_string(), Value::String(self.merkle_pin_hex.as_str().to_string()));
        map.insert("module".to_string(), Value::String(self.module.clone()));
        map.insert("theorem".to_string(), Value::String(self.theorem.clone()));
        Value::Object(map)
    }
}

fn is_valid_lean_qualified_ident(raw: &str, allow_prime: bool) -> bool {
    if raw.is_empty() || raw.len() > 256 {
        return false;
    }
    if raw.starts_with('.') || raw.ends_with('.') || raw.contains("..") {
        return false;
    }
    for segment in raw.split('.') {
        if segment.is_empty() {
            return false;
        }
        let mut chars = segment.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        if !(first.is_ascii_alphabetic() || first == '_') {
            return false;
        }
        for ch in chars {
            let ok = ch.is_ascii_alphanumeric() || ch == '_' || (allow_prime && ch == '\'');
            if !ok {
                return false;
            }
        }
    }
    true
}

/// Fail-closed validation of a [`MechanizedSpecBinding`].
///
/// Rejects:
/// - Empty or syntactically invalid Lean `module` or `theorem` identifiers (including path
///   traversal `..`, whitespace, slashes, or empty dot segments).
/// - `merkle_pin_hex` that is not 64 lowercase hex characters or is the all-zero placeholder.
pub fn validate_mechanized_spec_binding(
    binding: &MechanizedSpecBinding,
) -> Result<ValidatedMechanizedSpecBinding, IdentityError> {
    let MechanizedSpecBinding {
        module,
        theorem,
        merkle_pin_hex,
    } = binding;

    if !is_valid_lean_qualified_ident(module, false) {
        return Err(IdentityError::new(
            E_MECHANIZED_SPEC_BINDING_INVALID,
            format!(
                "mechanized_spec_binding.module `{module}` is not a valid Lean module identifier"
            ),
        ));
    }
    if !is_valid_lean_qualified_ident(theorem, true) {
        return Err(IdentityError::new(
            E_MECHANIZED_SPEC_BINDING_INVALID,
            format!(
                "mechanized_spec_binding.theorem `{theorem}` is not a valid Lean declaration identifier"
            ),
        ));
    }
    let parsed_pin = Hex64::parse(merkle_pin_hex).map_err(|_| {
        IdentityError::new(
            E_MECHANIZED_SPEC_BINDING_INVALID,
            format!(
                "mechanized_spec_binding.merkle_pin_hex `{merkle_pin_hex}` must be 64 lowercase hex chars"
            ),
        )
    })?;
    if parsed_pin.as_str() == ALL_ZERO_HEX64 {
        return Err(IdentityError::new(
            E_MECHANIZED_SPEC_BINDING_INVALID,
            "mechanized_spec_binding.merkle_pin_hex cannot be the all-zero placeholder digest",
        ));
    }
    Ok(ValidatedMechanizedSpecBinding {
        module: module.clone(),
        theorem: theorem.clone(),
        merkle_pin_hex: parsed_pin,
        _sealed: (),
    })
}

/// Parse and validate a JSON `mechanized_spec_binding` object fail-closed (rejects unknown fields).
pub fn parse_mechanized_spec_binding_value(
    val: &Value,
) -> Result<ValidatedMechanizedSpecBinding, IdentityError> {
    let obj = val.as_object().ok_or_else(|| {
        IdentityError::new(
            E_MECHANIZED_SPEC_BINDING_INVALID,
            "mechanized_spec_binding must be a JSON object",
        )
    })?;
    for key in obj.keys() {
        if !matches!(key.as_str(), "module" | "theorem" | "merkle_pin_hex") {
            return Err(IdentityError::new(
                E_MECHANIZED_SPEC_BINDING_INVALID,
                format!("unknown field `{key}` in mechanized_spec_binding"),
            ));
        }
    }
    let module = obj
        .get("module")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            IdentityError::new(
                E_MECHANIZED_SPEC_BINDING_INVALID,
                "mechanized_spec_binding.module must be a string",
            )
        })?
        .to_string();
    let theorem = obj
        .get("theorem")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            IdentityError::new(
                E_MECHANIZED_SPEC_BINDING_INVALID,
                "mechanized_spec_binding.theorem must be a string",
            )
        })?
        .to_string();
    let merkle_pin_hex = obj
        .get("merkle_pin_hex")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            IdentityError::new(
                E_MECHANIZED_SPEC_BINDING_INVALID,
                "mechanized_spec_binding.merkle_pin_hex must be a string",
            )
        })?
        .to_string();
    let binding = MechanizedSpecBinding {
        module,
        theorem,
        merkle_pin_hex,
    };
    validate_mechanized_spec_binding(&binding)
}

/// Parse a JSON array of residual assumptions into a deduplicated `BTreeSet<ResidualAssumption>`,
/// rejecting non-arrays, non-strings, unknown assumption tokens, and (when `require_non_empty`)
/// empty sets.
pub fn parse_residual_assumptions_value(
    val: &Value,
    require_non_empty: bool,
) -> Result<BTreeSet<ResidualAssumption>, IdentityError> {
    let arr = val.as_array().ok_or_else(|| {
        IdentityError::new(
            E_RESIDUAL_ASSUMPTION_UNKNOWN,
            "residual_assumptions must be a JSON array of closed ResidualAssumption tokens",
        )
    })?;
    let mut set = BTreeSet::new();
    for item in arr {
        let s = item.as_str().ok_or_else(|| {
            IdentityError::new(
                E_RESIDUAL_ASSUMPTION_UNKNOWN,
                "residual_assumptions elements must be strings",
            )
        })?;
        set.insert(ResidualAssumption::parse_str(s)?);
    }
    if require_non_empty && set.is_empty() {
        return Err(IdentityError::new(
            E_RESIDUAL_ASSUMPTIONS_EMPTY,
            "release dossiers MUST declare a non-empty residual_assumptions set",
        ));
    }
    Ok(set)
}
