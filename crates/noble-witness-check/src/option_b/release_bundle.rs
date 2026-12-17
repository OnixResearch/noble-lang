#![forbid(unsafe_code)]
//! Per-symbol, per-ISA-slice `spec_verified` Release Bundle Admission Gate.
//!
//! Enforces strict consumer-owned release promotion over every exported `(symbol, isa)` slice:
//! 1. Every exported symbol in every native ISA slice MUST independently carry
//!    `VerificationDepth::SpecVerified` + an inhabited non-vacuity entry witness at the exact
//!    signed stack bound (`E_RELEASE_MISSING_SPEC_VERIFIED`).
//! 2. Credit transfer across ISA slices (e.g. `x86_64` -> `aarch64`), ABI profiles, compiled
//!    artifact lowerings, or distinct symbols is strictly forbidden
//!    (`E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN`).
//! 3. Only `ClaimEvidenceTier::RelocatableUniversalNative` evidence is admissible for release
//!    promotion — concrete vector runs, abstract identity-oracle compositions, and fixed-harness
//!    universal proofs fail closed (`E_RELEASE_NON_UNIVERSAL_EVIDENCE`).

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::receipt::VerificationDepth;
use noble_pcc::release::spec_manifest::VerifiedSpecProfileManifest;
use noble_pcc::release::ReleaseReceipt;
use serde::Serialize;

use crate::{werr, WitnessCheckError};
use super::certification::{certify_with_profile, StoreWorldSymbolRequest};

pub const E_RELEASE_MISSING_SPEC_VERIFIED: &str = "E_RELEASE_MISSING_SPEC_VERIFIED";
pub const E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN: &str = "E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN";
pub const E_RELEASE_NON_UNIVERSAL_EVIDENCE: &str = "E_RELEASE_NON_UNIVERSAL_EVIDENCE";

pub const RELEASE_BUNDLE_ADMISSION_SCHEMA: &str = "noble-release-bundle-spec-verified/v1";
pub const RELEASE_BUNDLE_ADMISSION_DOMAIN: &str = "noble-release-bundle-spec-verified-digest/v1";

/// Closed hierarchy of formal proof evidence tiers for shipped release claims.
///
/// Only [`ClaimEvidenceTier::RelocatableUniversalNative`] is admissible for release bundle
/// promotion; all lower tiers fail closed with [`E_RELEASE_NON_UNIVERSAL_EVIDENCE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ClaimEvidenceTier {
    /// Fixed concrete vector executions (e.g., finite sample KAT runs).
    ConcreteVectorRun,
    /// Universal composition over abstract identity oracles (e.g., unlinked `kpkeEnc`/`kpkeDec`).
    AbstractOracleComposition,
    /// Universal input quantification restricted to a fixed-address / fixed-canary ABI harness.
    FixedHarnessUniversal,
    /// Universal all-input, relocatable native machine-code refinement bound to exact bytes.
    RelocatableUniversalNative,
}

impl ClaimEvidenceTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ConcreteVectorRun => "concrete_vector_run",
            Self::AbstractOracleComposition => "abstract_oracle_composition",
            Self::FixedHarnessUniversal => "fixed_harness_universal",
            Self::RelocatableUniversalNative => "relocatable_universal_native",
        }
    }

    pub const fn is_universal_relocatable_native(self) -> bool {
        match self {
            Self::ConcreteVectorRun => false,
            Self::AbstractOracleComposition => false,
            Self::FixedHarnessUniversal => false,
            Self::RelocatableUniversalNative => true,
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, WitnessCheckError> {
        match raw {
            "concrete_vector_run" => Ok(Self::ConcreteVectorRun),
            "abstract_oracle_composition" => Ok(Self::AbstractOracleComposition),
            "fixed_harness_universal" => Ok(Self::FixedHarnessUniversal),
            "relocatable_universal_native" => Ok(Self::RelocatableUniversalNative),
            other => Err(werr(
                E_RELEASE_NON_UNIVERSAL_EVIDENCE,
                format!("unknown ClaimEvidenceTier `{other}`"),
            )),
        }
    }
}

/// Canonical `(isa, symbol_name)` key identifying a single native slice of an exported symbol.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct SymbolSliceKey {
    isa: String,
    symbol_name: String,
}

impl SymbolSliceKey {
    pub fn new(isa: impl Into<String>, symbol_name: impl Into<String>) -> Self {
        Self {
            isa: isa.into(),
            symbol_name: symbol_name.into(),
        }
    }

    pub fn isa(&self) -> &str {
        &self.isa
    }

    pub fn symbol_name(&self) -> &str {
        &self.symbol_name
    }
}

/// Required exported `(symbol, isa)` slice declared by a release package or fat multi-ISA bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseSymbolSliceSpec {
    pub symbol_name: String,
    pub isa: String,
    pub abi_id: String,
    pub spec_id: String,
    pub artifact_blake3: String,
    pub stmt_blake3: String,
    pub stack_bound: u64,
}

/// Consumer-derived per-symbol, per-ISA-slice evidence submitted to the release bundle gate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSliceEvidence {
    pub symbol_name: String,
    pub isa: String,
    pub abi_id: String,
    pub spec_id: String,
    pub artifact_blake3: String,
    pub stmt_blake3: String,
    pub receipt_blake3: String,
    pub max_stack_bytes: u64,
    pub verification_depth: VerificationDepth,
    pub evidence_tier: ClaimEvidenceTier,
    pub nonvacuous_entry_witnessed: bool,
}

impl SymbolSliceEvidence {
    /// Construct a [`SymbolSliceEvidence`] directly from a live consumer-certified
    /// [`ReleaseReceipt`] and its LMS-verified [`VerifiedSpecProfileManifest`].
    pub fn from_certified_receipt(
        symbol_name: impl Into<String>,
        isa: impl Into<String>,
        receipt: &ReleaseReceipt,
        profile: &VerifiedSpecProfileManifest,
        evidence_tier: ClaimEvidenceTier,
        nonvacuous_entry_witnessed: bool,
    ) -> Self {
        Self {
            symbol_name: symbol_name.into(),
            isa: isa.into(),
            abi_id: encode_hex(profile.abi_id()),
            spec_id: encode_hex(profile.spec_id()),
            artifact_blake3: receipt.artifact_blake3().to_string(),
            stmt_blake3: encode_hex(profile.target_theorem_ast_blake3()),
            receipt_blake3: receipt.receipt_blake3().to_string(),
            max_stack_bytes: profile.max_stack_bytes(),
            verification_depth: receipt.verification_depth(),
            evidence_tier,
            nonvacuous_entry_witnessed,
        }
    }
}

/// Sealed per-symbol, per-ISA-slice certification record (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CertifiedReleaseSlice {
    symbol_name: String,
    isa: String,
    abi_id: String,
    spec_id: String,
    artifact_blake3: String,
    stmt_blake3: String,
    receipt_blake3: String,
    max_stack_bytes: u64,
    verification_depth: VerificationDepth,
    evidence_tier: ClaimEvidenceTier,
}

impl CertifiedReleaseSlice {
    pub fn symbol_name(&self) -> &str {
        &self.symbol_name
    }
    pub fn isa(&self) -> &str {
        &self.isa
    }
    pub fn abi_id(&self) -> &str {
        &self.abi_id
    }
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }
    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }
    pub fn stmt_blake3(&self) -> &str {
        &self.stmt_blake3
    }
    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.verification_depth
    }
    pub const fn evidence_tier(&self) -> ClaimEvidenceTier {
        self.evidence_tier
    }
}

/// Sealed release bundle admission verdict (`Serialize` ONLY, ZERO `Deserialize`).
///
/// Constructible SOLELY by [`certify_release_bundle_slices`] (and its `.npkg` wrapper
/// `certify_npkg_store_world_release_bundle`), which statically guarantees every exported
/// `(symbol, isa)` slice achieved `VerificationDepth::SpecVerified` at
/// `ClaimEvidenceTier::RelocatableUniversalNative` with zero cross-slice credit transfer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CertifiedReleaseBundle {
    schema: &'static str,
    bundle_blake3: String,
    all_slices_spec_verified: bool,
    evidence_tier: ClaimEvidenceTier,
    slice_count: usize,
    isa_slices: BTreeSet<String>,
    certified_slices: Vec<CertifiedReleaseSlice>,
    bundle_admission_blake3: String,
}

impl CertifiedReleaseBundle {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub fn bundle_blake3(&self) -> &str {
        &self.bundle_blake3
    }
    pub const fn all_slices_spec_verified(&self) -> bool {
        self.all_slices_spec_verified
    }
    pub const fn evidence_tier(&self) -> ClaimEvidenceTier {
        self.evidence_tier
    }
    pub const fn slice_count(&self) -> usize {
        self.slice_count
    }
    pub fn isa_slices(&self) -> &BTreeSet<String> {
        &self.isa_slices
    }
    pub fn certified_slices(&self) -> &[CertifiedReleaseSlice] {
        &self.certified_slices
    }
    pub fn bundle_admission_blake3(&self) -> &str {
        &self.bundle_admission_blake3
    }
}

fn validate_non_empty_field(value: &str, label: &str, code: &'static str) -> Result<(), WitnessCheckError> {
    if value.trim().is_empty() || value != value.trim() {
        return Err(werr(code, format!("release bundle field `{label}` must be non-empty and trimmed")));
    }
    Ok(())
}

fn compute_release_bundle_admission_blake3(
    bundle_blake3: &str,
    slices: &[CertifiedReleaseSlice],
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(RELEASE_BUNDLE_ADMISSION_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(&(bundle_blake3.len() as u64).to_le_bytes());
    h.update(bundle_blake3.as_bytes());
    h.update(&[0u8]);
    h.update(&(slices.len() as u64).to_le_bytes());
    for slice in slices {
        let CertifiedReleaseSlice {
            ref symbol_name,
            ref isa,
            ref abi_id,
            ref spec_id,
            ref artifact_blake3,
            ref stmt_blake3,
            ref receipt_blake3,
            max_stack_bytes,
            verification_depth,
            evidence_tier,
        } = *slice;
        for field in [
            symbol_name.as_str(),
            isa.as_str(),
            abi_id.as_str(),
            spec_id.as_str(),
            artifact_blake3.as_str(),
            stmt_blake3.as_str(),
            receipt_blake3.as_str(),
            verification_depth.as_str(),
            evidence_tier.as_str(),
        ] {
            h.update(&(field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
            h.update(&[0u8]);
        }
        h.update(&max_stack_bytes.to_le_bytes());
    }
    h.finalize().to_hex().to_string()
}

/// Enforce the per-symbol, per-ISA-slice `spec_verified` release bundle admission gate.
///
/// Fail-closed invariants (ZERO `..` struct wildcards, ZERO catch-all enum arms):
/// 1. Every required `(isa, symbol_name)` slice MUST have its own matching consumer evidence.
/// 2. Any attempt to transfer credit across ISA slices, ABI profiles, artifact lowerings,
///    or duplicate receipts/artifacts across ISAs fails closed with
///    [`E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN`].
/// 3. Any slice with `VerificationDepth::StatementChecked` or `VerificationDepth::CompilationVerified`,
///    missing `nonvacuous_entry_witnessed`, or mismatched `spec_id`/`stmt_blake3`/`stack_bound`
///    fails closed with [`E_RELEASE_MISSING_SPEC_VERIFIED`].
/// 4. Any slice with `ClaimEvidenceTier` below `RelocatableUniversalNative` fails closed with
///    [`E_RELEASE_NON_UNIVERSAL_EVIDENCE`].
pub fn certify_release_bundle_slices(
    bundle_blake3: &str,
    required_slices: &[ReleaseSymbolSliceSpec],
    provided_evidence: &[SymbolSliceEvidence],
) -> Result<CertifiedReleaseBundle, WitnessCheckError> {
    validate_non_empty_field(bundle_blake3, "bundle_blake3", E_RELEASE_MISSING_SPEC_VERIFIED)?;
    if required_slices.is_empty() {
        return Err(werr(
            E_RELEASE_MISSING_SPEC_VERIFIED,
            "release bundle declares zero exported symbol slices",
        ));
    }

    let mut req_map: BTreeMap<SymbolSliceKey, &ReleaseSymbolSliceSpec> = BTreeMap::new();
    for spec in required_slices {
        let ReleaseSymbolSliceSpec {
            ref symbol_name,
            ref isa,
            ref abi_id,
            ref spec_id,
            ref artifact_blake3,
            ref stmt_blake3,
            stack_bound: _,
        } = *spec;
        validate_non_empty_field(symbol_name, "required.symbol_name", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(isa, "required.isa", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(abi_id, "required.abi_id", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(spec_id, "required.spec_id", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(artifact_blake3, "required.artifact_blake3", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(stmt_blake3, "required.stmt_blake3", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        let key = SymbolSliceKey::new(isa.clone(), symbol_name.clone());
        if req_map.insert(key, spec).is_some() {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!("duplicate required slice ({isa}, `{symbol_name}`) in release bundle"),
            ));
        }
    }

    let mut ev_map: BTreeMap<SymbolSliceKey, &SymbolSliceEvidence> = BTreeMap::new();
    let mut ev_by_symbol: BTreeMap<&str, Vec<&SymbolSliceEvidence>> = BTreeMap::new();
    for ev in provided_evidence {
        let SymbolSliceEvidence {
            ref symbol_name,
            ref isa,
            ref abi_id,
            ref spec_id,
            ref artifact_blake3,
            ref stmt_blake3,
            ref receipt_blake3,
            max_stack_bytes: _,
            verification_depth: _,
            evidence_tier: _,
            nonvacuous_entry_witnessed: _,
        } = *ev;
        validate_non_empty_field(symbol_name, "evidence.symbol_name", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(isa, "evidence.isa", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(abi_id, "evidence.abi_id", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(spec_id, "evidence.spec_id", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(artifact_blake3, "evidence.artifact_blake3", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(stmt_blake3, "evidence.stmt_blake3", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        validate_non_empty_field(receipt_blake3, "evidence.receipt_blake3", E_RELEASE_MISSING_SPEC_VERIFIED)?;
        let key = SymbolSliceKey::new(isa.clone(), symbol_name.clone());
        if ev_map.insert(key, ev).is_some() {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!("duplicate evidence supplied for slice ({isa}, `{symbol_name}`)"),
            ));
        }
        ev_by_symbol.entry(symbol_name.as_str()).or_default().push(ev);
    }

    // Reject extra/unmatched evidence targeting a different ISA slice or unknown symbol.
    for (ev_key, ev) in &ev_map {
        if !req_map.contains_key(ev_key) {
            let symbol_exists_in_other_isa = req_map
                .keys()
                .any(|rk| rk.symbol_name() == ev.symbol_name && rk.isa() != ev.isa);
            if symbol_exists_in_other_isa {
                return Err(werr(
                    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                    format!(
                        "evidence for `{}` targets ISA `{}` which is not the required slice ISA",
                        ev.symbol_name, ev.isa
                    ),
                ));
            }
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!(
                    "unexpected extra evidence entry for unexported slice ({}, `{}`)",
                    ev.isa, ev.symbol_name
                ),
            ));
        }
    }

    let mut seen_receipt_owners: BTreeMap<&str, &SymbolSliceKey> = BTreeMap::new();
    let mut seen_artifact_isa: BTreeMap<&str, &str> = BTreeMap::new();
    let mut isa_slices = BTreeSet::new();
    let mut certified_slices = Vec::with_capacity(req_map.len());

    for (key, req) in &req_map {
        let ReleaseSymbolSliceSpec {
            symbol_name: ref req_symbol,
            isa: ref req_isa,
            abi_id: ref req_abi,
            spec_id: ref req_spec,
            artifact_blake3: ref req_art,
            stmt_blake3: ref req_stmt,
            stack_bound: req_stack,
        } = **req;

        let Some(ev) = ev_map.get(key) else {
            if let Some(other_evs) = ev_by_symbol.get(req_symbol.as_str()) {
                if let Some(donor) = other_evs.iter().find(|cand| cand.isa != *req_isa) {
                    return Err(werr(
                        E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                        format!(
                            "symbol `{req_symbol}` requires ISA slice `{req_isa}`, cannot credit evidence from ISA `{}`",
                            donor.isa
                        ),
                    ));
                }
            }
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("missing spec_verified evidence for slice ({req_isa}, `{req_symbol}`)"),
            ));
        };

        let SymbolSliceEvidence {
            symbol_name: ref ev_symbol,
            isa: ref ev_isa,
            abi_id: ref ev_abi,
            spec_id: ref ev_spec,
            artifact_blake3: ref ev_art,
            stmt_blake3: ref ev_stmt,
            receipt_blake3: ref ev_rcpt,
            max_stack_bytes: ev_stack,
            verification_depth: ev_depth,
            evidence_tier: ev_tier,
            nonvacuous_entry_witnessed: ev_nonvacuous,
        } = **ev;

        if ev_symbol != req_symbol || ev_isa != req_isa || ev_abi != req_abi || ev_art != req_art {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!(
                    "cross-slice/cross-lowering mismatch for ({req_isa}, `{req_symbol}`): evidence targets ({ev_isa}, `{ev_symbol}`, abi={ev_abi}, artifact={ev_art})"
                ),
            ));
        }

        if let Some(prev_key) = seen_receipt_owners.insert(ev_rcpt.as_str(), key) {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!(
                    "receipt `{ev_rcpt}` reused across distinct slices ({}, `{}`) and ({req_isa}, `{req_symbol}`)",
                    prev_key.isa(),
                    prev_key.symbol_name()
                ),
            ));
        }
        if let Some(prev_isa) = seen_artifact_isa.insert(ev_art.as_str(), req_isa.as_str()) {
            if prev_isa != req_isa.as_str() {
                return Err(werr(
                    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                    format!(
                        "artifact `{ev_art}` cannot be credited across distinct ISA slices `{prev_isa}` and `{req_isa}`"
                    ),
                ));
            }
        }

        match ev_depth {
            VerificationDepth::SpecVerified => {}
            VerificationDepth::CompilationVerified => {
                return Err(werr(
                    E_RELEASE_MISSING_SPEC_VERIFIED,
                    format!(
                        "slice ({req_isa}, `{req_symbol}`) has only `compilation_verified` depth; release bundle requires `spec_verified`"
                    ),
                ));
            }
            VerificationDepth::StatementChecked => {
                return Err(werr(
                    E_RELEASE_MISSING_SPEC_VERIFIED,
                    format!(
                        "slice ({req_isa}, `{req_symbol}`) has only `statement_checked` depth; release bundle requires `spec_verified`"
                    ),
                ));
            }
        }

        if !ev_nonvacuous {
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("slice ({req_isa}, `{req_symbol}`) lacks a non-vacuity entry witness"),
            ));
        }

        if ev_spec != req_spec || ev_stmt != req_stmt || ev_stack != req_stack {
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!(
                    "slice ({req_isa}, `{req_symbol}`) spec/statement/stack binding disagrees with release contract"
                ),
            ));
        }

        match ev_tier {
            ClaimEvidenceTier::RelocatableUniversalNative => {}
            ClaimEvidenceTier::ConcreteVectorRun => {
                return Err(werr(
                    E_RELEASE_NON_UNIVERSAL_EVIDENCE,
                    format!(
                        "slice ({req_isa}, `{req_symbol}`) has `concrete_vector_run` evidence; release bundle requires `relocatable_universal_native`"
                    ),
                ));
            }
            ClaimEvidenceTier::AbstractOracleComposition => {
                return Err(werr(
                    E_RELEASE_NON_UNIVERSAL_EVIDENCE,
                    format!(
                        "slice ({req_isa}, `{req_symbol}`) has `abstract_oracle_composition` evidence; release bundle requires `relocatable_universal_native`"
                    ),
                ));
            }
            ClaimEvidenceTier::FixedHarnessUniversal => {
                return Err(werr(
                    E_RELEASE_NON_UNIVERSAL_EVIDENCE,
                    format!(
                        "slice ({req_isa}, `{req_symbol}`) has `fixed_harness_universal` evidence; release bundle requires `relocatable_universal_native`"
                    ),
                ));
            }
        }

        isa_slices.insert(req_isa.clone());
        certified_slices.push(CertifiedReleaseSlice {
            symbol_name: req_symbol.clone(),
            isa: req_isa.clone(),
            abi_id: req_abi.clone(),
            spec_id: req_spec.clone(),
            artifact_blake3: req_art.clone(),
            stmt_blake3: req_stmt.clone(),
            receipt_blake3: ev_rcpt.clone(),
            max_stack_bytes: ev_stack,
            verification_depth: ev_depth,
            evidence_tier: ev_tier,
        });
    }

    let bundle_admission_blake3 = compute_release_bundle_admission_blake3(bundle_blake3, &certified_slices);
    Ok(CertifiedReleaseBundle {
        schema: RELEASE_BUNDLE_ADMISSION_SCHEMA,
        bundle_blake3: bundle_blake3.to_string(),
        all_slices_spec_verified: true,
        evidence_tier: ClaimEvidenceTier::RelocatableUniversalNative,
        slice_count: certified_slices.len(),
        isa_slices,
        certified_slices,
        bundle_admission_blake3,
    })
}


/// Guard helper for [`super::certification::certify_npkg_store_world`].
pub(super) fn check_symbol_isa_matches_package(
    pkg_isa: Option<&str>,
    sym_name: &str,
    sym_isa: &str,
) -> Result<(), WitnessCheckError> {
    if let Some(expected) = pkg_isa {
        if sym_isa != expected {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!("symbol `{sym_name}` ISA `{sym_isa}` disagrees with verified package target_isa `{expected}`"),
            ));
        }
    }
    Ok(())
}

/// Guard helper enforcing required `spec_verified` depth when requested.
pub(super) fn check_required_spec_depth(
    require_spec_verified: bool,
    sym_name: &str,
    depth: VerificationDepth,
) -> Result<(), WitnessCheckError> {
    if require_spec_verified {
        match depth {
            VerificationDepth::SpecVerified => {}
            VerificationDepth::CompilationVerified | VerificationDepth::StatementChecked => {
                return Err(werr(
                    E_RELEASE_MISSING_SPEC_VERIFIED,
                    format!("symbol `{sym_name}` achieved `{}` instead of required `spec_verified`", depth.as_str()),
                ));
            }
        }
    }
    Ok(())
}

/// Consumer-supplied per-symbol, per-ISA-slice request for strict release bundle admission.
pub struct ReleaseBundleSymbolRequest<'a> {
    pub symbol_request: StoreWorldSymbolRequest<'a>,
    pub target_isa: &'a str,
    pub evidence_tier: ClaimEvidenceTier,
}

/// Strict per-symbol, per-ISA-slice `spec_verified` release bundle certification over a verified
/// `.npkg` witness.
///
/// Rejects:
/// - Any symbol lacking consumer-derived `VerificationDepth::SpecVerified`
///   (`E_RELEASE_MISSING_SPEC_VERIFIED`),
/// - Any attempt to credit proof evidence across ISA slices or mismatched symbol/ABI/artifact
///   bindings (`E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN`),
/// - Any evidence tier weaker than `ClaimEvidenceTier::RelocatableUniversalNative`
///   (`E_RELEASE_NON_UNIVERSAL_EVIDENCE`).
pub fn certify_npkg_store_world_release_bundle(
    pkg: &crate::VerifiedNpkgWitness,
    consumers: &BTreeMap<SymbolSliceKey, ReleaseBundleSymbolRequest<'_>>,
) -> Result<CertifiedReleaseBundle, WitnessCheckError> {
    let bundle = pkg.symbol_receipts().ok_or_else(|| {
        werr(
            E_RELEASE_MISSING_SPEC_VERIFIED,
            "release bundle requires signed per-symbol receipts for every exported symbol",
        )
    })?;
    let count = pkg.exported_symbol_count();
    if count == 0
        || count != bundle.symbols().len()
        || !bundle.all_exported_symbols_bound()
        || count != pkg.authenticated_symbol_count()
    {
        return Err(werr(
            E_RELEASE_MISSING_SPEC_VERIFIED,
            "release bundle symbol receipt coverage is incomplete",
        ));
    }

    let entries: BTreeMap<_, _> = bundle
        .symbols()
        .iter()
        .map(|s| (s.symbol_name(), s))
        .collect();
    let mut required_slices = Vec::with_capacity(count);
    let mut provided_evidence = Vec::with_capacity(count);

    for symbol in pkg.symbols() {
        let sym_name = symbol.name();
        let sym_isa = symbol.isa();
        if let Some(pkg_isa) = pkg.target_isa() {
            if sym_isa != pkg_isa {
                return Err(werr(
                    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                    format!(
                        "symbol `{sym_name}` ISA `{sym_isa}` disagrees with verified package target_isa `{pkg_isa}`"
                    ),
                ));
            }
        }
        let entry = entries.get(sym_name).ok_or_else(|| {
            werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("missing packaged receipt entry for `{sym_name}` on ISA `{sym_isa}`"),
            )
        })?;
        let key = SymbolSliceKey::new(sym_isa, sym_name);
        let Some(input) = consumers.get(&key) else {
            if let Some(other_key) = consumers
                .keys()
                .find(|k| k.symbol_name() == sym_name && k.isa() != sym_isa)
            {
                return Err(werr(
                    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                    format!(
                        "symbol `{sym_name}` requires ISA `{sym_isa}`, cannot credit consumer input for ISA `{}`",
                        other_key.isa()
                    ),
                ));
            }
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("missing consumer certification input for ({sym_isa}, `{sym_name}`)"),
            ));
        };

        let ReleaseBundleSymbolRequest {
            ref symbol_request,
            target_isa,
            evidence_tier,
        } = *input;
        if target_isa != sym_isa {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!(
                    "consumer target_isa `{target_isa}` disagrees with packaged symbol `{sym_name}` ISA `{sym_isa}`"
                ),
            ));
        }
        if !evidence_tier.is_universal_relocatable_native() {
            return Err(werr(
                E_RELEASE_NON_UNIVERSAL_EVIDENCE,
                format!(
                    "slice ({sym_isa}, `{sym_name}`) claims `{}`; release admission requires `relocatable_universal_native`",
                    evidence_tier.as_str()
                ),
            ));
        }

        let req = &symbol_request.request;
        if !req.require_spec_verified || req.spec_ast_blake3.is_none() {
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!(
                    "slice ({sym_isa}, `{sym_name}`) must set require_spec_verified=true with a pinned behavioral spec digest"
                ),
            ));
        }
        if symbol.slice_blake3() != req.expected_artifact_blake3
            || entry.artifact_blake3() != symbol.slice_blake3()
            || entry.size_bytes() != req.artifact_len
            || usize::try_from(symbol.size()).ok() != Some(req.artifact_len)
        {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!("slice ({sym_isa}, `{sym_name}`) artifact bytes disagree with consumer request"),
            ));
        }

        let (receipt, profile) = certify_with_profile(req, symbol_request.nonvacuous_theorem)?;
        if entry.receipt_blake3() != receipt.receipt_blake3()
            || entry.claim_id() != receipt.claim_id()
            || entry.spec_id() != encode_hex(profile.spec_id())
            || entry.abi_id() != encode_hex(profile.abi_id())
            || entry.abi_id() != pkg.abi_id()
            || pkg.contract_id() != encode_hex(profile.contract_id())
            || entry.stmt_blake3() != encode_hex(profile.target_theorem_ast_blake3())
            || u64::from(symbol.stack_bound()) != profile.max_stack_bytes()
        {
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("slice ({sym_isa}, `{sym_name}`) receipt/profile binding disagrees with packaged symbol"),
            ));
        }

        required_slices.push(ReleaseSymbolSliceSpec {
            symbol_name: sym_name.to_string(),
            isa: sym_isa.to_string(),
            abi_id: entry.abi_id().to_string(),
            spec_id: entry.spec_id().to_string(),
            artifact_blake3: symbol.slice_blake3().to_string(),
            stmt_blake3: entry.stmt_blake3().to_string(),
            stack_bound: u64::from(symbol.stack_bound()),
        });
        provided_evidence.push(SymbolSliceEvidence::from_certified_receipt(
            sym_name,
            sym_isa,
            &receipt,
            &profile,
            evidence_tier,
            true,
        ));
    }

    if consumers.len() != count {
        for key in consumers.keys() {
            let matched = pkg
                .symbols()
                .iter()
                .any(|s| s.name() == key.symbol_name() && s.isa() == key.isa());
            if !matched {
                let same_sym_other_isa = pkg
                    .symbols()
                    .iter()
                    .any(|s| s.name() == key.symbol_name() && s.isa() != key.isa());
                if same_sym_other_isa {
                    return Err(werr(
                        E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                        format!(
                            "unexpected consumer input for `{}` targeting non-matching ISA `{}`",
                            key.symbol_name(),
                            key.isa()
                        ),
                    ));
                }
                return Err(werr(
                    E_RELEASE_MISSING_SPEC_VERIFIED,
                    format!(
                        "unexpected extra consumer input for unexported slice ({}, `{}`)",
                        key.isa(),
                        key.symbol_name()
                    ),
                ));
            }
        }
    }

    certify_release_bundle_slices(pkg.npkg_blake3(), &required_slices, &provided_evidence)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex_tag(label: &str) -> String {
        blake3::hash(label.as_bytes()).to_hex().to_string()
    }

    fn mk_slice_pair(
        sym: &str,
        isa: &str,
        depth: VerificationDepth,
        tier: ClaimEvidenceTier,
    ) -> (ReleaseSymbolSliceSpec, SymbolSliceEvidence) {
        let abi_id = hex_tag(&format!("abi:{isa}"));
        let spec_id = hex_tag(&format!("spec:{sym}"));
        let artifact_blake3 = hex_tag(&format!("art:{isa}:{sym}"));
        let stmt_blake3 = hex_tag(&format!("stmt:{isa}:{sym}"));
        let receipt_blake3 = hex_tag(&format!("rcpt:{isa}:{sym}"));
        let req = ReleaseSymbolSliceSpec {
            symbol_name: sym.to_string(),
            isa: isa.to_string(),
            abi_id: abi_id.clone(),
            spec_id: spec_id.clone(),
            artifact_blake3: artifact_blake3.clone(),
            stmt_blake3: stmt_blake3.clone(),
            stack_bound: 1032,
        };
        let ev = SymbolSliceEvidence {
            symbol_name: sym.to_string(),
            isa: isa.to_string(),
            abi_id,
            spec_id,
            artifact_blake3,
            stmt_blake3,
            receipt_blake3,
            max_stack_bytes: 1032,
            verification_depth: depth,
            evidence_tier: tier,
            nonvacuous_entry_witnessed: true,
        };
        (req, ev)
    }

    #[test]
    fn release_bundle_accepts_full_14_symbol_dual_isa_spec_verified_universal_native() {
        let syms = [
            "noble_blake3_compress",
            "noble_chacha20_block",
            "noble_poly1305_mac",
            "noble_aead_seal",
            "noble_aead_open",
            "noble_sha3_256",
            "noble_shake256",
            "noble_mlkem1024_ntt",
            "noble_mlkem1024_ct_select",
            "noble_mlkem1024_decaps",
            "noble_mldsa87_ntt",
            "noble_mldsa87_verify_gate",
            "noble_mldsa87_verify",
            "noble_lms_ct_root_eq",
        ];
        let mut reqs = Vec::new();
        let mut evs = Vec::new();
        for isa in ["x86_64", "aarch64"] {
            for sym in syms {
                let (r, e) = mk_slice_pair(
                    sym,
                    isa,
                    VerificationDepth::SpecVerified,
                    ClaimEvidenceTier::RelocatableUniversalNative,
                );
                reqs.push(r);
                evs.push(e);
            }
        }
        let bundle = certify_release_bundle_slices(&hex_tag("bundle:fat-crypto"), &reqs, &evs)
            .expect("all 28 slices spec_verified + relocatable_universal_native must pass");
        assert!(bundle.all_slices_spec_verified());
        assert_eq!(bundle.slice_count(), 28);
        assert_eq!(bundle.evidence_tier(), ClaimEvidenceTier::RelocatableUniversalNative);
        assert!(bundle.isa_slices().contains("x86_64"));
        assert!(bundle.isa_slices().contains("aarch64"));
    }

    #[test]
    fn release_bundle_rejects_13_of_14_spec_verified_plus_1_compilation_verified() {
        let mut reqs = Vec::new();
        let mut evs = Vec::new();
        for idx in 0..14 {
            let sym = format!("sym_{idx:02}");
            let depth = if idx == 13 {
                VerificationDepth::CompilationVerified
            } else {
                VerificationDepth::SpecVerified
            };
            let (r, e) = mk_slice_pair(&sym, "x86_64", depth, ClaimEvidenceTier::RelocatableUniversalNative);
            reqs.push(r);
            evs.push(e);
        }
        let err = certify_release_bundle_slices(&hex_tag("bundle:13of14"), &reqs, &evs)
            .expect_err("13/14 spec_verified + 1 compilation_verified must fail closed");
        assert_eq!(err.code, E_RELEASE_MISSING_SPEC_VERIFIED);
    }

    #[test]
    fn release_bundle_rejects_x86_to_arm64_cross_slice_credit_transfer() {
        let (req_x86, ev_x86) = mk_slice_pair(
            "noble_aead_seal",
            "x86_64",
            VerificationDepth::SpecVerified,
            ClaimEvidenceTier::RelocatableUniversalNative,
        );
        let (req_arm, _ev_arm) = mk_slice_pair(
            "noble_aead_seal",
            "aarch64",
            VerificationDepth::SpecVerified,
            ClaimEvidenceTier::RelocatableUniversalNative,
        );
        // Case 1: Only x86_64 evidence supplied when aarch64 slice is also required.
        let err_missing_arm = certify_release_bundle_slices(
            &hex_tag("bundle:x86-only"),
            &[req_x86.clone(), req_arm.clone()],
            &[ev_x86.clone()],
        )
        .expect_err("x86_64 evidence must not credit aarch64 slice");
        assert_eq!(err_missing_arm.code, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN);

        // Case 2: Forged aarch64 evidence reusing the x86_64 receipt_blake3 / artifact_blake3.
        let mut cloned_arm = ev_x86.clone();
        cloned_arm.isa = "aarch64".to_string();
        cloned_arm.abi_id = req_arm.abi_id.clone();
        cloned_arm.artifact_blake3 = req_arm.artifact_blake3.clone();
        cloned_arm.stmt_blake3 = req_arm.stmt_blake3.clone();
        let err_reused_rcpt = certify_release_bundle_slices(
            &hex_tag("bundle:reused-rcpt"),
            &[req_x86, req_arm],
            &[ev_x86, cloned_arm],
        )
        .expect_err("reused receipt across ISAs must fail closed");
        assert_eq!(err_reused_rcpt.code, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN);
    }

    #[test]
    fn release_bundle_rejects_non_universal_evidence_tiers() {
        for bad_tier in [
            ClaimEvidenceTier::ConcreteVectorRun,
            ClaimEvidenceTier::AbstractOracleComposition,
            ClaimEvidenceTier::FixedHarnessUniversal,
        ] {
            assert!(!bad_tier.is_universal_relocatable_native());
            let (req, ev) = mk_slice_pair("noble_mlkem_decaps", "x86_64", VerificationDepth::SpecVerified, bad_tier);
            let err = certify_release_bundle_slices(&hex_tag("bundle:tier"), &[req], &[ev])
                .expect_err("non-universal evidence tier must fail closed");
            assert_eq!(err.code, E_RELEASE_NON_UNIVERSAL_EVIDENCE);
        }
        assert!(ClaimEvidenceTier::RelocatableUniversalNative.is_universal_relocatable_native());
    }
}
