#![forbid(unsafe_code)]
//! Closed Claim Registry separating formal proof kinds, observation models, and provenance.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use noble_pcc_elf_core::optb_stmt_core::{
    core_residual_assumption_bit, parse_core_residual_assumption, validate_residual_assumption_mask,
    CoreResidualAssumption, OptBStmtCoreError,
};
use noble_pcc_elf_core::receipt_admit_core::{
    validate_claim_registry_join_pair, ClaimJoinPairError, ClaimJoinPairInput, CoreClaimKind,
    CoreClaimProvenance,
};

pub const CLAIM_RECORD_DOMAIN: &str = "noble-claim-record/v2";
pub const E_CLAIM_ID_MISMATCH: &str = "E_CLAIM_ID_MISMATCH";
pub const E_CLAIM_MISSING_DEPENDENCY: &str = "E_CLAIM_MISSING_DEPENDENCY";
pub const E_CLAIM_CYCLE_DETECTED: &str = "E_CLAIM_CYCLE_DETECTED";
pub const E_CLAIM_MISSING_BYTE_REFINEMENT: &str = "E_CLAIM_MISSING_BYTE_REFINEMENT";
pub const E_CLAIM_MISSING_SOURCE_PROPERTY: &str = "E_CLAIM_MISSING_SOURCE_PROPERTY";
pub const E_CLAIM_METADATA_MISMATCH: &str = "E_CLAIM_METADATA_MISMATCH";
pub const E_CLAIM_MISSING_COMPOSITION_THEOREM: &str = "E_CLAIM_MISSING_COMPOSITION_THEOREM";
pub const E_CLAIM_ASSUMPTION_MISMATCH: &str = "E_CLAIM_ASSUMPTION_MISMATCH";
pub const E_CLAIM_PROVENANCE_BINDING_MISMATCH: &str = "E_CLAIM_PROVENANCE_BINDING_MISMATCH";
pub const E_CLAIM_RESIDUAL_ASSUMPTIONS_EMPTY: &str = "E_CLAIM_RESIDUAL_ASSUMPTIONS_EMPTY";
pub const E_CLAIM_RESIDUAL_ASSUMPTION_UNKNOWN: &str = "E_CLAIM_RESIDUAL_ASSUMPTION_UNKNOWN";

pub type ResidualAssumption = CoreResidualAssumption;

/// Private-constructor validated non-empty set of closed [`ResidualAssumption`]s (zero `Deserialize`/`Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedClaimResidualAssumptions { mask: u8, assumptions: Vec<ResidualAssumption> }

impl ValidatedClaimResidualAssumptions {
    pub fn parse_strict(raw: &[String]) -> Result<Self, ClaimRegistryError> {
        let (mut mask, mut assumptions) = (0u8, Vec::with_capacity(raw.len()));
        for token in raw {
            let parsed = parse_core_residual_assumption(token.as_bytes()).ok_or_else(|| {
                ClaimRegistryError::new(E_CLAIM_RESIDUAL_ASSUMPTION_UNKNOWN, format!("unrecognized ResidualAssumption `{token}`"))
            })?;
            let bit = core_residual_assumption_bit(parsed);
            if (mask & bit) == 0 { mask |= bit; assumptions.push(parsed); }
        }
        let validated_mask = validate_residual_assumption_mask(mask).map_err(|err| match err {
            OptBStmtCoreError::ResidualAssumptionsEmpty => ClaimRegistryError::new(E_CLAIM_RESIDUAL_ASSUMPTIONS_EMPTY, "release claim requires non-empty ResidualAssumption set"),
            OptBStmtCoreError::ResidualAssumptionUnknown | OptBStmtCoreError::InvalidIdentifier
            | OptBStmtCoreError::LinkedCompanionForbidden | OptBStmtCoreError::LinkedContractMismatch
            | OptBStmtCoreError::LinkedCalleeSubstitution | OptBStmtCoreError::LinkedStackBudgetExceeded
            | OptBStmtCoreError::RegAllocLinkedQuarantined | OptBStmtCoreError::MissingArtifactByteDef
            | OptBStmtCoreError::ForbiddenAxiom | OptBStmtCoreError::MissingAxiomPin
            | OptBStmtCoreError::MissingRequiredBaseDecl | OptBStmtCoreError::PinnedDigestMismatch
            | OptBStmtCoreError::UnpinnedProtectedNamespaceDecl | OptBStmtCoreError::DagEdgeSliceMismatch
            | OptBStmtCoreError::DagRankBufTooShort | OptBStmtCoreError::DagNodeOutOfBounds
            | OptBStmtCoreError::DagCycleDetected | OptBStmtCoreError::DagDepthExceeded
            | OptBStmtCoreError::AxiomSliceMismatch => ClaimRegistryError::new(E_CLAIM_RESIDUAL_ASSUMPTION_UNKNOWN, "invalid residual assumption bitmask"),
        })?;
        Ok(Self { mask: validated_mask, assumptions })
    }
    pub const fn mask(&self) -> u8 { self.mask }
    pub fn as_slice(&self) -> &[ResidualAssumption] { &self.assumptions }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRegistryError { pub code: String, pub message: String }
impl ClaimRegistryError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self { Self { code: code.to_string(), message: message.into() } }
}
impl fmt::Display for ClaimRegistryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) }
}
impl std::error::Error for ClaimRegistryError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimKind { ModelTheorem, SourceProperty, ByteRefinement, ImageComposition, ObservedRun }
impl ClaimKind {
    pub fn tag(self) -> &'static str {
        match self {
            Self::ModelTheorem => "ModelTheorem", Self::SourceProperty => "SourceProperty",
            Self::ByteRefinement => "ByteRefinement", Self::ImageComposition => "ImageComposition",
            Self::ObservedRun => "ObservedRun",
        }
    }
    pub fn all() -> [Self; 5] { [Self::ModelTheorem, Self::SourceProperty, Self::ByteRefinement, Self::ImageComposition, Self::ObservedRun] }
    const fn to_core(self) -> CoreClaimKind {
        match self {
            Self::ModelTheorem => CoreClaimKind::ModelTheorem, Self::SourceProperty => CoreClaimKind::SourceProperty,
            Self::ByteRefinement => CoreClaimKind::ByteRefinement, Self::ImageComposition => CoreClaimKind::ImageComposition,
            Self::ObservedRun => CoreClaimKind::ObservedRun,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimProvenance { DeclarativeDisplayOnly, CheckerReplayed }
impl ClaimProvenance {
    pub fn tag(self) -> &'static str {
        match self { Self::DeclarativeDisplayOnly => "declarative-display-only", Self::CheckerReplayed => "checker-replayed" }
    }
    const fn to_core(self) -> CoreClaimProvenance {
        match self { Self::DeclarativeDisplayOnly => CoreClaimProvenance::DeclarativeDisplayOnly, Self::CheckerReplayed => CoreClaimProvenance::CheckerReplayed }
    }
    const fn from_core(p: CoreClaimProvenance) -> Self {
        match p { CoreClaimProvenance::DeclarativeDisplayOnly => Self::DeclarativeDisplayOnly, CoreClaimProvenance::CheckerReplayed => Self::CheckerReplayed }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClaimKindCounts {
    pub total: usize, pub model_theorem: usize, pub source_property: usize,
    pub byte_refinement: usize, pub image_composition: usize, pub observed_run: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRecord {
    pub claim_id: [u8; 32], pub kind: ClaimKind, pub proposition: String, pub artifact_blake3: [u8; 32],
    pub entry_symbol: String, pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32], pub observation_model: String, pub composition_theorem: Option<String>,
    pub assumptions: Vec<String>, pub checker_closure: String, pub dependencies: Vec<[u8; 32]>,
}

fn update_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes()); h.update(s.as_bytes());
}

pub fn compute_claim_id(record: &ClaimRecord) -> [u8; 32] {
    let ClaimRecord {
        claim_id: _, kind, proposition, artifact_blake3, entry_symbol, spec_id, contract_id, abi_id,
        canonical_ssa_blake3, observation_model, composition_theorem, assumptions, checker_closure, dependencies,
    } = record;
    let mut h = blake3::Hasher::new();
    h.update(CLAIM_RECORD_DOMAIN.as_bytes()); h.update(&[0u8]);
    update_len_prefixed_str(&mut h, kind.tag());
    update_len_prefixed_str(&mut h, proposition);
    h.update(artifact_blake3);
    update_len_prefixed_str(&mut h, entry_symbol);
    for b in [spec_id, contract_id, abi_id, canonical_ssa_blake3] { h.update(b); }
    update_len_prefixed_str(&mut h, observation_model);
    match composition_theorem {
        Some(thm) => { h.update(&[1u8]); update_len_prefixed_str(&mut h, thm); }
        None => { h.update(&[0u8]); }
    }
    h.update(&(assumptions.len() as u64).to_le_bytes());
    for a in assumptions { update_len_prefixed_str(&mut h, a); }
    update_len_prefixed_str(&mut h, checker_closure);
    h.update(&(dependencies.len() as u64).to_le_bytes());
    for dep in dependencies { h.update(dep); }
    *h.finalize().as_bytes()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinedKernelClaim {
    pub source_property_claim_id: [u8; 32], pub byte_refinement_claim_id: [u8; 32],
    pub entry_symbol: String, pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32], pub artifact_blake3: [u8; 32],
    pub source_observation_model: String, pub target_observation_model: String,
    pub composition_theorem: String, pub provenance: ClaimProvenance,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RegisteredClaim { record: ClaimRecord, provenance: ClaimProvenance }

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimRegistry { records: BTreeMap<[u8; 32], RegisteredClaim> }

impl ClaimRegistry {
    pub fn new() -> Self { Self { records: BTreeMap::new() } }
    pub fn len(&self) -> usize { self.records.len() }
    pub fn is_empty(&self) -> bool { self.records.is_empty() }
    pub fn get(&self, claim_id: &[u8; 32]) -> Option<&ClaimRecord> { self.records.get(claim_id).map(|e| &e.record) }
    pub fn provenance(&self, claim_id: &[u8; 32]) -> Option<ClaimProvenance> { self.records.get(claim_id).map(|e| e.provenance) }

    pub fn kind_counts(&self) -> ClaimKindCounts {
        let mut c = ClaimKindCounts { total: self.records.len(), model_theorem: 0, source_property: 0, byte_refinement: 0, image_composition: 0, observed_run: 0 };
        for e in self.records.values() {
            let slot = match e.record.kind {
                ClaimKind::ModelTheorem => &mut c.model_theorem, ClaimKind::SourceProperty => &mut c.source_property,
                ClaimKind::ByteRefinement => &mut c.byte_refinement, ClaimKind::ImageComposition => &mut c.image_composition,
                ClaimKind::ObservedRun => &mut c.observed_run,
            };
            *slot = slot.saturating_add(1);
        }
        c
    }

    fn insert_validated(&mut self, record: ClaimRecord, provenance: ClaimProvenance) -> Result<(), ClaimRegistryError> {
        if record.claim_id != compute_claim_id(&record) {
            return Err(ClaimRegistryError::new(E_CLAIM_ID_MISMATCH, "ClaimRecord.claim_id does not match canonical BLAKE3 digest"));
        }
        for dep in &record.dependencies {
            if *dep == record.claim_id { return Err(ClaimRegistryError::new(E_CLAIM_CYCLE_DETECTED, "ClaimRecord depends on itself")); }
            if !self.records.contains_key(dep) { return Err(ClaimRegistryError::new(E_CLAIM_MISSING_DEPENDENCY, "ClaimRecord references unregistered dependency")); }
        }
        let (mut stack, mut visited) = (record.dependencies.clone(), BTreeSet::new());
        while let Some(curr) = stack.pop() {
            if curr == record.claim_id { return Err(ClaimRegistryError::new(E_CLAIM_CYCLE_DETECTED, "ClaimRecord dependency graph contains a cycle")); }
            if visited.insert(curr) {
                if let Some(node) = self.records.get(&curr) { stack.extend(node.record.dependencies.iter().copied()); }
            }
        }
        self.records.insert(record.claim_id, RegisteredClaim { record, provenance });
        Ok(())
    }

    pub fn register_declarative(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> { self.insert_validated(record, ClaimProvenance::DeclarativeDisplayOnly) }
    pub fn register(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> { self.register_declarative(record) }

    pub fn require_release_kernel(&self, spec_id: [u8; 32], contract_id: [u8; 32], canonical_ssa_blake3: [u8; 32], artifact_blake3: [u8; 32]) -> Result<JoinedKernelClaim, ClaimRegistryError> {
        let byte_refs: Vec<&RegisteredClaim> = self.records.values().filter(|e| {
            let r = &e.record;
            r.kind == ClaimKind::ByteRefinement && r.spec_id == spec_id && r.contract_id == contract_id
                && r.canonical_ssa_blake3 == canonical_ssa_blake3 && r.artifact_blake3 == artifact_blake3
        }).collect();
        if byte_refs.is_empty() { return Err(ClaimRegistryError::new(E_CLAIM_MISSING_BYTE_REFINEMENT, "no matching ByteRefinement found")); }
        let source_props: Vec<&RegisteredClaim> = self.records.values().filter(|e| {
            let r = &e.record;
            r.kind == ClaimKind::SourceProperty && r.spec_id == spec_id && r.contract_id == contract_id && r.canonical_ssa_blake3 == canonical_ssa_blake3
        }).collect();
        if source_props.is_empty() { return Err(ClaimRegistryError::new(E_CLAIM_MISSING_SOURCE_PROPERTY, "no matching SourceProperty found")); }
        let (mut metadata_matched, mut theorem_matched, mut fallback) = (false, false, None);
        for br_e in &byte_refs {
            let br = &br_e.record;
            let comp_thm = br.composition_theorem.as_deref().map(str::trim).filter(|s| !s.is_empty());
            for sp_e in &source_props {
                let sp = &sp_e.record;
                let pair_in = ClaimJoinPairInput {
                    br_kind: br.kind.to_core(), sp_kind: sp.kind.to_core(), target_spec_id: spec_id, target_contract_id: contract_id,
                    target_canonical_ssa_blake3: canonical_ssa_blake3, target_artifact_blake3: artifact_blake3,
                    br_spec_id: br.spec_id, br_contract_id: br.contract_id, br_canonical_ssa_blake3: br.canonical_ssa_blake3, br_artifact_blake3: br.artifact_blake3,
                    sp_spec_id: sp.spec_id, sp_contract_id: sp.contract_id, sp_canonical_ssa_blake3: sp.canonical_ssa_blake3,
                    br_abi_id: br.abi_id, sp_abi_id: sp.abi_id, entry_symbol_matches: br.entry_symbol == sp.entry_symbol,
                    sp_observation_model_nonempty: !sp.observation_model.trim().is_empty(), br_observation_model_nonempty: !br.observation_model.trim().is_empty(),
                    has_nonempty_composition_theorem: comp_thm.is_some(), assumptions_match: br.assumptions == sp.assumptions,
                    br_provenance: br_e.provenance.to_core(), sp_provenance: sp_e.provenance.to_core(),
                };
                match (validate_claim_registry_join_pair(&pair_in), comp_thm) {
                    (Ok(core_prov), Some(composition_theorem)) => {
                        (metadata_matched, theorem_matched) = (true, true);
                        let provenance = ClaimProvenance::from_core(core_prov);
                        let joined = JoinedKernelClaim {
                            source_property_claim_id: sp.claim_id, byte_refinement_claim_id: br.claim_id, entry_symbol: br.entry_symbol.clone(),
                            spec_id, contract_id, abi_id: br.abi_id, canonical_ssa_blake3, artifact_blake3,
                            source_observation_model: sp.observation_model.clone(), target_observation_model: br.observation_model.clone(),
                            composition_theorem: composition_theorem.to_string(), provenance,
                        };
                        if provenance == ClaimProvenance::CheckerReplayed { return Ok(joined); }
                        if fallback.is_none() { fallback = Some(joined); }
                    }
                    (Ok(_), None) | (Err(ClaimJoinPairError::MissingCompositionTheorem), _) => { metadata_matched = true; }
                    (Err(ClaimJoinPairError::ClaimAssumptionMismatch), _) => { (metadata_matched, theorem_matched) = (true, true); }
                    (Err(ClaimJoinPairError::ClaimMetadataMismatch | ClaimJoinPairError::MissingByteRefinement | ClaimJoinPairError::MissingSourceProperty), _) => {}
                }
            }
        }
        if let Some(joined) = fallback { return Ok(joined); }
        if !metadata_matched { return Err(ClaimRegistryError::new(E_CLAIM_METADATA_MISMATCH, "SourceProperty and ByteRefinement metadata mismatch")); }
        if !theorem_matched { return Err(ClaimRegistryError::new(E_CLAIM_MISSING_COMPOSITION_THEOREM, "ByteRefinement lacks non-empty composition_theorem")); }
        Err(ClaimRegistryError::new(E_CLAIM_ASSUMPTION_MISMATCH, "SourceProperty and ByteRefinement assumptions mismatch"))
    }

    pub fn require_release_kernel_with_residuals(&self, spec_id: [u8; 32], contract_id: [u8; 32], canonical_ssa_blake3: [u8; 32], artifact_blake3: [u8; 32]) -> Result<(JoinedKernelClaim, ValidatedClaimResidualAssumptions), ClaimRegistryError> {
        let joined = self.require_release_kernel(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3)?;
        let br = self.get(&joined.byte_refinement_claim_id).ok_or_else(|| ClaimRegistryError::new(E_CLAIM_MISSING_BYTE_REFINEMENT, "joined ByteRefinement absent"))?;
        Ok((joined, ValidatedClaimResidualAssumptions::parse_strict(&br.assumptions)?))
    }

    pub fn render_vault_claim_table(&self) -> String {
        let mut out = String::new();
        for kind in ClaimKind::all() {
            out.push_str(&format!("=== {}\n\n|===\n| Claim ID | Entry Symbol | Observation Model | Composition Theorem | Provenance | Proposition | Checker Closure | Assumptions\n", kind.tag()));
            for entry in self.records.values().filter(|e| e.record.kind == kind) {
                let rec = &entry.record;
                let thm = rec.composition_theorem.as_deref().filter(|s| !s.trim().is_empty()).unwrap_or("none");
                let assump = if rec.assumptions.is_empty() { "none".to_string() } else { rec.assumptions.join("; ") };
                let id_hex = crate::pqc_lms::encode_hex(&rec.claim_id[..8]);
                out.push_str(&format!("| `{id_hex}` | `{}` | `{}` | `{thm}` | `{}` | {} | `{}` | {assump}\n", rec.entry_symbol, rec.observation_model, entry.provenance.tag(), rec.proposition, rec.checker_closure));
            }
            out.push_str("|===\n\n");
        }
        out
    }
}
