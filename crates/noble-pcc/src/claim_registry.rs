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

use crate::loader_image::ReplayedKernelClaim;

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

/// Closed non-dischargeable residual TCB assumption taxonomy backed by Verus `optb_stmt_core`.
pub type ResidualAssumption = CoreResidualAssumption;

/// Private-constructor validated non-empty set of closed [`ResidualAssumption`]s (zero `Deserialize`/`Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedClaimResidualAssumptions {
    mask: u8,
    assumptions: Vec<ResidualAssumption>,
}

impl ValidatedClaimResidualAssumptions {
    pub fn parse_strict(raw: &[String]) -> Result<Self, ClaimRegistryError> {
        let mut mask = 0u8;
        let mut assumptions = Vec::with_capacity(raw.len());
        for token in raw {
            let parsed = parse_core_residual_assumption(token.as_bytes()).ok_or_else(|| {
                ClaimRegistryError::new(E_CLAIM_RESIDUAL_ASSUMPTION_UNKNOWN, format!("unrecognized ResidualAssumption `{token}`"))
            })?;
            let bit = core_residual_assumption_bit(parsed);
            if (mask & bit) == 0 {
                mask |= bit;
                assumptions.push(parsed);
            }
        }
        let validated_mask = validate_residual_assumption_mask(mask).map_err(|err| match err {
            OptBStmtCoreError::ResidualAssumptionsEmpty => ClaimRegistryError::new(
                E_CLAIM_RESIDUAL_ASSUMPTIONS_EMPTY,
                "release claim requires a non-empty closed ResidualAssumption set",
            ),
            OptBStmtCoreError::ResidualAssumptionUnknown
            | OptBStmtCoreError::InvalidIdentifier | OptBStmtCoreError::LinkedCompanionForbidden
            | OptBStmtCoreError::LinkedContractMismatch | OptBStmtCoreError::LinkedCalleeSubstitution
            | OptBStmtCoreError::LinkedStackBudgetExceeded | OptBStmtCoreError::RegAllocLinkedQuarantined
            | OptBStmtCoreError::MissingArtifactByteDef | OptBStmtCoreError::ForbiddenAxiom
            | OptBStmtCoreError::MissingAxiomPin | OptBStmtCoreError::MissingRequiredBaseDecl
            | OptBStmtCoreError::PinnedDigestMismatch | OptBStmtCoreError::UnpinnedProtectedNamespaceDecl
            | OptBStmtCoreError::DagEdgeSliceMismatch | OptBStmtCoreError::DagRankBufTooShort
            | OptBStmtCoreError::DagNodeOutOfBounds | OptBStmtCoreError::DagCycleDetected
            | OptBStmtCoreError::DagDepthExceeded | OptBStmtCoreError::AxiomSliceMismatch => ClaimRegistryError::new(
                E_CLAIM_RESIDUAL_ASSUMPTION_UNKNOWN,
                "invalid residual assumption bitmask",
            ),
        })?;
        Ok(Self { mask: validated_mask, assumptions })
    }
    pub const fn mask(&self) -> u8 { self.mask }
    pub fn as_slice(&self) -> &[ResidualAssumption] { &self.assumptions }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRegistryError { pub code: String, pub message: String }

impl ClaimRegistryError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self { code: code.to_string(), message: message.into() }
    }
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
            Self::ModelTheorem => "ModelTheorem",
            Self::SourceProperty => "SourceProperty",
            Self::ByteRefinement => "ByteRefinement",
            Self::ImageComposition => "ImageComposition",
            Self::ObservedRun => "ObservedRun",
        }
    }
    pub fn all() -> [Self; 5] {
        [Self::ModelTheorem, Self::SourceProperty, Self::ByteRefinement, Self::ImageComposition, Self::ObservedRun]
    }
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
    pub claim_id: [u8; 32],
    pub kind: ClaimKind,
    pub proposition: String,
    pub artifact_blake3: [u8; 32],
    pub entry_symbol: String,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32],
    pub observation_model: String,
    pub composition_theorem: Option<String>,
    pub assumptions: Vec<String>,
    pub checker_closure: String,
    pub dependencies: Vec<[u8; 32]>,
}

fn update_len_prefixed_str(hasher: &mut blake3::Hasher, s: &str) {
    hasher.update(&(s.len() as u64).to_le_bytes());
    hasher.update(s.as_bytes());
}

pub fn compute_claim_id(record: &ClaimRecord) -> [u8; 32] {
    let ClaimRecord {
        claim_id: _, kind, proposition, artifact_blake3, entry_symbol, spec_id, contract_id, abi_id,
        canonical_ssa_blake3, observation_model, composition_theorem, assumptions, checker_closure, dependencies,
    } = record;
    let mut hasher = blake3::Hasher::new();
    hasher.update(CLAIM_RECORD_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    update_len_prefixed_str(&mut hasher, kind.tag());
    update_len_prefixed_str(&mut hasher, proposition);
    hasher.update(artifact_blake3);
    update_len_prefixed_str(&mut hasher, entry_symbol);
    hasher.update(spec_id);
    hasher.update(contract_id);
    hasher.update(abi_id);
    hasher.update(canonical_ssa_blake3);
    update_len_prefixed_str(&mut hasher, observation_model);
    match composition_theorem {
        Some(thm) => { hasher.update(&[1u8]); update_len_prefixed_str(&mut hasher, thm); }
        None => { hasher.update(&[0u8]); }
    }
    hasher.update(&(assumptions.len() as u64).to_le_bytes());
    for a in assumptions { update_len_prefixed_str(&mut hasher, a); }
    update_len_prefixed_str(&mut hasher, checker_closure);
    hasher.update(&(dependencies.len() as u64).to_le_bytes());
    for dep in dependencies { hasher.update(dep); }
    *hasher.finalize().as_bytes()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinedKernelClaim {
    pub source_property_claim_id: [u8; 32],
    pub byte_refinement_claim_id: [u8; 32],
    pub entry_symbol: String,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub source_observation_model: String,
    pub target_observation_model: String,
    pub composition_theorem: String,
    pub provenance: ClaimProvenance,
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
        let mut counts = ClaimKindCounts {
            total: self.records.len(), model_theorem: 0, source_property: 0,
            byte_refinement: 0, image_composition: 0, observed_run: 0,
        };
        for entry in self.records.values() {
            match entry.record.kind {
                ClaimKind::ModelTheorem => counts.model_theorem = counts.model_theorem.saturating_add(1),
                ClaimKind::SourceProperty => counts.source_property = counts.source_property.saturating_add(1),
                ClaimKind::ByteRefinement => counts.byte_refinement = counts.byte_refinement.saturating_add(1),
                ClaimKind::ImageComposition => counts.image_composition = counts.image_composition.saturating_add(1),
                ClaimKind::ObservedRun => counts.observed_run = counts.observed_run.saturating_add(1),
            }
        }
        counts
    }

    fn insert_validated(&mut self, record: ClaimRecord, provenance: ClaimProvenance) -> Result<(), ClaimRegistryError> {
        if record.claim_id != compute_claim_id(&record) {
            return Err(ClaimRegistryError::new(E_CLAIM_ID_MISMATCH, "ClaimRecord.claim_id does not match canonical BLAKE3 digest"));
        }
        for dep in &record.dependencies {
            if *dep == record.claim_id {
                return Err(ClaimRegistryError::new(E_CLAIM_CYCLE_DETECTED, "ClaimRecord depends on itself"));
            }
            if !self.records.contains_key(dep) {
                return Err(ClaimRegistryError::new(E_CLAIM_MISSING_DEPENDENCY, "ClaimRecord references an unregistered dependency claim_id"));
            }
        }
        let mut stack = record.dependencies.clone();
        let mut visited = BTreeSet::new();
        while let Some(curr) = stack.pop() {
            if curr == record.claim_id {
                return Err(ClaimRegistryError::new(E_CLAIM_CYCLE_DETECTED, "ClaimRecord dependency graph contains a cycle"));
            }
            if visited.insert(curr) {
                if let Some(node) = self.records.get(&curr) {
                    stack.extend(node.record.dependencies.iter().copied());
                }
            }
        }
        self.records.insert(record.claim_id, RegisteredClaim { record, provenance });
        Ok(())
    }

    pub fn register_declarative(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> {
        self.insert_validated(record, ClaimProvenance::DeclarativeDisplayOnly)
    }
    pub fn register(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> {
        self.register_declarative(record)
    }

    pub fn register_replayed(&mut self, record: ClaimRecord, replayed: &ReplayedKernelClaim) -> Result<(), ClaimRegistryError> {
        if record.entry_symbol != replayed.entry_symbol()
            || record.spec_id != replayed.spec_id()
            || record.contract_id != replayed.contract_id()
            || record.abi_id != replayed.abi_id()
            || record.canonical_ssa_blake3 != replayed.canonical_ssa_blake3()
            || record.assumptions.as_slice() != replayed.assumptions()
        {
            return Err(ClaimRegistryError::new(E_CLAIM_PROVENANCE_BINDING_MISMATCH, "ClaimRecord identity or assumptions disagree with sealed ReplayedKernelClaim"));
        }
        match record.kind {
            ClaimKind::SourceProperty if record.observation_model != replayed.source_observation_model() => {
                return Err(ClaimRegistryError::new(E_CLAIM_PROVENANCE_BINDING_MISMATCH, "SourceProperty observation_model disagrees with ReplayedKernelClaim"));
            }
            ClaimKind::ByteRefinement
                if record.artifact_blake3 != replayed.artifact_blake3()
                    || record.observation_model != replayed.target_observation_model()
                    || record.composition_theorem.as_deref() != Some(replayed.composition_theorem_name()) =>
            {
                return Err(ClaimRegistryError::new(E_CLAIM_PROVENANCE_BINDING_MISMATCH, "ByteRefinement artifact, observation_model, or composition_theorem disagrees with ReplayedKernelClaim"));
            }
            ClaimKind::SourceProperty | ClaimKind::ByteRefinement => {}
            other => {
                return Err(ClaimRegistryError::new(
                    E_CLAIM_PROVENANCE_BINDING_MISMATCH,
                    format!("register_replayed accepts only SourceProperty or ByteRefinement, got {}", other.tag()),
                ));
            }
        }
        self.insert_validated(record, ClaimProvenance::CheckerReplayed)
    }

    pub fn require_release_kernel(
        &self, spec_id: [u8; 32], contract_id: [u8; 32], canonical_ssa_blake3: [u8; 32], artifact_blake3: [u8; 32],
    ) -> Result<JoinedKernelClaim, ClaimRegistryError> {
        let byte_refs: Vec<&RegisteredClaim> = self.records.values().filter(|e| {
            let r = &e.record;
            r.kind == ClaimKind::ByteRefinement && r.spec_id == spec_id && r.contract_id == contract_id
                && r.canonical_ssa_blake3 == canonical_ssa_blake3 && r.artifact_blake3 == artifact_blake3
        }).collect();
        if byte_refs.is_empty() {
            return Err(ClaimRegistryError::new(E_CLAIM_MISSING_BYTE_REFINEMENT, "no matching ClaimKind::ByteRefinement found for release kernel"));
        }
        let source_props: Vec<&RegisteredClaim> = self.records.values().filter(|e| {
            let r = &e.record;
            r.kind == ClaimKind::SourceProperty && r.spec_id == spec_id && r.contract_id == contract_id
                && r.canonical_ssa_blake3 == canonical_ssa_blake3
        }).collect();
        if source_props.is_empty() {
            return Err(ClaimRegistryError::new(E_CLAIM_MISSING_SOURCE_PROPERTY, "no matching ClaimKind::SourceProperty found for release kernel"));
        }
        let (mut metadata_matched, mut theorem_matched) = (false, false);
        let mut fallback: Option<JoinedKernelClaim> = None;
        for br_entry in &byte_refs {
            let br = &br_entry.record;
            for sp_entry in &source_props {
                let sp = &sp_entry.record;
                let comp_thm = br.composition_theorem.as_deref().map(str::trim).filter(|s| !s.is_empty());
                let pair_in = ClaimJoinPairInput {
                    br_kind: br.kind.to_core(), sp_kind: sp.kind.to_core(),
                    target_spec_id: spec_id, target_contract_id: contract_id,
                    target_canonical_ssa_blake3: canonical_ssa_blake3, target_artifact_blake3: artifact_blake3,
                    br_spec_id: br.spec_id, br_contract_id: br.contract_id, br_canonical_ssa_blake3: br.canonical_ssa_blake3, br_artifact_blake3: br.artifact_blake3,
                    sp_spec_id: sp.spec_id, sp_contract_id: sp.contract_id, sp_canonical_ssa_blake3: sp.canonical_ssa_blake3,
                    br_abi_id: br.abi_id, sp_abi_id: sp.abi_id, entry_symbol_matches: br.entry_symbol == sp.entry_symbol,
                    sp_observation_model_nonempty: !sp.observation_model.trim().is_empty(), br_observation_model_nonempty: !br.observation_model.trim().is_empty(),
                    has_nonempty_composition_theorem: comp_thm.is_some(), assumptions_match: br.assumptions == sp.assumptions,
                    br_provenance: br_entry.provenance.to_core(), sp_provenance: sp_entry.provenance.to_core(),
                };
                match (validate_claim_registry_join_pair(&pair_in), comp_thm) {
                    (Ok(core_prov), Some(composition_theorem)) => {
                        metadata_matched = true; theorem_matched = true;
                        let provenance = ClaimProvenance::from_core(core_prov);
                        let joined = JoinedKernelClaim {
                            source_property_claim_id: sp.claim_id, byte_refinement_claim_id: br.claim_id,
                            entry_symbol: br.entry_symbol.clone(), spec_id, contract_id, abi_id: br.abi_id,
                            canonical_ssa_blake3, artifact_blake3, source_observation_model: sp.observation_model.clone(),
                            target_observation_model: br.observation_model.clone(), composition_theorem: composition_theorem.to_string(), provenance,
                        };
                        if provenance == ClaimProvenance::CheckerReplayed { return Ok(joined); }
                        if fallback.is_none() { fallback = Some(joined); }
                    }
                    (Ok(_), None) | (Err(ClaimJoinPairError::MissingCompositionTheorem), _) => { metadata_matched = true; }
                    (Err(ClaimJoinPairError::ClaimAssumptionMismatch), _) => { metadata_matched = true; theorem_matched = true; }
                    (Err(ClaimJoinPairError::ClaimMetadataMismatch | ClaimJoinPairError::MissingByteRefinement | ClaimJoinPairError::MissingSourceProperty), _) => {}
                }
            }
        }
        if let Some(joined) = fallback {
            return Ok(joined);
        }
        if !metadata_matched {
            return Err(ClaimRegistryError::new(E_CLAIM_METADATA_MISMATCH, "SourceProperty and ByteRefinement entry_symbol, abi_id, or non-empty observation_model do not match"));
        }
        if !theorem_matched {
            return Err(ClaimRegistryError::new(E_CLAIM_MISSING_COMPOSITION_THEOREM, "ByteRefinement lacks an explicit non-empty composition_theorem connecting source_observation_model to target_observation_model"));
        }
        Err(ClaimRegistryError::new(E_CLAIM_ASSUMPTION_MISMATCH, "SourceProperty and ByteRefinement assumptions do not match"))
    }

    /// Require a joined release kernel whose declared assumptions strictly belong to the
    /// non-empty closed [`ResidualAssumption`] taxonomy verified by Verus `optb_stmt_core`.
    pub fn require_release_kernel_with_residuals(
        &self, spec_id: [u8; 32], contract_id: [u8; 32], canonical_ssa_blake3: [u8; 32], artifact_blake3: [u8; 32],
    ) -> Result<(JoinedKernelClaim, ValidatedClaimResidualAssumptions), ClaimRegistryError> {
        let joined = self.require_release_kernel(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3)?;
        let br = self.get(&joined.byte_refinement_claim_id).ok_or_else(|| {
            ClaimRegistryError::new(E_CLAIM_MISSING_BYTE_REFINEMENT, "joined ByteRefinement record absent")
        })?;
        let residuals = ValidatedClaimResidualAssumptions::parse_strict(&br.assumptions)?;
        Ok((joined, residuals))
    }

    pub fn render_vault_claim_table(&self) -> String {
        let mut out = String::new();
        for kind in ClaimKind::all() {
            out.push_str(&format!("=== {}\n\n|===\n| Claim ID | Entry Symbol | Observation Model | Composition Theorem | Provenance | Proposition | Checker Closure | Assumptions\n", kind.tag()));
            for entry in self.records.values().filter(|e| e.record.kind == kind) {
                let rec = &entry.record;
                let theorem = rec.composition_theorem.as_deref().filter(|s| !s.trim().is_empty()).unwrap_or("none");
                let assumptions = if rec.assumptions.is_empty() { "none".to_string() } else { rec.assumptions.join("; ") };
                out.push_str(&format!(
                    "| `{}` | `{}` | `{}` | `{}` | `{}` | {} | `{}` | {}\n",
                    short_hex(&rec.claim_id), rec.entry_symbol, rec.observation_model, theorem,
                    entry.provenance.tag(), rec.proposition, rec.checker_closure, assumptions
                ));
            }
            out.push_str("|===\n\n");
        }
        out
    }
}

fn short_hex(bytes: &[u8; 32]) -> String {
    bytes[..8].iter().map(|b| format!("{b:02x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::loader_image::ReplayedClaimBinding;

    struct TestIds {
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        canonical_ssa_blake3: [u8; 32],
        artifact_blake3: [u8; 32],
    }

    fn make_record(
        kind: ClaimKind,
        proposition: &str,
        ids: &TestIds,
        observation_model: &str,
        composition_theorem: Option<&str>,
        assumptions: Vec<String>,
        dependencies: Vec<[u8; 32]>,
    ) -> ClaimRecord {
        let mut rec = ClaimRecord {
            claim_id: [0u8; 32],
            kind,
            proposition: proposition.to_string(),
            artifact_blake3: ids.artifact_blake3,
            entry_symbol: "os_nvme_queue_exec".to_string(),
            spec_id: ids.spec_id,
            contract_id: ids.contract_id,
            abi_id: [0xAB; 32],
            canonical_ssa_blake3: ids.canonical_ssa_blake3,
            observation_model: observation_model.to_string(),
            composition_theorem: composition_theorem.map(str::to_string),
            assumptions,
            checker_closure: "lean-4.35.0+nanoda_bin-8mib+leanchecker-paranoid-fresh".to_string(),
            dependencies,
        };
        rec.claim_id = compute_claim_id(&rec);
        rec
    }

    #[test]
    fn observed_run_and_model_theorem_cannot_satisfy_release_kernel() {
        let mut reg = ClaimRegistry::new();
        let ids = TestIds {
            spec_id: [1u8; 32],
            contract_id: [2u8; 32],
            canonical_ssa_blake3: [3u8; 32],
            artifact_blake3: [4u8; 32],
        };

        let obs = make_record(
            ClaimKind::ObservedRun,
            "zen5 fuzz 5000 cases",
            &ids,
            "live-zen5-silicon-observed",
            None,
            vec!["if=0".to_string()],
            vec![],
        );
        let model = make_record(
            ClaimKind::ModelTheorem,
            "abstract model theorem",
            &ids,
            "abstract-model",
            None,
            vec!["if=0".to_string()],
            vec![],
        );
        reg.register(obs).unwrap();
        reg.register(model).unwrap();

        let err = reg
            .require_release_kernel(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .unwrap_err();
        assert_eq!(err.code, E_CLAIM_MISSING_BYTE_REFINEMENT);
    }

    #[test]
    fn byte_refinement_without_source_property_fails_closed() {
        let mut reg = ClaimRegistry::new();
        let ids = TestIds {
            spec_id: [1u8; 32],
            contract_id: [2u8; 32],
            canonical_ssa_blake3: [3u8; 32],
            artifact_blake3: [4u8; 32],
        };

        let br = make_record(
            ClaimKind::ByteRefinement,
            "x86 bytes refine canonical SSA",
            &ids,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            vec!["if=0".to_string()],
            vec![],
        );
        reg.register(br).unwrap();

        let err = reg
            .require_release_kernel(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .unwrap_err();
        assert_eq!(err.code, E_CLAIM_MISSING_SOURCE_PROPERTY);
    }

    #[test]
    fn missing_composition_theorem_fails_closed() {
        let mut reg = ClaimRegistry::new();
        let ids = TestIds {
            spec_id: [1u8; 32],
            contract_id: [2u8; 32],
            canonical_ssa_blake3: [3u8; 32],
            artifact_blake3: [4u8; 32],
        };
        let sp_ids = TestIds {
            spec_id: ids.spec_id,
            contract_id: ids.contract_id,
            canonical_ssa_blake3: ids.canonical_ssa_blake3,
            artifact_blake3: [0u8; 32],
        };
        let assumptions = vec!["if=0".to_string()];

        let sp = make_record(
            ClaimKind::SourceProperty,
            "canonical SSA satisfies pure spec",
            &sp_ids,
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br_no_thm = make_record(
            ClaimKind::ByteRefinement,
            "x86 bytes refine canonical SSA without composition theorem",
            &ids,
            "x86_64-sysv-pvh",
            None,
            assumptions,
            vec![sp.claim_id],
        );
        reg.register(sp).unwrap();
        reg.register(br_no_thm).unwrap();

        let err = reg
            .require_release_kernel(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .unwrap_err();
        assert_eq!(err.code, E_CLAIM_MISSING_COMPOSITION_THEOREM);
    }

    #[test]
    fn mismatched_assumptions_fail_closed() {
        let mut reg = ClaimRegistry::new();
        let ids = TestIds {
            spec_id: [1u8; 32],
            contract_id: [2u8; 32],
            canonical_ssa_blake3: [3u8; 32],
            artifact_blake3: [4u8; 32],
        };
        let sp_ids = TestIds {
            spec_id: ids.spec_id,
            contract_id: ids.contract_id,
            canonical_ssa_blake3: ids.canonical_ssa_blake3,
            artifact_blake3: [0u8; 32],
        };

        let sp = make_record(
            ClaimKind::SourceProperty,
            "canonical SSA satisfies pure spec",
            &sp_ids,
            "noble-storeworld-ssa",
            None,
            vec!["if=0".to_string(), "no-dma".to_string()],
            vec![],
        );
        let br = make_record(
            ClaimKind::ByteRefinement,
            "x86 bytes refine canonical SSA",
            &ids,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            vec!["if=0".to_string()],
            vec![sp.claim_id],
        );
        reg.register(sp).unwrap();
        reg.register(br).unwrap();

        let err = reg
            .require_release_kernel(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .unwrap_err();
        assert_eq!(err.code, E_CLAIM_ASSUMPTION_MISMATCH);
    }

    #[test]
    fn separated_observation_models_join_cleanly_with_composition_theorem_and_provenance() {
        let mut reg = ClaimRegistry::new();
        let ids = TestIds {
            spec_id: [1u8; 32],
            contract_id: [2u8; 32],
            canonical_ssa_blake3: [3u8; 32],
            artifact_blake3: [4u8; 32],
        };
        let sp_ids = TestIds {
            spec_id: ids.spec_id,
            contract_id: ids.contract_id,
            canonical_ssa_blake3: ids.canonical_ssa_blake3,
            artifact_blake3: [0u8; 32],
        };
        let assumptions = vec!["if=0".to_string(), "w^x-4kib".to_string()];

        let sp = make_record(
            ClaimKind::SourceProperty,
            "canonical SSA satisfies pure spec",
            &sp_ids,
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br = make_record(
            ClaimKind::ByteRefinement,
            "x86 bytes refine canonical SSA",
            &ids,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp.claim_id],
        );
        reg.register_declarative(sp.clone()).unwrap();
        reg.register_declarative(br.clone()).unwrap();

        assert_eq!(
            reg.provenance(&sp.claim_id),
            Some(ClaimProvenance::DeclarativeDisplayOnly)
        );
        assert_eq!(
            reg.provenance(&br.claim_id),
            Some(ClaimProvenance::DeclarativeDisplayOnly)
        );

        let joined = reg
            .require_release_kernel(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .expect("valid separated observation models + composition theorem must join");
        assert_eq!(joined.source_property_claim_id, sp.claim_id);
        assert_eq!(joined.byte_refinement_claim_id, br.claim_id);
        assert_eq!(joined.source_observation_model, "noble-storeworld-ssa");
        assert_eq!(joined.target_observation_model, "x86_64-sysv-pvh");
        assert_eq!(
            joined.composition_theorem,
            "consumer_sw_pcc_sound_connected_e2e"
        );
        assert_eq!(joined.provenance, ClaimProvenance::DeclarativeDisplayOnly);

        let counts = reg.kind_counts();
        assert_eq!(
            counts,
            ClaimKindCounts {
                total: 2,
                model_theorem: 0,
                source_property: 1,
                byte_refinement: 1,
                image_composition: 0,
                observed_run: 0,
            }
        );

        let table1 = reg.render_vault_claim_table();
        let table2 = reg.render_vault_claim_table();
        assert_eq!(table1, table2);
        assert!(table1.contains("noble-storeworld-ssa"));
        assert!(table1.contains("x86_64-sysv-pvh"));
        assert!(table1.contains("consumer_sw_pcc_sound_connected_e2e"));
        assert!(table1.contains("declarative-display-only"));

        // Checker-replayed registration backed by a sealed ReplayedKernelClaim upgrades provenance.
        let mut replayed_reg = ClaimRegistry::new();
        let replayed = ReplayedKernelClaim::for_unit_test(
            ids.artifact_blake3,
            [9u8; 32],
            [8u8; 32],
            ReplayedClaimBinding {
                entry_symbol: "os_nvme_queue_exec".to_string(),
                slot_vaddr: Some(0x0020_d000),
                spec_id: ids.spec_id,
                contract_id: ids.contract_id,
                abi_id: [0xAB; 32],
                canonical_ssa_blake3: ids.canonical_ssa_blake3,
                source_observation_model: "noble-storeworld-ssa".to_string(),
                target_observation_model: "x86_64-sysv-pvh".to_string(),
                composition_theorem_name: "consumer_sw_pcc_sound_connected_e2e".to_string(),
                assumptions,
            },
        )
        .unwrap();
        replayed_reg.register_replayed(sp, &replayed).unwrap();
        replayed_reg.register_replayed(br, &replayed).unwrap();
        let replayed_join = replayed_reg
            .require_release_kernel(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .expect("checker-replayed join");
        assert_eq!(replayed_join.provenance, ClaimProvenance::CheckerReplayed);
    }

    #[test]
    fn cross_candidate_join_refused_without_widening_filters() {
        // Candidate A has only SourceProperty; Candidate B has only ByteRefinement.
        // Both share the exact same behavioral `(spec_id, contract_id, abi_id)`!
        let mut reg = ClaimRegistry::new();
        let shared_spec_id = [0x11u8; 32];
        let shared_contract_id = [0x22u8; 32];
        let ssa_a = [0xA1u8; 32];
        let art_a = [0xA2u8; 32];
        let ssa_b = [0xB1u8; 32];
        let art_b = [0xB2u8; 32];
        let assumptions = vec!["single-core-if=0".to_string(), "wx-4kib-pvh-loader".to_string()];

        let sp_a_ids = TestIds {
            spec_id: shared_spec_id,
            contract_id: shared_contract_id,
            canonical_ssa_blake3: ssa_a,
            artifact_blake3: [0u8; 32],
        };
        let br_b_ids = TestIds {
            spec_id: shared_spec_id,
            contract_id: shared_contract_id,
            canonical_ssa_blake3: ssa_b,
            artifact_blake3: art_b,
        };

        let sp_a = make_record(
            ClaimKind::SourceProperty,
            "Candidate A canonical SSA satisfies NVMe behavioral spec",
            &sp_a_ids,
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br_b = make_record(
            ClaimKind::ByteRefinement,
            "Candidate B x86 bytes refine Candidate B canonical SSA",
            &br_b_ids,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions,
            vec![],
        );
        reg.register_declarative(sp_a).unwrap();
        reg.register_declarative(br_b).unwrap();

        // Querying for Candidate A -> missing Candidate A's ByteRefinement!
        let err_a = reg
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_a)
            .expect_err("Candidate A SourceProperty + Candidate B ByteRefinement MUST fail for A");
        assert_eq!(err_a.code, E_CLAIM_MISSING_BYTE_REFINEMENT);

        // Querying for Candidate B -> missing Candidate B's SourceProperty!
        let err_b = reg
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_b, art_b)
            .expect_err("Candidate A SourceProperty + Candidate B ByteRefinement MUST fail for B");
        assert_eq!(err_b.code, E_CLAIM_MISSING_SOURCE_PROPERTY);

        // Cross-querying Candidate A SSA with Candidate B artifact -> MUST also fail closed!
        let err_cross = reg
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_b)
            .expect_err("cross-candidate (ssa_A, art_B) query MUST fail closed");
        assert_eq!(err_cross.code, E_CLAIM_MISSING_BYTE_REFINEMENT);
    }

    #[test]
    fn same_candidate_metadata_mismatch_fails_closed() {
        let shared_spec_id = [0x11u8; 32];
        let shared_contract_id = [0x22u8; 32];
        let ssa_a = [0x33u8; 32];
        let art_a = [0x44u8; 32];
        let assumptions = vec!["single-core-if=0".to_string()];

        let sp_ids = TestIds {
            spec_id: shared_spec_id,
            contract_id: shared_contract_id,
            canonical_ssa_blake3: ssa_a,
            artifact_blake3: [0u8; 32],
        };
        let br_ids = TestIds {
            spec_id: shared_spec_id,
            contract_id: shared_contract_id,
            canonical_ssa_blake3: ssa_a,
            artifact_blake3: art_a,
        };

        // 1. Mismatched `entry_symbol` under identical `(spec_id, contract_id, canonical_ssa_blake3)`
        let mut reg_sym = ClaimRegistry::new();
        let sp_sym = make_record(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            &sp_ids,
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let mut br_sym = make_record(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            &br_ids,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp_sym.claim_id],
        );
        br_sym.entry_symbol = "os_impostor_exec".to_string();
        br_sym.claim_id = compute_claim_id(&br_sym);
        reg_sym.register_declarative(sp_sym).unwrap();
        reg_sym.register_declarative(br_sym).unwrap();
        let err_sym = reg_sym
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_a)
            .expect_err("mismatched entry_symbol MUST fail closed");
        assert_eq!(err_sym.code, E_CLAIM_METADATA_MISMATCH);

        // 2. Mismatched `abi_id` under identical `(spec_id, contract_id, canonical_ssa_blake3)`
        let mut reg_abi = ClaimRegistry::new();
        let sp_abi = make_record(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            &sp_ids,
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let mut br_abi = make_record(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            &br_ids,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp_abi.claim_id],
        );
        br_abi.abi_id = [0xCDu8; 32];
        br_abi.claim_id = compute_claim_id(&br_abi);
        reg_abi.register_declarative(sp_abi).unwrap();
        reg_abi.register_declarative(br_abi).unwrap();
        let err_abi = reg_abi
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_a)
            .expect_err("mismatched abi_id MUST fail closed");
        assert_eq!(err_abi.code, E_CLAIM_METADATA_MISMATCH);

        // 3. Empty `observation_model` on SourceProperty -> E_CLAIM_METADATA_MISMATCH
        let mut reg_empty_sp_obs = ClaimRegistry::new();
        let sp_empty = make_record(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            &sp_ids,
            "   ",
            None,
            assumptions.clone(),
            vec![],
        );
        let br_valid = make_record(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            &br_ids,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp_empty.claim_id],
        );
        reg_empty_sp_obs.register_declarative(sp_empty).unwrap();
        reg_empty_sp_obs.register_declarative(br_valid).unwrap();
        let err_sp_obs = reg_empty_sp_obs
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_a)
            .expect_err("empty SourceProperty observation_model MUST fail closed");
        assert_eq!(err_sp_obs.code, E_CLAIM_METADATA_MISMATCH);

        // 4. Empty `observation_model` on ByteRefinement -> E_CLAIM_METADATA_MISMATCH
        let mut reg_empty_br_obs = ClaimRegistry::new();
        let sp_valid = make_record(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            &sp_ids,
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br_empty = make_record(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            &br_ids,
            "",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions,
            vec![sp_valid.claim_id],
        );
        reg_empty_br_obs.register_declarative(sp_valid).unwrap();
        reg_empty_br_obs.register_declarative(br_empty).unwrap();
        let err_br_obs = reg_empty_br_obs
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_a)
            .expect_err("empty ByteRefinement observation_model MUST fail closed");
        assert_eq!(err_br_obs.code, E_CLAIM_METADATA_MISMATCH);
    }

    #[test]
    fn two_independent_candidates_share_behavioral_spec_contract_abi_identity() {
        let mut reg = ClaimRegistry::new();
        let shared_spec_id = [0x10u8; 32];
        let shared_contract_id = [0x20u8; 32];
        let shared_abi_id = [0xABu8; 32];
        let ssa_a = [0xA1u8; 32];
        let art_a = [0xA2u8; 32];
        let ssa_b = [0xB1u8; 32];
        let art_b = [0xB2u8; 32];
        let assumptions = vec![
            "single-core-if=0".to_string(),
            "nvme-controller-phase-compliance".to_string(),
            "wx-4kib-pvh-loader".to_string(),
        ];

        // Candidate A
        let sp_a = make_record(
            ClaimKind::SourceProperty,
            "Candidate A (stack-slot) satisfies NVMe behavioral spec",
            &TestIds {
                spec_id: shared_spec_id,
                contract_id: shared_contract_id,
                canonical_ssa_blake3: ssa_a,
                artifact_blake3: [0u8; 32],
            },
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br_a = make_record(
            ClaimKind::ByteRefinement,
            "Candidate A x86 bytes refine Candidate A SSA",
            &TestIds {
                spec_id: shared_spec_id,
                contract_id: shared_contract_id,
                canonical_ssa_blake3: ssa_a,
                artifact_blake3: art_a,
            },
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp_a.claim_id],
        );

        // Candidate B (distinct SSA + distinct bytes, IDENTICAL behavioral spec/contract/abi!)
        let sp_b = make_record(
            ClaimKind::SourceProperty,
            "Candidate B (regalloc) satisfies NVMe behavioral spec",
            &TestIds {
                spec_id: shared_spec_id,
                contract_id: shared_contract_id,
                canonical_ssa_blake3: ssa_b,
                artifact_blake3: [0u8; 32],
            },
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br_b = make_record(
            ClaimKind::ByteRefinement,
            "Candidate B x86 bytes refine Candidate B SSA",
            &TestIds {
                spec_id: shared_spec_id,
                contract_id: shared_contract_id,
                canonical_ssa_blake3: ssa_b,
                artifact_blake3: art_b,
            },
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp_b.claim_id],
        );

        let replayed_a = ReplayedKernelClaim::for_unit_test(
            art_a,
            [0x61u8; 32],
            [0x71u8; 32],
            ReplayedClaimBinding {
                entry_symbol: "os_nvme_queue_exec".to_string(),
                slot_vaddr: Some(0x0020_d000),
                spec_id: shared_spec_id,
                contract_id: shared_contract_id,
                abi_id: shared_abi_id,
                canonical_ssa_blake3: ssa_a,
                source_observation_model: "noble-storeworld-ssa".to_string(),
                target_observation_model: "x86_64-sysv-pvh".to_string(),
                composition_theorem_name: "consumer_sw_pcc_sound_connected_e2e".to_string(),
                assumptions: assumptions.clone(),
            },
        )
        .unwrap();
        let replayed_b = ReplayedKernelClaim::for_unit_test(
            art_b,
            [0x62u8; 32],
            [0x72u8; 32],
            ReplayedClaimBinding {
                entry_symbol: "os_nvme_queue_exec".to_string(),
                slot_vaddr: Some(0x0020_d000),
                spec_id: shared_spec_id,
                contract_id: shared_contract_id,
                abi_id: shared_abi_id,
                canonical_ssa_blake3: ssa_b,
                source_observation_model: "noble-storeworld-ssa".to_string(),
                target_observation_model: "x86_64-sysv-pvh".to_string(),
                composition_theorem_name: "consumer_sw_pcc_sound_connected_e2e".to_string(),
                assumptions,
            },
        )
        .unwrap();

        reg.register_replayed(sp_a.clone(), &replayed_a).unwrap();
        reg.register_replayed(br_a.clone(), &replayed_a).unwrap();
        reg.register_replayed(sp_b.clone(), &replayed_b).unwrap();
        reg.register_replayed(br_b.clone(), &replayed_b).unwrap();

        let join_a = reg
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_a)
            .expect("Candidate A must join cleanly");
        let join_b = reg
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_b, art_b)
            .expect("Candidate B must join cleanly");

        assert_eq!(join_a.spec_id, shared_spec_id);
        assert_eq!(join_a.contract_id, shared_contract_id);
        assert_eq!(join_a.abi_id, shared_abi_id);
        assert_eq!(join_b.spec_id, shared_spec_id);
        assert_eq!(join_b.contract_id, shared_contract_id);
        assert_eq!(join_b.abi_id, shared_abi_id);

        assert_eq!(join_a.canonical_ssa_blake3, ssa_a);
        assert_eq!(join_a.artifact_blake3, art_a);
        assert_eq!(join_a.source_property_claim_id, sp_a.claim_id);
        assert_eq!(join_a.byte_refinement_claim_id, br_a.claim_id);
        assert_eq!(join_a.provenance, ClaimProvenance::CheckerReplayed);

        assert_eq!(join_b.canonical_ssa_blake3, ssa_b);
        assert_eq!(join_b.artifact_blake3, art_b);
        assert_eq!(join_b.source_property_claim_id, sp_b.claim_id);
        assert_eq!(join_b.byte_refinement_claim_id, br_b.claim_id);
        assert_eq!(join_b.provenance, ClaimProvenance::CheckerReplayed);

        assert_ne!(join_a.canonical_ssa_blake3, join_b.canonical_ssa_blake3);
        assert_ne!(join_a.artifact_blake3, join_b.artifact_blake3);
        assert_ne!(
            join_a.source_property_claim_id,
            join_b.source_property_claim_id
        );
        assert_ne!(
            join_a.byte_refinement_claim_id,
            join_b.byte_refinement_claim_id
        );

        // Cross-joining Candidate A SSA with Candidate B artifact MUST still fail closed!
        let err_cross = reg
            .require_release_kernel(shared_spec_id, shared_contract_id, ssa_a, art_b)
            .expect_err("cross-candidate (ssa_A, art_B) MUST fail closed even when both A & B exist");
        assert_eq!(err_cross.code, E_CLAIM_MISSING_BYTE_REFINEMENT);
    }

    #[test]
    fn audit_p3_3_require_release_kernel_prefers_checker_replayed_over_declarative() {
        let mut reg = ClaimRegistry::new();
        let spec_id = [0x11u8; 32];
        let contract_id = [0x22u8; 32];
        let abi_id = [0x33u8; 32];
        let ssa_b3 = [0x44u8; 32];
        let art_b3 = [0x55u8; 32];
        let assumptions = vec!["x86_64-tso".to_string()];

        let mk_rec = |kind: ClaimKind, prop: &str, obs: &str, comp: Option<&str>| {
            let mut rec = ClaimRecord {
                claim_id: [0u8; 32],
                kind,
                entry_symbol: "demo_fn".to_string(),
                spec_id,
                contract_id,
                abi_id,
                canonical_ssa_blake3: ssa_b3,
                artifact_blake3: art_b3,
                proposition: prop.to_string(),
                checker_closure: "closure".to_string(),
                observation_model: obs.to_string(),
                composition_theorem: comp.map(str::to_string),
                assumptions: assumptions.clone(),
                dependencies: Vec::new(),
            };
            rec.claim_id = compute_claim_id(&rec);
            rec
        };

        // Pick deterministic propositions whose canonical claim_ids place the declarative pair BEFORE replayed in BTreeMap!
        let (sp_a, sp_b) = (
            mk_rec(ClaimKind::SourceProperty, "sp-variant-1", "noble-storeworld-ssa", None),
            mk_rec(ClaimKind::SourceProperty, "sp-variant-2", "noble-storeworld-ssa", None),
        );
        let (sp_decl, sp_rep) = if sp_a.claim_id < sp_b.claim_id { (sp_a, sp_b) } else { (sp_b, sp_a) };
        let (br_a, br_b) = (
            mk_rec(ClaimKind::ByteRefinement, "br-variant-1", "x86_64-sysv-pvh", Some("demo_comp_thm")),
            mk_rec(ClaimKind::ByteRefinement, "br-variant-2", "x86_64-sysv-pvh", Some("demo_comp_thm")),
        );
        let (br_decl, br_rep) = if br_a.claim_id < br_b.claim_id { (br_a, br_b) } else { (br_b, br_a) };
        assert!(sp_decl.claim_id < sp_rep.claim_id && br_decl.claim_id < br_rep.claim_id);

        reg.register_declarative(sp_decl).unwrap();
        reg.register_declarative(br_decl).unwrap();
        let replayed = ReplayedKernelClaim::for_unit_test(
            art_b3,
            [0xAAu8; 32],
            [0xBBu8; 32],
            ReplayedClaimBinding {
                entry_symbol: "demo_fn".to_string(),
                slot_vaddr: Some(0x20_0000),
                spec_id,
                contract_id,
                abi_id,
                canonical_ssa_blake3: ssa_b3,
                source_observation_model: "noble-storeworld-ssa".to_string(),
                target_observation_model: "x86_64-sysv-pvh".to_string(),
                composition_theorem_name: "demo_comp_thm".to_string(),
                assumptions,
            },
        )
        .unwrap();
        reg.register_replayed(sp_rep.clone(), &replayed).unwrap();
        reg.register_replayed(br_rep.clone(), &replayed).unwrap();

        let joined = reg
            .require_release_kernel(spec_id, contract_id, ssa_b3, art_b3)
            .expect("join succeeds");
        assert_eq!(joined.provenance, ClaimProvenance::CheckerReplayed);
        assert_eq!(joined.source_property_claim_id, sp_rep.claim_id);
        assert_eq!(joined.byte_refinement_claim_id, br_rep.claim_id);
    }

    #[test]
    fn closed_residual_assumption_validation_and_release_join_fail_closed() {
        let valid = ValidatedClaimResidualAssumptions::parse_strict(&[
            "physical_cpu_silicon".to_string(),
            "pinned_external_verifier_binaries".to_string(),
            "physical_cpu_silicon".to_string(),
        ])
        .expect("closed canonical tokens accepted and deduplicated");
        assert_eq!(valid.as_slice().len(), 2);
        assert_ne!(valid.mask(), 0);

        let err_empty = ValidatedClaimResidualAssumptions::parse_strict(&[])
            .expect_err("empty residual assumption set must fail closed");
        assert_eq!(err_empty.code, E_CLAIM_RESIDUAL_ASSUMPTIONS_EMPTY);

        let err_unknown = ValidatedClaimResidualAssumptions::parse_strict(&[
            "trust_me_bro".to_string(),
        ])
        .expect_err("unknown residual assumption token must fail closed");
        assert_eq!(err_unknown.code, E_CLAIM_RESIDUAL_ASSUMPTION_UNKNOWN);

        let ids = TestIds {
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            canonical_ssa_blake3: [0x33; 32],
            artifact_blake3: [0x44; 32],
        };
        let mut reg = ClaimRegistry::new();
        let good_assumptions = vec![
            "physical_cpu_silicon".to_string(),
            "microarchitectural_side_channels".to_string(),
            "pinned_external_verifier_binaries".to_string(),
        ];
        reg.register(make_record(
            ClaimKind::SourceProperty,
            "source ok",
            &ids,
            "noble-storeworld-ssa",
            None,
            good_assumptions.clone(),
            vec![],
        ))
        .unwrap();
        reg.register(make_record(
            ClaimKind::ByteRefinement,
            "bytes ok",
            &ids,
            "x86_64-sysv",
            Some("comp_thm"),
            good_assumptions,
            vec![],
        ))
        .unwrap();
        let (joined, residuals) = reg
            .require_release_kernel_with_residuals(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .expect("closed residual join succeeds");
        assert_eq!(joined.composition_theorem, "comp_thm");
        assert_eq!(residuals.as_slice().len(), 3);
    }
}
