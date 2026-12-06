#![forbid(unsafe_code)]
//! Closed Claim Registry separating formal proof kinds, observation models, and provenance.
//!
//! Enforces strict separation between:
//! - `ModelTheorem`
//! - `SourceProperty`
//! - `ByteRefinement`
//! - `ImageComposition`
//! - `ObservedRun`
//!
//! And strict provenance separation between:
//! - `ClaimProvenance::DeclarativeDisplayOnly` (JSON-indexed reporting/ledger claims — CANNOT
//!   construct `ReplayedKernelClaim` or `AdmittedOsImage`), and
//! - `ClaimProvenance::CheckerReplayed` (backed by an in-memory sealed `ReplayedKernelClaim`
//!   minted from live `ReleaseChecker::certify` evidence).
//!
//! An `ObservedRun` or `ModelTheorem` can NEVER satisfy `ByteRefinement` or `ImageComposition`.
//! Joining a `SourceProperty` (e.g., `observation_model = "noble-storeworld-ssa"`) and a
//! `ByteRefinement` (e.g., `observation_model = "x86_64-sysv-pvh"`) represents both observation
//! models separately on [`JoinedKernelClaim`] and requires an explicit non-empty
//! `composition_theorem` relating them, over identical `(spec_id, contract_id, abi_id,
//! entry_symbol, canonical_ssa_blake3)` and identical `assumptions`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRegistryError {
    pub code: String,
    pub message: String,
}

impl ClaimRegistryError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

impl fmt::Display for ClaimRegistryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for ClaimRegistryError {}

/// Closed taxonomy of verification and observation claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimKind {
    ModelTheorem,
    SourceProperty,
    ByteRefinement,
    ImageComposition,
    ObservedRun,
}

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
        [
            Self::ModelTheorem,
            Self::SourceProperty,
            Self::ByteRefinement,
            Self::ImageComposition,
            Self::ObservedRun,
        ]
    }
}

/// Authority provenance distinguishing declarative JSON display entries from live
/// checker-replayed proof claims.
///
/// `DeclarativeDisplayOnly` entries CANNOT construct `ReplayedKernelClaim` or `AdmittedOsImage`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimProvenance {
    DeclarativeDisplayOnly,
    CheckerReplayed,
}

impl ClaimProvenance {
    pub fn tag(self) -> &'static str {
        match self {
            Self::DeclarativeDisplayOnly => "declarative-display-only",
            Self::CheckerReplayed => "checker-replayed",
        }
    }
}

/// Typed per-kind counts exposed directly by [`ClaimRegistry::kind_counts`] so callers never
/// parse counts back out of rendered AsciiDoc text.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClaimKindCounts {
    pub total: usize,
    pub model_theorem: usize,
    pub source_property: usize,
    pub byte_refinement: usize,
    pub image_composition: usize,
    pub observed_run: usize,
}

/// Content-addressed verification or observation claim record.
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

/// Exhaustively compute the canonical BLAKE3 `claim_id` over every non-id field of
/// [`ClaimRecord`]. Zero `..` wildcards permitted.
pub fn compute_claim_id(record: &ClaimRecord) -> [u8; 32] {
    let ClaimRecord {
        claim_id: _,
        kind,
        proposition,
        artifact_blake3,
        entry_symbol,
        spec_id,
        contract_id,
        abi_id,
        canonical_ssa_blake3,
        observation_model,
        composition_theorem,
        assumptions,
        checker_closure,
        dependencies,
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
        Some(thm) => {
            hasher.update(&[1u8]);
            update_len_prefixed_str(&mut hasher, thm);
        }
        None => {
            hasher.update(&[0u8]);
        }
    }
    hasher.update(&(assumptions.len() as u64).to_le_bytes());
    for assumption in assumptions {
        update_len_prefixed_str(&mut hasher, assumption);
    }
    update_len_prefixed_str(&mut hasher, checker_closure);
    hasher.update(&(dependencies.len() as u64).to_le_bytes());
    for dep in dependencies {
        hasher.update(dep);
    }
    *hasher.finalize().as_bytes()
}

/// Joined release-kernel evidence pairing a `SourceProperty` and a `ByteRefinement`
/// over the exact same `(entry_symbol, spec_id, contract_id, abi_id, canonical_ssa_blake3)`
/// and identical `assumptions`, keeping `source_observation_model` and `target_observation_model`
/// distinct and explicitly linked by `composition_theorem`.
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
struct RegisteredClaim {
    record: ClaimRecord,
    provenance: ClaimProvenance,
}

/// Deterministic, fail-closed registry of content-addressed [`ClaimRecord`]s with explicit
/// [`ClaimProvenance`] tagging.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimRegistry {
    records: BTreeMap<[u8; 32], RegisteredClaim>,
}

impl ClaimRegistry {
    pub fn new() -> Self {
        Self {
            records: BTreeMap::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }

    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    pub fn get(&self, claim_id: &[u8; 32]) -> Option<&ClaimRecord> {
        self.records.get(claim_id).map(|entry| &entry.record)
    }

    pub fn provenance(&self, claim_id: &[u8; 32]) -> Option<ClaimProvenance> {
        self.records.get(claim_id).map(|entry| entry.provenance)
    }

    /// Return typed per-[`ClaimKind`] counts directly from registry entries (zero AsciiDoc parsing).
    pub fn kind_counts(&self) -> ClaimKindCounts {
        let mut counts = ClaimKindCounts {
            total: self.records.len(),
            model_theorem: 0,
            source_property: 0,
            byte_refinement: 0,
            image_composition: 0,
            observed_run: 0,
        };
        for entry in self.records.values() {
            match entry.record.kind {
                ClaimKind::ModelTheorem => counts.model_theorem += 1,
                ClaimKind::SourceProperty => counts.source_property += 1,
                ClaimKind::ByteRefinement => counts.byte_refinement += 1,
                ClaimKind::ImageComposition => counts.image_composition += 1,
                ClaimKind::ObservedRun => counts.observed_run += 1,
            }
        }
        counts
    }

    fn insert_validated(
        &mut self,
        record: ClaimRecord,
        provenance: ClaimProvenance,
    ) -> Result<(), ClaimRegistryError> {
        let expected = compute_claim_id(&record);
        if record.claim_id != expected {
            return Err(ClaimRegistryError::new(
                E_CLAIM_ID_MISMATCH,
                "ClaimRecord.claim_id does not match canonical BLAKE3 digest",
            ));
        }

        for dep in &record.dependencies {
            if *dep == record.claim_id {
                return Err(ClaimRegistryError::new(
                    E_CLAIM_CYCLE_DETECTED,
                    "ClaimRecord depends on itself",
                ));
            }
            if !self.records.contains_key(dep) {
                return Err(ClaimRegistryError::new(
                    E_CLAIM_MISSING_DEPENDENCY,
                    "ClaimRecord references an unregistered dependency claim_id",
                ));
            }
        }

        // Check that no existing dependency transitively points back to `record.claim_id`.
        let mut stack: Vec<[u8; 32]> = record.dependencies.clone();
        let mut visited: BTreeSet<[u8; 32]> = BTreeSet::new();
        while let Some(curr) = stack.pop() {
            if curr == record.claim_id {
                return Err(ClaimRegistryError::new(
                    E_CLAIM_CYCLE_DETECTED,
                    "ClaimRecord dependency graph contains a cycle",
                ));
            }
            if visited.insert(curr) {
                if let Some(node) = self.records.get(&curr) {
                    stack.extend(node.record.dependencies.iter().copied());
                }
            }
        }

        self.records.insert(
            record.claim_id,
            RegisteredClaim { record, provenance },
        );
        Ok(())
    }

    /// Register a declarative/JSON-indexed [`ClaimRecord`], explicitly tagged
    /// [`ClaimProvenance::DeclarativeDisplayOnly`].
    pub fn register_declarative(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> {
        self.insert_validated(record, ClaimProvenance::DeclarativeDisplayOnly)
    }

    /// Register a [`ClaimRecord`] after verifying `claim_id`, dependencies, and acyclicity.
    ///
    /// Always tags externally supplied records as [`ClaimProvenance::DeclarativeDisplayOnly`].
    pub fn register(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> {
        self.register_declarative(record)
    }

    /// Register a checker-replayed [`ClaimRecord`] backed by a sealed [`ReplayedKernelClaim`]
    /// minted inside `noble-pcc` from live `ReleaseEvidence`.
    pub fn register_replayed(
        &mut self,
        record: ClaimRecord,
        replayed: &ReplayedKernelClaim,
    ) -> Result<(), ClaimRegistryError> {
        if record.entry_symbol != replayed.entry_symbol()
            || record.spec_id != replayed.spec_id()
            || record.contract_id != replayed.contract_id()
            || record.abi_id != replayed.abi_id()
            || record.canonical_ssa_blake3 != replayed.canonical_ssa_blake3()
            || record.assumptions.as_slice() != replayed.assumptions()
        {
            return Err(ClaimRegistryError::new(
                E_CLAIM_PROVENANCE_BINDING_MISMATCH,
                "ClaimRecord identity or assumptions disagree with sealed ReplayedKernelClaim",
            ));
        }
        match record.kind {
            ClaimKind::SourceProperty => {
                if record.observation_model != replayed.source_observation_model() {
                    return Err(ClaimRegistryError::new(
                        E_CLAIM_PROVENANCE_BINDING_MISMATCH,
                        "SourceProperty observation_model disagrees with ReplayedKernelClaim",
                    ));
                }
            }
            ClaimKind::ByteRefinement => {
                if record.artifact_blake3 != replayed.artifact_blake3()
                    || record.observation_model != replayed.target_observation_model()
                    || record.composition_theorem.as_deref()
                        != Some(replayed.composition_theorem_name())
                {
                    return Err(ClaimRegistryError::new(
                        E_CLAIM_PROVENANCE_BINDING_MISMATCH,
                        "ByteRefinement artifact, observation_model, or composition_theorem disagrees with ReplayedKernelClaim",
                    ));
                }
            }
            other => {
                return Err(ClaimRegistryError::new(
                    E_CLAIM_PROVENANCE_BINDING_MISMATCH,
                    format!(
                        "register_replayed accepts only SourceProperty or ByteRefinement, got {}",
                        other.tag()
                    ),
                ));
            }
        }
        self.insert_validated(record, ClaimProvenance::CheckerReplayed)
    }

    /// Fail-closed release-kernel join gate: requires BOTH a `ClaimKind::ByteRefinement`
    /// AND a `ClaimKind::SourceProperty` matching the exact same
    /// `(entry_symbol, spec_id, contract_id, abi_id, canonical_ssa_blake3)` and identical
    /// `assumptions`, with the `ByteRefinement` bound to `artifact_blake3` and carrying an
    /// explicit non-empty `composition_theorem` connecting `source_observation_model` to
    /// `target_observation_model` (NEVER demanding identical observation strings).
    pub fn require_release_kernel(
        &self,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        canonical_ssa_blake3: [u8; 32],
        artifact_blake3: [u8; 32],
    ) -> Result<JoinedKernelClaim, ClaimRegistryError> {
        let byte_refs: Vec<&RegisteredClaim> = self
            .records
            .values()
            .filter(|entry| {
                let r = &entry.record;
                r.kind == ClaimKind::ByteRefinement
                    && r.spec_id == spec_id
                    && r.contract_id == contract_id
                    && r.canonical_ssa_blake3 == canonical_ssa_blake3
                    && r.artifact_blake3 == artifact_blake3
            })
            .collect();

        if byte_refs.is_empty() {
            return Err(ClaimRegistryError::new(
                E_CLAIM_MISSING_BYTE_REFINEMENT,
                "no matching ClaimKind::ByteRefinement found for release kernel",
            ));
        }

        let source_props: Vec<&RegisteredClaim> = self
            .records
            .values()
            .filter(|entry| {
                let r = &entry.record;
                r.kind == ClaimKind::SourceProperty
                    && r.spec_id == spec_id
                    && r.contract_id == contract_id
                    && r.canonical_ssa_blake3 == canonical_ssa_blake3
            })
            .collect();

        if source_props.is_empty() {
            return Err(ClaimRegistryError::new(
                E_CLAIM_MISSING_SOURCE_PROPERTY,
                "no matching ClaimKind::SourceProperty found for release kernel",
            ));
        }

        let mut metadata_matched = false;
        let mut theorem_matched = false;
        for br_entry in &byte_refs {
            let br = &br_entry.record;
            for sp_entry in &source_props {
                let sp = &sp_entry.record;
                if br.entry_symbol == sp.entry_symbol
                    && br.abi_id == sp.abi_id
                    && !sp.observation_model.trim().is_empty()
                    && !br.observation_model.trim().is_empty()
                {
                    metadata_matched = true;
                    let Some(composition_theorem) = br
                        .composition_theorem
                        .as_deref()
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                    else {
                        continue;
                    };
                    theorem_matched = true;
                    if br.assumptions == sp.assumptions {
                        let provenance = if br_entry.provenance == ClaimProvenance::CheckerReplayed
                            && sp_entry.provenance == ClaimProvenance::CheckerReplayed
                        {
                            ClaimProvenance::CheckerReplayed
                        } else {
                            ClaimProvenance::DeclarativeDisplayOnly
                        };
                        return Ok(JoinedKernelClaim {
                            source_property_claim_id: sp.claim_id,
                            byte_refinement_claim_id: br.claim_id,
                            entry_symbol: br.entry_symbol.clone(),
                            spec_id,
                            contract_id,
                            abi_id: br.abi_id,
                            canonical_ssa_blake3,
                            artifact_blake3,
                            source_observation_model: sp.observation_model.clone(),
                            target_observation_model: br.observation_model.clone(),
                            composition_theorem: composition_theorem.to_string(),
                            provenance,
                        });
                    }
                }
            }
        }

        if !metadata_matched {
            return Err(ClaimRegistryError::new(
                E_CLAIM_METADATA_MISMATCH,
                "SourceProperty and ByteRefinement entry_symbol, abi_id, or non-empty observation_model do not match",
            ));
        }

        if !theorem_matched {
            return Err(ClaimRegistryError::new(
                E_CLAIM_MISSING_COMPOSITION_THEOREM,
                "ByteRefinement lacks an explicit non-empty composition_theorem connecting source_observation_model to target_observation_model",
            ));
        }

        Err(ClaimRegistryError::new(
            E_CLAIM_ASSUMPTION_MISMATCH,
            "SourceProperty and ByteRefinement assumptions do not match",
        ))
    }

    /// Render a deterministic AsciiDoc claim table cleanly separating each [`ClaimKind`] and
    /// disclosing observation models, composition theorems, and provenance.
    pub fn render_vault_claim_table(&self) -> String {
        let mut out = String::new();
        for kind in ClaimKind::all() {
            out.push_str(&format!("=== {}\n\n", kind.tag()));
            out.push_str("|===\n");
            out.push_str(
                "| Claim ID | Entry Symbol | Observation Model | Composition Theorem | Provenance | Proposition | Checker Closure | Assumptions\n",
            );
            for entry in self.records.values().filter(|e| e.record.kind == kind) {
                let rec = &entry.record;
                let id_hex = short_hex(&rec.claim_id);
                let theorem = rec
                    .composition_theorem
                    .as_deref()
                    .filter(|s| !s.trim().is_empty())
                    .unwrap_or("none");
                let assumptions = if rec.assumptions.is_empty() {
                    "none".to_string()
                } else {
                    rec.assumptions.join("; ")
                };
                out.push_str(&format!(
                    "| `{}` | `{}` | `{}` | `{}` | `{}` | {} | `{}` | {}\n",
                    id_hex,
                    rec.entry_symbol,
                    rec.observation_model,
                    theorem,
                    entry.provenance.tag(),
                    rec.proposition,
                    rec.checker_closure,
                    assumptions
                ));
            }
            out.push_str("|===\n\n");
        }
        out
    }
}

fn short_hex(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(16);
    for b in &bytes[..8] {
        s.push_str(&format!("{b:02x}"));
    }
    s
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
}
