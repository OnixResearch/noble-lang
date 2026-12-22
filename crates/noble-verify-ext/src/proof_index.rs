#![forbid(unsafe_code)]
//! Artifact × Claim Proof Index (`noble-proof-index/v1`).
//!
//! Indexes verified and research-only entries by composite key
//! `(artifact_blake3, claim_profile, spec_id)` rather than one coarse row per kernel name,
//! so scalar, regalloc, superopt, and vector builds of the same kernel coexist cleanly with
//! deterministic per-kind summary counts.
//!
//! Admitted entries can ONLY be recorded from an authorized [`AdmissionCapability`];
//! un-admitted [`ResearchEvidence`] can ONLY be recorded under [`ClaimKind::ResearchOnly`].

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use noble_verify_core::evidence::{AdmissionCapability, ReleaseProfile, ResearchEvidence};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::resource_bound::ResourceUnit;
use noble_verify_core::witness_envelope::mini_json::escape_json_string;

/// Canonical schema tag for v1 artifact × claim proof indexes.
pub const PROOF_INDEX_SCHEMA_V1: &str = "noble-proof-index/v1";

/// Domain tag for canonical BLAKE3 digest of a [`ProofIndex`].
pub const PROOF_INDEX_DIGEST_DOMAIN: &str = "noble-proof-index-digest/v1";

/// Denial code: empty or invalid build variant label.
pub const E_PROOF_INDEX_INVALID_VARIANT: &str = "E_PROOF_INDEX_INVALID_VARIANT";
/// Denial code: conflicting entry already exists for identical `(artifact_blake3, claim, spec_id)`.
pub const E_PROOF_INDEX_CONFLICTING_ENTRY: &str = "E_PROOF_INDEX_CONFLICTING_ENTRY";

/// Fail-closed error returned by [`ProofIndex`] operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofIndexError {
    pub code: &'static str,
    pub message: String,
}

impl ProofIndexError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ProofIndexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Closed claim kind distinguishing admitted release profiles from research-only evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimKind {
    Admitted(ReleaseProfile),
    ResearchOnly,
}

impl ClaimKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Admitted(profile) => profile.as_str(),
            Self::ResearchOnly => "research_only",
        }
    }
}

/// Composite proof-index key: `(artifact_blake3, claim_profile, spec_id)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofIndexKey {
    pub artifact_blake3: [u8; 32],
    pub claim_profile: ClaimKind,
    pub spec_id: Option<[u8; 32]>,
}

/// Immutable entry inside [`ProofIndex`] (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofIndexEntry {
    key: ProofIndexKey,
    kernel_name: String,
    build_variant: String,
    source_ssa_blake3: [u8; 32],
    execution_model_label: String,
    has_proven_bound: bool,
    bound_unit: Option<ResourceUnit>,
    statement_blake3: [u8; 32],
    capability_blake3: Option<[u8; 32]>,
}

impl ProofIndexEntry {
    pub const fn key(&self) -> ProofIndexKey {
        self.key
    }

    pub fn kernel_name(&self) -> &str {
        &self.kernel_name
    }

    pub fn build_variant(&self) -> &str {
        &self.build_variant
    }

    pub const fn source_ssa_blake3(&self) -> [u8; 32] {
        self.source_ssa_blake3
    }

    pub fn execution_model_label(&self) -> &str {
        &self.execution_model_label
    }

    pub const fn has_proven_bound(&self) -> bool {
        self.has_proven_bound
    }

    pub const fn bound_unit(&self) -> Option<ResourceUnit> {
        self.bound_unit
    }

    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }

    pub const fn capability_blake3(&self) -> Option<[u8; 32]> {
        self.capability_blake3
    }
}

/// Deterministic counts by evidence kind across a [`ProofIndex`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofIndexSummary {
    pub total_entries: usize,
    pub compilation_verified: usize,
    pub spec_verified: usize,
    pub callable_callee: usize,
    pub secret_handling: usize,
    pub research_only: usize,
    pub proven_bound_count: usize,
}

/// Deterministic artifact × claim proof index (`noble-proof-index/v1`, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofIndex {
    schema: String,
    entries: BTreeMap<ProofIndexKey, ProofIndexEntry>,
}

impl ProofIndex {
    pub fn new() -> Self {
        Self {
            schema: PROOF_INDEX_SCHEMA_V1.to_string(),
            entries: BTreeMap::new(),
        }
    }

    pub fn schema(&self) -> &str {
        &self.schema
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, key: &ProofIndexKey) -> Option<&ProofIndexEntry> {
        self.entries.get(key)
    }

    /// Returns all entries matching `kernel_name` in deterministic composite-key order.
    pub fn entries_for_kernel(&self, kernel_name: &str) -> Vec<&ProofIndexEntry> {
        self.entries
            .values()
            .filter(|e| e.kernel_name == kernel_name)
            .collect()
    }

    /// Records an admitted entry strictly from an authorized [`AdmissionCapability`].
    pub fn record_admitted(
        &mut self,
        build_variant: &str,
        cap: &AdmissionCapability,
        statement_blake3: [u8; 32],
    ) -> Result<ProofIndexKey, ProofIndexError> {
        if build_variant.is_empty() {
            return Err(ProofIndexError::new(
                E_PROOF_INDEX_INVALID_VARIANT,
                "build_variant must be non-empty",
            ));
        }
        let ids = cap.identities();
        let key = ProofIndexKey {
            artifact_blake3: ids.artifact_blake3,
            claim_profile: ClaimKind::Admitted(cap.profile()),
            spec_id: ids.spec_id,
        };
        let entry = ProofIndexEntry {
            key,
            kernel_name: ids.kernel_name.clone(),
            build_variant: build_variant.to_string(),
            source_ssa_blake3: ids.source_ssa_blake3,
            execution_model_label: cap.execution_model().label().to_string(),
            has_proven_bound: true,
            bound_unit: Some(cap.proven_bound().unit()),
            statement_blake3,
            capability_blake3: Some(cap.capability_blake3()),
        };
        self.insert_nonconflicting(entry)?;
        Ok(key)
    }

    /// Records a research-only entry from [`ResearchEvidence`] under [`ClaimKind::ResearchOnly`].
    pub fn record_research(
        &mut self,
        build_variant: &str,
        evidence: &ResearchEvidence,
        statement_blake3: [u8; 32],
    ) -> Result<ProofIndexKey, ProofIndexError> {
        if build_variant.is_empty() {
            return Err(ProofIndexError::new(
                E_PROOF_INDEX_INVALID_VARIANT,
                "build_variant must be non-empty",
            ));
        }
        let ids = evidence.identities();
        let bound_unit = evidence
            .properties()
            .execution_bound
            .as_proven()
            .map(|b| b.unit());
        let key = ProofIndexKey {
            artifact_blake3: ids.artifact_blake3,
            claim_profile: ClaimKind::ResearchOnly,
            spec_id: ids.spec_id,
        };
        let entry = ProofIndexEntry {
            key,
            kernel_name: ids.kernel_name.clone(),
            build_variant: build_variant.to_string(),
            source_ssa_blake3: ids.source_ssa_blake3,
            execution_model_label: evidence.execution_model().label().to_string(),
            has_proven_bound: bound_unit.is_some(),
            bound_unit,
            statement_blake3,
            capability_blake3: None,
        };
        self.insert_nonconflicting(entry)?;
        Ok(key)
    }

    fn insert_nonconflicting(&mut self, entry: ProofIndexEntry) -> Result<(), ProofIndexError> {
        if let Some(existing) = self.entries.get(&entry.key) {
            if existing != &entry {
                return Err(ProofIndexError::new(
                    E_PROOF_INDEX_CONFLICTING_ENTRY,
                    format!(
                        "conflicting proof index entry for artifact `{}` claim `{}`",
                        encode_hex(&entry.key.artifact_blake3),
                        entry.key.claim_profile.as_str()
                    ),
                ));
            }
            return Ok(());
        }
        self.entries.insert(entry.key, entry);
        Ok(())
    }

    /// Computes deterministic summary counts by evidence kind (exhaustive match, ZERO `..`).
    pub fn summary(&self) -> ProofIndexSummary {
        let mut compilation_verified = 0usize;
        let mut spec_verified = 0usize;
        let mut callable_callee = 0usize;
        let mut secret_handling = 0usize;
        let mut research_only = 0usize;
        let mut proven_bound_count = 0usize;

        for entry in self.entries.values() {
            let ProofIndexEntry {
                key,
                kernel_name: _,
                build_variant: _,
                source_ssa_blake3: _,
                execution_model_label: _,
                has_proven_bound,
                bound_unit: _,
                statement_blake3: _,
                capability_blake3: _,
            } = entry;
            match key.claim_profile {
                ClaimKind::Admitted(ReleaseProfile::CompilationVerified) => {
                    compilation_verified += 1;
                }
                ClaimKind::Admitted(ReleaseProfile::SpecVerified) => {
                    spec_verified += 1;
                }
                ClaimKind::Admitted(ReleaseProfile::CallableCallee) => {
                    callable_callee += 1;
                }
                ClaimKind::Admitted(ReleaseProfile::SecretHandlingExecution) => {
                    secret_handling += 1;
                }
                ClaimKind::ResearchOnly => {
                    research_only += 1;
                }
            }
            if *has_proven_bound {
                proven_bound_count += 1;
            }
        }

        ProofIndexSummary {
            total_entries: self.entries.len(),
            compilation_verified,
            spec_verified,
            callable_callee,
            secret_handling,
            research_only,
            proven_bound_count,
        }
    }

    /// Serializes the index into deterministic canonical JSON (exhaustive destructuring).
    pub fn to_canonical_json(&self) -> String {
        let Self { schema, entries } = self;
        let summary = self.summary();
        let ProofIndexSummary {
            total_entries,
            compilation_verified,
            spec_verified,
            callable_callee,
            secret_handling,
            research_only,
            proven_bound_count,
        } = summary;

        let mut out = String::from("{");
        out.push_str("\"schema\":");
        out.push_str(&escape_json_string(schema));
        out.push_str(",\"summary\":{");
        out.push_str(&format!(
            "\"total_entries\":{total_entries},\"compilation_verified\":{compilation_verified},\"spec_verified\":{spec_verified},\"callable_callee\":{callable_callee},\"secret_handling\":{secret_handling},\"research_only\":{research_only},\"proven_bound_count\":{proven_bound_count}"
        ));
        out.push_str("},\"entries\":[");
        for (idx, entry) in entries.values().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            let ProofIndexEntry {
                key:
                    ProofIndexKey {
                        artifact_blake3,
                        claim_profile,
                        spec_id,
                    },
                kernel_name,
                build_variant,
                source_ssa_blake3,
                execution_model_label,
                has_proven_bound,
                bound_unit,
                statement_blake3,
                capability_blake3,
            } = entry;
            out.push_str("{\"artifact_blake3\":");
            out.push_str(&escape_json_string(&encode_hex(artifact_blake3)));
            out.push_str(",\"claim_profile\":");
            out.push_str(&escape_json_string(claim_profile.as_str()));
            out.push_str(",\"spec_id\":");
            match spec_id {
                None => out.push_str("null"),
                Some(s) => out.push_str(&escape_json_string(&encode_hex(s))),
            }
            out.push_str(",\"kernel_name\":");
            out.push_str(&escape_json_string(kernel_name));
            out.push_str(",\"build_variant\":");
            out.push_str(&escape_json_string(build_variant));
            out.push_str(",\"source_ssa_blake3\":");
            out.push_str(&escape_json_string(&encode_hex(source_ssa_blake3)));
            out.push_str(",\"execution_model\":");
            out.push_str(&escape_json_string(execution_model_label));
            out.push_str(",\"has_proven_bound\":");
            out.push_str(if *has_proven_bound { "true" } else { "false" });
            out.push_str(",\"bound_unit\":");
            match bound_unit {
                None => out.push_str("null"),
                Some(u) => out.push_str(&escape_json_string(u.as_str())),
            }
            out.push_str(",\"statement_blake3\":");
            out.push_str(&escape_json_string(&encode_hex(statement_blake3)));
            out.push_str(",\"capability_blake3\":");
            match capability_blake3 {
                None => out.push_str("null"),
                Some(c) => out.push_str(&escape_json_string(&encode_hex(c))),
            }
            out.push('}');
        }
        out.push_str("]}");
        out
    }

    /// Computes canonical BLAKE3 digest over the serialized proof index.
    pub fn digest_blake3(&self) -> [u8; 32] {
        let json = self.to_canonical_json();
        let mut h = blake3::Hasher::new();
        h.update(PROOF_INDEX_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(json.len() as u64).to_le_bytes());
        h.update(json.as_bytes());
        *h.finalize().as_bytes()
    }
}

impl Default for ProofIndex {
    fn default() -> Self {
        Self::new()
    }
}
