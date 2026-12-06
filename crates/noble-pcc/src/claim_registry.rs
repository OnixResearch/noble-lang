#![forbid(unsafe_code)]
//! Closed Claim Registry separating formal proof kinds from empirical runs.
//!
//! Enforces strict separation between:
//! - `ModelTheorem`
//! - `SourceProperty`
//! - `ByteRefinement`
//! - `ImageComposition`
//! - `ObservedRun`
//!
//! An `ObservedRun` or `ModelTheorem` can NEVER satisfy `ByteRefinement` or
//! `ImageComposition`, and release-kernel admission requires a joined
//! (`SourceProperty` + `ByteRefinement`) pair over the exact same
//! `(spec_id, contract_id, canonical_ssa_blake3)` and identical `assumptions`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

pub const CLAIM_RECORD_DOMAIN: &str = "noble-claim-record/v1";

pub const E_CLAIM_ID_MISMATCH: &str = "E_CLAIM_ID_MISMATCH";
pub const E_CLAIM_MISSING_DEPENDENCY: &str = "E_CLAIM_MISSING_DEPENDENCY";
pub const E_CLAIM_CYCLE_DETECTED: &str = "E_CLAIM_CYCLE_DETECTED";
pub const E_CLAIM_MISSING_BYTE_REFINEMENT: &str = "E_CLAIM_MISSING_BYTE_REFINEMENT";
pub const E_CLAIM_MISSING_SOURCE_PROPERTY: &str = "E_CLAIM_MISSING_SOURCE_PROPERTY";
pub const E_CLAIM_METADATA_MISMATCH: &str = "E_CLAIM_METADATA_MISMATCH";
pub const E_CLAIM_ASSUMPTION_MISMATCH: &str = "E_CLAIM_ASSUMPTION_MISMATCH";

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
/// over the exact same `(spec_id, contract_id, canonical_ssa_blake3)` and `assumptions`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinedKernelClaim {
    pub source_property_claim_id: [u8; 32],
    pub byte_refinement_claim_id: [u8; 32],
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
}

/// Deterministic, fail-closed registry of content-addressed [`ClaimRecord`]s.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimRegistry {
    records: BTreeMap<[u8; 32], ClaimRecord>,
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
        self.records.get(claim_id)
    }

    /// Register a [`ClaimRecord`] after verifying:
    /// 1. `record.claim_id == compute_claim_id(&record)`,
    /// 2. every dependency exists in the registry, and
    /// 3. inserting the record introduces no dependency cycle.
    pub fn register(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> {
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
                    stack.extend(node.dependencies.iter().copied());
                }
            }
        }

        self.records.insert(record.claim_id, record);
        Ok(())
    }

    /// Fail-closed release-kernel admission gate: requires BOTH a `ClaimKind::ByteRefinement`
    /// AND a `ClaimKind::SourceProperty` matching the exact same
    /// `(spec_id, contract_id, canonical_ssa_blake3)` and identical `assumptions`, with the
    /// `ByteRefinement` bound to `artifact_blake3`.
    pub fn require_release_kernel(
        &self,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        canonical_ssa_blake3: [u8; 32],
        artifact_blake3: [u8; 32],
    ) -> Result<JoinedKernelClaim, ClaimRegistryError> {
        let byte_refs: Vec<&ClaimRecord> = self
            .records
            .values()
            .filter(|r| {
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

        let source_props: Vec<&ClaimRecord> = self
            .records
            .values()
            .filter(|r| {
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
        for br in &byte_refs {
            for sp in &source_props {
                if br.entry_symbol == sp.entry_symbol
                    && br.abi_id == sp.abi_id
                    && br.observation_model == sp.observation_model
                {
                    metadata_matched = true;
                    if br.assumptions == sp.assumptions {
                        return Ok(JoinedKernelClaim {
                            source_property_claim_id: sp.claim_id,
                            byte_refinement_claim_id: br.claim_id,
                            spec_id,
                            contract_id,
                            canonical_ssa_blake3,
                            artifact_blake3,
                        });
                    }
                }
            }
        }

        if !metadata_matched {
            return Err(ClaimRegistryError::new(
                E_CLAIM_METADATA_MISMATCH,
                "SourceProperty and ByteRefinement entry_symbol, abi_id, or observation_model do not match",
            ));
        }

        Err(ClaimRegistryError::new(
            E_CLAIM_ASSUMPTION_MISMATCH,
            "SourceProperty and ByteRefinement assumptions do not match",
        ))
    }

    /// Render a deterministic AsciiDoc claim table cleanly separating each [`ClaimKind`].
    pub fn render_vault_claim_table(&self) -> String {
        let mut out = String::new();
        for kind in ClaimKind::all() {
            out.push_str(&format!("=== {}\n\n", kind.tag()));
            out.push_str("|===\n");
            out.push_str("| Claim ID | Entry Symbol | Proposition | Checker Closure | Assumptions\n");
            for rec in self.records.values().filter(|r| r.kind == kind) {
                let id_hex = short_hex(&rec.claim_id);
                let assumptions = if rec.assumptions.is_empty() {
                    "none".to_string()
                } else {
                    rec.assumptions.join("; ")
                };
                out.push_str(&format!(
                    "| `{}` | `{}` | {} | `{}` | {}\n",
                    id_hex, rec.entry_symbol, rec.proposition, rec.checker_closure, assumptions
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
        assumptions: Vec<String>,
        dependencies: Vec<[u8; 32]>,
    ) -> ClaimRecord {
        let mut rec = ClaimRecord {
            claim_id: [0u8; 32],
            kind,
            proposition: proposition.to_string(),
            artifact_blake3: ids.artifact_blake3,
            entry_symbol: "fnv1a_hash_u8".to_string(),
            spec_id: ids.spec_id,
            contract_id: ids.contract_id,
            abi_id: [0xAB; 32],
            canonical_ssa_blake3: ids.canonical_ssa_blake3,
            observation_model: "x86_64-sysv-pvh".to_string(),
            assumptions,
            checker_closure: "lean-4.35.0+nanoda_bin-8mib".to_string(),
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
            vec!["if=0".to_string()],
            vec![],
        );
        let model = make_record(
            ClaimKind::ModelTheorem,
            "abstract model theorem",
            &ids,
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
    fn mismatched_assumptions_fail_closed() {
        let mut reg = ClaimRegistry::new();
        let ids = TestIds {
            spec_id: [1u8; 32],
            contract_id: [2u8; 32],
            canonical_ssa_blake3: [3u8; 32],
            artifact_blake3: [4u8; 32],
        };
        let sp_ids = TestIds {
            artifact_blake3: [0u8; 32],
            ..ids
        };

        let sp = make_record(
            ClaimKind::SourceProperty,
            "canonical SSA satisfies pure spec",
            &sp_ids,
            vec!["if=0".to_string(), "no-dma".to_string()],
            vec![],
        );
        let br = make_record(
            ClaimKind::ByteRefinement,
            "x86 bytes refine canonical SSA",
            &ids,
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
    fn valid_joined_pair_succeeds_and_renders_deterministic_asciidoc() {
        let mut reg = ClaimRegistry::new();
        let ids = TestIds {
            spec_id: [1u8; 32],
            contract_id: [2u8; 32],
            canonical_ssa_blake3: [3u8; 32],
            artifact_blake3: [4u8; 32],
        };
        let sp_ids = TestIds {
            artifact_blake3: [0u8; 32],
            ..ids
        };
        let assumptions = vec!["if=0".to_string(), "w^x-4kib".to_string()];

        let sp = make_record(
            ClaimKind::SourceProperty,
            "canonical SSA satisfies pure spec",
            &sp_ids,
            assumptions.clone(),
            vec![],
        );
        let br = make_record(
            ClaimKind::ByteRefinement,
            "x86 bytes refine canonical SSA",
            &ids,
            assumptions,
            vec![sp.claim_id],
        );
        reg.register(sp.clone()).unwrap();
        reg.register(br.clone()).unwrap();

        let joined = reg
            .require_release_kernel(
                ids.spec_id,
                ids.contract_id,
                ids.canonical_ssa_blake3,
                ids.artifact_blake3,
            )
            .expect("valid joined pair");
        assert_eq!(joined.source_property_claim_id, sp.claim_id);
        assert_eq!(joined.byte_refinement_claim_id, br.claim_id);

        let table1 = reg.render_vault_claim_table();
        let table2 = reg.render_vault_claim_table();
        assert_eq!(table1, table2);
        assert!(table1.contains("=== SourceProperty"));
        assert!(table1.contains("=== ByteRefinement"));
        assert!(table1.contains("=== ObservedRun"));
    }
}
