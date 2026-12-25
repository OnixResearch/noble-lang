use noble_pcc_elf_core::receipt_admit_core::{
    validate_claim_registry_join_pair, ClaimJoinPairError, ClaimJoinPairInput, CoreClaimKind,
    CoreClaimProvenance,
};
use std::collections::{BTreeMap, BTreeSet};
pub const CLAIM_RECORD_DOMAIN: &str = "noble-claim-record/v2";
crate::define_string_error!(ClaimRegistryError);
pub_codes!(
    E_CLAIM_ID_MISMATCH,
    E_CLAIM_MISSING_DEPENDENCY,
    E_CLAIM_CYCLE_DETECTED,
    E_CLAIM_MISSING_BYTE_REFINEMENT,
    E_CLAIM_MISSING_SOURCE_PROPERTY,
    E_CLAIM_METADATA_MISMATCH,
    E_CLAIM_MISSING_COMPOSITION_THEOREM,
    E_CLAIM_ASSUMPTION_MISMATCH
);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimKind {
    ModelTheorem,
    SourceProperty,
    ByteRefinement,
    ImageComposition,
    ObservedRun,
}
impl ClaimKind {
    pub const fn tag(self) -> &'static str {
        match self {
            Self::ModelTheorem => "ModelTheorem",
            Self::SourceProperty => "SourceProperty",
            Self::ByteRefinement => "ByteRefinement",
            Self::ImageComposition => "ImageComposition",
            Self::ObservedRun => "ObservedRun",
        }
    }
    pub const fn all() -> [Self; 5] {
        [
            Self::ModelTheorem,
            Self::SourceProperty,
            Self::ByteRefinement,
            Self::ImageComposition,
            Self::ObservedRun,
        ]
    }
    const fn to_core(self) -> CoreClaimKind {
        match self {
            Self::ModelTheorem => CoreClaimKind::ModelTheorem,
            Self::SourceProperty => CoreClaimKind::SourceProperty,
            Self::ByteRefinement => CoreClaimKind::ByteRefinement,
            Self::ImageComposition => CoreClaimKind::ImageComposition,
            Self::ObservedRun => CoreClaimKind::ObservedRun,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimProvenance {
    DeclarativeDisplayOnly,
    CheckerReplayed,
}
impl ClaimProvenance {
    pub const fn tag(self) -> &'static str {
        match self {
            Self::DeclarativeDisplayOnly => "declarative-display-only",
            Self::CheckerReplayed => "checker-replayed",
        }
    }
    const fn to_core(self) -> CoreClaimProvenance {
        match self {
            Self::DeclarativeDisplayOnly => CoreClaimProvenance::DeclarativeDisplayOnly,
            Self::CheckerReplayed => CoreClaimProvenance::CheckerReplayed,
        }
    }
    const fn from_core(p: CoreClaimProvenance) -> Self {
        match p {
            CoreClaimProvenance::DeclarativeDisplayOnly => Self::DeclarativeDisplayOnly,
            CoreClaimProvenance::CheckerReplayed => Self::CheckerReplayed,
        }
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClaimKindCounts {
    pub total: usize,
    pub model_theorem: usize,
    pub source_property: usize,
    pub byte_refinement: usize,
    pub image_composition: usize,
    pub observed_run: usize,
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
    let (mut h, put_s) = (blake3::Hasher::new(), |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    });
    h.update(CLAIM_RECORD_DOMAIN.as_bytes());
    h.update(&[0]);
    put_s(&mut h, kind.tag());
    put_s(&mut h, proposition);
    h.update(artifact_blake3);
    put_s(&mut h, entry_symbol);
    for b in [spec_id, contract_id, abi_id, canonical_ssa_blake3] {
        h.update(b);
    }
    put_s(&mut h, observation_model);
    if let Some(t) = composition_theorem {
        h.update(&[1]);
        put_s(&mut h, t);
    } else {
        h.update(&[0]);
    }
    h.update(&(assumptions.len() as u64).to_le_bytes());
    for a in assumptions {
        put_s(&mut h, a);
    }
    put_s(&mut h, checker_closure);
    h.update(&(dependencies.len() as u64).to_le_bytes());
    for d in dependencies {
        h.update(d);
    }
    *h.finalize().as_bytes()
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimRegistry {
    records: BTreeMap<[u8; 32], (ClaimRecord, ClaimProvenance)>,
}
impl ClaimRegistry {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn kind_counts(&self) -> ClaimKindCounts {
        let mut c = ClaimKindCounts {
            total: self.records.len(),
            model_theorem: 0,
            source_property: 0,
            byte_refinement: 0,
            image_composition: 0,
            observed_run: 0,
        };
        for (r, _) in self.records.values() {
            let s = match r.kind {
                ClaimKind::ModelTheorem => &mut c.model_theorem,
                ClaimKind::SourceProperty => &mut c.source_property,
                ClaimKind::ByteRefinement => &mut c.byte_refinement,
                ClaimKind::ImageComposition => &mut c.image_composition,
                ClaimKind::ObservedRun => &mut c.observed_run,
            };
            *s = s.saturating_add(1);
        }
        c
    }
    pub fn register(&mut self, record: ClaimRecord) -> Result<(), ClaimRegistryError> {
        ensure_err!(
            record.claim_id == compute_claim_id(&record),
            ClaimRegistryError::new(E_CLAIM_ID_MISMATCH, "ClaimRecord.claim_id mismatch")
        );
        for dep in &record.dependencies {
            ensure_err!(
                *dep != record.claim_id,
                ClaimRegistryError::new(E_CLAIM_CYCLE_DETECTED, "self-dependency")
            );
            ensure_err!(
                self.records.contains_key(dep),
                ClaimRegistryError::new(E_CLAIM_MISSING_DEPENDENCY, "unregistered dependency")
            );
        }
        let (mut stack, mut visited) = (record.dependencies.clone(), BTreeSet::new());
        while let Some(curr) = stack.pop() {
            ensure_err!(
                curr != record.claim_id,
                ClaimRegistryError::new(E_CLAIM_CYCLE_DETECTED, "dependency cycle")
            );
            if visited.insert(curr) {
                if let Some((n, _)) = self.records.get(&curr) {
                    stack.extend(n.dependencies.iter().copied());
                }
            }
        }
        self.records.insert(
            record.claim_id,
            (record, ClaimProvenance::DeclarativeDisplayOnly),
        );
        Ok(())
    }
    pub fn require_release_kernel(
        &self,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        canonical_ssa_blake3: [u8; 32],
        artifact_blake3: [u8; 32],
    ) -> Result<JoinedKernelClaim, ClaimRegistryError> {
        let base = |r: &ClaimRecord| {
            r.spec_id == spec_id
                && r.contract_id == contract_id
                && r.canonical_ssa_blake3 == canonical_ssa_blake3
        };
        let (brs, sps): (Vec<_>, Vec<_>) = (
            self.records
                .values()
                .filter(|(r, _)| {
                    r.kind == ClaimKind::ByteRefinement
                        && base(r)
                        && r.artifact_blake3 == artifact_blake3
                })
                .collect(),
            self.records
                .values()
                .filter(|(r, _)| r.kind == ClaimKind::SourceProperty && base(r))
                .collect(),
        );
        ensure_err!(
            !brs.is_empty(),
            ClaimRegistryError::new(
                E_CLAIM_MISSING_BYTE_REFINEMENT,
                "no matching ByteRefinement"
            )
        );
        ensure_err!(
            !sps.is_empty(),
            ClaimRegistryError::new(
                E_CLAIM_MISSING_SOURCE_PROPERTY,
                "no matching SourceProperty"
            )
        );
        let (mut meta_ok, mut thm_ok, mut fallback) = (false, false, None);
        for &(br, br_prov) in &brs {
            let comp_thm = br
                .composition_theorem
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty());
            for &(sp, sp_prov) in &sps {
                match (
                    validate_claim_registry_join_pair(&ClaimJoinPairInput {
                        br_kind: br.kind.to_core(),
                        sp_kind: sp.kind.to_core(),
                        target_spec_id: spec_id,
                        target_contract_id: contract_id,
                        target_canonical_ssa_blake3: canonical_ssa_blake3,
                        target_artifact_blake3: artifact_blake3,
                        br_spec_id: br.spec_id,
                        br_contract_id: br.contract_id,
                        br_canonical_ssa_blake3: br.canonical_ssa_blake3,
                        br_artifact_blake3: br.artifact_blake3,
                        sp_spec_id: sp.spec_id,
                        sp_contract_id: sp.contract_id,
                        sp_canonical_ssa_blake3: sp.canonical_ssa_blake3,
                        br_abi_id: br.abi_id,
                        sp_abi_id: sp.abi_id,
                        entry_symbol_matches: br.entry_symbol == sp.entry_symbol,
                        sp_observation_model_nonempty: !sp.observation_model.trim().is_empty(),
                        br_observation_model_nonempty: !br.observation_model.trim().is_empty(),
                        has_nonempty_composition_theorem: comp_thm.is_some(),
                        assumptions_match: br.assumptions == sp.assumptions,
                        br_provenance: br_prov.to_core(),
                        sp_provenance: sp_prov.to_core(),
                    }),
                    comp_thm,
                ) {
                    (Ok(cp), Some(ct)) => {
                        (meta_ok, thm_ok) = (true, true);
                        let prov = ClaimProvenance::from_core(cp);
                        let joined = JoinedKernelClaim {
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
                            composition_theorem: ct.into(),
                            provenance: prov,
                        };
                        if prov == ClaimProvenance::CheckerReplayed {
                            return Ok(joined);
                        }
                        fallback.get_or_insert(joined);
                    }
                    (Ok(_), None) | (Err(ClaimJoinPairError::MissingCompositionTheorem), _) => {
                        meta_ok = true
                    }
                    (Err(ClaimJoinPairError::ClaimAssumptionMismatch), _) => {
                        (meta_ok, thm_ok) = (true, true)
                    }
                    (
                        Err(
                            ClaimJoinPairError::ClaimMetadataMismatch
                            | ClaimJoinPairError::MissingByteRefinement
                            | ClaimJoinPairError::MissingSourceProperty,
                        ),
                        _,
                    ) => {}
                }
            }
        }
        fallback.ok_or_else(|| {
            ClaimRegistryError::new(
                if !meta_ok {
                    E_CLAIM_METADATA_MISMATCH
                } else if !thm_ok {
                    E_CLAIM_MISSING_COMPOSITION_THEOREM
                } else {
                    E_CLAIM_ASSUMPTION_MISMATCH
                },
                "claim join rejected",
            )
        })
    }
    pub fn render_vault_claim_table(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        for kind in ClaimKind::all() {
            let _ = writeln!(
                out,
                "=== {}\n\n|===\n| Claim ID | Entry Symbol | Observation Model | \
                 Composition Theorem | Provenance | Proposition | Checker Closure | Assumptions",
                kind.tag()
            );
            for (r, prov) in self.records.values().filter(|(r, _)| r.kind == kind) {
                let _ = writeln!(
                    out,
                    "| `{}` | `{}` | `{}` | `{}` | `{}` | {} | `{}` | {}",
                    crate::pqc_lms::encode_hex(&r.claim_id[..8]),
                    r.entry_symbol,
                    r.observation_model,
                    r.composition_theorem
                        .as_deref()
                        .filter(|s| !s.trim().is_empty())
                        .unwrap_or("none"),
                    prov.tag(),
                    r.proposition,
                    r.checker_closure,
                    if r.assumptions.is_empty() {
                        "none".into()
                    } else {
                        r.assumptions.join("; ")
                    }
                );
            }
            out.push_str("|===\n\n");
        }
        out
    }
}
