use noble_pcc_elf_core::receipt_admit_core::*;
use std::collections::{BTreeMap, BTreeSet};
pub const CLAIM_RECORD_DOMAIN: &str = "noble-claim-record/v2";
crate::define_string_error!(ClaimRegistryError);
type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type U = usize;
type CRes<T> = Result<T, ClaimRegistryError>;
fn cerr(c: SS, m: SS) -> ClaimRegistryError {
    ClaimRegistryError::new(c, m)
}
macro_rules! ccodes { ($($a:ident = $c:ident),+) => { $(pub const $c: SS = stringify!($c); const $a: SS = $c;)+ }; }
ccodes!(
    EID = E_CLAIM_ID_MISMATCH,
    EMD = E_CLAIM_MISSING_DEPENDENCY,
    ECY = E_CLAIM_CYCLE_DETECTED,
    EBR = E_CLAIM_MISSING_BYTE_REFINEMENT,
    ESP = E_CLAIM_MISSING_SOURCE_PROPERTY,
    EMM = E_CLAIM_METADATA_MISMATCH,
    ECT = E_CLAIM_MISSING_COMPOSITION_THEOREM,
    EAM = E_CLAIM_ASSUMPTION_MISMATCH
);
macro_rules! kind_def {
    ($($v:ident),+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum ClaimKind { $($v,)+ }
        impl ClaimKind {
            pub const fn tag(self) -> SS {
                [$(stringify!($v)),+][self as U]
            }
            pub const fn all() -> [Self; 5] {
                [$(Self::$v),+]
            }
            const fn to_core(self) -> CoreClaimKind {
                [$(CoreClaimKind::$v),+][self as U]
            }
        }
    };
}
kind_def!(
    ModelTheorem,
    SourceProperty,
    ByteRefinement,
    ImageComposition,
    ObservedRun
);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimProvenance {
    DeclarativeDisplayOnly,
    CheckerReplayed,
}
impl ClaimProvenance {
    pub const fn tag(self) -> SS {
        ["declarative-display-only", "checker-replayed"][self as U]
    }
    const fn to_core(self) -> CoreClaimProvenance {
        use CoreClaimProvenance as C;
        [C::DeclarativeDisplayOnly, C::CheckerReplayed][self as U]
    }
    const fn from_core(p: CoreClaimProvenance) -> Self {
        match p {
            CoreClaimProvenance::DeclarativeDisplayOnly => Self::DeclarativeDisplayOnly,
            CoreClaimProvenance::CheckerReplayed => Self::CheckerReplayed,
        }
    }
}
macro_rules! cr_st {
    ($(#[$m:meta])* $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        $(#[$m])*
        pub struct $n { $($(pub $f: $t,)+)+ }
    };
}
cr_st!(#[derive(Copy, Default)] ClaimKindCounts {
    total, model_theorem, source_property, byte_refinement, image_composition, observed_run: U;
});
cr_st!(ClaimRecord {
    claim_id, artifact_blake3, spec_id, contract_id, abi_id, canonical_ssa_blake3: B3;
    kind: ClaimKind;
    proposition, entry_symbol, observation_model, checker_closure: S;
    composition_theorem: Option<S>;
    assumptions: Vec<S>;
    dependencies: Vec<B3>;
});
cr_st!(JoinedKernelClaim {
    source_property_claim_id, byte_refinement_claim_id, spec_id, contract_id, abi_id,
    canonical_ssa_blake3, artifact_blake3: B3;
    entry_symbol, source_observation_model, target_observation_model, composition_theorem: S;
    provenance: ClaimProvenance;
});
pub fn compute_claim_id(r: &ClaimRecord) -> B3 {
    let ClaimRecord {
        claim_id: _,
        kind,
        proposition: pr,
        artifact_blake3: ab,
        entry_symbol: es,
        spec_id: s,
        contract_id: c,
        abi_id: a,
        canonical_ssa_blake3: cs,
        observation_model: om,
        composition_theorem: ct,
        assumptions: ax,
        checker_closure: cc,
        dependencies: dp,
    } = r;
    let mut h = crate::HashBuf::new(CLAIM_RECORD_DOMAIN);
    h.lstr(kind.tag());
    h.lstr(pr);
    h.raw(ab);
    h.lstr(es);
    for b in [s, c, a, cs] {
        h.raw(b);
    }
    h.lstr(om);
    h.opt_str(ct.as_deref(), false);
    h.strs(ax, false);
    h.lstr(cc);
    h.u64(dp.len() as u64);
    for d in dp {
        h.raw(d);
    }
    h.bytes()
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimRegistry {
    records: BTreeMap<B3, (ClaimRecord, ClaimProvenance)>,
}
impl ClaimRegistry {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn kind_counts(&self) -> ClaimKindCounts {
        use ClaimKind as K;
        let mut c = ClaimKindCounts::default();
        c.total = self.records.len();
        for (r, _) in self.records.values() {
            let s = match r.kind {
                K::ModelTheorem => &mut c.model_theorem,
                K::SourceProperty => &mut c.source_property,
                K::ByteRefinement => &mut c.byte_refinement,
                K::ImageComposition => &mut c.image_composition,
                K::ObservedRun => &mut c.observed_run,
            };
            *s = s.saturating_add(1);
        }
        c
    }
    pub fn register(&mut self, r: ClaimRecord) -> CRes<()> {
        ensure_err!(r.claim_id == compute_claim_id(&r), cerr(EID, "id"));
        for d in &r.dependencies {
            ensure_err!(*d != r.claim_id, cerr(ECY, "self"));
            ensure_err!(self.records.contains_key(d), cerr(EMD, "dep"));
        }
        let (mut stk, mut vis) = (r.dependencies.clone(), BTreeSet::new());
        while let Some(cur) = stk.pop() {
            ensure_err!(cur != r.claim_id, cerr(ECY, "cycle"));
            if vis.insert(cur) {
                if let Some((n, _)) = self.records.get(&cur) {
                    stk.extend(n.dependencies.iter().copied());
                }
            }
        }
        self.records
            .insert(r.claim_id, (r, ClaimProvenance::DeclarativeDisplayOnly));
        Ok(())
    }
    pub fn require_release_kernel(&self, s: B3, c: B3, cs: B3, ab: B3) -> CRes<JoinedKernelClaim> {
        let flt = |k, chk_ab: bool| -> Vec<_> {
            self.records
                .values()
                .filter(|(r, _)| {
                    r.kind == k
                        && r.spec_id == s
                        && r.contract_id == c
                        && r.canonical_ssa_blake3 == cs
                        && (!chk_ab || r.artifact_blake3 == ab)
                })
                .collect()
        };
        let (brs, sps) = (
            flt(ClaimKind::ByteRefinement, true),
            flt(ClaimKind::SourceProperty, false),
        );
        ensure_err!(!brs.is_empty(), cerr(EBR, "br"));
        ensure_err!(!sps.is_empty(), cerr(ESP, "sp"));
        let (mut meta_ok, mut thm_ok, mut fb) = (false, false, None);
        for &(br, bp) in &brs {
            let ct = br
                .composition_theorem
                .as_deref()
                .map(str::trim)
                .filter(|x| !x.is_empty());
            for &(sp, spp) in &sps {
                let res = validate_claim_registry_join_pair(&ClaimJoinPairInput {
                    br_kind: br.kind.to_core(),
                    sp_kind: sp.kind.to_core(),
                    target_spec_id: s,
                    target_contract_id: c,
                    target_canonical_ssa_blake3: cs,
                    target_artifact_blake3: ab,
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
                    has_nonempty_composition_theorem: ct.is_some(),
                    assumptions_match: br.assumptions == sp.assumptions,
                    br_provenance: bp.to_core(),
                    sp_provenance: spp.to_core(),
                });
                match (res, ct) {
                    (Ok(cp), Some(t)) => {
                        (meta_ok, thm_ok) = (true, true);
                        let prov = ClaimProvenance::from_core(cp);
                        let j = JoinedKernelClaim {
                            source_property_claim_id: sp.claim_id,
                            byte_refinement_claim_id: br.claim_id,
                            entry_symbol: br.entry_symbol.clone(),
                            spec_id: s,
                            contract_id: c,
                            abi_id: br.abi_id,
                            canonical_ssa_blake3: cs,
                            artifact_blake3: ab,
                            source_observation_model: sp.observation_model.clone(),
                            target_observation_model: br.observation_model.clone(),
                            composition_theorem: t.into(),
                            provenance: prov,
                        };
                        if prov == ClaimProvenance::CheckerReplayed {
                            return Ok(j);
                        }
                        fb.get_or_insert(j);
                    }
                    (Ok(_), None) | (Err(ClaimJoinPairError::MissingCompositionTheorem), _) => {
                        meta_ok = true
                    }
                    (Err(ClaimJoinPairError::ClaimAssumptionMismatch), _) => {
                        (meta_ok, thm_ok) = (true, true)
                    }
                    (Err(_), _) => {}
                }
            }
        }
        fb.ok_or_else(|| {
            cerr(
                if !meta_ok {
                    EMM
                } else if !thm_ok {
                    ECT
                } else {
                    EAM
                },
                "join",
            )
        })
    }
    pub fn render_vault_claim_table(&self) -> S {
        use std::fmt::Write as _;
        let mut out = S::new();
        for kind in ClaimKind::all() {
            let _ = writeln!(
                out,
                "=== {}\n\n|===\n| Claim ID | Entry Symbol | Observation Model | \
                 Composition Theorem | Provenance | Proposition | Checker Closure | Assumptions",
                kind.tag()
            );
            for (r, p) in self.records.values().filter(|(r, _)| r.kind == kind) {
                let ct = r
                    .composition_theorem
                    .as_deref()
                    .filter(|s| !s.trim().is_empty())
                    .unwrap_or("none");
                let ax = if r.assumptions.is_empty() {
                    S::from("none")
                } else {
                    r.assumptions.join("; ")
                };
                let _ = writeln!(
                    out,
                    "| `{}` | `{}` | `{}` | `{}` | `{}` | {} | `{}` | {}",
                    crate::pqc_lms::encode_hex(&r.claim_id[..8]),
                    r.entry_symbol,
                    r.observation_model,
                    ct,
                    p.tag(),
                    r.proposition,
                    r.checker_closure,
                    ax
                );
            }
            out.push_str("|===\n\n");
        }
        out
    }
}
