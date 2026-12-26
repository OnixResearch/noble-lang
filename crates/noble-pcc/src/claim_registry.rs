use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::claim_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::claim_pub::*;
use std::collections::{BTreeMap, BTreeSet};
crate::define_string_error!(ClaimRegistryError);
ta!(S = String, B3 = [u8; 32], Cce_ = Cce);
type CRes<T> = Result<T, ClaimRegistryError>;
fn ce(e: Cce_) -> ClaimRegistryError {
    ClaimRegistryError::new(e.error_code(), e.error_code())
}
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub ClaimRecord {
    pub claim_id, artifact_blake3, spec_id, contract_id, abi_id, canonical_ssa_blake3: B3;
    pub kind: ClaimKind;
    pub proposition, entry_symbol, observation_model, checker_closure: S;
    pub composition_theorem: Option<S>;
    pub assumptions: Vec<S>;
    pub dependencies: Vec<B3>;
});
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub JoinedKernelClaim {
    pub source_property_claim_id, byte_refinement_claim_id, spec_id, contract_id, abi_id,
        canonical_ssa_blake3, artifact_blake3: B3;
    pub entry_symbol, source_observation_model, target_observation_model, composition_theorem: S;
    pub provenance: ClaimProvenance;
});
fn ids4(r: &ClaimRecord) -> [&B3; 4] {
    [
        &r.spec_id,
        &r.contract_id,
        &r.canonical_ssa_blake3,
        &r.artifact_blake3,
    ]
}
pub fn compute_claim_id(r: &ClaimRecord) -> B3 {
    let ClaimRecord {
        claim_id: _,
        kind,
        proposition: p,
        artifact_blake3: ab,
        entry_symbol: e,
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
    let abx: Vec<_> = ax.iter().map(S::as_bytes).collect();
    hash_claim(
        *kind,
        [p, e, om, cc].map(S::as_bytes),
        [ab, s, c, a, cs],
        ct.as_deref().map(str::as_bytes),
        &abx,
        dp,
    )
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
        let mut c = ClaimKindCounts::default();
        self.records
            .values()
            .for_each(|(r, _)| acc_kind(&mut c, r.kind));
        c
    }
    pub fn register(&mut self, r: ClaimRecord) -> CRes<()> {
        let (cid, mut vis, mut stk) = (
            compute_claim_id(&r),
            BTreeSet::new(),
            r.dependencies.clone(),
        );
        for d in &r.dependencies {
            v_dep(&r.claim_id, d, self.records.contains_key(d)).map_err(ce)?;
        }
        while let Some(cur) = stk.pop() {
            v_dfs(&r.claim_id, &cur).map_err(ce)?;
            if vis.insert(cur) {
                if let Some((n, _)) = self.records.get(&cur) {
                    stk.extend(&n.dependencies);
                }
            }
        }
        let [s, c, cs, ab] = ids4(&r);
        let w: Crw = v_reg(
            [&r.claim_id, &cid, s, c, cs, ab],
            r.kind,
            r.dependencies.len(),
        )
        .map_err(ce)?;
        self.records
            .insert(w.claim_id(), (r, ClaimProvenance::DeclarativeDisplayOnly));
        Ok(())
    }
    pub fn require_release_kernel(&self, s: B3, c: B3, cs: B3, ab: B3) -> CRes<JoinedKernelClaim> {
        use {ClaimKind as K, ClaimProvenance as P, JStep as Js};
        let tgt = [&s, &c, &cs, &ab];
        let flt = |k, f| -> Vec<_> {
            self.records
                .values()
                .filter(|(r, _)| flt_rec([r.kind, k], ids4(r), tgt, f))
                .collect()
        };
        let (brs, sps) = (flt(K::ByteRefinement, true), flt(K::SourceProperty, false));
        v_nonempty(brs.len(), sps.len()).map_err(ce)?;
        let (mut scan, mut hit) = (JScan::new(), None);
        'scan: for &(br, bp) in &brs {
            let ct = br
                .composition_theorem
                .as_deref()
                .map(str::trim)
                .filter(|x| !x.is_empty());
            for &(sp, spp) in &sps {
                let st = validate_claim_registry_join_pair(
                    &mut scan,
                    [br.kind, sp.kind],
                    [*bp, *spp],
                    tgt,
                    ids4(br),
                    [&sp.spec_id, &sp.contract_id, &sp.canonical_ssa_blake3],
                    [&br.abi_id, &sp.abi_id],
                    [
                        br.entry_symbol == sp.entry_symbol,
                        !sp.observation_model.trim().is_empty(),
                        !br.observation_model.trim().is_empty(),
                        ct.is_some(),
                        br.assumptions == sp.assumptions,
                    ],
                );
                if let (Js::JoinedCheckerReplayed | Js::JoinedDeclarativeFallback, Some(t)) =
                    (st, ct)
                {
                    if st == Js::JoinedCheckerReplayed {
                        hit = Some((br, sp, t, P::CheckerReplayed));
                        break 'scan;
                    }
                    hit.get_or_insert((br, sp, t, P::DeclarativeDisplayOnly));
                }
            }
        }
        let bid = hit.map_or([0; 32], |(b, _, _, _)| b.claim_id);
        let w: Crw = scan.finalize(&bid, &s, &c, &cs, &ab).map_err(ce)?;
        debug_assert!(w.is_joined_kernel());
        let (br, sp, t, provenance) = hit.ok_or_else(|| ce(Cce::ClaimMetadataMismatch))?;
        Ok(JoinedKernelClaim {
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
            provenance,
        })
    }
    pub fn render_vault_claim_table(&self) -> S {
        let mut out = Vec::new();
        for k in ClaimKind::all() {
            out.extend_from_slice(kind_hdr(k).as_bytes());
            for (r, p) in self.records.values().filter(|(r, _)| r.kind == k) {
                let f5 = [
                    &r.entry_symbol,
                    &r.observation_model,
                    &r.proposition,
                    &r.checker_closure,
                ]
                .map(S::as_bytes);
                let f5 = [f5[0], f5[1], p.tag().as_bytes(), f5[2], f5[3]];
                let (ax, ct): (Vec<_>, _) = (
                    r.assumptions.iter().map(S::as_bytes).collect(),
                    r.composition_theorem.as_deref().map(str::as_bytes),
                );
                let o = out.len();
                out.resize(o + row_len(f5, ct, &ax), 0);
                let _ = fmt_row(&r.claim_id, f5, ct, &ax, &mut out[o..]);
            }
            out.extend_from_slice(b"|===\n\n");
        }
        S::from_utf8(out).unwrap_or_default()
    }
}
