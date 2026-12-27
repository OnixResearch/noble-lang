use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec::Vec,
};
use core::fmt;
use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::claim_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::claim_pub::*;
use noble_verify_core::option_b_dag::utf8_lossy_empty;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRegistryError {
    pub code: String,
    pub message: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimRegistryError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self {
            code: code.to_owned(),
            message: msg.into(),
        }
    }
}

impl fmt::Display for ClaimRegistryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for ClaimRegistryError {}

type CRes<T> = Result<T, ClaimRegistryError>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ce(e: Cce) -> ClaimRegistryError {
    ClaimRegistryError::new(e.error_code(), e.error_code().to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRecord {
    pub claim_id: B3,
    pub artifact_blake3: B3,
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub canonical_ssa_blake3: B3,
    pub kind: ClaimKind,
    pub proposition: String,
    pub entry_symbol: String,
    pub observation_model: String,
    pub checker_closure: String,
    pub composition_theorem: Option<String>,
    pub assumptions: Vec<String>,
    pub dependencies: Vec<B3>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinedKernelClaim {
    pub source_property_claim_id: B3,
    pub byte_refinement_claim_id: B3,
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub canonical_ssa_blake3: B3,
    pub artifact_blake3: B3,
    pub entry_symbol: String,
    pub source_observation_model: String,
    pub target_observation_model: String,
    pub composition_theorem: String,
    pub provenance: ClaimProvenance,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ids4(r: &ClaimRecord) -> [&B3; 4] {
    [
        &r.spec_id,
        &r.contract_id,
        &r.canonical_ssa_blake3,
        &r.artifact_blake3,
    ]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_vec_bytes<'a>(xs: &'a [String]) -> Vec<&'a [u8]> {
    let mut out: Vec<&'a [u8]> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        out.push(xs[i].as_str().as_bytes());
        i = i + 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn trim_ascii<'a>(s: &'a str) -> &'a str {
    let b = s.as_bytes();
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= b@.len(), decreases b@.len() - lo))]
    while lo < b.len() && (b[lo] == 0x20u8 || b[lo] == 0x09u8 || b[lo] == 0x0Au8 || b[lo] == 0x0Du8)
    {
        lo = lo + 1;
    }
    let mut hi = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= hi <= b@.len(), decreases hi - lo))]
    while hi > lo
        && (b[hi - 1] == 0x20u8
            || b[hi - 1] == 0x09u8
            || b[hi - 1] == 0x0Au8
            || b[hi - 1] == 0x0Du8)
    {
        hi = hi - 1;
    }
    if lo <= hi && hi <= s.len() && s.is_char_boundary(lo) && s.is_char_boundary(hi) {
        let (_, tail) = s.split_at(lo);
        let len = hi - lo;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid;
        }
    }
    ""
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_str_bytes<'a>(o: &'a Option<String>) -> Option<&'a [u8]> {
    match o {
        Some(s) => Some(s.as_str().as_bytes()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_slice_eq(a: &[String], b: &[String]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len(), a@.len() == b@.len(), decreases a@.len() - i))]
    while i < a.len() {
        if a[i].as_str() != b[i].as_str() {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    let abx = str_vec_bytes(ax.as_slice());
    let f4: [&[u8]; 4] = [
        p.as_str().as_bytes(),
        e.as_str().as_bytes(),
        om.as_str().as_bytes(),
        cc.as_str().as_bytes(),
    ];
    hash_claim(
        *kind,
        f4,
        [ab, s, c, a, cs],
        opt_str_bytes(ct),
        abx.as_slice(),
        dp.as_slice(),
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClaimRegistry {
    index: BTreeMap<B3, usize>,
    entries: Vec<(B3, ClaimRecord, ClaimProvenance)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn claim_kind_eq(a: ClaimKind, b: ClaimKind) -> bool {
    match (a, b) {
        (ClaimKind::ModelTheorem, ClaimKind::ModelTheorem)
        | (ClaimKind::SourceProperty, ClaimKind::SourceProperty)
        | (ClaimKind::ByteRefinement, ClaimKind::ByteRefinement)
        | (ClaimKind::ImageComposition, ClaimKind::ImageComposition)
        | (ClaimKind::ObservedRun, ClaimKind::ObservedRun) => true,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimRegistry {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new() -> Self {
        Self {
            index: BTreeMap::new(),
            entries: Vec::new(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn kind_counts(&self) -> ClaimKindCounts {
        let mut c = ClaimKindCounts {
            total: 0,
            model_theorem: 0,
            source_property: 0,
            byte_refinement: 0,
            image_composition: 0,
            observed_run: 0,
        };
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.entries@.len(), decreases self.entries@.len() - i))]
        while i < self.entries.len() {
            acc_kind(&mut c, self.entries[i].1.kind);
            i = i + 1;
        }
        c
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn register(&mut self, r: ClaimRecord) -> CRes<()> {
        let cid = compute_claim_id(&r);
        let mut di: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= r.dependencies@.len(), decreases r.dependencies@.len() - di))]
        while di < r.dependencies.len() {
            let d = &r.dependencies[di];
            match v_dep(&r.claim_id, d, self.index.contains_key(d)) {
                Ok(()) => {}
                Err(e) => return Err(ce(e)),
            }
            di = di + 1;
        }
        let mut vis: BTreeSet<B3> = BTreeSet::new();
        let mut stk: Vec<B3> = Vec::new();
        let mut si: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= r.dependencies@.len(), decreases r.dependencies@.len() - si))]
        while si < r.dependencies.len() {
            stk.push(r.dependencies[si]);
            si = si + 1;
        }
        let max_steps: usize = match self.entries.len().checked_mul(64) {
            Some(v) => v.saturating_add(1024),
            None => usize::MAX,
        };
        let mut steps: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= max_steps, decreases max_steps - steps))]
        while steps < max_steps {
            let cur = match stk.pop() {
                Some(v) => v,
                None => break,
            };
            match v_dfs(&r.claim_id, &cur) {
                Ok(()) => {}
                Err(e) => return Err(ce(e)),
            }
            if vis.insert(cur) {
                if let Some(idx_ref) = self.index.get(&cur) {
                    let idx = *idx_ref;
                    if idx < self.entries.len() {
                        let deps = &self.entries[idx].1.dependencies;
                        let mut k: usize = 0;
                        #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= deps@.len(), decreases deps@.len() - k))]
                        while k < deps.len() {
                            stk.push(deps[k]);
                            k = k + 1;
                        }
                    }
                }
            }
            steps = steps + 1;
        }
        let i4 = ids4(&r);
        let w: Crw = match v_reg(
            [&r.claim_id, &cid, i4[0], i4[1], i4[2], i4[3]],
            r.kind,
            r.dependencies.len(),
        ) {
            Ok(v) => v,
            Err(e) => return Err(ce(e)),
        };
        let key = w.claim_id();
        if let Some(old_ref) = self.index.get(&key) {
            let old_idx = *old_ref;
            if old_idx < self.entries.len() {
                self.entries[old_idx] = (key, r, ClaimProvenance::DeclarativeDisplayOnly);
                return Ok(());
            }
        }
        let idx = self.entries.len();
        self.entries
            .push((key, r, ClaimProvenance::DeclarativeDisplayOnly));
        let _old = self.index.insert(key, idx);
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn require_release_kernel(&self, s: B3, c: B3, cs: B3, ab: B3) -> CRes<JoinedKernelClaim> {
        let tgt = [&s, &c, &cs, &ab];
        let mut brs: Vec<usize> = Vec::new();
        let mut sps: Vec<usize> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.entries@.len(), decreases self.entries@.len() - i))]
        while i < self.entries.len() {
            let rec = &self.entries[i].1;
            if flt_rec([rec.kind, ClaimKind::ByteRefinement], ids4(rec), tgt, true) {
                brs.push(i);
            }
            if flt_rec([rec.kind, ClaimKind::SourceProperty], ids4(rec), tgt, false) {
                sps.push(i);
            }
            i = i + 1;
        }
        match v_nonempty(brs.len(), sps.len()) {
            Ok(()) => {}
            Err(e) => return Err(ce(e)),
        }
        let mut scan = noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::claim_join_scan_new();
        let mut hit: Option<(usize, usize, String, ClaimProvenance)> = None;
        let mut found_replayed = false;
        let mut bi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                bi <= brs@.len(),
                noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::spec_claim_join_scan_wf(scan),
            decreases brs@.len() - bi,
        ))]
        while bi < brs.len() && !found_replayed {
            let bidx = brs[bi];
            if bidx < self.entries.len() {
                let br = &self.entries[bidx].1;
                let bp = self.entries[bidx].2;
                let ct: Option<&str> = match &br.composition_theorem {
                    Some(raw) => {
                        let t = trim_ascii(raw.as_str());
                        if t.is_empty() {
                            None
                        } else {
                            Some(t)
                        }
                    }
                    None => None,
                };
                let mut sj: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        sj <= sps@.len(),
                        noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::spec_claim_join_scan_wf(scan),
                    decreases sps@.len() - sj,
                ))]
                while sj < sps.len() && !found_replayed {
                    let sidx = sps[sj];
                    if sidx < self.entries.len() {
                        let sp = &self.entries[sidx].1;
                        let spp = self.entries[sidx].2;
                        let st = validate_claim_registry_join_pair(
                            &mut scan,
                            [br.kind, sp.kind],
                            [bp, spp],
                            tgt,
                            ids4(br),
                            [&sp.spec_id, &sp.contract_id, &sp.canonical_ssa_blake3],
                            [&br.abi_id, &sp.abi_id],
                            [
                                br.entry_symbol.as_str() == sp.entry_symbol.as_str(),
                                !trim_ascii(sp.observation_model.as_str()).is_empty(),
                                !trim_ascii(br.observation_model.as_str()).is_empty(),
                                ct.is_some(),
                                str_slice_eq(br.assumptions.as_slice(), sp.assumptions.as_slice()),
                            ],
                        );
                        if let Some(t) = ct {
                            if matches!(st, JStep::JoinedCheckerReplayed) {
                                hit = Some((
                                    bidx,
                                    sidx,
                                    t.to_owned(),
                                    ClaimProvenance::CheckerReplayed,
                                ));
                                found_replayed = true;
                            } else if matches!(st, JStep::JoinedDeclarativeFallback)
                                && hit.is_none()
                            {
                                hit = Some((
                                    bidx,
                                    sidx,
                                    t.to_owned(),
                                    ClaimProvenance::DeclarativeDisplayOnly,
                                ));
                            }
                        }
                    }
                    sj = sj + 1;
                }
            }
            bi = bi + 1;
        }
        let bid = match &hit {
            Some((bidx, _, _, _)) => {
                if *bidx < self.entries.len() {
                    self.entries[*bidx].1.claim_id
                } else {
                    [0u8; 32]
                }
            }
            None => [0u8; 32],
        };
        let w: Crw = match scan.finalize(&bid, &s, &c, &cs, &ab) {
            Ok(v) => v,
            Err(e) => return Err(ce(e)),
        };
        if !w.is_joined_kernel() {
            return Err(ce(Cce::ClaimMetadataMismatch));
        }
        let (bidx, sidx, composition_theorem, provenance) = match hit {
            Some(v) => v,
            None => return Err(ce(Cce::ClaimMetadataMismatch)),
        };
        if bidx >= self.entries.len() || sidx >= self.entries.len() {
            return Err(ce(Cce::ClaimMetadataMismatch));
        }
        let br = &self.entries[bidx].1;
        let sp = &self.entries[sidx].1;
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
            composition_theorem,
            provenance,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn render_vault_claim_table(&self) -> String {
        let mut out: Vec<u8> = Vec::new();
        let kinds = ClaimKind::all();
        let mut ki: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ki <= kinds@.len(), decreases kinds@.len() - ki))]
        while ki < kinds.len() {
            let k = kinds[ki];
            out.extend_from_slice(kind_hdr(k).as_bytes());
            let mut ei: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ei <= self.entries@.len(), decreases self.entries@.len() - ei))]
            while ei < self.entries.len() {
                let r = &self.entries[ei].1;
                let p = self.entries[ei].2;
                if claim_kind_eq(r.kind, k) {
                    let f5: [&[u8]; 5] = [
                        r.entry_symbol.as_str().as_bytes(),
                        r.observation_model.as_str().as_bytes(),
                        p.tag().as_bytes(),
                        r.proposition.as_str().as_bytes(),
                        r.checker_closure.as_str().as_bytes(),
                    ];
                    let ax = str_vec_bytes(r.assumptions.as_slice());
                    let ct = opt_str_bytes(&r.composition_theorem);
                    let rlen = row_len(f5, ct, ax.as_slice());
                    let mut row: Vec<u8> = alloc::vec![0u8; rlen];
                    let _ = fmt_row(&r.claim_id, f5, ct, ax.as_slice(), row.as_mut_slice());
                    out.extend_from_slice(row.as_slice());
                }
                ei = ei + 1;
            }
            out.extend_from_slice("|===\n\n".as_bytes());
            ki = ki + 1;
        }
        utf8_lossy_empty(out.as_slice())
    }
}
