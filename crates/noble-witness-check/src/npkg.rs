use crate::*;
use alloc::{borrow::ToOwned, collections::BTreeMap as Bm, string::String, vec, vec::Vec};
use core::ops::Deref;
use noble_pcc::{
    pqc_lms::LmsPublicKey as Pk,
    release::{ReleasePolicy as Rp, UntrustedReceipt as Ur},
};
pub use noble_pcc_elf_core::tcb_parsers::{
    cic_ev_wc_core::{SymbolReceiptDigestInput, VerifiedWitnessAuditVerdict},
    witness_verify_core::*,
};
use noble_pcc_elf_core::{
    elf64_loader::parse_elf64_header,
    pqc_lms_core::ct_root_eq,
    tcb_parsers::{cic_ev_wc_core::*, roles_ast_wc_core as rac, wc_pin_ssa_core as wps},
};
pub use noble_verify_core::npkg_core::*;
use noble_verify_core::{
    npkg_v3_core::NpkgV3StructuralView as V3s, option_b_dag::decode_utf8_string, ports::JsonWriter,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) mod approval;
mod cli;
mod pinned;
pub use approval::*;
pub use cli::*;
pub use pinned::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_STATIC_UNREPLAYED_STATUS: SS = AUTHENTICATED_UNREPLAYED_STATUS;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_PUBKEY_JSON_BYTES: u64 = MAX_PK_JSON;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_PINNED_SPEC_MANIFEST_BYTES: u64 = MAX_PIN_MAN;

pub(crate) type E = CoreWitnessVerifyError;
pub type PackageSoLiveReplayConfig = CorePackageSoLiveReplayConfig<S>;
pub type NpkgReplayPolicy<'a> = CoreNpkgReplayPolicy<'a, PackageSoLiveReplayConfig>;
pub type NpkgAuthPolicy<'a> = CoreNpkgAuthPolicy<'a, Pk, PinnedSpecPolicy>;
pub type NpkgVerifyRequest<'a> = CoreNpkgVerifyRequest<'a, Pk, NpkgReplayPolicy<'a>>;
pub type NpkgVerifyPolicyRequest<'a> =
    CoreNpkgVerifyPolicyRequest<'a, NpkgAuthPolicy<'a>, NpkgReplayPolicy<'a>>;
pub type VerifiedNpkgSymbol = wps::CoreVerifiedNpkgSymbol<WcStr>;

type Sym = VerifiedNpkgSymbol;
type Wit = VerifiedNpkgWitness;
type Flat = NpkgFlatSymbolEntry;
type WitInner = wps::CoreNpkgWitnessInner<WcStr, WcVec<Sym>>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn wve(e: E) -> WitnessCheckError {
    let k = e.witness_error_code();
    werr(k, k.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn m<T>(r: Result<T, E>) -> WRes<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(wve(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const fn ec(e: E) -> SS {
    e.witness_error_code()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn nd<T>(o: O<T>, e: E) -> WRes<T> {
    need(o, ec(e))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_symbol_receipt_bundle_blake3(
    a: &str,
    b: &str,
    d: &str,
    f: &str,
    g: &str,
    xs: &[SymbolReceiptDigestInput<'_>],
) -> S {
    let mut v: Vec<([&[u8]; 8], bool)> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        v.push(wc_sym_receipt_fields(&xs[i]));
        i = i + 1;
    }
    let h5: [&[u8]; 5] = [
        a.as_bytes(),
        b.as_bytes(),
        d.as_bytes(),
        f.as_bytes(),
        g.as_bytes(),
    ];
    let dig = compute_symbol_receipt_bundle_digest(h5, v.as_mut_slice());
    hex32(&dig)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn sym_from_flat(s: &Flat, vaddr: u64, b3: &B3) -> Sym {
    Sym::from_verified(
        ws(s.name()),
        ws(s.isa()),
        ws(hex32(b3)),
        s.exec_offset(),
        s.size_bytes(),
        s.stack_bound_bytes(),
        vaddr,
    )
}

/// ```compile_fail,E0451
/// use noble_witness_check::VerifiedNpkgWitness as W;
/// fn forge() -> W {
///     W { admitted: false, independent_kernel_verified: false, npkg_blake3: String::new(), inner: todo!() }
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNpkgWitness {
    admitted: bool,
    independent_kernel_verified: bool,
    npkg_blake3: String,
    inner: WitInner,
}

impl Deref for Wit {
    type Target = WitInner;
    fn deref(&self) -> &WitInner {
        &self.inner
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Wit {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn npkg_blake3(&self) -> &str {
        self.npkg_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.inner.json_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> S {
        self.inner.json_str().to_owned()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn uflat(l: u64, sy: &[Flat]) -> u64 {
    let mut spans: Vec<(u32, u32)> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sy@.len(), decreases sy@.len() - i))]
    while i < sy.len() {
        spans.push((sy[i].exec_offset(), sy[i].size_bytes()));
        i = i + 1;
    }
    compute_uncovered_span_bytes(l, spans.as_mut_slice())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn v3_pin(
    p: &PinnedSpecPolicy,
    s: &V3s<'_>,
    sy: &[Sym],
    sp: &Bm<S, B3>,
) -> WRes<O<Vec<(S, S)>>> {
    let ab = s.abi_id();
    let ct = s.contract_id();
    verify_pinned_artifacts(sy, p)?;
    if wps::v3_pin_should_skip_core(
        s.witness_slice().is_empty(),
        p.check_policy(ab, ct, false).is_ok(),
    ) {
        return Ok(None);
    }
    p.check_policy(ab, ct, true)?;
    let pt_hex = hex32(s.proof_table_blake3());
    p.check_bundle(pt_hex.as_str())?;
    let mut ex_keys: Vec<S> = Vec::new();
    let mut ex_seen: Bm<S, bool> = Bm::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sy@.len(), decreases sy@.len() - i))]
    while i < sy.len() {
        let _ = h32(sy[i].slice_blake3())?;
        let nm = sy[i].name().to_owned();
        if !ex_seen.contains_key(&nm) {
            let _old = ex_seen.insert(nm.clone(), true);
            ex_keys.push(nm);
        }
        i = i + 1;
    }
    let cov = verify_pinned_spec_coverage(ex_keys.as_slice(), ex_seen.len(), sp, p)?;
    Ok(Some(cov))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn format_kv_pairs_json(opt: &Option<Vec<(S, S)>>) -> S {
    let pairs = match opt {
        Some(v) => v,
        None => return "null".to_owned(),
    };
    let mut sorted: Vec<(S, S)> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= pairs@.len(), decreases pairs@.len() - i))]
    while i < pairs.len() {
        sorted.push((pairs[i].0.clone(), pairs[i].1.clone()));
        i = i + 1;
    }
    let mut si: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant si <= sorted@.len() || sorted@.len() == 0,
        decreases if sorted@.len() > si { sorted@.len() - si } else { 0 },
    ))]
    while si < sorted.len() {
        #[cfg(verus_keep_ghost)]
        let n_before = sorted.len();
        let item = (sorted[si].0.clone(), sorted[si].1.clone());
        let mut sj = si;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant sj <= si < sorted@.len(), sorted@.len() == n_before,
            decreases sj,
        ))]
        while sj > 0 && item.0.as_str().as_bytes() < sorted[sj - 1].0.as_str().as_bytes() {
            let prev = (sorted[sj - 1].0.clone(), sorted[sj - 1].1.clone());
            sorted[sj] = prev;
            sj = sj - 1;
        }
        sorted[sj] = item;
        si = si + 1;
    }
    let mut w = JsonWriter::new(false);
    w.begin_obj();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= sorted@.len(), decreases sorted@.len() - k))]
    while k < sorted.len() {
        w.field_str(sorted[k].0.as_str(), sorted[k].1.as_str());
        k = k + 1;
    }
    w.end_obj();
    w.finish()
}

type WitExt = (O<(S, S, S, CertifiedExecutionBound)>, O<Vec<(S, S)>>, O<S>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_str_ref<'a>(o: &'a O<S>) -> O<&'a str> {
    match o {
        Some(s) => Some(s.as_str()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bwit(
    nb: &[u8],
    hd: [&B3; 7],
    xo: u64,
    v: &VerifiedWitnessAuditVerdict,
    sy: V<Sym>,
    ex: WitExt,
) -> Wit {
    let nb3 = b3_bytes(nb);
    let (em, ef, pf, pb) = match ex.0 {
        Some((a, b, d, f)) => (Some(a), Some(b), Some(d), Some(f)),
        None => (None, None, None, None),
    };
    let bj = match &pb {
        Some(b) => b.to_json_string(),
        None => "null".to_owned(),
    };
    let pj = format_kv_pairs_json(&ex.1);
    let o0 = em;
    let o1 = ef;
    let o2 = pf;
    let o3 = ex.2;
    let b3s: [&B3; 8] = [&nb3, hd[0], hd[1], hd[2], hd[3], hd[4], hd[5], hd[6]];
    let op: [O<&[u8]>; 4] = [
        ob(opt_str_ref(&o0)),
        ob(opt_str_ref(&o1)),
        ob(opt_str_ref(&o2)),
        ob(opt_str_ref(&o3)),
    ];
    let sy_bytes = match sy.len().checked_mul(512) {
        Some(v_s) => v_s,
        None => usize::MAX,
    };
    let mut sz = 8192usize
        .saturating_add(sy_bytes)
        .saturating_add(bj.as_str().len())
        .saturating_add(pj.as_str().len());
    if sz < 4096 {
        sz = 4096;
    }
    let mut m_meta = rac::CoreNpkgMetaCopy::from_verdict(v, xo);
    let mut j = "{}".to_owned();
    let mut tries: usize = 0;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant tries <= 8, decreases 8 - tries))]
    while tries < 8 && !done {
        let mut buf = vec![0u8; sz];
        let half = buf.len() / 2;
        let (out, s2) = buf.as_mut_slice().split_at_mut(half);
        match wps::wc_npkg_format_witness_and_syms_core(
            out,
            s2,
            v,
            xo,
            b3s,
            sy.as_slice(),
            [bj.as_str().as_bytes(), pj.as_str().as_bytes()],
            op,
        ) {
            Ok((meta, n)) => {
                let end = if n <= out.len() { n } else { out.len() };
                m_meta = meta;
                j = match decode_utf8_string(&out[0..end]) {
                    Some(val) => val,
                    None => "{}".to_owned(),
                };
                done = true;
            }
            Err(rac::RolesAstWcCoreError::CapacityExceeded) => {
                sz = sz.saturating_add(sz);
            }
            Err(_) => {
                done = true;
            }
        }
        tries = tries + 1;
    }
    let h6 = [
        ws(hex32(hd[0])),
        ws(hex32(hd[1])),
        ws(hex32(hd[2])),
        ws(hex32(hd[3])),
        ws(hex32(hd[4])),
        ws(hex32(hd[6])),
    ];
    let o_ws = [
        match o0 {
            Some(x) => Some(ws(x)),
            None => None,
        },
        match o1 {
            Some(x) => Some(ws(x)),
            None => None,
        },
        match o2 {
            Some(x) => Some(ws(x)),
            None => None,
        },
        match o3 {
            Some(x) => Some(ws(x)),
            None => None,
        },
    ];
    let inner = WitInner::from_verified(m_meta, h6, wv(sy), o_ws, ws(j));
    let admitted = v.admitted();
    let independent_kernel_verified = v.independent_kernel_verified();
    Wit {
        admitted,
        independent_kernel_verified,
        npkg_blake3: hex32(&nb3),
        inner,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn v3_wit(
    nb: &[u8],
    s: &V3s<'_>,
    v: &VerifiedWitnessAuditVerdict,
    sy: V<Sym>,
    psi: O<Vec<(S, S)>>,
    isa: O<S>,
    bm: O<(S, S, S, CertifiedExecutionBound)>,
) -> Wit {
    let a = s.artifact_blake3();
    let hd = [
        s.header_blake3(),
        s.spec_id(),
        s.contract_id(),
        s.abi_id(),
        a,
        a,
        s.exec_text_blake3(),
    ];
    let bm_f = if v.spec_verified() { bm } else { None };
    bwit(nb, hd, s.exec_text_off(), v, sy, (bm_f, psi, isa))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn rj(e: &[u8], o: O<&str>, mm: SS, iv: SS) -> WRes<O<String>> {
    let e_owned: Option<String> = if !e.is_empty() {
        decode_utf8_string(e)
    } else {
        None
    };
    let e_ref: Option<&str> = match &e_owned {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let pair = match wc_dual_json_str(!e.is_empty(), e_ref, o, iv) {
        Ok(v) => v,
        Err(c) => return Err(werr(c, c.to_owned())),
    };
    let (a, b) = match pair {
        Some(v) => v,
        None => return Ok(None),
    };
    let va = canonicalize_strict_json_obj(a, iv, iv)?;
    if let Some(es) = b {
        let vb = canonicalize_strict_json_obj(es, iv, iv)?;
        chk(va.as_str() == vb.as_str(), mm)?;
    }
    Ok(Some(a.to_owned()))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_lms_pubkey_json(raw: &str) -> WRes<Pk> {
    let (a, b) = m(extract_lms_pubkey_hex_from_json(raw.as_bytes()))?;
    parse_lms_pubkey_hex(str_slice_sub(raw, a, b))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn vkb(
    raw: &str,
    ids: [&B3; 5],
    fat: bool,
    exp: &SmMap,
    pin: &PinnedSpecPolicy,
    rr: bool,
) -> WRes<Vec<(S, S)>> {
    let mut buf = vec![CoreKeylessSymEntry::empty(); MAX_KL_SYMS];
    let pb = m(parse_keyless_bundle_json(
        raw.as_bytes(),
        ids,
        fat,
        buf.as_mut_slice(),
    ))?;
    let bd_hex = hex32(&pb.bundle_digest);
    pin.check_bundle(bd_hex.as_str())?;
    let cnt = if pb.sym_count <= buf.len() {
        pb.sym_count
    } else {
        buf.len()
    };
    let mut ss: Bm<S, B3> = Bm::new();
    let mut ap = true;
    let pol = Rp::pinned_435();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cnt <= buf@.len(), decreases cnt - i))]
    while i < cnt {
        let e = &buf[i];
        let n = str_slice_sub(raw, e.name.0, e.name.1);
        let _old = ss.insert(n.to_owned(), e.spec_id);
        ap = ap && pin.stmt_pin(n).is_some();
        i = i + 1;
    }
    let vm = verify_pinned_spec_coverage(exp.1.as_slice(), exp.0.len(), &ss, pin)?;
    match wps::verify_keyless_bundle_final_core(rr, ap, ss.len(), exp.0.len()) {
        Ok(()) => {}
        Err(e) => return Err(wps_e(e)),
    }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= cnt <= buf@.len(), decreases cnt - j))]
    while j < cnt {
        let e = &buf[j];
        let n = str_slice_sub(raw, e.name.0, e.name.1);
        let nk = n.to_owned();
        let s3 = nd(exp.0.get(&nk), E::SymbolReceiptMismatch)?.0;
        let r_sub = str_slice_sub(raw, e.receipt_json.0, e.receipt_json.1);
        let rc = match Ur::from_json_str(r_sub) {
            Ok(v) => v,
            Err(_) => return Err(wve(E::SymbolReceiptParse)),
        };
        let reval = rc.revalidate_against(&pol, s3, e.claim_id)?;
        let rb_sub = str_slice_sub(raw, e.receipt_b3.0, e.receipt_b3.1);
        let ok_r = ct_root_eq(&e.artifact_b3, &s3) && reval.receipt_blake3() == rb_sub;
        let stmt_ok = match pin.stmt_pin(n) {
            Some(p_b3) => ct_root_eq(&p_b3, &e.stmt_b3),
            None => true,
        };
        m(verify_keyless_bundle_entry([
            stmt_ok,
            axioms_permitted(rc.axioms.as_slice()),
            ok_r,
        ]))?;
        j = j + 1;
    }
    Ok(vm)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bsyms(
    fl: &[Flat],
    ex: &[u8],
    fi_s: O<&str>,
    em: O<&SmMap>,
    tva: O<u64>,
    pay: O<&[u8]>,
) -> WRes<(V<Sym>, SmMap)> {
    let mut fi: Vec<(&[u8], &[u8], u32, u32)> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= fl@.len(), decreases fl@.len() - i))]
    while i < fl.len() {
        let s = &fl[i];
        fi.push((
            s.name().as_bytes(),
            s.isa().as_bytes(),
            s.exec_offset(),
            s.size_bytes(),
        ));
        i = i + 1;
    }
    let mut ei_vec: Vec<(&[u8], B3, usize, u64)> = Vec::new();
    let has_em = match em {
        Some(x) => {
            let mut k: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= x.1@.len(), decreases x.1@.len() - k))]
            while k < x.1.len() {
                let kn = &x.1[k];
                if let Some(val) = x.0.get(kn) {
                    ei_vec.push((kn.as_str().as_bytes(), val.0, val.1, val.2));
                }
                k = k + 1;
            }
            true
        }
        None => false,
    };
    let ei_arg = if has_em {
        Some((ei_vec.as_slice(), tva))
    } else {
        None
    };
    let cap = if fl.len() < MAX_KL_SYMS {
        fl.len()
    } else {
        MAX_KL_SYMS
    };
    let mut out = vec![(0usize, 0u32, 0u32, 0u64, [0u8; 32]); cap];
    let n = m(verify_npkg_slice_symbols(
        fi.as_slice(),
        ex,
        ob(fi_s),
        ei_arg,
        pay,
        out.as_mut_slice(),
    ))?;
    let lim = if n <= out.len() { n } else { out.len() };
    let mut sy: Vec<Sym> = Vec::new();
    let mut exp_map: Bm<S, (B3, U, u64)> = Bm::new();
    let mut exp_keys: Vec<S> = Vec::new();
    let mut oi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant oi <= lim <= out@.len(), decreases lim - oi))]
    while oi < lim {
        let (idx, _, z, va, b3) = out[oi];
        if idx < fl.len() {
            let nm = fl[idx].name().to_owned();
            if !exp_map.contains_key(&nm) {
                exp_keys.push(nm.clone());
            }
            let _old = exp_map.insert(nm, (b3, z as U, va));
            sy.push(sym_from_flat(&fl[idx], va, &b3));
        }
        oi = oi + 1;
    }
    Ok((sy, (exp_map, exp_keys)))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_bytes(r: &NpkgVerifyRequest<'_>) -> WRes<Wit> {
    let rp = match r.replay_policy {
        CoreNpkgReplayPolicy::StaticUnreplayed => CoreNpkgReplayPolicy::StaticUnreplayed,
        CoreNpkgReplayPolicy::RequireLiveReplay(c) => CoreNpkgReplayPolicy::RequireLiveReplay(c),
    };
    verify_npkg_bytes_with_policy_for_isa(&r.into_policy(rp), None)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_bytes_with_policy_for_isa(
    r: &NpkgVerifyPolicyRequest<'_>,
    tisa: O<&str>,
) -> WRes<Wit> {
    let nb = r.npkg_bytes;
    let mo = r.manifest_override_json;
    let (pk, pin) = r.auth.split();
    let cv = match verify_npkg_structural_bytes(nb) {
        Ok(v) => v,
        Err(e) => {
            return Err(werr(
                map_npkg_core_error_code(e.kind.code().as_bytes()),
                e.message,
            ))
        }
    };
    let cs = cv.symbols();
    let fat = cv.is_fat_multi_isa();
    let ex = cv.exec_text_slice();
    let xl = cv.exec_text_len();
    let sp0 = cv.spec_id();
    let ct0 = cv.contract_id();
    let ab0 = cv.abi_id();
    let ar0 = cv.artifact_blake3();
    let offs = [
        cv.symtab_off(),
        cv.metadata_off(),
        cv.witness_len(),
        cv.witness_off(),
        cv.approval_len(),
        cv.approval_off(),
    ];
    let tva = m(verify_npkg_header_and_metadata(
        cv.symtab_count(),
        offs,
        cv.metadata_slice(),
        [sp0, ct0, ab0],
    ))?;
    let wj = rj(
        cv.witness_slice(),
        r.symbol_receipts_override_json,
        "E_NPKG_WITNESS_MISMATCH",
        ec(E::WitnessInvalid),
    )?;
    let (sp, aso, sy, exp, oi) = if fat {
        let pr = match tisa {
            Some(s) => NpkgCoreIsaProfile::parse_strict(s),
            None => None,
        };
        let slices = cv.fat_slices();
        let mut sl_idx: Option<usize> = None;
        if let Some(p_prof) = pr {
            let mut si: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= slices@.len(), decreases slices@.len() - si))]
            while si < slices.len() {
                if (slices[si].isa_profile() as u8) == (p_prof as u8) && sl_idx.is_none() {
                    sl_idx = Some(si);
                }
                si = si + 1;
            }
        }
        let p_slice: &[u8] = match sl_idx {
            Some(idx) if idx < slices.len() => slices[idx].payload_slice(),
            _ => &[],
        };
        let el = m(cic_verify_npkg_fat_precheck(
            tisa.is_some(),
            pr.is_some(),
            sl_idx.is_some(),
            pk.is_some(),
            p_slice,
        ))?;
        let ri = nd(tisa, E::TargetIsaRequired)?;
        let em = if el {
            Some(audit_so_exported_symbols(p_slice)?)
        } else {
            None
        };
        let (s_v, e_m) = bsyms(cs, ex, Some(ri), em.as_ref(), None, Some(p_slice))?;
        let sl_b3 = match sl_idx {
            Some(idx) if idx < slices.len() => *slices[idx].artifact_blake3(),
            _ => return Err(wve(E::IsaSliceNotFound)),
        };
        (p_slice, sl_b3, s_v, e_m, Some(ri.to_owned()))
    } else {
        let pay = cv.payload_slice();
        let ok = match tisa {
            None => true,
            Some(x) => {
                let mut all_m = !cs.is_empty();
                let mut ci: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= cs@.len(), decreases cs@.len() - ci))]
                while ci < cs.len() {
                    if cs[ci].isa() != x {
                        all_m = false;
                    }
                    ci = ci + 1;
                }
                all_m
            }
        };
        m(verify_npkg_single_elf_precheck(
            cv.flags(),
            ex.len(),
            ok,
            pay,
        ))?;
        match parse_elf64_header(pay) {
            Ok(_) => {}
            Err(_) => return Err(wve(E::ElfHeaderInvalid)),
        }
        let (pv, exp_m) = audit_so_single_elf(cv.flags(), ex, ok, tva, pay)?;
        let (s_v, _) = bsyms(cs, ex, None, Some(&exp_m), Some(pv), None)?;
        let oi_v = match tisa {
            Some(x) => Some(x.to_owned()),
            None => None,
        };
        (pay, b3_bytes(pay), s_v, exp_m, oi_v)
    };
    let rr = r.replay_policy.live();
    let ids = [sp0, ct0, ab0, ar0, &aso];
    let (ao, po, psi) = match (pk, pin) {
        (Some(k), pn) => {
            let ap_json = rj(
                cv.approval_slice(),
                mo,
                "E_NPKG_APPROVAL_MISMATCH",
                ec(E::ApprovalInvalid),
            )?;
            let ap_str = need(ap_json, "E_NPKG_MISSING_APPROVAL")?;
            let ap = verify_npkg_approval_and_payload(sp, ap_str.as_str(), k)?;
            ap.verify_binding(ids, fat)?;
            if let Some(p) = pn {
                verify_pinned_artifacts(sy.as_slice(), p)?;
                p.check_policy(ab0, ct0, wj.is_some())?;
            }
            (true, pn.is_some(), None)
        }
        (None, Some(p)) => {
            if mo.is_some() {
                let _ = rj(
                    cv.approval_slice(),
                    mo,
                    "E_NPKG_APPROVAL_MISMATCH",
                    ec(E::ApprovalInvalid),
                )?;
            }
            verify_pinned_artifacts(sy.as_slice(), p)?;
            p.check_policy(ab0, ct0, wj.is_some())?;
            let psi_v = match &wj {
                Some(w_s) => Some(vkb(w_s.as_str(), ids, fat, &exp, p, rr)?),
                None => None,
            };
            (false, true, psi_v)
        }
        (None, None) => (false, false, None),
    };
    let f = [rr, ao, po, wj.is_some(), psi.is_some()];
    let v = m(wc_npkg_auth_and_verdict(
        pk.is_some(),
        pin.is_some(),
        f,
        sy.len(),
        xl,
        uflat(xl, cs),
    ))?;
    let hd = [
        cv.header_blake3(),
        sp0,
        ct0,
        ab0,
        ar0,
        &aso,
        cv.exec_text_blake3(),
    ];
    Ok(bwit(nb, hd, cv.exec_text_off(), &v, sy, (None, psi, oi)))
}
