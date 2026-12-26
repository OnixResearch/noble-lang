use crate::*;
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
    tcb_parsers::{cic_ev_wc_core::*, roles_ast_wc_core as rac, wc_pin_ssa_core as wps},
};
pub use noble_verify_core::npkg_core::*;
use noble_verify_core::npkg_v3_core::NpkgV3StructuralView as V3s;
use serde::{Serialize, Serializer};
use std::{collections::BTreeMap as Bm, ops::Deref, path::PathBuf as Pb};
pub(crate) mod approval;
mod cli;
mod pinned;
pub use approval::*;
pub use cli::*;
pub use pinned::*;
pub const NPKG_STATIC_UNREPLAYED_STATUS: SS = AUTHENTICATED_UNREPLAYED_STATUS;
const MAX_PUBKEY_JSON_BYTES: u64 = MAX_PK_JSON;
const MAX_PINNED_SPEC_MANIFEST_BYTES: u64 = MAX_PIN_MAN;
pub(crate) type E = CoreWitnessVerifyError;
pub type PackageSoLiveReplayConfig = CorePackageSoLiveReplayConfig<Pb>;
pub type NpkgReplayPolicy<'a> = CoreNpkgReplayPolicy<'a, PackageSoLiveReplayConfig>;
pub type NpkgAuthPolicy<'a> = CoreNpkgAuthPolicy<'a, Pk, PinnedSpecPolicy>;
pub type NpkgVerifyRequest<'a> = CoreNpkgVerifyRequest<'a, Pk, NpkgReplayPolicy<'a>>;
pub type NpkgVerifyPolicyRequest<'a> =
    CoreNpkgVerifyPolicyRequest<'a, NpkgAuthPolicy<'a>, NpkgReplayPolicy<'a>>;
pub type VerifiedNpkgSymbol = wps::CoreVerifiedNpkgSymbol<WcStr>;
type Sm = Bm<S, (B3, U, u64)>;
type Sym = VerifiedNpkgSymbol;
type Wit = VerifiedNpkgWitness;
type Flat = NpkgFlatSymbolEntry;
type WitInner = wps::CoreNpkgWitnessInner<WcStr, WcVec<Sym>>;
pub(crate) fn wve(e: E) -> WitnessCheckError {
    let k = e.witness_error_code();
    werr(k, k)
}
pub(crate) fn m<T>(r: Result<T, E>) -> WRes<T> {
    r.map_err(wve)
}
pub(crate) const fn ec(e: E) -> SS {
    e.witness_error_code()
}
pub(crate) fn nd<T>(o: O<T>, e: E) -> WRes<T> {
    need(o, ec(e))
}
pub fn compute_symbol_receipt_bundle_blake3(
    a: &str,
    b: &str,
    d: &str,
    f: &str,
    g: &str,
    xs: &[SymbolReceiptDigestInput<'_>],
) -> S {
    let mut v: V<_> = xs.iter().map(wc_sym_receipt_fields).collect();
    hex32(&compute_symbol_receipt_bundle_digest(
        sb([a, b, d, f, g]),
        &mut v,
    ))
}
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
ser_json_str!(Wit, |s| s.inner.json_str());
impl Wit {
    g!(c [admitted, independent_kernel_verified]: bool; s [npkg_blake3];);
}
pub(crate) fn uflat(l: u64, sy: &[Flat]) -> u64 {
    compute_uncovered_span_bytes(
        l,
        &mut sy
            .iter()
            .map(|s| (s.exec_offset(), s.size_bytes()))
            .collect::<V<_>>(),
    )
}
pub(crate) fn v3_pin(
    p: &PinnedSpecPolicy,
    s: &V3s<'_>,
    sy: &[Sym],
    sp: &Bm<S, B3>,
) -> WRes<O<Bm<S, S>>> {
    let (ab, ct) = (s.abi_id(), s.contract_id());
    verify_pinned_artifacts(sy, p)?;
    if wps::v3_pin_should_skip_core(
        s.witness_slice().is_empty(),
        p.check_policy(ab, ct, false).is_ok(),
    ) {
        return Ok(None);
    }
    p.check_policy(ab, ct, true)?;
    p.check_bundle(&hex32(s.proof_table_blake3()))?;
    let e = sy
        .iter()
        .map(|x| {
            Ok((
                x.name().into(),
                (h32(x.slice_blake3())?, x.size() as U, x.vaddr()),
            ))
        })
        .collect::<WRes<Sm>>()?;
    Ok(Some(verify_pinned_spec_coverage(&e, sp, p)?))
}
type WitExt = (O<(S, S, S, CertifiedExecutionBound)>, O<Bm<S, S>>, O<S>);
fn bwit(
    nb: &[u8],
    hd: [&B3; 7],
    xo: u64,
    v: &VerifiedWitnessAuditVerdict,
    sy: V<Sym>,
    ex: WitExt,
) -> Wit {
    let nb3 = b3_bytes(nb);
    let (em, ef, pf, pb) = ex.0.map_or(Default::default(), |(a, b, d, f)| {
        (Some(a), Some(b), Some(d), Some(f))
    });
    let (bj, pj, o) = (rj_s(&pb), rj_s(&ex.1), [em, ef, pf, ex.2]);
    let (b3s, op) = (
        [&nb3, hd[0], hd[1], hd[2], hd[3], hd[4], hd[5], hd[6]],
        o.each_ref().map(|x| ob(x.as_deref())),
    );
    let (m, j) = mj(8192 + sy.len() * 512 + bj.len() + pj.len(), |b| {
        let (out, s2) = b.split_at_mut(b.len() / 2);
        wps::wc_npkg_format_witness_and_syms_core(out, s2, v, xo, b3s, &sy, sb([&bj, &pj]), op)
    })
    .unwrap_or_else(|_| (rac::CoreNpkgMetaCopy::from_verdict(v, xo), "{}".into()));
    let h6 = [hd[0], hd[1], hd[2], hd[3], hd[4], hd[6]].map(|d| ws(hex32(d)));
    let inner = WitInner::from_verified(m, h6, wv(sy), o.map(|x| x.map(ws)), ws(j));
    let (admitted, independent_kernel_verified) = (v.admitted(), v.independent_kernel_verified());
    Wit {
        admitted,
        independent_kernel_verified,
        npkg_blake3: hex32(&nb3),
        inner,
    }
}
pub(crate) fn v3_wit(
    nb: &[u8],
    s: &V3s<'_>,
    v: &VerifiedWitnessAuditVerdict,
    sy: V<Sym>,
    psi: O<Bm<S, S>>,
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
    bwit(
        nb,
        hd,
        s.exec_text_off(),
        v,
        sy,
        (bm.filter(|_| v.spec_verified()), psi, isa),
    )
}
fn rj<'a>(e: &'a [u8], o: O<&'a str>, mm: SS, iv: SS) -> WRes<O<&'a str>> {
    let p = |s: &'a str| parse_json(s, iv, iv);
    let Some((a, b)) = wc_dual_json_str(!e.is_empty(), std::str::from_utf8(e).ok(), o, iv)
        .map_err(|c| werr(c, c))?
    else {
        return Ok(None);
    };
    let va = p(a)?;
    if let Some(es) = b {
        chk(p(es)? == va, mm)?;
    }
    Ok(Some(a))
}
pub fn parse_lms_pubkey_json(raw: &str) -> WRes<Pk> {
    let (a, b) = m(extract_lms_pubkey_hex_from_json(raw.as_bytes()))?;
    parse_lms_pubkey_hex(&raw[a..b])
}
fn vkb(
    raw: &str,
    ids: [&B3; 5],
    fat: bool,
    exp: &Sm,
    pin: &PinnedSpecPolicy,
    rr: bool,
) -> WRes<Bm<S, S>> {
    let mut buf = vec![CoreKeylessSymEntry::empty(); MAX_KL_SYMS];
    let pb = m(parse_keyless_bundle_json(
        raw.as_bytes(),
        ids,
        fat,
        &mut buf,
    ))?;
    pin.check_bundle(&hex32(&pb.bundle_digest))?;
    let (ents, mut ss, mut ap, pol, sl) = (
        &buf[..pb.sym_count],
        Bm::new(),
        true,
        Rp::pinned_435(),
        |r: (U, U)| &raw[r.0..r.1],
    );
    for e in ents {
        let n = sl(e.name);
        ss.insert(n.into(), e.spec_id);
        ap &= pin.stmt_pin(n).is_some();
    }
    let vm = verify_pinned_spec_coverage(exp, &ss, pin)?;
    wps::verify_keyless_bundle_final_core(rr, ap, ss.len(), exp.len()).map_err(wps_e)?;
    for e in ents {
        let n = sl(e.name);
        let s3 = nd(exp.get(n), E::SymbolReceiptMismatch)?.0;
        let rc: Ur =
            serde_json::from_str(sl(e.receipt_json)).map_err(|_| wve(E::SymbolReceiptParse))?;
        let ok_r = e.artifact_b3 == s3
            && rc
                .revalidate_against(&pol, s3, e.claim_id)?
                .receipt_blake3()
                == sl(e.receipt_b3);
        m(verify_keyless_bundle_entry([
            pin.stmt_pin(n).is_none_or(|p| p == e.stmt_b3),
            axioms_permitted(&rc.axioms),
            ok_r,
        ]))?;
    }
    Ok(vm)
}
fn bsyms(
    fl: &[Flat],
    ex: &[u8],
    fi_s: O<&str>,
    em: O<&Sm>,
    tva: O<u64>,
    pay: O<&[u8]>,
) -> WRes<(V<Sym>, Sm)> {
    let fi: V<_> = fl
        .iter()
        .map(|s| {
            (
                s.name().as_bytes(),
                s.isa().as_bytes(),
                s.exec_offset(),
                s.size_bytes(),
            )
        })
        .collect();
    let ei: O<V<_>> = em.map(|x| {
        x.iter()
            .map(|(k, &(b, z, v))| (k.as_bytes(), b, z, v))
            .collect()
    });
    let mut out = vec![(0, 0, 0, 0, [0; 32]); fl.len().min(MAX_KL_SYMS)];
    let n = m(verify_npkg_slice_symbols(
        &fi,
        ex,
        ob(fi_s),
        ei.as_deref().map(|x| (x, tva)),
        pay,
        &mut out,
    ))?;
    let (mut sy, mut exp) = (vec![], Bm::new());
    for &(i, _, z, va, b3) in &out[..n] {
        exp.insert(fl[i].name().into(), (b3, z as U, va));
        sy.push(sym_from_flat(&fl[i], va, &b3));
    }
    Ok((sy, exp))
}
pub fn verify_npkg_bytes(r: &NpkgVerifyRequest<'_>) -> WRes<Wit> {
    verify_npkg_bytes_with_policy_for_isa(&r.into_policy(r.replay_policy.clone()), None)
}
pub fn verify_npkg_bytes_with_policy_for_isa(
    r: &NpkgVerifyPolicyRequest<'_>,
    tisa: O<&str>,
) -> WRes<Wit> {
    let (nb, mo, (pk, pin)) = (r.npkg_bytes, r.manifest_override_json, r.auth.split());
    let cv = verify_npkg_structural_bytes(nb).map_err(|e| {
        werr(
            map_npkg_core_error_code(e.kind.code().as_bytes()),
            e.message,
        )
    })?;
    let (cs, fat, ex, xl) = (
        cv.symbols(),
        cv.is_fat_multi_isa(),
        cv.exec_text_slice(),
        cv.exec_text_len(),
    );
    let (sp0, ct0, ab0, ar0) = (
        cv.spec_id(),
        cv.contract_id(),
        cv.abi_id(),
        cv.artifact_blake3(),
    );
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
        ne!("WITNESS_MISMATCH"),
        ec(E::WitnessInvalid),
    )?;
    let (sp, aso, sy, exp, oi) = if fat {
        let pr = tisa.and_then(NpkgCoreIsaProfile::parse_strict);
        let sl = pr.and_then(|p| cv.fat_slices().iter().find(|s| s.isa_profile() == p));
        let p = sl.map_or(&[][..], |s| s.payload_slice());
        let el = m(cic_verify_npkg_fat_precheck(
            tisa.is_some(),
            pr.is_some(),
            sl.is_some(),
            pk.is_some(),
            p,
        ))?;
        let ri = nd(tisa, E::TargetIsaRequired)?;
        let em = el.then(|| audit_so_exported_symbols(p)).transpose()?;
        let (s, e) = bsyms(cs, ex, Some(ri), em.as_ref(), None, Some(p))?;
        (
            p,
            *nd(sl, E::IsaSliceNotFound)?.artifact_blake3(),
            s,
            e,
            Some(ri.into()),
        )
    } else {
        let (pay, ok) = (
            cv.payload_slice(),
            tisa.is_none_or(|x| !cs.is_empty() && cs.iter().all(|s| s.isa() == x)),
        );
        m(verify_npkg_single_elf_precheck(
            cv.flags(),
            ex.len(),
            ok,
            pay,
        ))?;
        parse_elf64_header(pay).map_err(|_| wve(E::ElfHeaderInvalid))?;
        let (pv, exp) = audit_so_single_elf(cv.flags(), ex, ok, tva, pay)?;
        let (s, _) = bsyms(cs, ex, None, Some(&exp), Some(pv), None)?;
        (pay, b3_bytes(pay), s, exp, tisa.map(str::to_owned))
    };
    let (rr, ids) = (r.replay_policy.live(), [sp0, ct0, ab0, ar0, &aso]);
    let ra = || {
        rj(
            cv.approval_slice(),
            mo,
            ne!("APPROVAL_MISMATCH"),
            ec(E::ApprovalInvalid),
        )
    };
    let cp = |p: &PinnedSpecPolicy| -> WRes {
        verify_pinned_artifacts(&sy, p)?;
        p.check_policy(ab0, ct0, wj.is_some())
    };
    let (ao, po, psi) = match (pk, pin) {
        (Some(k), pn) => {
            let ap =
                verify_npkg_approval_and_payload(sp, need(ra()?, ne!("MISSING_APPROVAL"))?, k)?;
            let ai = [ap.spec_id(), ap.contract_id(), ap.abi_id(), ap.so_blake3()];
            rac::verify_npkg_approval_binding_with_witness_core(ap.core_witness(), ids, ai, fat)
                .map_err(rac_e)?;
            if let Some(p) = pn {
                cp(p)?;
            }
            (true, pn.is_some(), None)
        }
        (None, Some(p)) => {
            if mo.is_some() {
                ra()?;
            }
            cp(p)?;
            (
                false,
                true,
                wj.map(|w| vkb(w, ids, fat, &exp, p, rr)).transpose()?,
            )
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
