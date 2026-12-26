use crate::*;
use noble_pcc::{
    pqc_lms::LmsPublicKey as Pk,
    release::{ReleasePolicy as Rp, UntrustedReceipt as Ur},
};
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::*;
pub use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::{
    SymbolReceiptDigestInput, VerifiedWitnessAuditVerdict,
};
pub use noble_pcc_elf_core::tcb_parsers::witness_verify_core::*;
pub use noble_verify_core::npkg_core::*;
use noble_verify_core::npkg_v3_core::NpkgV3StructuralView as V3s;
use serde::Serialize;
use std::{collections::BTreeMap as Bm, path::PathBuf as Pb};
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
type Sm = Bm<S, (B3, U, u64)>;
type Sym = VerifiedNpkgSymbol;
type Wit = VerifiedNpkgWitness;
type Psp = PinnedSpecPolicy;
type Vpr<'a> = NpkgVerifyPolicyRequest<'a>;
type Flat = NpkgFlatSymbolEntry;
type Ceb = CertifiedExecutionBound;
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
pub(crate) fn ck(b: bool, e: E) -> WRes {
    chk(b, ec(e))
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
        [a, b, d, f, g].map(str::as_bytes),
        &mut v,
    ))
}
wit_st!(VerifiedNpkgSymbol {
    s S: name, isa, slice_blake3;
    c u32: offset, size, stack_bound;
    c u64: vaddr;
});
impl Sym {
    pub(crate) fn from_flat(s: &Flat, vaddr: u64, b3: &B3) -> Self {
        Self {
            name: s.name().into(),
            offset: s.exec_offset(),
            size: s.size_bytes(),
            stack_bound: s.stack_bound_bytes(),
            isa: s.isa().into(),
            vaddr,
            slice_blake3: hex32(b3),
        }
    }
}
def_fixed!(NpkgFixed, NPKG_FIXED, { schema = NPKG_WITNESS_SCHEMA, authenticated: bool = true, wx_clean: bool = true });
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedNpkgWitness as W; fn f() -> W { W { fx: todo!(), status: todo!(), verification_depth: todo!(), code_bound: todo!(), auth_mode: todo!(), admitted: todo!(), verified: todo!(), live_replayed: todo!(), independent_kernel_verified: todo!(), unverified_text_bytes: todo!(), uncovered_text_bytes: todo!(), npkg_blake3: todo!(), header_blake3: todo!(), spec_id: todo!(), contract_id: todo!(), abi_id: todo!(), artifact_blake3: todo!(), so_blake3: todo!(), exec_text_blake3: todo!(), exec_text_off: todo!(), exec_text_len: todo!(), exported_symbol_count: todo!(), authenticated_symbol_count: todo!(), replayed_symbol_count: todo!(), verified_symbol_count: todo!(), symbols: todo!(), execution_model: todo!(), exec_fn: todo!(), peak_stack_fn: todo!(), proven_execution_bound: todo!(), pinned_spec_ids: todo!(), target_isa: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgWitness {
    #[serde(flatten)]
    fx: NpkgFixed,
    status: SS,
    #[serde(skip_serializing_if = "O::is_none")]
    verification_depth: O<SS>,
    #[serde(skip_serializing_if = "O::is_none")]
    code_bound: O<bool>,
    auth_mode: SS,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    uncovered_text_bytes: u64,
    npkg_blake3: String,
    header_blake3: S,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    artifact_blake3: S,
    so_blake3: S,
    exec_text_blake3: S,
    exec_text_off: u64,
    exec_text_len: u64,
    exported_symbol_count: usize,
    authenticated_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
    symbols: V<Sym>,
    execution_model: O<S>,
    exec_fn: O<S>,
    peak_stack_fn: O<S>,
    proven_execution_bound: O<Ceb>,
    pinned_spec_ids: O<Bm<S, S>>,
    #[serde(skip_serializing_if = "O::is_none")]
    target_isa: O<S>,
}
impl Wit {
    wc_getters!(
        sub fx [schema]: SS;
        sub fx [authenticated, wx_clean]: bool;
        copy [status, auth_mode]: SS;
        copy [verification_depth]: O<SS>;
        copy [code_bound]: O<bool>;
        copy [admitted, verified, live_replayed, independent_kernel_verified]: bool;
        copy [unverified_text_bytes, uncovered_text_bytes, exec_text_off, exec_text_len]: u64;
        copy [exported_symbol_count, authenticated_symbol_count, replayed_symbol_count, verified_symbol_count]: usize;
        str [npkg_blake3, header_blake3, spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3];
        slice [symbols: Sym];
        opt_str [execution_model, exec_fn, peak_stack_fn, target_isa];
    );
    pub const fn unverified_symbol_bytes(&self) -> u64 {
        cic_unverified_symbol_bytes(self.unverified_text_bytes, self.uncovered_text_bytes)
    }
}
pub(crate) fn uspan(l: u64, sp: impl Iterator<Item = (u32, u32)>) -> u64 {
    compute_uncovered_span_bytes(l, &mut sp.collect::<V<_>>())
}
pub(crate) fn uflat(l: u64, sy: &[Flat]) -> u64 {
    uspan(l, sy.iter().map(|s| (s.exec_offset(), s.size_bytes())))
}
pub(crate) fn v3_pin(p: &Psp, s: &V3s<'_>, sy: &[Sym], sp: &Bm<S, B3>) -> WRes<O<Bm<S, S>>> {
    let (ab, ct) = (s.abi_id(), s.contract_id());
    verify_pinned_artifacts(sy, p)?;
    if cic_v3_pin_can_skip(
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
                x.name.clone(),
                (h32(&x.slice_blake3)?, x.size as U, x.vaddr),
            ))
        })
        .collect::<WRes<Sm>>()?;
    Ok(Some(verify_pinned_spec_coverage(&e, sp, p)?))
}
fn bwit(
    nb: &[u8],
    hd: [&B3; 7],
    ex_off: u64,
    v: &VerifiedWitnessAuditVerdict,
    sy: V<Sym>,
    bm: O<(S, S, S, Ceb)>,
    psi: O<Bm<S, S>>,
    isa: O<S>,
) -> Wit {
    let ([h0, h1, h2, h3, h4, h5, h6], (em, ef, pf, pb)) = (
        hd.map(hex32),
        bm.map_or(Default::default(), |(a, b, d, f)| {
            (Some(a), Some(b), Some(d), Some(f))
        }),
    );
    Wit {
        fx: NPKG_FIXED,
        status: v.status(),
        verification_depth: v.verification_depth_label(),
        code_bound: v.code_bound(),
        auth_mode: v.auth_mode(),
        admitted: v.admitted(),
        verified: v.verified(),
        live_replayed: v.live_replayed(),
        independent_kernel_verified: v.independent_kernel_verified(),
        unverified_text_bytes: v.unverified_text_bytes(),
        uncovered_text_bytes: v.uncovered_text_bytes(),
        npkg_blake3: b3_hex(nb),
        header_blake3: h0,
        spec_id: h1,
        contract_id: h2,
        abi_id: h3,
        artifact_blake3: h4,
        so_blake3: h5,
        exec_text_blake3: h6,
        exec_text_off: ex_off,
        exec_text_len: v.exec_text_len(),
        exported_symbol_count: v.exported_symbol_count(),
        authenticated_symbol_count: v.exported_symbol_count(),
        replayed_symbol_count: v.replayed_symbol_count(),
        verified_symbol_count: v.verified_symbol_count(),
        symbols: sy,
        execution_model: em,
        exec_fn: ef,
        peak_stack_fn: pf,
        proven_execution_bound: pb,
        pinned_spec_ids: psi,
        target_isa: isa,
    }
}
pub(crate) fn v3_wit(
    nb: &[u8],
    s: &V3s<'_>,
    v: &VerifiedWitnessAuditVerdict,
    sy: V<Sym>,
    psi: O<Bm<S, S>>,
    isa: O<S>,
    bm: O<(S, S, S, Ceb)>,
) -> Wit {
    bwit(
        nb,
        [
            s.header_blake3(),
            s.spec_id(),
            s.contract_id(),
            s.abi_id(),
            s.artifact_blake3(),
            s.artifact_blake3(),
            s.exec_text_blake3(),
        ],
        s.exec_text_off(),
        v,
        sy,
        bm.filter(|_| v.spec_verified()),
        psi,
        isa,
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
fn vkb(raw: &str, ids: [&B3; 5], fat: bool, exp: &Sm, pin: &Psp, rr: bool) -> WRes<Bm<S, S>> {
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
    m(cic_check_keyless_bundle_final(rr, ap, ss.len(), exp.len()))?;
    for e in ents {
        let n = sl(e.name);
        let s3 = nd(exp.get(n), E::SymbolReceiptMismatch)?.0;
        let rc: Ur =
            serde_json::from_str(sl(e.receipt_json)).map_err(|_| wve(E::SymbolReceiptParse))?;
        m(verify_keyless_bundle_entry([
            pin.stmt_pin(n).is_none_or(|p| p == e.stmt_b3),
            axioms_permitted(&rc.axioms),
            e.artifact_b3 == s3
                && rc
                    .revalidate_against(&pol, s3, e.claim_id)?
                    .receipt_blake3()
                    == sl(e.receipt_b3),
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
        fi_s.map(str::as_bytes),
        ei.as_deref().map(|x| (x, tva)),
        pay,
        &mut out,
    ))?;
    let (mut sy, mut exp) = (vec![], Bm::new());
    for &(i, _, z, va, b3) in &out[..n] {
        let f = &fl[i];
        exp.insert(f.name().into(), (b3, z as U, va));
        sy.push(Sym::from_flat(f, va, &b3));
    }
    Ok((sy, exp))
}
pub fn verify_npkg_bytes(r: &NpkgVerifyRequest<'_>) -> WRes<Wit> {
    verify_npkg_bytes_with_policy_for_isa(&r.into_policy(r.replay_policy.clone()), None)
}
pub fn verify_npkg_bytes_with_policy_for_isa(r: &Vpr<'_>, tisa: O<&str>) -> WRes<Wit> {
    let (nb, mo, (pk, pin)) = (r.npkg_bytes, r.manifest_override_json, r.auth.split());
    let cv = verify_npkg_structural_bytes(nb).map_err(|e| {
        werr(
            map_npkg_core_error_code(e.kind.code().as_bytes()),
            e.message,
        )
    })?;
    let (cs, sp0, ct0, ab0, ar0, fat, ex, xl) = (
        cv.symbols(),
        cv.spec_id(),
        cv.contract_id(),
        cv.abi_id(),
        cv.artifact_blake3(),
        cv.is_fat_multi_isa(),
        cv.exec_text_slice(),
        cv.exec_text_len(),
    );
    let tva = m(verify_npkg_header_and_metadata(
        cv.symtab_count(),
        [
            cv.symtab_off(),
            cv.metadata_off(),
            cv.witness_len(),
            cv.witness_off(),
            cv.approval_len(),
            cv.approval_off(),
        ],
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
        let need_el = m(cic_verify_npkg_fat_precheck(
            tisa.is_some(),
            pr.is_some(),
            sl.is_some(),
            pk.is_some(),
            p,
        ))?;
        let ri = nd(tisa, E::TargetIsaRequired)?;
        let em = need_el.then(|| audit_so_exported_symbols(p)).transpose()?;
        let (s, e) = bsyms(cs, ex, Some(ri), em.as_ref(), None, Some(p))?;
        (
            p,
            *nd(sl, E::IsaSliceNotFound)?.artifact_blake3(),
            s,
            e,
            Some(ri.into()),
        )
    } else {
        let pay = cv.payload_slice();
        m(verify_npkg_single_elf_precheck(
            cv.flags(),
            ex.len(),
            tisa.is_none_or(|x| !cs.is_empty() && cs.iter().all(|s| s.isa() == x)),
            pay,
        ))?;
        ck(
            noble_pcc_elf_core::elf64_loader::parse_elf64_header(pay).is_ok(),
            E::ElfHeaderInvalid,
        )?;
        let (_, _, seg, px) = extract_single_wx_clean_pf_x(pay, ec(E::ExecTextMismatch))?;
        m(verify_npkg_single_elf_match(ex, px, tva, seg.p_vaddr))?;
        let exp = audit_so_exported_symbols(pay)?;
        let (s, _) = bsyms(cs, ex, None, Some(&exp), Some(seg.p_vaddr), None)?;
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
    let cp = |p: &Psp| -> WRes {
        verify_pinned_artifacts(&sy, p)?;
        p.check_policy(ab0, ct0, wj.is_some())
    };
    let (ao, po, psi) = match (pk, pin) {
        (Some(k), pn) => {
            let ap =
                verify_npkg_approval_and_payload(sp, need(ra()?, ne!("MISSING_APPROVAL"))?, k)?;
            m(verify_npkg_approval_identity_binding(
                ids,
                [ap.spec_id(), ap.contract_id(), ap.abi_id(), ap.so_blake3()],
                fat,
            ))?;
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
    let v = m(wc_npkg_auth_and_verdict(
        pk.is_some(),
        pin.is_some(),
        [rr, ao, po, wj.is_some(), psi.is_some()],
        sy.len(),
        xl,
        uflat(xl, cs),
    ))?;
    Ok(bwit(
        nb,
        [
            cv.header_blake3(),
            sp0,
            ct0,
            ab0,
            ar0,
            &aso,
            cv.exec_text_blake3(),
        ],
        cv.exec_text_off(),
        &v,
        sy,
        None,
        psi,
        oi,
    ))
}
