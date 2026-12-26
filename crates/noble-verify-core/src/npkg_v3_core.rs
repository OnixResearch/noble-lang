#![forbid(unsafe_code)]
use crate::{
    binary_delta_export::*,
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::OptionBNoStdExprAst as Ast,
    ports::*,
    pqc_lms::{ct_root_eq as ceq, hss_vd, lms_vd, *},
    recipe::*,
};
use alloc::{borrow::Cow, collections::BTreeMap};
pub use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::*;
pub use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::npkg_v3_pub::*;
use noble_pcc_elf_core::{
    nld1_nfat_core::parse_nfat_header, tcb_parsers::store_lms_delta_core::npkg_v3_api as vc,
    wx_hotswap_core::wx_seal_rx_after_verify,
};
define_kind_error!(NpkgV3Error, NpkgV3ErrorKind);
use vc::{Arch, Ek, Gw, Isa, Lay, Pm, Pv, RelMode, Rk, SemCls, WxErr, WxSlot, K};
use {
    NpkgAuthVerdict as Vd, NpkgV3AdmissionPolicy as P, NpkgV3Auth as A, NpkgV3CodeBound as Cb,
    NpkgV3Error as E, NpkgV3ProofEntry as Pe, NpkgV3ReplayPolicy as RP,
    NpkgV3ReplayedSymbolReceipt as Rep, NpkgV3SpecVerifiedView as Vw, NpkgV3StructuralView as SV,
    SealPermit as Sp,
};
type R<T = ()> = Result<T, E>;
type SymMap<X> = M<(String, String), X>;
macro_rules! from_v3 {
    ($($t:ty => $f:expr),* $(,)?) => {
        $(impl From<$t> for E {
            fn from(x: $t) -> Self { Self::ke($f(x)) }
        })*
    };
}
from_v3!(K => |k| k, vc::CoreErr => vc::map_core, vc::ObErr => vc::map_ob);
fn es() -> E {
    E::ke(K::StructuralInvalid)
}
pub use crate::pqc_lms::{is_dev_ci_hss_pubkey_bytes, is_dev_ci_lms_pubkey_bytes};
pub fn is_dev_ci_lms_pubkey(pk: &LmsPublicKey) -> B {
    is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())
}
pub fn is_dev_ci_hss_pubkey(pk: &HssPublicKey) -> B {
    is_dev_ci_hss_pubkey_bytes(&pk.to_bytes())
}
pub fn enforce_release_lms_key_custody(pk: &LmsPublicKey, p: Rk) -> R {
    Ok(vc::cust(p, is_dev_ci_lms_pubkey(pk))?)
}
pub fn enforce_release_hss_key_custody(pk: &HssPublicKey, p: Rk) -> R {
    enforce_release_lms_key_custody(pk.top_pk(), p)
}
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    vc::magic_ok(b).map_err(|_| E::new(K::StructuralInvalid, "E_SECONDARY_CONTAINER_FORBIDDEN"))
}
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> R {
    Ok(vc::no_v12(b)?)
}
pub fn enforce_default_spec_verified_mode(m: RelMode) -> R {
    Ok(vc::def_mode(m)?)
}
pub fn canonical_npkg_lms_signing_message_v3(i: &NpkgLmsSigningInputsV3) -> V<u8> {
    vc::lms_v3_msg(i, false).to_vec()
}
der_eq! {
    pub enum NpkgV3Auth<'a> {
        ProofReplayWithOptionalPins { expected_spec_id: O<B3>, expected_exec_text_blake3: O<B3>, expected_artifact_blake3: O<B3> },
        PinnedLmsSignatureV3 { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature, custody: Rk },
        PinnedEmbeddedLmsSignatureV3 { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature, custody: Rk },
        PinnedHssSignatureV3 { pubkey: &'a HssPublicKey, signature: &'a HssSignature, custody: Rk },
    }
}
sealed_record! {
    pub struct NpkgV3ProofEntry<'a>(
        0 raw m: vc::PeMeta<'a>,
        1 ref symbol_name: String => str,
        2 ref target_root: String => str,
    )
}
delegate_getters!(NpkgV3ProofEntry<'a> => 0 {
    copy symbol_index: U, copy isa_profile: Isa, copy stack_bound_bytes: u32,
    copy verification_depth: u32, copy nld1_slice: &'a [u8], copy rx_bytes: &'a [u8],
    const spec_id: &B3, const contract_id: &B3, const abi_id: &B3,
    const artifact_blake3: &B3, const nld1_blake3: &B3,
});
impl Pe<'_> {
    im!(s; key() -> (String, String) => (s.0.isa_profile.as_str().into(), s.1.clone()));
}
sealed_record! {
    pub struct NpkgV3StructuralView<'a>(
        0 raw m: vc::HdrMeta,
        1 raw h: vc::RawHdr,
        2 raw s: CommonNpkgSlices<'a>,
        3 ref symbols: V<NpkgFlatSymbolEntry> => [NpkgFlatSymbolEntry],
        4 ref fat_slices: V<NpkgFatSliceRecord<'a>> => [NpkgFatSliceRecord<'a>],
        5 ref proof_entries: V<Pe<'a>> => [Pe<'a>],
        6 raw spn: V<vc::Span>,
    )
}
delegate_getters!(NpkgV3StructuralView<'a> => 0 {
    copy layout: Lay, copy elf_kind: Ek, copy verification_depth: u32,
    copy proof_table_off: u64, copy proof_table_len: u64, const proof_table_blake3: &B3,
});
delegate_npkg_common!(NpkgV3StructuralView<'a> 1 2);
impl<'a> SV<'a> {
    cim! {
        s;
        pub proof_table_slice() -> &'a [u8] => s.2 .0[6];
        pub is_fat_multi_isa() -> B => matches!(s.0.layout, Lay::FatMultiIsa);
    }
    im! {
        s;
        lms_msg(e: B) -> V<u8> => vc::lms_v3_msg(&s.lms_signing_inputs_v3(), e).to_vec();
        pub canonical_lms_signing_message_v3() -> V<u8> => s.lms_msg(false);
        pub canonical_embedded_lms_signing_message_v3() -> V<u8> => s.lms_msg(true);
        pub native_exec_image() -> R<Cow<'a, [u8]>> => s.exec_image_for_arch(Arch::native().k(K::ExecArchAbsent)?);
        pub lms_signing_inputs_v3() -> NpkgLmsSigningInputsV3 => s.0.lms_inputs(&s.1);
        pub exec_image_for_arch(arch: Arch) -> R<Cow<'a, [u8]>> => {
            let (et, id) = (s.2 .0[2], arch.id());
            if vc::arch_has(&s.6, id).map_err(|_| E::new(K::ExecArchAbsent, arch.as_str()))? {
                return Ok(Cow::Borrowed(et));
            }
            let mut img = vec![0; et.len()];
            vc::arch_cp(et, &s.6, id, arch.trap_fill_byte(), &mut img)?;
            Ok(Cow::Owned(img))
        };
    }
}
#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: O<&'a SymMap<Ast>>,
    pub symbol_bindings: O<&'a SymMap<DeltaCodeBinding>>,
    pub limits: KernelCheckLimits,
}
/// ```compile_fail,E0063
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: todo!(), expected_symbol_spec_ids: None,
///     expected_statements: todo!(), limits: todo!(),
/// };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: todo!(), expected_symbol_spec_ids: None,
///     expected_statements: todo!(), symbol_bindings: None, limits: todo!(),
/// };
/// ```
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: &'a BTreeMap<(String, String), Ast>,
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
    pub limits: KernelCheckLimits,
}
impl<'a> P<'a> {
    cim!(s; pub replay_policy() -> RP<'a> => {
        let Self { base_checkpoint, expected_symbol_spec_ids, expected_statements, symbol_bindings, limits } = *s;
        RP { base_checkpoint, expected_symbol_spec_ids, expected_statements: Some(expected_statements), symbol_bindings: Some(symbol_bindings), limits }
    });
}
sealed_record! {
    pub struct NpkgV3ReplayedSymbolReceipt(
        0 raw d: vc::Dig, 1 ref symbol_name: String => str,
        2 ref target_root: String => str, 3 cref kernel_report: BinaryDeltaKernelReport,
    )
}
delegate_getters!(NpkgV3ReplayedSymbolReceipt => 0 {
    copy isa_profile: Isa, const spec_id: &B3, const artifact_blake3: &B3, const nld1_blake3: &B3,
});
sealed_record! {
    pub struct NpkgV3SpecVerifiedView<'a>(
        0 cref structure: SV<'a>, 1 cref auth_verdict: Vd, 2 ref replayed_symbols: V<Rep> => [Rep],
        3 copy statement_bound: B, 4 copy code_bound: B, 5 raw custody: (Rk, B),
    )
}
impl<'a> Vw<'a> {
    cim! {
        _s;
        pub authenticated() -> B => !matches!(_s.1, Vd::Unauthenticated);
        pub spec_verified() -> B => _s.3 && _s.4;
        pub admitted() -> B => _s.spec_verified() && _s.authenticated();
        pub live_replayed() -> B => true;
        pub independent_kernel_verified() -> B => false;
    }
    im!(s; pub replayed_symbol_count() -> U => s.2.len());
}
pub fn verify_npkg_v3_structural_bytes<'a>(raw: &'a [u8]) -> R<SV<'a>> {
    use K::*;
    let hw = vc::hdr_sec(raw)?;
    let sl = hw.section_spans().map(|sp| &raw[sp.off..sp.off + sp.len]);
    let (h, hm) = (parse_npkg_base_header(raw, es)?, vc::HdrMeta::from_hw(&hw));
    let (ix, l) = (hm.elf_kind == Ek::Exec, hm.layout);
    let (y, ps) = decode_npkg_symtab(sl[0], &h, vc::HDR_SZ, l, true, |_| es())?;
    let (et, pay, pt, n) = (sl[2], sl[3], sl[6], y.len());
    let inp: V<_> = y
        .iter()
        .zip(&ps)
        .map(|(s, &p)| {
            vc::SymInp::of(
                s.exec_offset(),
                s.size_bytes(),
                s.stack_bound_bytes(),
                p.wire_id(),
            )
        })
        .collect();
    let (mut spn, mut sb, mut isas) = (vec![vc::ZSPAN; n], vec![0; n], vec![0; n]);
    vc::build_spn(&inp, &mut spn, &mut sb, &mut isas)?;
    let (f, ar) = if hw.is_fat_multi_isa() {
        let hdr = parse_nfat_header(pay).k(StructuralInvalid)?;
        let rs = decode_nfat_entries_with_hdr(
            pay,
            hdr.slice_count,
            hdr.dir_end,
            |_| es(),
            |c| E::ke(vc::nfat_err(c)),
        )?;
        let ar = rs
            .iter()
            .map(|r| {
                Ok(vc::nfat_bind(
                    r.payload_slice(),
                    et,
                    ix,
                    r.isa_profile().wire_id(),
                    &spn,
                )?)
            })
            .collect::<R<V<_>>>()?;
        (rs, ar)
    } else {
        vc::single_bind(pay, et, ix, ps[0].wire_id())?;
        (vec![], vec![ps[0].wire_id()])
    };
    let (mut gs, mut trl, mut ms, mut trs) = (
        vec![vc::GZ; n],
        vec![0; n],
        vec![vc::ZPE; n],
        vec![(0, 0); n],
    );
    vc::build_pes(
        et, &spn, &ar, pt, &inp, &sb, &isas, &ps, &h, &mut gs, &mut trl, &mut ms, &mut trs,
    )?;
    let p = ms
        .into_iter()
        .zip(trs)
        .zip(&y)
        .map(|((m, (ts, tl)), s)| {
            let tr = core::str::from_utf8(&pt[ts..ts + tl]).k(StructuralInvalid)?;
            decode_binary_delta_export_with_limit(m.nld1_slice, MAX_DELTA_WIRE_BYTES)
                .k(ProofTampered)?;
            Ok(Pe(m, s.name().into(), tr.into()))
        })
        .collect::<R<_>>()?;
    Ok(SV(hm, h, CommonNpkgSlices(sl), y, f, p, spn))
}
fn lms_v3(st: &SV<'_>, pk: &LmsPublicKey, sg: &LmsSignature, cu: Rk, emb: B) -> R<(Vd, Rk, B)> {
    let (w, c, d) = vc::auth_lms_p(
        &pk.0,
        &sg.0,
        &st.lms_signing_inputs_v3(),
        cu,
        emb,
        !st.approval_slice().is_empty(),
    )?;
    Ok((Vd::LmsVerified(lms_vd(pk, &w)), c, d))
}
fn auth_verify(st: &SV<'_>, auth: &A<'_>) -> R<(Vd, Rk, B)> {
    use A::*;
    match *auth {
        ProofReplayWithOptionalPins {
            expected_spec_id: s,
            expected_exec_text_blake3: x,
            expected_artifact_blake3: a,
        } => {
            let (pin, c, d) = vc::auth_keyless(
                st.spec_id(),
                st.exec_text_blake3(),
                st.artifact_blake3(),
                s.as_ref(),
                x.as_ref(),
                a.as_ref(),
            )?;
            Ok((
                if pin {
                    Vd::KeylessBlake3Pin
                } else {
                    Vd::Unauthenticated
                },
                c,
                d,
            ))
        }
        PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => lms_v3(st, pubkey, signature, custody, false),
        PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => lms_v3(st, pubkey, signature, custody, true),
        PinnedHssSignatureV3 {
            pubkey: pk,
            signature: sg,
            custody: cu,
        } => {
            let (w, c, d) = vc::auth_hss_p(
                &pk.top_pk().0,
                &sg.signed_pub_key_sig().0,
                &sg.child_pk().0,
                &sg.msg_sig().0,
                &st.lms_signing_inputs_v3(),
                cu,
            )?;
            Ok((Vd::HssVerified(hss_vd(pk, sg.child_pk(), &w)), c, d))
        }
    }
}
pub fn verify_npkg_v3_auth(st: &SV<'_>, auth: &A<'_>) -> R<Vd> {
    Ok(auth_verify(st, auth)?.0)
}
pub fn verify_npkg_v3_and_replay_nld1<'a>(b: &'a [u8], auth: &A<'_>, rp: &RP<'_>) -> R<Vw<'a>> {
    use vc::K::*;
    let RP {
        base_checkpoint: cp,
        expected_symbol_spec_ids: sp,
        expected_statements: st,
        symbol_bindings: bd,
        limits,
    } = *rp;
    let (v, kn) = (verify_npkg_v3_structural_bytes(b)?, NoStdLeanKernel::new());
    let ((av, cust, dev), mut reps) = (auth_verify(&v, auth)?, vec![]);
    for e in &v.5 {
        let (k, tr) = (e.key(), &e.2);
        let es = st
            .map(|m| m.get(&k).cloned().k(UnboundStatement))
            .transpose()?;
        let bi = bd.map(|m| m.get(&k).k(BindingRequired)).transpose()?;
        vc::rep_pre(
            sp.is_none_or(|m| m.get(&k).is_some_and(|x| ceq(&e.0.spec_id, x))),
            cp.base_decl_names().contains(tr.as_str()),
            es.is_some(),
            bi.is_some(),
        )?;
        let pol = DeltaVerifyPolicy {
            target_root: Some(tr.clone()),
            expected_statement: es,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let rep = match bi {
            Some(cb) => kn.verify_binary_delta_export_with_code_binding(
                cp,
                e.0.nld1_slice,
                &pol,
                cb,
                e.0.rx_bytes,
            ),
            None => kn.verify_binary_delta_export(cp, e.0.nld1_slice, &pol),
        }
        .map_err(|err| E::ke(vc::map_dr(err.code.as_bytes())))?;
        vc::rep_cnt(
            bi.is_some(),
            rep.meaning_closure_blake3().is_some(),
            rep.delta_checked_decls(),
            rep.delta_checked_theorems(),
        )?;
        reps.push(Rep(e.0.digests(), e.1.clone(), tr.clone(), rep));
    }
    vc::rep_post(reps.len(), v.3.len())?;
    Ok(Vw(v, av, reps, st.is_some(), bd.is_some(), (cust, dev)))
}
pub const fn npkg_v3_auth_is_unauthenticated(auth: &A<'_>) -> B {
    match auth {
        A::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: x,
            expected_artifact_blake3: a,
        } => vc::keyless_unauth(x.is_some(), a.is_some()),
        _ => false,
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3CodeBound { view: todo!(), verus_genesis_witnesses: vec![] };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let v: &NpkgV3SpecVerifiedView<'_> = todo!();
/// let _: &NpkgV3CodeBound<'_> = v;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: V<Gw>,
}
impl_getters!(NpkgV3CodeBound<'a> { cref view: Vw<'a>, ref verus_genesis_witnesses: [Gw] });
impl<'a> Cb<'a> {
    im!(s; pub verus_genesis_witness_count() -> U => s.verus_genesis_witnesses.len());
    pub fn mint_code_bound_seal_permit(&self) -> R<Sp> {
        let img = self.view.0.native_exec_image()?;
        Ok(Sp {
            exec_len: img.len(),
            exec_image_blake3: blake3_bytes(img.as_ref()),
            provenance: Pv::CodeBoundOnly,
        })
    }
}
fn upgrade_permit(cb: &Cb<'_>, prov: Pv) -> R<Sp> {
    let mut p = cb.mint_code_bound_seal_permit()?;
    p.provenance = prov;
    Ok(p)
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3Admitted { code_bound: todo!() };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _: &NpkgV3Admitted<'_> = c;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3Admitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3Admitted<'a> => code_bound {
    const view: &Vw<'a>,
    fn verus_genesis_witness_count: U,
    fn verus_genesis_witnesses: &[Gw]
});
impl<'a> NpkgV3Admitted<'a> {
    pub fn mint_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Pv::Admitted)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3IntegrityAdmitted { code_bound: todo!() };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let a: &NpkgV3IntegrityAdmitted<'_> = todo!();
/// let _: &NpkgV3Admitted<'_> = a;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3IntegrityAdmitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3IntegrityAdmitted<'a> => code_bound { const view: &Vw<'a>, fn verus_genesis_witness_count: U });
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    cim!(_s; pub semantics_class() -> SemCls => SemCls::IntegrityByteBindingOnly);
    pub fn mint_integrity_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Pv::IntegrityBindingOnly)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = SealPermit { exec_len: 4, exec_image_blake3: [0; 32], provenance: SealPermitProvenance::Admitted };
/// ```
/// ```compile_fail,E0599
/// use noble_verify_core::*;
/// let p: SealPermit = todo!();
/// let _ = p.clone();
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct SealPermit {
    exec_len: usize,
    exec_image_blake3: [u8; 32],
    provenance: SealPermitProvenance,
}
impl_getters!(Sp { copy exec_len: U, cref exec_image_blake3: B3, copy provenance: Pv });
impl Sp {
    cim! {
        s;
        pub is_admitted() -> B => matches!(s.provenance, Pv::Admitted);
        pub is_integrity_admitted() -> B => matches!(s.provenance, Pv::IntegrityBindingOnly);
    }
    im!(s; pub matches_staged_bytes(code: &[u8]) -> B => {
        let Self { exec_len, exec_image_blake3, provenance: _ } = s;
        vc::permit_match(*exec_len, exec_image_blake3, code)
    });
}
fn pol_w(v: &Vw<'_>, p: &P<'_>, m: Pm) -> R<vc::PolWit> {
    Ok(vc::pol_ok(
        v.0.version(),
        v.5 .0,
        v.5 .1,
        v.authenticated(),
        v.admitted(),
        m,
        v.0.native_exec_image().is_ok(),
        v.0 .3.len(),
        p.expected_statements.len(),
        p.symbol_bindings.len(),
        v.2.len(),
    )?)
}
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    use K::*;
    let view = verify_npkg_v3_and_replay_nld1(b, auth, &policy.replay_policy())?;
    let pw = pol_w(&view, policy, Pm::CodeBound)?;
    let wits: V<_> = view
        .0
         .5
        .iter()
        .zip(&view.2)
        .map(|(e, r)| {
            let bind = policy.symbol_bindings.get(&e.key()).k(BindingRequired)?;
            let obs = r.3.meaning_closure_blake3().k(CodeBindingMismatch)?;
            Ok(vc::sym_wit(
                b,
                e.0.rx_bytes,
                &obs,
                &bind.meaning_closure_blake3,
                pw.dev_key_allowed(),
            )?)
        })
        .collect::<R<_>>()?;
    vc::cb_card(wits.len(), view.0 .3.len())?;
    Ok(Cb {
        view,
        verus_genesis_witnesses: wits,
    })
}
pub fn verify_npkg_v3_and_admit<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    let hi = policy.expected_statements.values().any(|s| {
        s.visit_consts(U::MAX, || (), |n, pr| Ok(vc::is_cne(n.as_bytes(), pr)))
            .unwrap_or(false)
    });
    vc::pre_admit(npkg_v3_auth_is_unauthenticated(auth), hi, true)?;
    let code_bound = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    pol_w(&code_bound.view, policy, Pm::FullIsaAdmit)?;
    Ok(NpkgV3Admitted { code_bound })
}
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &P<'_>,
) -> R<NpkgV3IntegrityAdmitted<'a>> {
    vc::pre_admit(npkg_v3_auth_is_unauthenticated(auth), false, false)?;
    let code_bound = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    pol_w(&code_bound.view, policy, Pm::IntegrityOnlyAdmit)?;
    Ok(NpkgV3IntegrityAdmitted { code_bound })
}
fn seal_slot_with_verified_permit(s: WxSlot, p: &Sp, c: &[u8], a: Pv) -> Result<WxSlot, WxErr> {
    wx_seal_rx_after_verify(s, vc::prov_ok(p.provenance, a), p.matches_staged_bytes(c))
}
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = wx_seal_rx_with_permit(todo!(), &b""[..], &[]);
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _ = wx_seal_rx_with_permit(todo!(), c, &[]);
/// ```
pub fn wx_seal_rx_with_permit(
    s: WxSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxSlot, WxErr> {
    seal_slot_with_verified_permit(s, permit, staged_code, Pv::Admitted)
}
macro_rules! def_wx_seal {
    ($($f:ident => $p:ident),* $(,)?) => {
        $(pub fn $f(s: WxSlot, p: &Sp, c: &[u8]) -> Result<WxSlot, WxErr> {
            seal_slot_with_verified_permit(s, p, c, Pv::$p)
        })*
    };
}
def_wx_seal!(wx_seal_rx_with_code_bound_permit => CodeBoundOnly, wx_seal_rx_with_integrity_permit => IntegrityBindingOnly);
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _ = wx_seal_rx_for_admitted(todo!(), c, &[]);
/// ```
pub fn wx_seal_rx_for_admitted(
    s: WxSlot,
    admitted: &NpkgV3Admitted<'_>,
    staged_code: &[u8],
) -> Result<WxSlot, WxErr> {
    wx_seal_rx_with_permit(
        s,
        &admitted
            .mint_seal_permit()
            .map_err(|_| WxErr::BytesHashMismatch)?,
        staged_code,
    )
}
/// ```compile_fail,E0308
/// use noble_verify_core::{npkg_v3_core::*, ports::*};
/// let m: &mut SimulatedWxMemoryPort = todo!();
/// let _ = stage_and_seal_exec_port_with_permit(m, &b""[..], &[]);
/// ```
pub fn stage_and_seal_exec_port_with_permit<M: ExecMemoryPort>(
    m: &mut M,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<SealedExecRegion, ExecMemoryError> {
    let ea = K::Unauthenticated.code();
    let w = vc::seal_plan(permit.exec_len, &permit.exec_image_blake3, staged_code).ek(ea)?;
    let r = m.alloc_rw_pages(w.exec_len())?;
    m.write_code(r, 0, staged_code)?;
    let se = m.seal_rx_and_flush(r)?;
    vc::sealed_ok(&w, se.byte_len(), &se.code_blake3()).ek(ea)?;
    Ok(se)
}
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    cp: &BaseEnvCheckpoint,
    limits: KernelCheckLimits,
) -> R<Vw<'a>> {
    verify_npkg_v3_and_replay_nld1(
        b,
        auth,
        &RP {
            base_checkpoint: cp,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits,
        },
    )
}
