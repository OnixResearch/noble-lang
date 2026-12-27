#![forbid(unsafe_code)]
use crate::{
    binary_delta_export::*,
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::{Ops, OptionBNoStdExprAst as Ast},
    ports::*,
    pqc_lms::{hss_vd, lms_vd, *},
    recipe::*,
    resource_bound::next_item,
};
use alloc::{borrow::Cow, collections::BTreeMap};
use core::marker::PhantomData;
pub use noble_pcc_elf_core::tcb_parsers::{
    npkg_v3_parse_core::*, store_lms_delta_core::npkg_v3_pub::*,
    v3_delta_ev_core::VerifiedV3ReplayPlanWitness,
};
use noble_pcc_elf_core::{
    nld1_nfat_core::parse_nfat_header, tcb_parsers::v3_delta_ev_core::v3_ops as vc,
    wx_hotswap_core::wx_seal_rx_after_verify,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
define_kind_error!(@v NpkgV3Error, NpkgV3ErrorKind);
use vc::{Arch, Ek, Gw, Lay, Pm, Pv, RelMode, Rk, SemCls, WxErr, WxSlot, K};
use {
    BaseEnvCheckpoint as Bcp, BinaryDeltaKernelReport as Bdr, DeltaCodeBinding as Dcb,
    HssPublicKey as Hpk, HssSignature as Hsg, KernelCheckLimits as Kl, LmsPublicKey as Lpk,
    LmsSignature as Lsg, NpkgAuthVerdict as Vd, NpkgFatSliceRecord as Fat,
    NpkgFlatSymbolEntry as Sym, NpkgV3AdmissionPolicy as P, NpkgV3Auth as A, NpkgV3CodeBound as Cb,
    NpkgV3Error as E, NpkgV3ProofEntry as Pe, NpkgV3ReplayPolicy as RP,
    NpkgV3ReplayedSymbolReceipt as Rep, NpkgV3SpecVerifiedView as Vw, NpkgV3StructuralView as SV,
    SealPermit as Sp,
};
type R<T = ()> = Result<T, E>;
type SymMap<X> = M<(String, String), X>;
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<K> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: K) -> Self {
        arbitrary()
    }
}

impl vstd::std_specs::convert::FromSpecImpl<vc::CoreErr> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: vc::CoreErr) -> Self {
        arbitrary()
    }
}

impl vstd::std_specs::convert::FromSpecImpl<vc::ObErr> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: vc::ObErr) -> Self {
        arbitrary()
    }
}
} // verus!
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<K> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(x: K) -> Self {
        Self::ke(x)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<vc::CoreErr> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(x: vc::CoreErr) -> Self {
        Self::ke(vc::map_core(x))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<vc::ObErr> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(x: vc::ObErr) -> Self {
        Self::ke(vc::map_ob(x))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn es() -> E {
    E::ke(K::StructuralInvalid)
}
pub use crate::pqc_lms::{is_dev_ci_hss_pubkey_bytes, is_dev_ci_lms_pubkey_bytes};
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_dev_ci_lms_pubkey(pk: &Lpk) -> B {
    let b = pk.to_bytes();
    is_dev_ci_lms_pubkey_bytes(&b)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_dev_ci_hss_pubkey(pk: &Hpk) -> B {
    let b = pk.to_bytes();
    is_dev_ci_hss_pubkey_bytes(&b)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_release_lms_key_custody(pk: &Lpk, p: Rk) -> R {
    vc::cust(p, is_dev_ci_lms_pubkey(pk))?;
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_release_hss_key_custody(pk: &Hpk, p: Rk) -> R {
    enforce_release_lms_key_custody(pk.top_pk(), p)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    match vc::magic_ok(b) {
        Ok(()) => Ok(()),
        Err(_) => Err(E::new(K::StructuralInvalid, vc::E_SEC_CONT)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> R {
    vc::no_v12(b)?;
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_default_spec_verified_mode(m: RelMode) -> R {
    vc::def_mode(m)?;
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_npkg_lms_signing_message_v3(i: &NpkgLmsSigningInputsV3) -> V<u8> {
    let m = vc::lms_msg(i, false);
    bytes_to_vec(&m)
}
pub type NpkgV3Auth<'a> = vc::AuthC<'a, Lpk, Lsg, Hpk, Hsg>;
pub type NpkgV3ReplayPolicy<'a> = vc::RpC<'a, Bcp, SymMap<B3>, SymMap<Ast>, SymMap<Dcb>>;
sealed_record! {
    @v
    pub struct NpkgV3ProofEntry<'a>(
        0 raw m: vc::PeMeta<'a>, 1 ref symbol_name: String => str, 2 ref target_root: String => str,
    )
}
delegate_getters!(@v NpkgV3ProofEntry<'a> => 0 {
    copy symbol_index: U,
    copy isa_profile: vc::Isa,
    copy stack_bound_bytes: u32,
    copy verification_depth: u32,
    copy nld1_slice: &'a [u8],
    copy rx_bytes: &'a [u8],
    const spec_id: &B3,
    const contract_id: &B3,
    const abi_id: &B3,
    const artifact_blake3: &B3,
    const nld1_blake3: &B3,
});
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> vc::PeV<'a, String> for Pe<'a> {
    im! {
        @v e;
        pe_meta() -> &vc::PeMeta<'a> => &e.0;
        pe_names() -> (&String, &String) => (&e.1, &e.2);
    }
}
sealed_record! {
    @v
    pub struct NpkgV3ReplayedSymbolReceipt(
        0 raw d: vc::PeDigests, 1 ref symbol_name: String => str, 2 ref target_root: String => str,
        3 ref kernel_report: Bdr,
    )
}
delegate_getters!(@v NpkgV3ReplayedSymbolReceipt => 0 {
    copy isa_profile: vc::Isa,
    const spec_id: &B3,
    const artifact_blake3: &B3,
    const nld1_blake3: &B3,
});
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl vc::McV for Rep {
    im!(@v r; rep_observed_mc() -> O<B3> => r.3.meaning_closure_blake3());
}
sealed_record! {
    @v
    pub struct NpkgV3SpecVerifiedView<'a>(
        0 cref structure: SV<'a>, 1 cref auth_verdict: Vd, 2 ref replayed_symbols: V<Rep> => [Rep],
        3 raw f: vc::VwFlags,
    )
}
delegate_getters!(@v NpkgV3SpecVerifiedView<'a> => 3 {
    copy authenticated: B,
    copy statement_bound: B,
    copy code_bound: B,
    copy custody_profile: Rk,
    copy is_dev_key: B,
    const spec_verified: B,
    const admitted: B,
    const live_replayed: B,
    const independent_kernel_verified: B,
});
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Vw<'a> {
    cim!(@v s; pub replayed_symbol_count() -> U => s.2.len());
}
sealed_record! {
    @v
    pub struct NpkgV3StructuralView<'a>(
        0 raw m: vc::HdrMeta,
        1 raw h: vc::RawHdr,
        2 raw s: CommonNpkgSlices<'a>,
        3 ref symbols: V<Sym> => [Sym],
        4 ref fat_slices: V<Fat<'a>> => [Fat<'a>],
        5 ref proof_entries: V<Pe<'a>> => [Pe<'a>],
        6 raw spn: V<vc::Span>,
    )
}
delegate_getters!(@v NpkgV3StructuralView<'a> => 0 {
    copy layout: Lay, copy elf_kind: Ek, copy verification_depth: u32,
    copy proof_table_off: u64, copy proof_table_len: u64, const proof_table_blake3: &B3,
});
delegate_npkg_common!(NpkgV3StructuralView<'a> 1 2);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> SV<'a> {
    cim! {
        @v s;
        pub proof_table_slice() -> &'a [u8] => s.2 .0[6];
        pub is_fat_multi_isa() -> B => match s.0.layout {
            Lay::FatMultiIsa => true,
            Lay::SingleIsa => false,
        };
    }
    im! {
        @v s;
        lms_msg(e: B) -> V<u8> => {
            let inp = s.lms_signing_inputs_v3();
            let m = vc::lms_msg(&inp, e);
            bytes_to_vec(&m)
        };
        pub canonical_lms_signing_message_v3() -> V<u8> => s.lms_msg(false);
        pub canonical_embedded_lms_signing_message_v3() -> V<u8> => s.lms_msg(true);
        pub lms_signing_inputs_v3() -> NpkgLmsSigningInputsV3 => s.0.lms_inputs(&s.1);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> SV<'a> {
    im! {
        @v s;
        pub native_exec_image() -> R<Cow<'a, [u8]>> => {
            let a = Arch::native().k(K::ExecArchAbsent)?;
            s.exec_image_for_arch(a)
        };
        pub exec_image_for_arch(a: Arch) -> R<Cow<'a, [u8]>> => {
            let et = s.2 .0[2];
            match vc::exec_for_arch(&Ops, et, s.6.as_slice(), a) {
                Ok(Some(owned)) => Ok(Cow::Owned(owned)),
                Ok(None) => Ok(Cow::Borrowed(et)),
                Err(_) => Err(E::new(K::ExecArchAbsent, a.as_str())),
            }
        };
    }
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a Bcp,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: &'a BTreeMap<(String, String), Ast>,
    pub symbol_bindings: &'a BTreeMap<(String, String), Dcb>,
    pub limits: Kl,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> P<'a> {
    cim!(@v s; pub replay_policy() -> RP<'a> => {
        let Self { base_checkpoint, expected_symbol_spec_ids, expected_statements, symbol_bindings, limits } = *s;
        RP { base_checkpoint, expected_symbol_spec_ids, expected_statements: Some(expected_statements), symbol_bindings: Some(symbol_bindings), limits }
    });
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn dec_nfat<'a>(pay: &'a [u8]) -> R<V<Fat<'a>>> {
    let h = parse_nfat_header(pay).k(K::StructuralInvalid)?;
    match decode_nfat_entries_with_hdr(pay, h.slice_count, h.dir_end) {
        Ok(v) => Ok(v),
        Err(c) => Err(E::ke(vc::nfat_err(c))),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct StH;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> vc::StH<'a, String, V<Sym>, V<Fat<'a>>, V<vc::Isa>, Pe<'a>, E> for StH {
    im! {
        @v _h;
        st_parse_base(raw: &'a [u8]) -> R<vc::RawHdr> => match parse_npkg_base_header(raw) {
            Ok(h) => Ok(h),
            Err(_) => Err(es()),
        };
        st_decode_symtab(st: &'a [u8], h: &vc::RawHdr, l: Lay) -> R<(V<Sym>, V<vc::Isa>)> => {
            match decode_npkg_symtab(st, h, vc::HDR_SZ, l, true) {
                Ok(v) => Ok(v),
                Err(_) => Err(es()),
            }
        };
        st_sym_meta(y: &V<Sym>, i: U) -> (u32, u32, u32, String) => {
            if i < y.len() {
                let s = &y[i];
                (s.exec_offset(), s.size_bytes(), s.stack_bound_bytes(), s.name().to_string())
            } else {
                (0, 0, 0, String::new())
            }
        };
        st_decode_nfat(pay: &'a [u8]) -> R<V<Fat<'a>>> => dec_nfat(pay);
        st_fat_meta(f: &V<Fat<'a>>, i: U) -> (&'a [u8], u32) => {
            if i < f.len() {
                (f[i].payload_slice(), f[i].isa_profile().wire_id())
            } else {
                (&[], 0)
            }
        };
        st_mk_pe(m: vc::PeMeta<'a>, sn: String, tr: String) -> Pe<'a> => Pe(m, sn, tr);
        st_check_nld1(nld1: &[u8]) -> R => {
            let _d = decode_binary_delta_export_with_limit(nld1, MAX_DELTA_WIRE_BYTES).k(K::ProofTampered)?;
            Ok(())
        };
        st_map_kind(k: K) -> E => E::ke(k);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_structural_bytes<'a>(raw: &'a [u8]) -> R<SV<'a>> {
    let mut sc = vc::StSc {
        inp: V::new(),
        sb: V::new(),
        isas: V::new(),
        ar: V::new(),
        gs: V::new(),
        trl: V::new(),
        ms: V::new(),
        trs: V::new(),
        _lt: PhantomData,
    };
    let (hm, h, sl, y, f, p, spn) = vc::verify_structural(&Ops, &StH, raw, &mut sc)?;
    Ok(SV(hm, h, CommonNpkgSlices(sl), y, f, p, spn))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct AuthH;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl vc::AuH<Lpk, Lsg, Hpk, Hsg, Vd> for AuthH {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn a_lms<'a>(&self, pk: &'a Lpk, sg: &'a Lsg) -> (&'a vc::LmsPkCore, &'a vc::LmsSigCore) {
        (&pk.0, &sg.0)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn a_hss<'a>(
        &self,
        pk: &'a Hpk,
        sg: &'a Hsg,
    ) -> (
        &'a vc::LmsPkCore,
        &'a vc::LmsSigCore,
        &'a vc::LmsPkCore,
        &'a vc::LmsSigCore,
    ) {
        (
            &pk.top_pk().0,
            &sg.signed_pub_key_sig().0,
            &sg.child_pk().0,
            &sg.msg_sig().0,
        )
    }
    im! {
        @v _h;
        a_mk_keyless(pin: B) -> Vd => if pin { Vd::KeylessBlake3Pin } else { Vd::Unauthenticated };
        a_mk_lms(pk: &Lpk, w: &vc::LmsWit) -> Vd => Vd::LmsVerified(lms_vd(pk, w));
        a_mk_hss(pk: &Hpk, sg: &Hsg, w: &vc::LmsWit) -> Vd => Vd::HssVerified(hss_vd(pk, sg.child_pk(), w));
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn auth_verify(st: &SV<'_>, auth: &A<'_>) -> R<(Vd, Rk, B)> {
    let inp = st.lms_signing_inputs_v3();
    let has_appr = st.approval_slice().len() != 0;
    let res = vc::verify_auth(&AuthH, auth, &inp, has_appr)?;
    Ok(res)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_auth(st: &SV<'_>, auth: &A<'_>) -> R<Vd> {
    let (vd, _rk, _dev) = auth_verify(st, auth)?;
    Ok(vd)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct RepH<'a>(&'a Bcp, NoStdLeanKernel);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl vc::RpH<String, Ast, Rep, E> for RepH<'_> {
    im! {
        @v h;
        r_exec_delta(
            dg: vc::PeDigests, sn: String, tr: String, n: &[u8],
            p: &DeltaVerifyPolicy, cb: O<&Dcb>, rx: &[u8]
        ) -> R<(Rep, B, U, U)> => {
            let r = match cb {
                Some(b) => h.1.verify_binary_delta_export_with_code_binding(h.0, n, p, b, rx),
                None => h.1.verify_binary_delta_export(h.0, n, p),
            };
            let r = match r {
                Ok(v) => v,
                Err(e) => return Err(E::ke(vc::map_dr(e.code.as_bytes()))),
            };
            let (m, d, t) = (r.meaning_closure_blake3().is_some(), r.delta_checked_decls(), r.delta_checked_theorems());
            Ok((Rep(dg, sn, tr, r), m, d, t))
        };
    }
    im! {
        @v _h;
        r_clone_ast(a: &Ast) -> Ast => a.clone_ast();
        r_map_kind(k: K) -> E => E::ke(k);
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn replay_nld1_witnessed<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    rp: &RP<'_>,
) -> R<(Vw<'a>, VerifiedV3ReplayPlanWitness)> {
    let v = verify_npkg_v3_structural_bytes(b)?;
    let (av, cust, dev) = auth_verify(&v, auth)?;
    let authed = match av {
        Vd::Unauthenticated => false,
        _ => true,
    };
    let is_dev_cust = match cust {
        Rk::DevTestOnly => true,
        _ => false,
    };
    let rh = RepH(rp.base_checkpoint, NoStdLeanKernel::new());
    let (reps, rw) = vc::replay_entries(
        &Ops,
        &rh,
        v.5.as_slice(),
        rp.base_checkpoint.base_decl_names(),
        rp.expected_symbol_spec_ids,
        rp.expected_statements,
        rp.symbol_bindings,
        rp.limits,
        v.3.len(),
        authed,
        is_dev_cust,
        v.version(),
    )?;
    let fl = vc::VwFlags::new(
        authed,
        rp.expected_statements.is_some(),
        rp.symbol_bindings.is_some(),
        cust,
        dev,
    );
    Ok((Vw(v, av, reps, fl), rw))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_replay_nld1<'a>(b: &'a [u8], auth: &A<'_>, rp: &RP<'_>) -> R<Vw<'a>> {
    let (vw, _rw) = replay_nld1_witnessed(b, auth, rp)?;
    Ok(vw)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn npkg_v3_auth_is_unauthenticated(auth: &A<'_>) -> B {
    vc::is_unauth(auth)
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: V<Gw>,
}
impl_getters!(@v NpkgV3CodeBound<'a> { cref view: Vw<'a>, ref verus_genesis_witnesses: [Gw] });
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Cb<'a> {
    im!(@v s; pub verus_genesis_witness_count() -> U => s.verus_genesis_witnesses.len());
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn mint_code_bound_seal_permit(&self) -> R<Sp> {
        let img = self.view.structure().native_exec_image()?;
        let sl: &[u8] = match &img {
            Cow::Borrowed(b) => b,
            Cow::Owned(v) => v.as_slice(),
        };
        Ok(Sp {
            exec_len: sl.len(),
            exec_image_blake3: vc::permit_digest(sl),
            provenance: Pv::CodeBoundOnly,
        })
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(@v NpkgV3Admitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(@v NpkgV3Admitted<'a> => code_bound {
    const view: &Vw<'a>,
    fn verus_genesis_witness_count: U,
    fn verus_genesis_witnesses: &[Gw]
});
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3Admitted<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(@v NpkgV3IntegrityAdmitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(@v NpkgV3IntegrityAdmitted<'a> => code_bound {
    const view: &Vw<'a>,
    fn verus_genesis_witness_count: U
});
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    cim!(@v _s; pub semantics_class() -> SemCls => SemCls::IntegrityByteBindingOnly);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct SealPermit {
    exec_len: usize,
    exec_image_blake3: [u8; 32],
    provenance: SealPermitProvenance,
}
impl_getters!(@v Sp { copy exec_len: U, cref exec_image_blake3: B3, copy provenance: Pv });
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sp {
    cim! {
        @v s;
        pub is_admitted() -> B => match s.provenance {
            Pv::Admitted => true,
            _ => false,
        };
        pub is_integrity_admitted() -> B => match s.provenance {
            Pv::IntegrityBindingOnly => true,
            _ => false,
        };
    }
    im!(@v s; pub matches_staged_bytes(code: &[u8]) -> B => {
        let Self { exec_len, exec_image_blake3, provenance: _ } = s;
        vc::permit_match(*exec_len, exec_image_blake3, code)
    });
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn fin_cb<'a>(cb: Cb<'a>, p: &P<'_>, m: Pm) -> R<Cb<'a>> {
    let (v, s) = (&cb.view, cb.view.structure());
    let _aw = v.3.fin_admit(
        s.version(),
        m,
        s.native_exec_image().is_ok(),
        s.3.len(),
        p.expected_statements.len(),
        p.symbol_bindings.len(),
        v.2.len(),
        cb.verus_genesis_witnesses.len(),
    )?;
    Ok(cb)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    b: &'a [u8],
    a: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let rp = policy.replay_policy();
    let (view, rw) = replay_nld1_witnessed(b, a, &rp)?;
    let s = view.structure();
    let pw = view.3.check_pol(
        s.version(),
        Pm::CodeBound,
        s.native_exec_image().is_ok(),
        s.3.len(),
        policy.expected_statements.len(),
        policy.symbol_bindings.len(),
        view.2.len(),
    )?;
    let (wits, _w) = vc::bind_genesis(
        &Ops,
        b,
        s.5.as_slice(),
        view.2.as_slice(),
        policy.symbol_bindings,
        &pw,
        &rw,
        s.3.len(),
    )?;
    Ok(Cb {
        view,
        verus_genesis_witnesses: wits,
    })
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ast_has_code_non_empty(root: &Ast) -> B {
    let mut st: V<&Ast> = V::new();
    st.push(root);
    let mut fuel: U = U::MAX;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0 {
        let n = match st.pop() {
            Some(x) => x,
            None => return false,
        };
        fuel = fuel - 1;
        match n {
            Ast::Const(nm) => {
                if vc::is_cne(nm.as_str().as_bytes(), false) {
                    return true;
                }
            }
            Ast::ConstLevels(nm, _) => {
                if vc::is_cne(nm.as_str().as_bytes(), false) {
                    return true;
                }
            }
            Ast::App(f, a) => {
                st.push(a);
                st.push(f);
            }
            Ast::Lam { ty, body } => {
                st.push(body);
                st.push(ty);
            }
            Ast::ForallE { ty, body } => {
                st.push(body);
                st.push(ty);
            }
            Ast::LetE { ty, val, body } => {
                st.push(body);
                st.push(val);
                st.push(ty);
            }
            Ast::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                if vc::is_cne(type_name.as_str().as_bytes(), true) {
                    return true;
                }
                st.push(struct_expr);
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
        }
    }
    false
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn any_stmt_has_code_non_empty<'a, I: Iterator<Item = &'a Ast>>(it: &mut I, mut rem: U) -> B {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
    while rem > 0 {
        match next_item(it) {
            Some(s) => {
                if ast_has_code_non_empty(s) {
                    return true;
                }
                rem = rem - 1;
            }
            None => return false,
        }
    }
    false
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_admit<'a>(
    b: &'a [u8],
    a: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    let mut vals = policy.expected_statements.values();
    let hi = any_stmt_has_code_non_empty(&mut vals, policy.expected_statements.len());
    vc::pre_admit(npkg_v3_auth_is_unauthenticated(a), hi, true)?;
    let cb = verify_npkg_v3_and_replay_code_bound(b, a, policy)?;
    Ok(NpkgV3Admitted {
        code_bound: fin_cb(cb, policy, Pm::FullIsaAdmit)?,
    })
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    b: &'a [u8],
    a: &A<'_>,
    policy: &P<'_>,
) -> R<NpkgV3IntegrityAdmitted<'a>> {
    vc::pre_admit(npkg_v3_auth_is_unauthenticated(a), false, false)?;
    let cb = verify_npkg_v3_and_replay_code_bound(b, a, policy)?;
    Ok(NpkgV3IntegrityAdmitted {
        code_bound: fin_cb(cb, policy, Pm::IntegrityOnlyAdmit)?,
    })
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wx_seal_rx_with_permit(
    s: WxSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxSlot, WxErr> {
    seal_slot_with_verified_permit(s, permit, staged_code, Pv::Admitted)
}
macro_rules! def_wx_seal {
    ($($f:ident => $p:ident),* $(,)?) => {
        $(#[cfg_attr(verus_keep_ghost, verus_verify)]
        pub fn $f(s: WxSlot, p: &Sp, c: &[u8]) -> Result<WxSlot, WxErr> {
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wx_seal_rx_for_admitted(
    s: WxSlot,
    admitted: &NpkgV3Admitted<'_>,
    staged_code: &[u8],
) -> Result<WxSlot, WxErr> {
    let p = match admitted.mint_seal_permit() {
        Ok(p) => p,
        Err(_) => return Err(WxErr::BytesHashMismatch),
    };
    wx_seal_rx_with_permit(s, &p, staged_code)
}
/// ```compile_fail,E0308
/// use noble_verify_core::{npkg_v3_core::*, ports::*};
/// let m: &mut SimulatedWxMemoryPort = todo!();
/// let _ = stage_and_seal_exec_port_with_permit(m, &b""[..], &[]);
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    cp: &Bcp,
    limits: Kl,
) -> R<Vw<'a>> {
    verify_npkg_v3_and_replay_nld1(b, auth, &RP::unadmitted(cp, limits))
}
