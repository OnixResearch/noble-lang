use crate::{b3_bytes, chk, cs, g, rac_e, st, werr, WRes};
use noble_pcc::{
    loader_image::{DynamicCarrier, LoaderImage},
    pqc_lms::{verify_lms_signature, LmsError, LmsPublicKey, LmsSignature},
};
use noble_pcc_elf_core::{
    elf64_loader::{parse_elf64_header, Elf64HeaderInfo, PtLoadEntry, ET_DYN},
    tcb_parsers::{roles_ast_wc_core as rac, witness_backstop_core as wbc},
};
pub use rac::BoundaryPackageSigningInputs;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
cs!(pub BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA = wbc::BOUNDARY_ENVELOPE_SCHEMA_V1);
cs!(pub(crate) AUTHENTICATED_UNREPLAYED_STATUS = "authenticated_unreplayed");
type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type O<T> = Option<T>;
type U = usize;
type Wbe = wbc::CoreWitnessBackstopError;
type Sm = BTreeMap<S, (B3, U, u64)>;
fn wbe(e: Wbe) -> crate::WitnessCheckError {
    let c = e.witness_error_code();
    werr(c, c)
}
st!(#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)] #[serde(deny_unknown_fields)] pub UntrustedBoundaryPackageLmsEnvelope {
    pub schema, signature_kind, spec_id, contract_id, abi_id, dossier_blake3, so_blake3,
        impl_cert_blake3, merkle_v2_blake3, receipt_blake3, symbol_text_blake3, claim_id,
        lms_signature_hex: S;
    pub static_stack_bound_bytes: u64;
});
/// ```compile_fail,E0451
/// use noble_witness_check::VerifiedNpkgApprovalWitness as W;
/// fn forge() -> W {
///     W { spec_id: [0; 32], so_blake3: [0; 32], d: [[0; 32]; 3],
///         lms_pubkey_blake3: String::new(), wx_clean: true, w: unreachable!() }
/// }
/// ```
/// ```compile_fail,E0451
/// use noble_witness_check::VerifiedNpkgApprovalWitness as W;
/// fn det(x: W) -> bool {
///     let W { spec_id: _, so_blake3: _, d: _, lms_pubkey_blake3: _, wx_clean, w: _ } = x;
///     wx_clean
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgApprovalWitness {
    spec_id: [u8; 32],
    so_blake3: [u8; 32],
    d: [B3; 3],
    lms_pubkey_blake3: S,
    wx_clean: bool,
    w: rac::VerifiedWitnessApprovalCore,
}
impl VerifiedNpkgApprovalWitness {
    pub(crate) const fn core_witness(&self) -> &rac::VerifiedWitnessApprovalCore {
        &self.w
    }
    g!(
        rb [spec_id, so_blake3];
        s [lms_pubkey_blake3];
        c [wx_clean]: bool;
        ib d [0 contract_id, 1 abi_id, 2 symbol_text_blake3];
        mc w [lms_leaf_index_q: u32, exported_symbol_count: U, trailing_padding_bytes: U];
    );
}
pub(crate) fn hash_len_prefixed_strs(h: &mut blake3::Hasher, parts: &[&str]) {
    for &p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
        h.update(&[0]);
    }
}
pub fn canonical_boundary_package_signing_message(i: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let mut b = [0u8; wbc::MAX_BOUNDARY_SIGNING_MSG_BYTES];
    let n = i.encode_signing_message_into(&mut b).unwrap_or(0);
    b[..n].to_vec()
}
fn load_img(so: &[u8]) -> WRes<LoaderImage<DynamicCarrier>> {
    LoaderImage::<DynamicCarrier>::from_bytes(so.to_vec(), 0)
        .map_err(|e| werr(rac::E_WITNESS_LOADER_IMAGE, format!("{e}")))
}
fn run_audit<T>(
    so: &[u8],
    f: impl FnOnce(
        &mut [rac::AuditedSoSymbolCore],
        &mut [(U, U)],
    ) -> Result<(T, rac::SoAuditSummaryCore), rac::RolesAstWcCoreError>,
) -> WRes<(T, U, Sm)> {
    let (mut sy, mut rg) = (
        vec![rac::AuditedSoSymbolCore::empty(); rac::WC_MAX_AUDITED_SO_SYMS],
        vec![(0, 0); rac::WC_MAX_AUDITED_SO_SYMS],
    );
    let (t, sum) = f(&mut sy, &mut rg).map_err(rac_e)?;
    let map = sy[..sum.symbol_count]
        .iter()
        .map(|s| {
            let nm = std::str::from_utf8(&so[s.name_start..s.name_end])
                .map_err(|_| wbe(Wbe::ElfDynsymInvalid))?;
            Ok((nm.into(), (s.slice_b3, s.slice_len, s.vaddr)))
        })
        .collect::<WRes<Sm>>()?;
    Ok((t, sum.trailing_padding_bytes, map))
}
pub(crate) fn extract_single_wx_clean_pf_x<'a>(
    so: &'a [u8],
    oob: SS,
) -> WRes<(
    Elf64HeaderInfo,
    LoaderImage<DynamicCarrier>,
    PtLoadEntry,
    &'a [u8],
)> {
    let eh = parse_elf64_header(so).map_err(|_| werr(rac::E_WITNESS_ELF_HEADER, "hdr"))?;
    chk(eh.e_type == ET_DYN, rac::E_WITNESS_ELF_TYPE)?;
    let img = load_img(so)?;
    let (seg, s, e) =
        rac::resolve_single_wx_clean_pf_x_mapped(so, img.pt_loads(), oob).map_err(rac_e)?;
    Ok((eh, img, seg, &so[s..e]))
}
pub(crate) fn audit_so_single_elf(
    fl: u32,
    ex: &[u8],
    ok: bool,
    tva: O<u64>,
    pay: &[u8],
) -> WRes<(u64, Sm)> {
    let img = load_img(pay)?;
    let (pv, _, map) = run_audit(pay, |s, r| {
        rac::verify_npkg_single_elf_full_core(fl, ex, ok, tva, pay, img.pt_loads(), s, r)
    })?;
    Ok((pv, map))
}
pub(crate) fn audit_so_exported_symbols(so: &[u8]) -> WRes<Sm> {
    Ok(audit_so(so, None)?.1)
}
fn audit_so(so: &[u8], exp: O<&B3>) -> WRes<(U, Sm)> {
    let (eh, img, _, _) =
        extract_single_wx_clean_pf_x(so, Wbe::ElfUnverifiedExecBytes.witness_error_code())?;
    let ((), tpb, map) = run_audit(so, |s, r| {
        rac::audit_so_exec_symbols_core(so, eh.e_phoff, eh.e_phnum, img.pt_loads(), exp, s, r)
            .map(|x| ((), x))
    })?;
    Ok((tpb, map))
}
pub(crate) fn verify_npkg_approval_and_payload(
    so: &[u8],
    aj: &str,
    pk: &LmsPublicKey,
) -> WRes<VerifiedNpkgApprovalWitness> {
    let (raw, mut msg) = (aj.as_bytes(), [0u8; wbc::MAX_BOUNDARY_SIGNING_MSG_BYTES]);
    let env = rac::parse_and_encode_approval_envelope_core(raw, &mut msg).map_err(rac_e)?;
    let me = |e: LmsError| werr(e.code, e.message);
    let sig = LmsSignature::from_hex(&aj[env.lms_sig_start..env.lms_sig_end]).map_err(me)?;
    let v = verify_lms_signature(pk, &sig, &msg[..env.msg_len]).map_err(me)?;
    let sb = b3_bytes(so);
    chk(sb == env.so_blake3, rac::E_WITNESS_SO_DIGEST_MISMATCH)?;
    let (tpb, ex) = audit_so(so, Some(&env.symbol_text_blake3))?;
    let w = rac::verify_wc_npkg_approval_from_env_core(
        raw,
        &env,
        v.lms_type(),
        v.lmots_type(),
        v.leaf_index_q(),
        &sb,
        v.pubkey_blake3().as_bytes(),
        ex.len(),
        tpb,
    )
    .map_err(rac_e)?;
    Ok(VerifiedNpkgApprovalWitness {
        spec_id: env.spec_id,
        so_blake3: env.so_blake3,
        d: [env.contract_id, env.abi_id, env.symbol_text_blake3],
        lms_pubkey_blake3: v.pubkey_blake3().into(),
        wx_clean: w.wx_clean(),
        w,
    })
}
