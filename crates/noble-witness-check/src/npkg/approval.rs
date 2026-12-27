use crate::{b3_bytes, chk, rac_e, str_slice_sub, werr, WRes};
use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, vec, vec::Vec};
use noble_pcc::{
    loader_image::{DynamicCarrier, LoaderImage},
    pqc_lms::{verify_lms_signature, LmsError, LmsPublicKey, LmsSignature},
};
use noble_pcc_elf_core::{
    elf64_loader::{parse_elf64_header, Elf64HeaderInfo, PtLoadEntry, ET_DYN},
    pqc_lms_core::ct_root_eq,
    tcb_parsers::{
        roles_ast_wc_core as rac, ssa_ast_recipe_core::CoreDomainHasher,
        witness_backstop_core as wbc,
    },
};
use noble_verify_core::option_b_dag::decode_utf8_string;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub use rac::BoundaryPackageSigningInputs;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &'static str = wbc::BOUNDARY_ENVELOPE_SCHEMA_V1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AUTHENTICATED_UNREPLAYED_STATUS: &'static str = "authenticated_unreplayed";

type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type O<T> = Option<T>;
type U = usize;
type Wbe = wbc::CoreWitnessBackstopError;
pub(crate) type SmMap = (BTreeMap<S, (B3, U, u64)>, Vec<S>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn wbe(e: Wbe) -> crate::WitnessCheckError {
    let c = e.witness_error_code();
    werr(c, c.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedBoundaryPackageLmsEnvelope {
    pub schema: S,
    pub signature_kind: S,
    pub spec_id: S,
    pub contract_id: S,
    pub abi_id: S,
    pub dossier_blake3: S,
    pub so_blake3: S,
    pub impl_cert_blake3: S,
    pub merkle_v2_blake3: S,
    pub receipt_blake3: S,
    pub symbol_text_blake3: S,
    pub claim_id: S,
    pub lms_signature_hex: S,
    pub static_stack_bound_bytes: u64,
}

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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgApprovalWitness {
    spec_id: [u8; 32],
    so_blake3: [u8; 32],
    d: [B3; 3],
    lms_pubkey_blake3: S,
    wx_clean: bool,
    w: rac::VerifiedWitnessApprovalCore,
}

#[cfg(verus_keep_ghost)]
verus! {
impl VerifiedNpkgApprovalWitness {
    pub closed spec fn spec_wf(&self) -> bool {
        rac::spec_wc_approval_wf(self.w)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNpkgApprovalWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires self.spec_wf(),
    ))]
    pub(crate) fn verify_binding(&self, ids: [&B3; 5], fat: bool) -> WRes<()> {
        let ai = [&self.spec_id, &self.d[0], &self.d[1], &self.so_blake3];
        match rac::verify_npkg_approval_binding_with_witness_core(&self.w, ids, ai, fat) {
            Ok(()) => Ok(()),
            Err(e) => Err(rac_e(e)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &B3 {
        &self.spec_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn so_blake3(&self) -> &B3 {
        &self.so_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lms_pubkey_blake3(&self) -> &str {
        self.lms_pubkey_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn wx_clean(&self) -> bool {
        self.wx_clean
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contract_id(&self) -> &B3 {
        &self.d[0]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn abi_id(&self) -> &B3 {
        &self.d[1]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symbol_text_blake3(&self) -> &B3 {
        &self.d[2]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_leaf_index_q(&self) -> u32 {
        self.w.lms_leaf_index_q()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exported_symbol_count(&self) -> U {
        self.w.exported_symbol_count()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn trailing_padding_bytes(&self) -> U {
        self.w.trailing_padding_bytes()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn hash_len_prefixed_strs(h: &mut CoreDomainHasher, parts: &[&str]) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= parts@.len(), decreases parts@.len() - i))]
    while i < parts.len() {
        h.update_len_prefixed(parts[i].as_bytes());
        h.update_byte(0u8);
        i = i + 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_boundary_package_signing_message(i: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let mut b = [0u8; wbc::MAX_BOUNDARY_SIGNING_MSG_BYTES];
    let n = match i.encode_signing_message_into(&mut b) {
        Ok(v) => v,
        Err(_) => 0usize,
    };
    let end = if n <= b.len() { n } else { b.len() };
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(&b[0..end]);
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn load_img(so: &[u8]) -> WRes<LoaderImage<DynamicCarrier>> {
    let mut v: Vec<u8> = Vec::new();
    v.extend_from_slice(so);
    match LoaderImage::<DynamicCarrier>::from_bytes(v, 0) {
        Ok(img) => Ok(img),
        Err(e) => Err(werr(rac::E_WITNESS_LOADER_IMAGE, e.message)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn collect_audited_syms(so: &[u8], sy: &[rac::AuditedSoSymbolCore], count: usize) -> WRes<SmMap> {
    let lim = if count <= sy.len() { count } else { sy.len() };
    let mut map: BTreeMap<S, (B3, U, u64)> = BTreeMap::new();
    let mut keys: Vec<S> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= lim <= sy@.len(), decreases lim - i))]
    while i < lim {
        let s = &sy[i];
        if s.name_start > s.name_end || s.name_end > so.len() {
            return Err(wbe(Wbe::ElfDynsymInvalid));
        }
        let nm = match decode_utf8_string(&so[s.name_start..s.name_end]) {
            Some(v) => v,
            None => return Err(wbe(Wbe::ElfDynsymInvalid)),
        };
        if !map.contains_key(&nm) {
            keys.push(nm.clone());
        }
        let _old = map.insert(nm, (s.slice_b3, s.slice_len, s.vaddr));
        i = i + 1;
    }
    Ok((map, keys))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn extract_single_wx_clean_pf_x<'a>(
    so: &'a [u8],
    oob: SS,
) -> WRes<(
    Elf64HeaderInfo,
    LoaderImage<DynamicCarrier>,
    PtLoadEntry,
    &'a [u8],
)> {
    let eh = match parse_elf64_header(so) {
        Ok(v) => v,
        Err(_) => return Err(werr(rac::E_WITNESS_ELF_HEADER, "hdr".to_owned())),
    };
    chk(eh.e_type == ET_DYN, rac::E_WITNESS_ELF_TYPE)?;
    let img = load_img(so)?;
    let (seg, s, e) = match rac::resolve_single_wx_clean_pf_x_mapped(so, img.pt_loads(), oob) {
        Ok(v) => v,
        Err(err) => return Err(rac_e(err)),
    };
    if s > e || e > so.len() {
        return Err(werr(rac::E_WITNESS_ELF_HEADER, "span".to_owned()));
    }
    Ok((eh, img, seg, &so[s..e]))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn audit_so_single_elf(
    fl: u32,
    ex: &[u8],
    ok: bool,
    tva: O<u64>,
    pay: &[u8],
) -> WRes<(u64, SmMap)> {
    let img = load_img(pay)?;
    let mut sy = vec![rac::AuditedSoSymbolCore::empty(); rac::WC_MAX_AUDITED_SO_SYMS];
    let mut rg = vec![(0usize, 0usize); rac::WC_MAX_AUDITED_SO_SYMS];
    let (pv, sum) = match rac::verify_npkg_single_elf_full_core(
        fl,
        ex,
        ok,
        tva,
        pay,
        img.pt_loads(),
        sy.as_mut_slice(),
        rg.as_mut_slice(),
    ) {
        Ok(v) => v,
        Err(e) => return Err(rac_e(e)),
    };
    let map = collect_audited_syms(pay, sy.as_slice(), sum.symbol_count)?;
    Ok((pv, map))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn audit_so_exported_symbols(so: &[u8]) -> WRes<SmMap> {
    let (_, map) = audit_so(so, None)?;
    Ok(map)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn audit_so(so: &[u8], exp: O<&B3>) -> WRes<(U, SmMap)> {
    let (eh, img, _, _) =
        extract_single_wx_clean_pf_x(so, Wbe::ElfUnverifiedExecBytes.witness_error_code())?;
    let mut sy = vec![rac::AuditedSoSymbolCore::empty(); rac::WC_MAX_AUDITED_SO_SYMS];
    let mut rg = vec![(0usize, 0usize); rac::WC_MAX_AUDITED_SO_SYMS];
    let sum = match rac::audit_so_exec_symbols_core(
        so,
        eh.e_phoff,
        eh.e_phnum,
        img.pt_loads(),
        exp,
        sy.as_mut_slice(),
        rg.as_mut_slice(),
    ) {
        Ok(v) => v,
        Err(e) => return Err(rac_e(e)),
    };
    let map = collect_audited_syms(so, sy.as_slice(), sum.symbol_count)?;
    Ok((sum.trailing_padding_bytes, map))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn lms_e(e: LmsError) -> crate::WitnessCheckError {
    werr(e.code, e.message)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() ==> res.unwrap().spec_wf(),
))]
pub(crate) fn verify_npkg_approval_and_payload(
    so: &[u8],
    aj: &str,
    pk: &LmsPublicKey,
) -> WRes<VerifiedNpkgApprovalWitness> {
    let raw = aj.as_bytes();
    let mut msg = [0u8; wbc::MAX_BOUNDARY_SIGNING_MSG_BYTES];
    let env = match rac::parse_and_encode_approval_envelope_core(raw, &mut msg) {
        Ok(v) => v,
        Err(e) => return Err(rac_e(e)),
    };
    let sig_hex = str_slice_sub(aj, env.lms_sig_start, env.lms_sig_end);
    let sig = match LmsSignature::from_hex(sig_hex) {
        Ok(v) => v,
        Err(e) => return Err(lms_e(e)),
    };
    let mlen = if env.msg_len <= msg.len() {
        env.msg_len
    } else {
        msg.len()
    };
    let v = match verify_lms_signature(pk, &sig, &msg[0..mlen]) {
        Ok(val) => val,
        Err(e) => return Err(lms_e(e)),
    };
    let sb = b3_bytes(so);
    chk(
        ct_root_eq(&sb, &env.so_blake3),
        rac::E_WITNESS_SO_DIGEST_MISMATCH,
    )?;
    let (tpb, ex) = audit_so(so, Some(&env.symbol_text_blake3))?;
    let w = match rac::verify_wc_npkg_approval_from_env_core(
        raw,
        &env,
        v.lms_type(),
        v.lmots_type(),
        v.leaf_index_q(),
        &sb,
        v.pubkey_blake3().as_bytes(),
        ex.0.len(),
        tpb,
    ) {
        Ok(val) => val,
        Err(e) => return Err(rac_e(e)),
    };
    Ok(VerifiedNpkgApprovalWitness {
        spec_id: env.spec_id,
        so_blake3: env.so_blake3,
        d: [env.contract_id, env.abi_id, env.symbol_text_blake3],
        lms_pubkey_blake3: v.pubkey_blake3().to_owned(),
        wx_clean: w.wx_clean(),
        w,
    })
}
