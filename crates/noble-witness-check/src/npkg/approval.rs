use crate::{b3_bytes, chk, cs, from_json, h32, need, oh32, parse_json, st, werr, WRes};
use noble_pcc::{
    loader_image::{DynamicCarrier, LoaderImage},
    pqc_lms::{
        verify_lms_signature, LmsError, LmsPublicKey, LmsSignature,
        LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    },
};
use noble_pcc_elf_core::{
    elf64_loader::{parse_elf64_header, Elf64HeaderInfo, PtLoadEntry, ET_DYN},
    tcb_parsers::{elf_so_audit_core as esa, witness_backstop_core as wbc},
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

cs!(pub BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA = wbc::BOUNDARY_ENVELOPE_SCHEMA_V1);
cs!(pub(crate) AUTHENTICATED_UNREPLAYED_STATUS = "authenticated_unreplayed");

type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type O<T> = Option<T>;
type U = usize;
type Wbe = wbc::CoreWitnessBackstopError;

fn wbe(e: Wbe) -> crate::WitnessCheckError {
    let c = e.witness_error_code();
    werr(c, c)
}

st!(#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub BoundaryPackageSigningInputs {
    pub spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3, merkle_v2_blake3,
        receipt_blake3, symbol_text_blake3, claim_id: B3;
    pub static_stack_bound_bytes: u64;
});

macro_rules! env_struct {
    ($(#[$m:meta])* $v:vis $n:ident, $fv:vis, $opt:ty) => {
        st!($(#[$m])* #[serde(deny_unknown_fields)] $v $n {
            $fv schema, signature_kind, spec_id, contract_id, abi_id, so_blake3,
                symbol_text_blake3, lms_signature_hex: S;
            $fv dossier_blake3, impl_cert_blake3, merkle_v2_blake3, receipt_blake3, claim_id: $opt;
            $fv static_stack_bound_bytes: u64;
        });
    };
}
env_struct!(
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    pub UntrustedBoundaryPackageLmsEnvelope, pub, S
);
env_struct!(#[derive(Deserialize)] RawLmsEnv, , O<S>);

#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedNpkgApprovalWitness as W; fn forge() -> W { W { spec_id: [0; 32], so_blake3: [0; 32], d: [[0; 32]; 3], q: 0, pk: String::new(), n: [1, 0], wx_clean: true } }\n```"]
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedNpkgApprovalWitness as W; fn destructure(w: W) -> bool { let W { spec_id: _, so_blake3: _, d: _, q: _, pk: _, n: _, wx_clean } = w; wx_clean }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgApprovalWitness {
    spec_id: [u8; 32],
    so_blake3: [u8; 32],
    d: [B3; 3],
    q: u32,
    pk: S,
    n: [U; 2],
    wx_clean: bool,
}

impl VerifiedNpkgApprovalWitness {
    pub const fn spec_id(&self) -> &B3 {
        &self.spec_id
    }
    pub const fn contract_id(&self) -> &B3 {
        &self.d[0]
    }
    pub const fn abi_id(&self) -> &B3 {
        &self.d[1]
    }
    pub const fn so_blake3(&self) -> &B3 {
        &self.so_blake3
    }
    pub const fn symbol_text_blake3(&self) -> &B3 {
        &self.d[2]
    }
    pub const fn lms_leaf_index_q(&self) -> u32 {
        self.q
    }
    pub fn lms_pubkey_blake3(&self) -> &str {
        &self.pk
    }
    pub const fn exported_symbol_count(&self) -> U {
        self.n[0]
    }
    pub const fn trailing_padding_bytes(&self) -> U {
        self.n[1]
    }
    pub const fn wx_clean(&self) -> bool {
        self.wx_clean
    }
}

pub(crate) fn hash_len_prefixed_strs(h: &mut blake3::Hasher, parts: &[&str]) {
    for &p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
        h.update(&[0]);
    }
}

pub fn canonical_boundary_package_signing_message(i: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let mut buf = [0u8; wbc::MAX_BOUNDARY_SIGNING_MSG_BYTES];
    let head = [
        i.spec_id,
        i.contract_id,
        i.abi_id,
        i.dossier_blake3,
        i.so_blake3,
        i.impl_cert_blake3,
        i.merkle_v2_blake3,
    ]
    .map(Some);
    let tail = [i.receipt_blake3, i.symbol_text_blake3, i.claim_id].map(Some);
    let n = wbc::encode_boundary_signing_message_into(
        wbc::ENVELOPE_VERSION_V1,
        &head,
        i.static_stack_bound_bytes,
        &tail,
        &mut buf,
    )
    .unwrap_or(0);
    buf[..n].to_vec()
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
    let ehdr = parse_elf64_header(so).map_err(|_| werr("E_WITNESS_ELF_HEADER", "hdr"))?;
    chk(ehdr.e_type == ET_DYN, "E_WITNESS_ELF_TYPE")?;
    let img = LoaderImage::<DynamicCarrier>::from_bytes(so.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("{e}")))?;
    let (seg, s, e) = wbc::resolve_single_wx_clean_pf_x(so, img.pt_loads()).map_err(|err| {
        if matches!(err, Wbe::WrongExecPtLoadCount | Wbe::ElfUnverifiedExecBytes) {
            werr(oob, oob)
        } else {
            wbe(err)
        }
    })?;
    Ok((ehdr, img, seg, &so[s..e]))
}

pub(crate) fn audit_so_exported_symbols(so: &[u8]) -> WRes<BTreeMap<S, (B3, U, u64)>> {
    Ok(audit_so(so, None)?.1)
}

fn audit_so(so: &[u8], exp: O<&B3>) -> WRes<(U, BTreeMap<S, (B3, U, u64)>)> {
    let (ue, se) = (
        Wbe::ElfUnverifiedExecBytes.witness_error_code(),
        Wbe::ElfDynsymInvalid.witness_error_code(),
    );
    let (ehdr, img, seg, ex) = extract_single_wx_clean_pf_x(so, ue)?;
    let loads = img.pt_loads();
    let exec_end = need(seg.p_vaddr.checked_add(seg.p_filesz), ue)?;
    let meta = wbc::audit_so_dynamic_phdrs(so, ehdr.e_phoff, ehdr.e_phnum, loads).map_err(wbe)?;
    let tbl = wbc::audit_so_hash_and_dynsym_tables(so, loads, meta).map_err(wbe)?;
    let (mut ranges, mut exported, mut seen) = (
        Vec::with_capacity(tbl.nchain as U),
        BTreeMap::new(),
        BTreeSet::new(),
    );
    for idx in 1..tbl.nchain {
        let Some(sp) =
            wbc::audit_so_dynsym_entry(so, &tbl, idx, seg.p_vaddr, exec_end).map_err(wbe)?
        else {
            continue;
        };
        let nm = std::str::from_utf8(&so[sp.name_start..sp.name_end]).map_err(|_| werr(se, se))?;
        chk(seen.insert(nm), se)?;
        ranges.push((sp.rel_start, sp.rel_end));
        let sl = &ex[sp.rel_start..sp.rel_end];
        exported.insert(nm.into(), (b3_bytes(sl), sl.len(), sp.vaddr));
    }
    ranges.sort_unstable();
    let (cur, tr) = wbc::verify_so_exec_padding_gaps(ex, &ranges).map_err(wbe)?;
    let tpb = match exp {
        Some(e) if b3_bytes(&ex[..cur]) == *e => tr,
        Some(e) if tr > 0 && b3_bytes(ex) == *e => 0,
        Some(_) => return Err(werr("E_WITNESS_SO_TEXT_MISMATCH", "PF_X")),
        None => tr,
    };
    Ok((tpb, exported))
}

pub(crate) fn verify_npkg_approval_and_payload(
    so: &[u8],
    approval_json: &str,
    pk: &LmsPublicKey,
) -> WRes<VerifiedNpkgApprovalWitness> {
    let pv = parse_json(approval_json, "E_WITNESS_INVALID_JSON", "approval")?;
    let sc = need(
        pv["schema"].as_str(),
        Wbe::InvalidEnvelopeSchema.witness_error_code(),
    )?
    .to_owned();
    let ver = wbc::classify_envelope_schema(sc.as_bytes()).map_err(wbe)?;
    let r: RawLmsEnv = from_json(pv, "E_WITNESS_PACKAGE_PARSE", "LMS")?;
    let [sp, ct, ab, so_h, sy_h] = [
        h32(&r.spec_id)?,
        h32(&r.contract_id)?,
        h32(&r.abi_id)?,
        h32(&r.so_blake3)?,
        h32(&r.symbol_text_blake3)?,
    ];
    let opt = |o: O<S>| -> WRes<O<B3>> {
        if ver == wbc::ENVELOPE_VERSION_V1 {
            Ok(Some(h32(&need(o, "E_WITNESS_PACKAGE_PARSE")?)?))
        } else {
            oh32(o.as_deref())
        }
    };
    let head = [
        Some(sp),
        Some(ct),
        Some(ab),
        opt(r.dossier_blake3)?,
        Some(so_h),
        opt(r.impl_cert_blake3)?,
        opt(r.merkle_v2_blake3)?,
    ];
    let tail = [opt(r.receipt_blake3)?, Some(sy_h), opt(r.claim_id)?];
    let mut msg = [0u8; wbc::MAX_BOUNDARY_SIGNING_MSG_BYTES];
    let mlen = wbc::encode_boundary_signing_message_into(
        ver,
        &head,
        r.static_stack_bound_bytes,
        &tail,
        &mut msg,
    )
    .map_err(wbe)?;
    chk(
        r.schema == sc,
        Wbe::InvalidEnvelopeSchema.witness_error_code(),
    )?;
    chk(
        r.signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        Wbe::InvalidSignatureKind.witness_error_code(),
    )?;
    let me = |e: LmsError| werr(e.code, e.message);
    let sig = LmsSignature::from_hex(&r.lms_signature_hex).map_err(me)?;
    let v = verify_lms_signature(pk, &sig, &msg[..mlen]).map_err(me)?;
    chk(b3_bytes(so) == so_h, "E_WITNESS_SO_DIGEST_MISMATCH")?;
    let (tpb, exported) = audit_so(so, Some(&sy_h))?;
    let n = exported.len() as u64;
    let pol_w = wbc::verify_npkg_approval_policy(
        r.schema.as_bytes(),
        r.signature_kind.as_bytes(),
        v.lms_type(),
        v.lmots_type(),
        v.leaf_index_q(),
        &sp,
        &ct,
        &ab,
        &so_h,
        &sy_h,
        v.pubkey_blake3().as_bytes(),
        1,
        true,
        true,
        n,
        n,
        tpb as u64,
        0,
    )
    .map_err(wbe)?;
    let wx_w = esa::verify_elf_so_segment_wx_policy(1, true, false, false, 0, true)
        .map_err(|_| werr("E_WITNESS_ELF_WX", "wx"))?;
    let cov_w = esa::verify_elf_so_symbol_gap_policy(n, n, false, tpb as u64, 0)
        .map_err(|_| werr("E_WITNESS_ELF_UNVERIFIED_TEXT", "gap"))?;
    let cust_w = esa::verify_elf_so_envelope_custody(
        so_h != [0; 32],
        sy_h != [0; 32],
        sp != [0; 32],
        !v.pubkey_blake3().is_empty(),
        true,
        true,
        true,
    )
    .map_err(|_| werr("E_WITNESS_PACKAGE_UNADMITTED", "cust"))?;
    if !pol_w.wx_clean() || !wx_w.wx_clean() || !cust_w.static_only_no_dlopen() {
        return Err(werr("E_WITNESS_ELF_WX", "verus"));
    }
    Ok(VerifiedNpkgApprovalWitness {
        spec_id: sp,
        so_blake3: so_h,
        d: [ct, ab, sy_h],
        q: pol_w.lms_leaf_index_q(),
        pk: v.pubkey_blake3().into(),
        n: [
            cov_w.exported_symbol_count() as U,
            cov_w.trailing_padding_bytes() as U,
        ],
        wx_clean: pol_w.wx_clean() && wx_w.wx_clean(),
    })
}
