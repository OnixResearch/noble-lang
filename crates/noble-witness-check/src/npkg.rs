use crate::*;
use noble_pcc::{
    pqc_lms::LmsPublicKey,
    release::{ReleasePolicy, UntrustedReceipt},
};
pub use noble_verify_core::npkg_core::{
    NPKG_FLAG_ELF_DYN as FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC as FLAG_ELF_EXEC,
    NPKG_FLAG_HAS_APPROVAL as FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT as FLAG_HAS_EXEC_TEXT,
    NPKG_FLAG_HAS_WITNESS as FLAG_HAS_WITNESS, NPKG_KNOWN_FLAGS_MASK as KNOWN_FLAGS_MASK, *,
};
use noble_verify_core::{npkg_core::NpkgCoreErrorKind as K, npkg_v3_core::*};
use serde::{Deserialize, Serialize};
use serde_json::Value as Jv;
use std::{
    collections::{BTreeMap as Bm, BTreeSet},
    path::PathBuf as Pb,
};
pub(crate) mod approval;
use approval::{
    audit_so_exported_symbols, extract_single_wx_clean_pf_x, hash_len_prefixed_strs,
    verify_npkg_approval_and_payload, AUTHENTICATED_UNREPLAYED_STATUS,
};
pub use approval::{
    canonical_boundary_package_signing_message, BoundaryPackageSigningInputs,
    UntrustedBoundaryPackageLmsEnvelope, VerifiedNpkgApprovalWitness,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
};
mod cli;
pub use cli::{run_verify_npkg_cli, run_verify_npkg_cli_with_env};
mod pinned;
pub use pinned::{
    parse_pinned_spec_manifest_json, PinnedSpecPolicy, NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
    NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1,
};
use pinned::{verify_pinned_artifacts, verify_pinned_spec_coverage};
pub const NPKG_SECTION_ALIGN: u64 = 8;
macro_rules! cs {
    ($v:vis $($n:ident = $x:expr),+ $(,)?) => { $($v const $n: SS = $x;)+ };
}
cs!(pub
    NPKG_WITNESS_SCHEMA = "noble-witness-check-npkg/v1",
    NPKG_STATIC_UNREPLAYED_STATUS = AUTHENTICATED_UNREPLAYED_STATUS,
    NPKG_AUTH_MODE_LMS_PUBKEY = "lms_pubkey",
    NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY = "pinned_spec_id_zero_key",
    NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC = "lms_pubkey+pinned_spec_id",
    SYMBOL_RECEIPT_BUNDLE_SCHEMA = "noble-symbol-receipt-bundle/v1",
    SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN = "noble-symbol-receipt-bundle-digest/v1"
);
const MAX_PUBKEY_JSON_BYTES: u64 = 64 << 10;
const MAX_PINNED_SPEC_MANIFEST_BYTES: u64 = 1 << 20;
const MS: usize = NPKG_MAX_SYMBOLS as usize;
macro_rules! ne {
    ($s:literal) => {
        concat!("E_NPKG_", $s)
    };
}
macro_rules! sr {
    ($s:literal) => {
        concat!("E_WITNESS_SYMBOL_RECEIPT_", $s)
    };
}
cs!(
    E_XM = ne!("EXEC_TEXT_MISMATCH"),
    E_IM = ne!("ISA_SLICE_NOT_FOUND"),
    E_ST = ne!("SYMTAB_MISMATCH"),
    E_LR = "E_WITNESS_LIVE_REPLAY_REQUIRED",
    E_TM = ne!("TOO_MANY_SYMBOLS"),
    E_SU = sr!("SIGNATURE_UNSUPPORTED"),
    E_ID = ne!("IDENTITY_MISMATCH"),
    E_WI = ne!("WITNESS_INVALID")
);
type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type O<T> = Option<T>;
type V<T> = Vec<T>;
type SymMap = Bm<S, (B3, usize, u64)>;
type Ceb = CertifiedExecutionBound;
type Sym = VerifiedNpkgSymbol;
type Wit = VerifiedNpkgWitness;
type Psp = PinnedSpecPolicy;
type Flat = NpkgFlatSymbolEntry;
type Srdi<'a> = SymbolReceiptDigestInput<'a>;
macro_rules! fstruct {
    ($(#[$m:meta])* $v:vis $n:ident $(<$l:lifetime>)? { $($fv:vis $($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* $v struct $n $(<$l>)? { $($($fv $f: $t,)+)+ }
    };
}
fstruct!(#[derive(Clone, Debug, PartialEq, Eq)] pub PackageSoLiveReplayConfig {
    pub symbol_exports_dir, nanoda_bin, con_ron_bin, leanchecker_paranoid_bin: O<Pb>;
    pub lean_bin: Pb;
    pub timeout_ms: u64;
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgReplayPolicy<'a> {
    StaticUnreplayed,
    RequireLiveReplay(&'a PackageSoLiveReplayConfig),
}
#[derive(Clone, Debug)]
pub enum NpkgAuthPolicy<'a> {
    LmsPubkey(&'a LmsPublicKey),
    PinnedSpecZeroKey(&'a Psp),
    LmsPubkeyAndPinnedSpec {
        pubkey: &'a LmsPublicKey,
        pinned_specs: &'a Psp,
    },
}
impl<'a> NpkgAuthPolicy<'a> {
    pub(crate) const fn split(&self) -> (O<&'a LmsPublicKey>, O<&'a Psp>) {
        match *self {
            Self::LmsPubkey(p) => (Some(p), None),
            Self::PinnedSpecZeroKey(p) => (None, Some(p)),
            Self::LmsPubkeyAndPinnedSpec {
                pubkey,
                pinned_specs,
            } => (Some(pubkey), Some(pinned_specs)),
        }
    }
}
fstruct!(#[derive(Clone, Debug)] pub NpkgVerifyRequest<'a> {
    pub npkg_bytes: &'a [u8];
    pub pubkey: &'a LmsPublicKey;
    pub manifest_override_json, symbol_receipts_override_json: O<&'a str>;
    pub replay_policy: NpkgReplayPolicy<'a>;
});
fstruct!(#[derive(Clone, Debug)] pub NpkgVerifyPolicyRequest<'a> {
    pub npkg_bytes: &'a [u8];
    pub auth: NpkgAuthPolicy<'a>;
    pub manifest_override_json, symbol_receipts_override_json: O<&'a str>;
    pub replay_policy: NpkgReplayPolicy<'a>;
});
fstruct!(#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub SymbolReceiptDigestInput<'a> {
    pub symbol_name, spec_id, abi_id, artifact_blake3, stmt_blake3, claim_id, release_receipt_blake3: &'a str;
    pub independent_kernel_verified: bool;
    pub lms_receipt_signature_hex: O<&'a str>;
});
pub fn compute_symbol_receipt_bundle_blake3(
    sc: &str,
    sp: &str,
    ct: &str,
    ab: &str,
    so: &str,
    xs: &[Srdi<'_>],
) -> S {
    let (mut v, mut h) = (xs.to_vec(), blake3::Hasher::new());
    v.sort_by(|a, b| a.symbol_name.cmp(b.symbol_name));
    h.update(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes());
    h.update(&[0]);
    hash_len_prefixed_strs(&mut h, &[sc, sp, ct, ab, so]);
    h.update(&(v.len() as u64).to_le_bytes());
    for e in v {
        hash_len_prefixed_strs(
            &mut h,
            &[
                e.symbol_name,
                e.spec_id,
                e.abi_id,
                e.artifact_blake3,
                e.stmt_blake3,
                e.claim_id,
                e.release_receipt_blake3,
                e.lms_receipt_signature_hex.unwrap_or(""),
            ],
        );
        h.update(&[e.independent_kernel_verified as u8]);
    }
    h.finalize().to_hex().to_string()
}
fstruct!(#[derive(Deserialize)] #[serde(deny_unknown_fields)] SymEnt {
    symbol_name, spec_id, abi_id, artifact_blake3, stmt_blake3, claim_id, release_receipt_blake3: S;
    independent_kernel_verified: bool;
    release_receipt: UntrustedReceipt;
    lms_receipt_signature_hex, option_b_export_path: O<S>;
    option_b_export: O<Jv>;
});
fstruct!(#[derive(Deserialize)] #[serde(deny_unknown_fields)] Bundle {
    schema, spec_id, contract_id, abi_id, so_blake3, bundle_blake3, signature_kind, lms_signature_hex: S;
    symbols: V<SymEnt>;
});
fstruct!(#[derive(Clone, Debug, PartialEq, Eq, Serialize)] pub VerifiedNpkgSymbol {
    name, isa, slice_blake3: S;
    offset, size, stack_bound: u32;
    vaddr: u64;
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
    wc_getters!(
        str [name, isa, slice_blake3];
        copy [offset, size, stack_bound]: u32;
        copy [vaddr]: u64;
    );
}
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedNpkgWitness as W; fn f() -> W { W { schema: todo!(), status: todo!(), verification_depth: todo!(), code_bound: todo!(), auth_mode: todo!(), authenticated: todo!(), admitted: todo!(), verified: todo!(), live_replayed: todo!(), independent_kernel_verified: todo!(), unverified_text_bytes: todo!(), uncovered_text_bytes: todo!(), wx_clean: todo!(), npkg_blake3: todo!(), header_blake3: todo!(), spec_id: todo!(), contract_id: todo!(), abi_id: todo!(), artifact_blake3: todo!(), so_blake3: todo!(), exec_text_blake3: todo!(), exec_text_off: todo!(), exec_text_len: todo!(), exported_symbol_count: todo!(), authenticated_symbol_count: todo!(), replayed_symbol_count: todo!(), verified_symbol_count: todo!(), symbols: todo!(), execution_model: todo!(), exec_fn: todo!(), peak_stack_fn: todo!(), proven_execution_bound: todo!(), pinned_spec_ids: todo!(), target_isa: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgWitness {
    schema: SS,
    status: SS,
    #[serde(skip_serializing_if = "O::is_none")]
    verification_depth: O<SS>,
    #[serde(skip_serializing_if = "O::is_none")]
    code_bound: O<bool>,
    auth_mode: SS,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    uncovered_text_bytes: u64,
    wx_clean: bool,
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
        copy [schema, status, auth_mode]: SS;
        copy [verification_depth]: O<SS>;
        copy [code_bound]: O<bool>;
        copy [authenticated, admitted, verified, live_replayed, independent_kernel_verified, wx_clean]: bool;
        copy [unverified_text_bytes, uncovered_text_bytes, exec_text_off, exec_text_len]: u64;
        copy [exported_symbol_count, authenticated_symbol_count, replayed_symbol_count, verified_symbol_count]: usize;
        str [npkg_blake3, header_blake3, spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3];
        slice [symbols: Sym];
        opt_str [execution_model, exec_fn, peak_stack_fn, target_isa];
    );
    pub const fn unverified_symbol_bytes(&self) -> u64 {
        self.unverified_text_bytes
            .saturating_sub(self.uncovered_text_bytes)
    }
}
pub(crate) fn uncovered_span_bytes(len: u64, spans: impl Iterator<Item = (u32, u32)>) -> u64 {
    let mut r: V<_> = spans
        .map(|(o, s)| {
            let a = (o as u64).min(len);
            (a, a.saturating_add(s as u64).min(len))
        })
        .collect();
    r.sort_unstable();
    len.saturating_sub(
        r.into_iter()
            .fold((0u64, 0u64), |(c, h), (s, e)| {
                (c + e.saturating_sub(s.max(h)), h.max(e))
            })
            .0,
    )
}
pub(crate) fn verify_v3_pinned_spec_policy(
    p: &Psp,
    s: &NpkgV3StructuralView<'_>,
    syms: &[Sym],
    specs: &Bm<S, B3>,
) -> WRes<O<Bm<S, S>>> {
    verify_pinned_artifacts(syms, p)?;
    if s.witness_slice().is_empty() && p.check_policy(s.abi_id(), s.contract_id(), false).is_ok() {
        return Ok(None);
    }
    p.check_policy(s.abi_id(), s.contract_id(), true)?;
    p.check_bundle(&hex32(s.proof_table_blake3()))?;
    let exp = syms
        .iter()
        .map(|x| {
            Ok((
                x.name.clone(),
                (h32(&x.slice_blake3)?, x.size as usize, x.vaddr),
            ))
        })
        .collect::<WRes<SymMap>>()?;
    Ok(Some(verify_pinned_spec_coverage(&exp, specs, p)?))
}
fn build_wit(
    nb: &[u8],
    hd: [&B3; 7],
    ex: (u64, u64),
    md: (SS, O<SS>, O<bool>, SS),
    fl: (bool, bool, bool),
    unv: (u64, u64),
    cnt: (usize, usize),
    syms: V<Sym>,
    bm: O<(S, S, S, Ceb)>,
    psi: O<Bm<S, S>>,
    isa: O<S>,
) -> Wit {
    let (n, [h0, h1, h2, h3, h4, h5, h6], (em, ef, pf, pb)) = (
        syms.len(),
        hd.map(hex32),
        bm.map_or(Default::default(), |(a, b, c, d)| {
            (Some(a), Some(b), Some(c), Some(d))
        }),
    );
    Wit {
        schema: NPKG_WITNESS_SCHEMA,
        status: md.0,
        verification_depth: md.1,
        code_bound: md.2,
        auth_mode: md.3,
        authenticated: true,
        admitted: fl.0,
        verified: fl.0,
        live_replayed: fl.1,
        independent_kernel_verified: fl.2,
        unverified_text_bytes: unv.0,
        uncovered_text_bytes: unv.1,
        wx_clean: true,
        npkg_blake3: b3_hex(nb),
        header_blake3: h0,
        spec_id: h1,
        contract_id: h2,
        abi_id: h3,
        artifact_blake3: h4,
        so_blake3: h5,
        exec_text_blake3: h6,
        exec_text_off: ex.0,
        exec_text_len: ex.1,
        exported_symbol_count: n,
        authenticated_symbol_count: n,
        replayed_symbol_count: cnt.0,
        verified_symbol_count: cnt.1,
        symbols: syms,
        execution_model: em,
        exec_fn: ef,
        peak_stack_fn: pf,
        proven_execution_bound: pb,
        pinned_spec_ids: psi,
        target_isa: isa,
    }
}
fn uncovered_flat(len: u64, syms: &[Flat]) -> u64 {
    uncovered_span_bytes(len, syms.iter().map(|s| (s.exec_offset(), s.size_bytes())))
}
pub(crate) fn mint_v3_replayed_witness(
    nb: &[u8],
    s: &NpkgV3StructuralView<'_>,
    v: &NpkgV3SpecVerifiedView<'_>,
    am: SS,
    ind: bool,
    syms: V<Sym>,
    psi: O<Bm<S, S>>,
    isa: O<S>,
    bm: O<(S, S, S, Ceb)>,
) -> Wit {
    let (n, sb, cb, xl) = (
        syms.len(),
        v.statement_bound(),
        v.code_bound(),
        s.exec_text_len(),
    );
    let sv = sb && cb;
    let out = uncovered_span_bytes(xl, syms.iter().map(|x| (x.offset, x.size)));
    build_wit(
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
        (s.exec_text_off(), xl),
        (
            npkg_v3::v3_status(sv, sb, "verified_live_replayed"),
            sv.then_some(npkg_v3::NPKG_SPEC_VERIFIED_STATUS),
            Some(cb),
            am,
        ),
        (sv, true, ind),
        (if sv { out } else { xl }, uncovered_flat(xl, s.symbols())),
        (n, if sv { n } else { 0 }),
        syms,
        bm.filter(|_| sv),
        psi,
        isa,
    )
}
fn map_err(e: NpkgCoreError) -> WitnessCheckError {
    macro_rules! mk { ($($v:pat => $c:ident),+ $(,)?) => { match e.kind { $($v => concat!("E_NPKG_", stringify!($c)),)+ } }; }
    use K::*;
    werr(
        mk!(
            TooShort => TOO_SHORT, TooLarge => TOO_LARGE, BadMagic => BAD_MAGIC,
            BadVersion => BAD_VERSION, UnknownFlags => UNKNOWN_FLAGS, NonZeroReserved => NONZERO_RESERVED,
            FlagMismatch => FLAG_MISMATCH, LengthMismatch => LENGTH_MISMATCH,
            HeaderHashMismatch => HEADER_HASH_MISMATCH, BadSymtab => BAD_SYMTAB_ENTRY_SIZE,
            SectionOob => SECTION_OOB, Unaligned => UNALIGNED_SECTION, Overlap => OVERLAP,
            PaddingTamper => NONZERO_PADDING, SectionHashMismatch => SECTION_HASH_MISMATCH,
            ArtifactHashMismatch => ARTIFACT_HASH_MISMATCH, BadSymbol | SymbolForged => BAD_SYMBOL,
            DuplicateSymbol => DUPLICATE_SYMBOL, UnknownIsa => UNKNOWN_ISA, InvalidFat => INVALID_FAT,
            DuplicateIsaProfile => DUPLICATE_ISA, SliceHashMismatch => SLICE_HASH_MISMATCH,
            SpecIdMismatch => IDENTITY_MISMATCH, ExecTextHashMismatch => EXEC_TEXT_MISMATCH,
            LmsSignatureInvalid => APPROVAL_INVALID,
        ),
        e.message,
    )
}
fn utf8_json<'a>(b: &'a [u8], c: SS) -> WRes<(&'a str, Jv)> {
    let s = std::str::from_utf8(b).map_err(|e| werr(c, format!("{e}")))?;
    Ok((s, parse_json(s, c, c)?))
}
fn resolve_json<'a>(emb: &'a [u8], ov: O<&'a str>, mm: SS, inv: SS) -> WRes<O<&'a str>> {
    let e = (!emb.is_empty()).then(|| utf8_json(emb, inv)).transpose()?;
    let o = ov.map(|s| Ok((s, parse_json(s, inv, inv)?))).transpose()?;
    match (e, o) {
        (Some((_, a)), Some((s, b))) => {
            chk(a == b, mm)?;
            Ok(Some(s))
        }
        (Some((s, _)), None) | (None, Some((s, _))) => Ok(Some(s)),
        (None, None) => Ok(None),
    }
}
pub fn parse_lms_pubkey_json(raw: &str) -> WRes<LmsPublicKey> {
    let (pe, mut fd) = ("E_WITNESS_INVALID_PUBKEY_JSON", None);
    let v = parse_json(raw, pe, "pk")?;
    let o = need(v.as_object(), pe)?;
    for k in ["lms_pubkey_hex", "pubkey_hex", "public_key_hex"] {
        if let Some(fv) = o.get(k) {
            let t = need(fv.as_str(), pe)?.trim();
            chk(fd.is_none_or(|p| p == t), pe)?;
            fd = Some(t);
        }
    }
    parse_lms_pubkey_hex(need(fd, pe)?)
}
fn verify_keyless_bundle(
    raw: &str,
    cv: &NpkgStructuralView<'_>,
    aso: B3,
    exp: &SymMap,
    pin: &Psp,
    rr: bool,
) -> WRes<Bm<S, S>> {
    let b: Bundle = from_json(parse_json(raw, E_WI, "w")?, sr!("PARSE"), "w")?;
    let (mut ss, sp, ct, ab, so) = (
        Bm::new(),
        &b.spec_id,
        &b.contract_id,
        &b.abi_id,
        &b.so_blake3,
    );
    h32(&b.bundle_blake3)?;
    req_all(&[
        (b.schema == SYMBOL_RECEIPT_BUNDLE_SCHEMA, sr!("SCHEMA")),
        (!b.symbols.is_empty(), sr!("MISSING")),
        (
            b.signature_kind == "none" && b.lms_signature_hex.is_empty(),
            E_SU,
        ),
        (
            h32(sp)? == *cv.spec_id()
                && h32(ct)? == *cv.contract_id()
                && h32(ab)? == *cv.abi_id()
                && h32(so)? == aso
                && (cv.is_fat_multi_isa() || *cv.artifact_blake3() == aso),
            E_ID,
        ),
    ])?;
    let ins: V<_> = b
        .symbols
        .iter()
        .map(|s| Srdi {
            symbol_name: &s.symbol_name,
            spec_id: &s.spec_id,
            abi_id: &s.abi_id,
            artifact_blake3: &s.artifact_blake3,
            stmt_blake3: &s.stmt_blake3,
            claim_id: &s.claim_id,
            independent_kernel_verified: s.independent_kernel_verified,
            release_receipt_blake3: &s.release_receipt_blake3,
            lms_receipt_signature_hex: s.lms_receipt_signature_hex.as_deref(),
        })
        .collect();
    let rec = compute_symbol_receipt_bundle_blake3(&b.schema, sp, ct, ab, so, &ins);
    chk(rec == b.bundle_blake3, sr!("TAMPERED"))?;
    pin.check_bundle(&rec)?;
    for e in &b.symbols {
        req_all(&[
            (ss.len() < MS, E_TM),
            (
                ss.insert(e.symbol_name.clone(), h32(&e.spec_id)?).is_none(),
                sr!("DUPLICATE"),
            ),
        ])?;
    }
    let vm = verify_pinned_spec_coverage(exp, &ss, pin)?;
    chk(
        !rr || b
            .symbols
            .iter()
            .all(|s| pin.stmt_pin(&s.symbol_name).is_some()),
        ne!("PINNED_STMT_MISSING"),
    )?;
    for e in b.symbols {
        let _ = (e.option_b_export_path, e.option_b_export);
        let sn = e.symbol_name.as_str();
        chk(!sn.trim().is_empty(), sr!("PARSE"))?;
        h32(&e.release_receipt_blake3)?;
        let (sb3, st, cl) = (
            need(exp.get(sn), sr!("EXTRA"))?.0,
            h32(&e.stmt_blake3)?,
            h32(&e.claim_id)?,
        );
        req_all(&[
            (e.independent_kernel_verified, sr!("UNVERIFIED")),
            (
                e.lms_receipt_signature_hex
                    .as_deref()
                    .is_none_or(str::is_empty),
                E_SU,
            ),
            (
                pin.stmt_pin(sn).is_none_or(|p| p == st),
                ne!("PINNED_STMT_MISMATCH"),
            ),
            (
                axioms_permitted(&e.release_receipt.axioms),
                "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
            ),
            (
                h32(&e.abi_id)? == *cv.abi_id()
                    && h32(&e.artifact_blake3)? == sb3
                    && e.release_receipt
                        .revalidate_against(&ReleasePolicy::pinned_435(), sb3, cl)?
                        .receipt_blake3()
                        == e.release_receipt_blake3,
                sr!("MISMATCH"),
            ),
        ])?;
    }
    req_all(&[(ss.len() == exp.len(), sr!("MISSING")), (!rr, E_LR)])?;
    Ok(vm)
}
fn build_slice_syms(
    flat: &[Flat],
    ex: &[u8],
    fisa: O<&str>,
    elf_exp: O<(&SymMap, O<u64>)>,
    raw_pay: O<&[u8]>,
) -> WRes<(V<Sym>, SymMap)> {
    let (mut syms, mut exp, mut seen, mut spans, is_f) =
        (vec![], Bm::new(), BTreeSet::new(), vec![], fisa.is_some());
    for sym in flat.iter().filter(|s| fisa.is_none_or(|r| s.isa() == r)) {
        let (n, off, sz) = (sym.name(), sym.exec_offset(), sym.size_bytes() as usize);
        req_all(&[
            (syms.len() < MS, E_TM),
            (seen.insert(n), ne!("DUPLICATE_SYMBOL")),
        ])?;
        let s = off as usize;
        let e = need(
            s.checked_add(sz).filter(|&x| x <= ex.len()),
            if is_f { ne!("BAD_SYMBOL") } else { E_ST },
        )?;
        let sb3 = b3_bytes(&ex[s..e]);
        let va = if let Some((em, tva)) = elf_exp {
            let &(eb3, esz, ev) = need(em.get(n), E_ST)?;
            req_all(&[
                (
                    tva.is_none_or(|tv| Some(off as u64) == ev.checked_sub(tv)) && sz == esz,
                    E_ST,
                ),
                (sb3 == eb3, E_XM),
            ])?;
            ev
        } else {
            spans.push((s, e));
            off as u64
        };
        exp.insert(n.into(), (sb3, sz, va));
        syms.push(Sym::from_flat(sym, va, &sb3));
    }
    chk(!syms.is_empty(), if is_f { E_IM } else { E_ST })?;
    if let Some((em, _)) = elf_exp {
        chk(seen.len() == em.len(), E_ST)?;
    } else if let Some(pay) = raw_pay {
        let (b, h) = spans
            .iter()
            .fold((usize::MAX, 0), |(l, h), &(s, e)| (l.min(s), h.max(e)));
        req_all(&[
            (&ex[b..h] == pay, E_XM),
            (
                uncovered_span_bytes(
                    (h - b) as u64,
                    spans.iter().map(|&(s, e)| ((s - b) as u32, (e - s) as u32)),
                ) == 0,
                "E_WITNESS_UNVERIFIED_EXEC_BYTES",
            ),
        ])?;
    }
    syms.sort_by_key(|s| s.offset);
    Ok((syms, exp))
}
pub fn verify_npkg_bytes(r: &NpkgVerifyRequest<'_>) -> WRes<Wit> {
    verify_npkg_bytes_with_policy_for_isa(
        &NpkgVerifyPolicyRequest {
            npkg_bytes: r.npkg_bytes,
            auth: NpkgAuthPolicy::LmsPubkey(r.pubkey),
            manifest_override_json: r.manifest_override_json,
            symbol_receipts_override_json: r.symbol_receipts_override_json,
            replay_policy: r.replay_policy.clone(),
        },
        None,
    )
}
pub fn verify_npkg_bytes_with_policy_for_isa(
    r: &NpkgVerifyPolicyRequest<'_>,
    tisa: O<&str>,
) -> WRes<Wit> {
    use {NpkgAuthPolicy as Ap, NpkgReplayPolicy as Rp};
    let (im, mm, nb, mo) = (
        ne!("INVALID_METADATA"),
        ne!("METADATA_ID_MISMATCH"),
        r.npkg_bytes,
        r.manifest_override_json,
    );
    let cv = verify_npkg_structural_bytes(nb).map_err(map_err)?;
    let (al, cs, fl, sp0, ct0, ab0, ar0, fat) = (
        |v: u64| v % 8 == 0,
        cv.symbols(),
        cv.flags(),
        cv.spec_id(),
        cv.contract_id(),
        cv.abi_id(),
        cv.artifact_blake3(),
        cv.is_fat_multi_isa(),
    );
    chk(
        (cv.symtab_count() == 0 || cv.symtab_off() == NPKG_HEADER_SIZE as u64)
            && al(cv.metadata_off())
            && (cv.witness_len() == 0 || al(cv.witness_off()))
            && (cv.approval_len() == 0 || al(cv.approval_off())),
        ne!("UNALIGNED_SECTION"),
    )?;
    let (_, mv) = utf8_json(cv.metadata_slice(), im)?;
    for (f, e) in [("spec_id", sp0), ("contract_id", ct0), ("abi_id", ab0)] {
        chk(need(mv[f].as_str(), im)? == hex32(e), mm)?;
    }
    let (tva, wj, ex) = (
        mv.get("text_vaddr")
            .filter(|v| !v.is_null())
            .map(|v| need(v.as_u64(), im))
            .transpose()?,
        resolve_json(
            cv.witness_slice(),
            r.symbol_receipts_override_json,
            ne!("WITNESS_MISMATCH"),
            E_WI,
        )?,
        cv.exec_text_slice(),
    );
    let (sp, aso, syms, exp, oisa) = if fat {
        let risa = need(tisa, ne!("TARGET_ISA_REQUIRED"))?;
        let prof = need(NpkgCoreIsaProfile::parse_strict(risa), E_IM)?;
        let sl = need(
            cv.fat_slices().iter().find(|s| s.isa_profile() == prof),
            E_IM,
        )?;
        let p = sl.payload_slice();
        let em = (!matches!(r.auth, Ap::PinnedSpecZeroKey(_)) || p.starts_with(b"\x7fELF"))
            .then(|| audit_so_exported_symbols(p))
            .transpose()?;
        let (s, e) = build_slice_syms(cs, ex, Some(risa), em.as_ref().map(|m| (m, None)), Some(p))?;
        (p, *sl.artifact_blake3(), s, e, Some(risa.into()))
    } else {
        let pay = cv.payload_slice();
        req_all(&[
            (
                tisa.is_none_or(|x| !cs.is_empty() && cs.iter().all(|s| s.isa() == x)),
                E_IM,
            ),
            ((fl & FLAG_ELF_DYN) != 0, ne!("UNSUPPORTED_ELF_KIND")),
            ((fl & FLAG_HAS_EXEC_TEXT) != 0 && !ex.is_empty(), E_XM),
        ])?;
        noble_pcc_elf_core::elf64_loader::parse_elf64_header(pay)
            .map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("{e:?}")))?;
        let (_, _, seg, pf_x) = extract_single_wx_clean_pf_x(pay, E_XM)?;
        req_all(&[
            (ex == pf_x, E_XM),
            (tva.is_none_or(|tv| tv == seg.p_vaddr), mm),
        ])?;
        let exp = audit_so_exported_symbols(pay)?;
        let (syms, _) = build_slice_syms(cs, ex, None, Some((&exp, Some(seg.p_vaddr))), None)?;
        (pay, b3_bytes(pay), syms, exp, tisa.map(str::to_owned))
    };
    let (rr, (pk_o, pin_o)) = (
        matches!(r.replay_policy, Rp::RequireLiveReplay(_)),
        r.auth.split(),
    );
    let ra = || {
        resolve_json(
            cv.approval_slice(),
            mo,
            ne!("APPROVAL_MISMATCH"),
            ne!("APPROVAL_INVALID"),
        )
    };
    let cp = |p: &Psp| -> WRes {
        verify_pinned_artifacts(&syms, p)?;
        p.check_policy(ab0, ct0, wj.is_some())
    };
    let (am, psi) = match (pk_o, pin_o) {
        (Some(pk), _) => {
            chk(!rr, E_LR)?;
            let ap =
                verify_npkg_approval_and_payload(sp, need(ra()?, ne!("MISSING_APPROVAL"))?, pk)?;
            req_all(&[
                (
                    sp0 == ap.spec_id() && ct0 == ap.contract_id() && ab0 == ap.abi_id(),
                    E_ID,
                ),
                (
                    aso == *ap.so_blake3() && (fat || ar0 == ap.so_blake3()),
                    ne!("ARTIFACT_HASH_MISMATCH"),
                ),
            ])?;
            if let Some(p) = pin_o {
                cp(p)?;
            }
            (
                if pin_o.is_some() {
                    NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC
                } else {
                    NPKG_AUTH_MODE_LMS_PUBKEY
                },
                None,
            )
        }
        (None, Some(p)) => {
            if mo.is_some() {
                let _ = ra()?;
            }
            cp(p)?;
            (
                NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
                match wj {
                    Some(raw) => Some(verify_keyless_bundle(raw, &cv, aso, &exp, p, rr)?),
                    None => {
                        chk(!rr, E_LR)?;
                        None
                    }
                },
            )
        }
        (None, None) => return Err(werr(ne!("AUTH_REQUIRED"), "a")),
    };
    let xl = cv.exec_text_len();
    Ok(build_wit(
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
        (cv.exec_text_off(), xl),
        (NPKG_STATIC_UNREPLAYED_STATUS, None, None, am),
        (false, false, false),
        (xl, uncovered_flat(xl, cs)),
        (0, 0),
        syms,
        None,
        psi,
        oisa,
    ))
}
