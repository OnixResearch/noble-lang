use crate::{
    axioms_permitted, b3_bytes, b3_hex,
    bound::CertifiedExecutionBound,
    chk, from_json, h32, hex32, need,
    package_so::{
        audit_so_exported_symbols, extract_single_wx_clean_pf_x, hash_len_prefixed_strs,
        verify_package_so_base, AUTHENTICATED_UNREPLAYED_STATUS,
    },
    parse_json, parse_lms_pubkey_hex, req_all, req_wc, wc_getters, werr, WRes, WitnessCheckError,
};
use noble_pcc::{
    pqc_lms::LmsPublicKey,
    release::{ReleasePolicy, UntrustedReceipt},
};
pub use noble_verify_core::npkg_core::{
    NPKG_FLAG_ELF_DYN as FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC as FLAG_ELF_EXEC,
    NPKG_FLAG_FAT_MULTI_ISA as FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_APPROVAL as FLAG_HAS_APPROVAL,
    NPKG_FLAG_HAS_EXEC_TEXT as FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS as FLAG_HAS_WITNESS,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_KNOWN_FLAGS_MASK as KNOWN_FLAGS_MASK,
    NPKG_MAGIC, NPKG_MAGIC_V2 as NPKG_MAGIC_FAT_V2, NPKG_MAX_FILE_BYTES, NPKG_MAX_METADATA_BYTES,
    NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_NAME_MAX, NPKG_VERSION,
    NPKG_VERSION_V2 as NPKG_VERSION_FAT_V2,
};
use noble_verify_core::{
    npkg_core::{
        verify_npkg_structural_bytes, NpkgCoreError, NpkgCoreErrorKind as K, NpkgCoreIsaProfile,
        NpkgFlatSymbolEntry, NpkgStructuralView,
    },
    npkg_v3_core::{NpkgV3SpecVerifiedView, NpkgV3StructuralView},
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
mod cli;
pub use cli::{run_verify_npkg_cli, run_verify_npkg_cli_with_env};
mod pinned;
pub use pinned::{
    parse_pinned_spec_manifest_json, PinnedSpecPolicy, NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
    NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1,
};
use pinned::{verify_pinned_artifacts, verify_pinned_spec_coverage};
pub const NPKG_SECTION_ALIGN: u64 = 8;
pub const NPKG_WITNESS_SCHEMA: &str = "noble-witness-check-npkg/v1";
pub const NPKG_STATIC_UNREPLAYED_STATUS: &str = AUTHENTICATED_UNREPLAYED_STATUS;
pub const NPKG_AUTH_MODE_LMS_PUBKEY: &str = "lms_pubkey";
pub const NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY: &str = "pinned_spec_id_zero_key";
pub const NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC: &str = "lms_pubkey+pinned_spec_id";
pub const SYMBOL_RECEIPT_BUNDLE_SCHEMA: &str = "noble-symbol-receipt-bundle/v1";
pub const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN: &str = "noble-symbol-receipt-bundle-digest/v1";
const MAX_PUBKEY_JSON_BYTES: u64 = 64 << 10;
const MAX_PINNED_SPEC_MANIFEST_BYTES: u64 = 1 << 20;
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
const E_EXEC_MM: &str = ne!("EXEC_TEXT_MISMATCH");
const E_ISA_MISS: &str = ne!("ISA_SLICE_NOT_FOUND");
const E_SYMTAB: &str = ne!("SYMTAB_MISMATCH");
const E_LIVE_REQ: &str = "E_WITNESS_LIVE_REPLAY_REQUIRED";
type S = String;
type B3 = [u8; 32];
type StrMap = BTreeMap<S, S>;
type SymMap = BTreeMap<S, (B3, usize, u64)>;
type BoundMeta = Option<(S, S, S, CertifiedExecutionBound)>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageSoLiveReplayConfig {
    pub symbol_exports_dir: Option<std::path::PathBuf>,
    pub lean_bin: std::path::PathBuf,
    pub nanoda_bin: Option<std::path::PathBuf>,
    pub con_ron_bin: Option<std::path::PathBuf>,
    pub leanchecker_paranoid_bin: Option<std::path::PathBuf>,
    pub timeout_ms: u64,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgReplayPolicy<'a> {
    StaticUnreplayed,
    RequireLiveReplay(&'a PackageSoLiveReplayConfig),
}
#[derive(Clone, Debug)]
pub enum NpkgAuthPolicy<'a> {
    LmsPubkey(&'a LmsPublicKey),
    PinnedSpecZeroKey(&'a PinnedSpecPolicy),
    LmsPubkeyAndPinnedSpec {
        pubkey: &'a LmsPublicKey,
        pinned_specs: &'a PinnedSpecPolicy,
    },
}
impl<'a> NpkgAuthPolicy<'a> {
    pub(crate) const fn split(&self) -> (Option<&'a LmsPublicKey>, Option<&'a PinnedSpecPolicy>) {
        match *self {
            Self::LmsPubkey(pk) => (Some(pk), None),
            Self::PinnedSpecZeroKey(p) => (None, Some(p)),
            Self::LmsPubkeyAndPinnedSpec {
                pubkey,
                pinned_specs,
            } => (Some(pubkey), Some(pinned_specs)),
        }
    }
}
#[derive(Clone, Debug)]
pub struct NpkgVerifyRequest<'a> {
    pub npkg_bytes: &'a [u8],
    pub pubkey: &'a LmsPublicKey,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: NpkgReplayPolicy<'a>,
}
#[derive(Clone, Debug)]
pub struct NpkgVerifyPolicyRequest<'a> {
    pub npkg_bytes: &'a [u8],
    pub auth: NpkgAuthPolicy<'a>,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: NpkgReplayPolicy<'a>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolReceiptDigestInput<'a> {
    pub symbol_name: &'a str,
    pub spec_id: &'a str,
    pub abi_id: &'a str,
    pub artifact_blake3: &'a str,
    pub stmt_blake3: &'a str,
    pub claim_id: &'a str,
    pub independent_kernel_verified: bool,
    pub release_receipt_blake3: &'a str,
    pub lms_receipt_signature_hex: Option<&'a str>,
}
pub fn compute_symbol_receipt_bundle_blake3(
    schema: &str,
    spec_id: &str,
    contract_id: &str,
    abi_id: &str,
    so_blake3: &str,
    entries: &[SymbolReceiptDigestInput<'_>],
) -> S {
    let (mut sorted, mut h) = (entries.to_vec(), blake3::Hasher::new());
    sorted.sort_by(|a, b| a.symbol_name.cmp(b.symbol_name));
    h.update(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes());
    h.update(&[0]);
    hash_len_prefixed_strs(&mut h, &[schema, spec_id, contract_id, abi_id, so_blake3]);
    h.update(&(sorted.len() as u64).to_le_bytes());
    for e in sorted {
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
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWitnessSymbolEntry {
    symbol_name: S,
    spec_id: S,
    abi_id: S,
    artifact_blake3: S,
    stmt_blake3: S,
    claim_id: S,
    independent_kernel_verified: bool,
    release_receipt_blake3: S,
    release_receipt: UntrustedReceipt,
    lms_receipt_signature_hex: Option<S>,
    option_b_export_path: Option<S>,
    option_b_export: Option<serde_json::Value>,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWitnessBundle {
    schema: S,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    so_blake3: S,
    bundle_blake3: S,
    signature_kind: S,
    lms_signature_hex: S,
    symbols: Vec<UntrustedWitnessSymbolEntry>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSymbol {
    pub(crate) name: S,
    pub(crate) offset: u32,
    pub(crate) size: u32,
    pub(crate) stack_bound: u32,
    pub(crate) isa: S,
    pub(crate) vaddr: u64,
    pub(crate) slice_blake3: S,
}
impl VerifiedNpkgSymbol {
    pub(crate) fn from_flat(s: &NpkgFlatSymbolEntry, vaddr: u64, b3: &B3) -> Self {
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
    schema: &'static str,
    status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    verification_depth: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    code_bound: Option<bool>,
    auth_mode: &'static str,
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
    symbols: Vec<VerifiedNpkgSymbol>,
    execution_model: Option<S>,
    exec_fn: Option<S>,
    peak_stack_fn: Option<S>,
    proven_execution_bound: Option<CertifiedExecutionBound>,
    pinned_spec_ids: Option<StrMap>,
    #[serde(skip_serializing_if = "Option::is_none")]
    target_isa: Option<S>,
}
impl VerifiedNpkgWitness {
    wc_getters!(
        copy [schema, status, auth_mode]: &'static str;
        copy [verification_depth]: Option<&'static str>;
        copy [code_bound]: Option<bool>;
        copy [authenticated, admitted, verified, live_replayed, independent_kernel_verified, wx_clean]: bool;
        copy [unverified_text_bytes, uncovered_text_bytes, exec_text_off, exec_text_len]: u64;
        copy [exported_symbol_count, authenticated_symbol_count, replayed_symbol_count, verified_symbol_count]: usize;
        str [npkg_blake3, header_blake3, spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3];
        slice [symbols: VerifiedNpkgSymbol];
        opt_str [execution_model, exec_fn, peak_stack_fn, target_isa];
    );
    pub const fn unverified_symbol_bytes(&self) -> u64 {
        self.unverified_text_bytes
            .saturating_sub(self.uncovered_text_bytes)
    }
}
pub(crate) fn uncovered_span_bytes(len: u64, spans: impl Iterator<Item = (u32, u32)>) -> u64 {
    let mut r: Vec<_> = spans
        .map(|(o, s)| {
            let a = (o as u64).min(len);
            (a, a.saturating_add(s as u64).min(len))
        })
        .collect();
    r.sort_unstable();
    let (mut cov, mut hi) = (0u64, 0u64);
    for (s, e) in r {
        cov += e.saturating_sub(s.max(hi));
        hi = hi.max(e);
    }
    len.saturating_sub(cov)
}
pub(crate) fn verify_v3_pinned_spec_policy(
    p: &PinnedSpecPolicy,
    s: &NpkgV3StructuralView<'_>,
    syms: &[VerifiedNpkgSymbol],
    specs: &BTreeMap<S, B3>,
) -> WRes<Option<StrMap>> {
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
fn build_witness(
    nb: &[u8],
    hdrs: [&B3; 7],
    ex: (u64, u64),
    st: &'static str,
    dep: Option<&'static str>,
    cb: Option<bool>,
    am: &'static str,
    fl: (bool, bool, bool),
    unv: (u64, u64),
    cnt: (usize, usize),
    syms: Vec<VerifiedNpkgSymbol>,
    bm: BoundMeta,
    psi: Option<StrMap>,
    isa: Option<S>,
) -> VerifiedNpkgWitness {
    let (n, (em, ef, pf, pb)) = (
        syms.len(),
        bm.map_or((None, None, None, None), |(a, b, c, d)| {
            (Some(a), Some(b), Some(c), Some(d))
        }),
    );
    let [hb, sp, ct, ab, ar, so, xb] = hdrs.map(hex32);
    VerifiedNpkgWitness {
        schema: NPKG_WITNESS_SCHEMA,
        status: st,
        verification_depth: dep,
        code_bound: cb,
        auth_mode: am,
        authenticated: true,
        admitted: fl.0,
        verified: fl.0,
        live_replayed: fl.1,
        independent_kernel_verified: fl.2,
        unverified_text_bytes: unv.0,
        uncovered_text_bytes: unv.1,
        wx_clean: true,
        npkg_blake3: b3_hex(nb),
        header_blake3: hb,
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        artifact_blake3: ar,
        so_blake3: so,
        exec_text_blake3: xb,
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
fn uncovered_flat(len: u64, syms: &[NpkgFlatSymbolEntry]) -> u64 {
    uncovered_span_bytes(len, syms.iter().map(|s| (s.exec_offset(), s.size_bytes())))
}
pub(crate) fn mint_v3_replayed_witness(
    nb: &[u8],
    s: &NpkgV3StructuralView<'_>,
    v: &NpkgV3SpecVerifiedView<'_>,
    am: &'static str,
    ind: bool,
    syms: Vec<VerifiedNpkgSymbol>,
    psi: Option<StrMap>,
    isa: Option<S>,
    bm: BoundMeta,
) -> VerifiedNpkgWitness {
    let (n, sb, cb, xl) = (
        syms.len(),
        v.statement_bound(),
        v.code_bound(),
        s.exec_text_len(),
    );
    let sv = sb && cb;
    let out = uncovered_span_bytes(xl, syms.iter().map(|x| (x.offset, x.size)));
    build_witness(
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
        crate::npkg_v3::v3_status(sv, sb, "verified_live_replayed"),
        sv.then_some(crate::npkg_v3::NPKG_SPEC_VERIFIED_STATUS),
        Some(cb),
        am,
        (sv, true, ind),
        (if sv { out } else { xl }, uncovered_flat(xl, s.symbols())),
        (n, if sv { n } else { 0 }),
        syms,
        bm.filter(|_| sv),
        psi,
        isa,
    )
}
fn map_core_npkg_err(err: NpkgCoreError) -> WitnessCheckError {
    macro_rules! mk {
        ($($v:pat => $c:ident),+ $(,)?) => {
            match err.kind { $($v => concat!("E_NPKG_", stringify!($c)),)+ }
        };
    }
    use K::*;
    werr(
        mk!(
            TooShort => TOO_SHORT,
            TooLarge => TOO_LARGE,
            BadMagic => BAD_MAGIC,
            BadVersion => BAD_VERSION,
            UnknownFlags => UNKNOWN_FLAGS,
            NonZeroReserved => NONZERO_RESERVED,
            FlagMismatch => FLAG_MISMATCH,
            LengthMismatch => LENGTH_MISMATCH,
            HeaderHashMismatch => HEADER_HASH_MISMATCH,
            BadSymtab => BAD_SYMTAB_ENTRY_SIZE,
            SectionOob => SECTION_OOB,
            Unaligned => UNALIGNED_SECTION,
            Overlap => OVERLAP,
            PaddingTamper => NONZERO_PADDING,
            SectionHashMismatch => SECTION_HASH_MISMATCH,
            ArtifactHashMismatch => ARTIFACT_HASH_MISMATCH,
            BadSymbol | SymbolForged => BAD_SYMBOL,
            DuplicateSymbol => DUPLICATE_SYMBOL,
            UnknownIsa => UNKNOWN_ISA,
            InvalidFat => INVALID_FAT,
            DuplicateIsaProfile => DUPLICATE_ISA,
            SliceHashMismatch => SLICE_HASH_MISMATCH,
            SpecIdMismatch => IDENTITY_MISMATCH,
            ExecTextHashMismatch => EXEC_TEXT_MISMATCH,
            LmsSignatureInvalid => APPROVAL_INVALID,
        ),
        err.message,
    )
}
fn utf8_json<'a>(b: &'a [u8], c: &'static str) -> WRes<(&'a str, serde_json::Value)> {
    let s = std::str::from_utf8(b).map_err(|e| werr(c, format!("{e}")))?;
    Ok((s, parse_json(s, c, c)?))
}
fn resolve_json<'a>(
    emb: &'a [u8],
    ov: Option<&'a str>,
    mm: &'static str,
    inv: &'static str,
) -> WRes<Option<&'a str>> {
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
    let (pe, mut fd) = ("E_WITNESS_INVALID_PUBKEY_JSON", None::<&str>);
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
fn verify_keyless_witness_bundle(
    raw: &str,
    cv: &NpkgStructuralView<'_>,
    aso: B3,
    exported: &SymMap,
    pinned: &PinnedSpecPolicy,
    req_rep: bool,
) -> WRes<StrMap> {
    let b: UntrustedWitnessBundle = from_json(
        parse_json(raw, ne!("WITNESS_INVALID"), "w")?,
        sr!("PARSE"),
        "w",
    )?;
    let (pol, mut sym_specs) = (ReleasePolicy::pinned_435(), BTreeMap::new());
    h32(&b.bundle_blake3)?;
    req_all(&[
        (b.schema == SYMBOL_RECEIPT_BUNDLE_SCHEMA, sr!("SCHEMA")),
        (!b.symbols.is_empty(), sr!("MISSING")),
        (
            b.signature_kind == "none" && b.lms_signature_hex.is_empty(),
            sr!("SIGNATURE_UNSUPPORTED"),
        ),
        (
            h32(&b.spec_id)? == *cv.spec_id()
                && h32(&b.contract_id)? == *cv.contract_id()
                && h32(&b.abi_id)? == *cv.abi_id()
                && h32(&b.so_blake3)? == aso
                && (cv.is_fat_multi_isa() || *cv.artifact_blake3() == aso),
            ne!("IDENTITY_MISMATCH"),
        ),
    ])?;
    let ins: Vec<_> = b
        .symbols
        .iter()
        .map(|s| SymbolReceiptDigestInput {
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
    let rec = compute_symbol_receipt_bundle_blake3(
        &b.schema,
        &b.spec_id,
        &b.contract_id,
        &b.abi_id,
        &b.so_blake3,
        &ins,
    );
    chk(rec == b.bundle_blake3, sr!("TAMPERED"))?;
    pinned.check_bundle(&rec)?;
    for e in &b.symbols {
        chk(
            sym_specs.len() < NPKG_MAX_SYMBOLS as usize,
            ne!("TOO_MANY_SYMBOLS"),
        )?;
        chk(
            sym_specs
                .insert(e.symbol_name.clone(), h32(&e.spec_id)?)
                .is_none(),
            sr!("DUPLICATE"),
        )?;
    }
    let vmap = verify_pinned_spec_coverage(exported, &sym_specs, pinned)?;
    chk(
        !req_rep
            || b.symbols
                .iter()
                .all(|s| pinned.stmt_pin(&s.symbol_name).is_some()),
        ne!("PINNED_STMT_MISSING"),
    )?;
    for e in b.symbols {
        let _ = (&e.option_b_export_path, &e.option_b_export);
        let sn = e.symbol_name.as_str();
        chk(!sn.trim().is_empty(), sr!("PARSE"))?;
        h32(&e.release_receipt_blake3)?;
        let (&(sb3, _, _), st, cl) = (
            need(exported.get(sn), sr!("EXTRA"))?,
            h32(&e.stmt_blake3)?,
            h32(&e.claim_id)?,
        );
        req_all(&[
            (e.independent_kernel_verified, sr!("UNVERIFIED")),
            (
                e.lms_receipt_signature_hex
                    .as_deref()
                    .unwrap_or("")
                    .is_empty(),
                sr!("SIGNATURE_UNSUPPORTED"),
            ),
            (
                pinned.stmt_pin(sn).is_none_or(|p| p == st),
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
                        .revalidate_against(&pol, sb3, cl)?
                        .receipt_blake3()
                        == e.release_receipt_blake3,
                sr!("MISMATCH"),
            ),
        ])?;
    }
    req_all(&[
        (sym_specs.len() == exported.len(), sr!("MISSING")),
        (!req_rep, E_LIVE_REQ),
    ])?;
    Ok(vmap)
}
fn build_symbols_for_slice(
    flat: &[NpkgFlatSymbolEntry],
    ex: &[u8],
    fisa: Option<&str>,
    elf_exp: Option<(&SymMap, Option<u64>)>,
    raw_pay: Option<&[u8]>,
) -> WRes<(Vec<VerifiedNpkgSymbol>, SymMap)> {
    let (mut syms, mut exported, mut seen, mut spans) =
        (vec![], BTreeMap::new(), BTreeSet::new(), vec![]);
    for sym in flat.iter().filter(|s| fisa.is_none_or(|r| s.isa() == r)) {
        let n = sym.name();
        chk(
            syms.len() < NPKG_MAX_SYMBOLS as usize,
            ne!("TOO_MANY_SYMBOLS"),
        )?;
        chk(seen.insert(n), ne!("DUPLICATE_SYMBOL"))?;
        let (s, sz) = (sym.exec_offset() as usize, sym.size_bytes() as usize);
        let e = need(
            s.checked_add(sz).filter(|&end| end <= ex.len()),
            if fisa.is_some() {
                ne!("BAD_SYMBOL")
            } else {
                E_SYMTAB
            },
        )?;
        let sb3 = b3_bytes(&ex[s..e]);
        let vaddr = if let Some((em, tva)) = elf_exp {
            let &(eb3, esz, ev) = need(em.get(n), E_SYMTAB)?;
            chk(
                tva.is_none_or(|tv| Some(sym.exec_offset() as u64) == ev.checked_sub(tv))
                    && sz == esz,
                E_SYMTAB,
            )?;
            chk(sb3 == eb3, E_EXEC_MM)?;
            ev
        } else {
            spans.push((s, e));
            sym.exec_offset() as u64
        };
        exported.insert(n.into(), (sb3, sz, vaddr));
        syms.push(VerifiedNpkgSymbol::from_flat(sym, vaddr, &sb3));
    }
    chk(
        !syms.is_empty(),
        if fisa.is_some() { E_ISA_MISS } else { E_SYMTAB },
    )?;
    if let Some((em, _)) = elf_exp {
        chk(seen.len() == em.len(), E_SYMTAB)?;
    } else if let Some(pay) = raw_pay {
        let (base, max_e) = spans
            .iter()
            .fold((usize::MAX, 0), |(lo, hi), &(s, e)| (lo.min(s), hi.max(e)));
        chk(&ex[base..max_e] == pay, E_EXEC_MM)?;
        chk(
            uncovered_span_bytes(
                (max_e - base) as u64,
                spans
                    .iter()
                    .map(|&(s, e)| ((s - base) as u32, (e - s) as u32)),
            ) == 0,
            "E_WITNESS_UNVERIFIED_EXEC_BYTES",
        )?;
    }
    syms.sort_by_key(|s| s.offset);
    Ok((syms, exported))
}
pub fn verify_npkg_bytes(req: &NpkgVerifyRequest<'_>) -> WRes<VerifiedNpkgWitness> {
    verify_npkg_bytes_with_policy_for_isa(
        &NpkgVerifyPolicyRequest {
            npkg_bytes: req.npkg_bytes,
            auth: NpkgAuthPolicy::LmsPubkey(req.pubkey),
            manifest_override_json: req.manifest_override_json,
            symbol_receipts_override_json: req.symbol_receipts_override_json,
            replay_policy: req.replay_policy.clone(),
        },
        None,
    )
}
pub fn verify_npkg_bytes_with_policy_for_isa(
    req: &NpkgVerifyPolicyRequest<'_>,
    tisa: Option<&str>,
) -> WRes<VerifiedNpkgWitness> {
    let (im, mm, nb) = (
        ne!("INVALID_METADATA"),
        ne!("METADATA_ID_MISMATCH"),
        req.npkg_bytes,
    );
    let cv = verify_npkg_structural_bytes(nb).map_err(map_core_npkg_err)?;
    chk(
        (cv.symtab_count() == 0 || cv.symtab_off() == NPKG_HEADER_SIZE as u64)
            && cv.metadata_off().is_multiple_of(NPKG_SECTION_ALIGN)
            && (cv.witness_len() == 0 || cv.witness_off().is_multiple_of(NPKG_SECTION_ALIGN))
            && (cv.approval_len() == 0 || cv.approval_off().is_multiple_of(NPKG_SECTION_ALIGN)),
        ne!("UNALIGNED_SECTION"),
    )?;
    let (_, mv) = utf8_json(cv.metadata_slice(), im)?;
    for (f, exp) in [
        ("spec_id", cv.spec_id()),
        ("contract_id", cv.contract_id()),
        ("abi_id", cv.abi_id()),
    ] {
        chk(need(mv[f].as_str(), im)? == hex32(exp), mm)?;
    }
    let (tva, wj, ex) = (
        match mv.get("text_vaddr") {
            None | Some(serde_json::Value::Null) => None,
            Some(v) => Some(need(v.as_u64(), im)?),
        },
        resolve_json(
            cv.witness_slice(),
            req.symbol_receipts_override_json,
            ne!("WITNESS_MISMATCH"),
            ne!("WITNESS_INVALID"),
        )?,
        cv.exec_text_slice(),
    );
    let (sp, aso, syms, exported, oisa) = if cv.is_fat_multi_isa() {
        let risa = need(tisa, ne!("TARGET_ISA_REQUIRED"))?;
        let prof = need(NpkgCoreIsaProfile::parse_strict(risa), E_ISA_MISS)?;
        let sl = need(
            cv.fat_slices().iter().find(|s| s.isa_profile() == prof),
            E_ISA_MISS,
        )?;
        let p = sl.payload_slice();
        let em = (!matches!(req.auth, NpkgAuthPolicy::PinnedSpecZeroKey(_))
            || p.starts_with(b"\x7fELF"))
        .then(|| audit_so_exported_symbols(p))
        .transpose()?;
        let (s, e) = build_symbols_for_slice(
            cv.symbols(),
            ex,
            Some(risa),
            em.as_ref().map(|m| (m, None)),
            Some(p),
        )?;
        (p, *sl.artifact_blake3(), s, e, Some(risa.into()))
    } else {
        let pay = cv.payload_slice();
        req_all(&[
            (
                tisa.is_none_or(|r| {
                    !cv.symbols().is_empty() && cv.symbols().iter().all(|s| s.isa() == r)
                }),
                E_ISA_MISS,
            ),
            (
                (cv.flags() & FLAG_ELF_DYN) != 0,
                ne!("UNSUPPORTED_ELF_KIND"),
            ),
            (
                (cv.flags() & FLAG_HAS_EXEC_TEXT) != 0 && !ex.is_empty(),
                E_EXEC_MM,
            ),
        ])?;
        noble_pcc_elf_core::elf64_loader::parse_elf64_header(pay)
            .map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("{e:?}")))?;
        let (_, _, seg, pf_x) = extract_single_wx_clean_pf_x(pay, E_EXEC_MM)?;
        req_all(&[
            (ex == pf_x, E_EXEC_MM),
            (tva.is_none_or(|tv| tv == seg.p_vaddr), mm),
        ])?;
        let exp = audit_so_exported_symbols(pay)?;
        let (syms, _) = build_symbols_for_slice(
            cv.symbols(),
            ex,
            None,
            Some((&exp, Some(seg.p_vaddr))),
            None,
        )?;
        (pay, b3_bytes(pay), syms, exp, tisa.map(str::to_owned))
    };
    let (rr, (pk_o, pin_o)) = (
        matches!(req.replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)),
        req.auth.split(),
    );
    let ra = || {
        resolve_json(
            cv.approval_slice(),
            req.manifest_override_json,
            ne!("APPROVAL_MISMATCH"),
            ne!("APPROVAL_INVALID"),
        )
    };
    let cp = |p: &PinnedSpecPolicy| -> WRes {
        verify_pinned_artifacts(&syms, p)?;
        p.check_policy(cv.abi_id(), cv.contract_id(), wj.is_some())
    };
    let (am, psi) = if let Some(pk) = pk_o {
        chk(!rr, E_LIVE_REQ)?;
        let mj = need(ra()?, ne!("MISSING_APPROVAL"))?;
        let (_, inp, _, _, _) = verify_package_so_base(sp, mj, pk, None)?;
        req_all(&[
            (
                *cv.spec_id() == inp.spec_id
                    && *cv.contract_id() == inp.contract_id
                    && *cv.abi_id() == inp.abi_id,
                ne!("IDENTITY_MISMATCH"),
            ),
            (
                aso == inp.so_blake3
                    && (cv.is_fat_multi_isa() || *cv.artifact_blake3() == inp.so_blake3),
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
    } else {
        let p = need(pin_o, ne!("AUTH_REQUIRED"))?;
        if req.manifest_override_json.is_some() {
            let _ = ra()?;
        }
        cp(p)?;
        (
            NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
            match wj {
                Some(raw) => Some(verify_keyless_witness_bundle(
                    raw, &cv, aso, &exported, p, rr,
                )?),
                None => {
                    chk(!rr, E_LIVE_REQ)?;
                    None
                }
            },
        )
    };
    let xl = cv.exec_text_len();
    Ok(build_witness(
        nb,
        [
            cv.header_blake3(),
            cv.spec_id(),
            cv.contract_id(),
            cv.abi_id(),
            cv.artifact_blake3(),
            &aso,
            cv.exec_text_blake3(),
        ],
        (cv.exec_text_off(), xl),
        NPKG_STATIC_UNREPLAYED_STATUS,
        None,
        None,
        am,
        (false, false, false),
        (xl, uncovered_flat(xl, cv.symbols())),
        (0, 0),
        syms,
        None,
        psi,
        oisa,
    ))
}
