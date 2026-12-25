use crate::{
    axioms_permitted, b3_bytes, b3_hex,
    bound::CertifiedExecutionBound,
    dec32, from_json,
    package_so::{
        audit_so_exported_symbols, extract_single_wx_clean_pf_x, hash_len_prefixed_strs,
        verify_package_so_base, AUTHENTICATED_UNREPLAYED_STATUS,
    },
    parse_json, parse_lms_pubkey_hex, req_all, req_wc, wc_getters, werr, WRes, WitnessCheckError,
};
use noble_pcc::{
    pqc_lms::{encode_hex, LmsPublicKey},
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
        verify_npkg_structural_bytes, NpkgCoreError, NpkgCoreErrorKind, NpkgCoreIsaProfile,
        NpkgFlatSymbolEntry,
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
const E_EXEC_MM: &str = "E_NPKG_EXEC_TEXT_MISMATCH";
const E_ISA_MISS: &str = "E_NPKG_ISA_SLICE_NOT_FOUND";
const E_SYMTAB: &str = "E_NPKG_SYMTAB_MISMATCH";
const E_LIVE_REQ: &str = "E_WITNESS_LIVE_REPLAY_REQUIRED";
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
) -> String {
    let (mut sorted, mut h) = (entries.to_vec(), blake3::Hasher::new());
    sorted.sort_by(|a, b| a.symbol_name.cmp(b.symbol_name));
    h.update(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    hash_len_prefixed_strs(&mut h, &[schema, spec_id, contract_id, abi_id, so_blake3]);
    h.update(&(sorted.len() as u64).to_le_bytes());
    for SymbolReceiptDigestInput {
        symbol_name,
        spec_id: es,
        abi_id: ea,
        artifact_blake3,
        stmt_blake3,
        claim_id,
        independent_kernel_verified,
        release_receipt_blake3,
        lms_receipt_signature_hex,
    } in sorted
    {
        hash_len_prefixed_strs(
            &mut h,
            &[
                symbol_name,
                es,
                ea,
                artifact_blake3,
                stmt_blake3,
                claim_id,
                release_receipt_blake3,
                lms_receipt_signature_hex.unwrap_or(""),
            ],
        );
        h.update(&[u8::from(independent_kernel_verified)]);
    }
    h.finalize().to_hex().to_string()
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWitnessSymbolEntry {
    symbol_name: String,
    spec_id: String,
    abi_id: String,
    artifact_blake3: String,
    stmt_blake3: String,
    claim_id: String,
    independent_kernel_verified: bool,
    release_receipt_blake3: String,
    release_receipt: UntrustedReceipt,
    lms_receipt_signature_hex: Option<String>,
    option_b_export_path: Option<String>,
    option_b_export: Option<serde_json::Value>,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWitnessBundle {
    schema: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    so_blake3: String,
    bundle_blake3: String,
    signature_kind: String,
    lms_signature_hex: String,
    symbols: Vec<UntrustedWitnessSymbolEntry>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSymbol {
    pub(crate) name: String,
    pub(crate) offset: u32,
    pub(crate) size: u32,
    pub(crate) stack_bound: u32,
    pub(crate) isa: String,
    pub(crate) vaddr: u64,
    pub(crate) slice_blake3: String,
}
impl VerifiedNpkgSymbol {
    pub(crate) fn from_flat(s: &NpkgFlatSymbolEntry, vaddr: u64, b3: &[u8; 32]) -> Self {
        Self {
            name: s.name().into(),
            offset: s.exec_offset(),
            size: s.size_bytes(),
            stack_bound: s.stack_bound_bytes(),
            isa: s.isa().into(),
            vaddr,
            slice_blake3: encode_hex(b3),
        }
    }
    wc_getters!(
        str [name, isa, slice_blake3];
        copy [offset, size, stack_bound]: u32;
        copy [vaddr]: u64;
    );
}
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedNpkgWitness; fn forge() -> VerifiedNpkgWitness { VerifiedNpkgWitness { schema: \"\", status: \"\", verification_depth: None, code_bound: None, auth_mode: \"\", authenticated: false, admitted: false, verified: false, live_replayed: false, independent_kernel_verified: false, unverified_text_bytes: 0, uncovered_text_bytes: 0, wx_clean: false, npkg_blake3: String::new(), header_blake3: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), artifact_blake3: String::new(), so_blake3: String::new(), exec_text_blake3: String::new(), exec_text_off: 0, exec_text_len: 0, exported_symbol_count: 0, authenticated_symbol_count: 0, replayed_symbol_count: 0, verified_symbol_count: 0, symbols: Vec::new(), execution_model: None, exec_fn: None, peak_stack_fn: None, proven_execution_bound: None, pinned_spec_ids: None, target_isa: None } }\n```"]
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
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    so_blake3: String,
    exec_text_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exported_symbol_count: usize,
    authenticated_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
    symbols: Vec<VerifiedNpkgSymbol>,
    execution_model: Option<String>,
    exec_fn: Option<String>,
    peak_stack_fn: Option<String>,
    proven_execution_bound: Option<CertifiedExecutionBound>,
    pinned_spec_ids: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    target_isa: Option<String>,
}
impl VerifiedNpkgWitness {
    wc_getters!(
        copy [schema, status, auth_mode]: &'static str;
        copy [verification_depth]: Option<&'static str>;
        copy [code_bound]: Option<bool>;
        copy [authenticated, admitted, verified, live_replayed, independent_kernel_verified, wx_clean]: bool;
        copy [unverified_text_bytes, uncovered_text_bytes, exec_text_off, exec_text_len]: u64;
        copy [exported_symbol_count, authenticated_symbol_count, replayed_symbol_count, verified_symbol_count]: usize;
        str [npkg_blake3, header_blake3, spec_id, contract_id, abi_id, artifact_blake3, so_blake3, exec_text_blake3];
        slice [symbols: VerifiedNpkgSymbol];
        opt_str [execution_model, exec_fn, peak_stack_fn, target_isa];
        opt_ref [proven_execution_bound: CertifiedExecutionBound, pinned_spec_ids: BTreeMap<String, String>];
    );
    pub const fn unverified_symbol_bytes(&self) -> u64 {
        self.unverified_text_bytes
            .saturating_sub(self.uncovered_text_bytes)
    }
}
pub(crate) fn uncovered_span_bytes(
    exec_text_len: u64,
    spans: impl Iterator<Item = (u32, u32)>,
) -> u64 {
    let mut ranges: Vec<_> = spans
        .map(|(o, s)| {
            let st = u64::from(o).min(exec_text_len);
            (st, st.saturating_add(u64::from(s)).min(exec_text_len))
        })
        .collect();
    ranges.sort_unstable();
    let (mut cov, mut reach) = (0u64, 0u64);
    for (s, e) in ranges {
        let lo = s.max(reach);
        if e > lo {
            cov += e - lo;
        }
        reach = reach.max(e);
    }
    exec_text_len.saturating_sub(cov)
}
pub(crate) fn verify_v3_pinned_spec_policy(
    pinned: &PinnedSpecPolicy,
    s: &NpkgV3StructuralView<'_>,
    syms: &[VerifiedNpkgSymbol],
    sym_specs: &BTreeMap<String, [u8; 32]>,
) -> WRes<Option<BTreeMap<String, String>>> {
    verify_pinned_artifacts(syms, pinned)?;
    if s.witness_slice().is_empty()
        && pinned
            .check_policy(s.abi_id(), s.contract_id(), false)
            .is_ok()
    {
        return Ok(None);
    }
    pinned.check_policy(s.abi_id(), s.contract_id(), true)?;
    pinned.check_bundle(&encode_hex(s.proof_table_blake3()))?;
    let exp = syms
        .iter()
        .map(|sym| {
            Ok((
                sym.name().into(),
                (
                    dec32!(sym.slice_blake3(), "slice_blake3"),
                    sym.size() as usize,
                    sym.vaddr(),
                ),
            ))
        })
        .collect::<WRes<BTreeMap<_, _>>>()?;
    Ok(Some(verify_pinned_spec_coverage(&exp, sym_specs, pinned)?))
}
fn build_witness(
    npkg_bytes: &[u8],
    hdrs: [&[u8; 32]; 7],
    exec: (u64, u64),
    status: &'static str,
    depth: Option<&'static str>,
    code_bound: Option<bool>,
    auth_mode: &'static str,
    flags: (bool, bool, bool),
    unv: (u64, u64),
    counts: (usize, usize),
    symbols: Vec<VerifiedNpkgSymbol>,
    bm: Option<(String, String, String, CertifiedExecutionBound)>,
    pinned_spec_ids: Option<BTreeMap<String, String>>,
    target_isa: Option<String>,
) -> VerifiedNpkgWitness {
    let (n, (em, ef, pf, cb)) = (
        symbols.len(),
        bm.map_or((None, None, None, None), |(a, b, c, d)| {
            (Some(a), Some(b), Some(c), Some(d))
        }),
    );
    let [hb, sp, ct, ab, ar, so, ex] = hdrs.map(|h| encode_hex(h));
    VerifiedNpkgWitness {
        schema: NPKG_WITNESS_SCHEMA,
        status,
        verification_depth: depth,
        code_bound,
        auth_mode,
        authenticated: true,
        admitted: flags.0,
        verified: flags.0,
        live_replayed: flags.1,
        independent_kernel_verified: flags.2,
        unverified_text_bytes: unv.0,
        uncovered_text_bytes: unv.1,
        wx_clean: true,
        npkg_blake3: b3_hex(npkg_bytes),
        header_blake3: hb,
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        artifact_blake3: ar,
        so_blake3: so,
        exec_text_blake3: ex,
        exec_text_off: exec.0,
        exec_text_len: exec.1,
        exported_symbol_count: n,
        authenticated_symbol_count: n,
        replayed_symbol_count: counts.0,
        verified_symbol_count: counts.1,
        symbols,
        execution_model: em,
        exec_fn: ef,
        peak_stack_fn: pf,
        proven_execution_bound: cb,
        pinned_spec_ids,
        target_isa,
    }
}
fn uncovered_flat(len: u64, syms: &[NpkgFlatSymbolEntry]) -> u64 {
    uncovered_span_bytes(len, syms.iter().map(|s| (s.exec_offset(), s.size_bytes())))
}
pub(crate) fn mint_v3_replayed_witness(
    npkg_bytes: &[u8],
    s: &NpkgV3StructuralView<'_>,
    view: &NpkgV3SpecVerifiedView<'_>,
    auth_mode: &'static str,
    ind_ok: bool,
    symbols: Vec<VerifiedNpkgSymbol>,
    pinned: Option<BTreeMap<String, String>>,
    isa: Option<String>,
    bm: Option<(String, String, String, CertifiedExecutionBound)>,
) -> VerifiedNpkgWitness {
    let (n, sv, sb, cb) = (
        symbols.len(),
        view.statement_bound() && view.code_bound(),
        view.statement_bound(),
        view.code_bound(),
    );
    let out = uncovered_span_bytes(
        s.exec_text_len(),
        symbols.iter().map(|sym| (sym.offset, sym.size)),
    );
    let uncov = uncovered_flat(s.exec_text_len(), s.symbols());
    build_witness(
        npkg_bytes,
        [
            s.header_blake3(),
            s.spec_id(),
            s.contract_id(),
            s.abi_id(),
            s.artifact_blake3(),
            s.artifact_blake3(),
            s.exec_text_blake3(),
        ],
        (s.exec_text_off(), s.exec_text_len()),
        crate::npkg_v3::v3_status(sv, sb, "verified_live_replayed"),
        sv.then_some(crate::npkg_v3::NPKG_SPEC_VERIFIED_STATUS),
        Some(cb),
        auth_mode,
        (sv, true, ind_ok),
        (if sv { out } else { s.exec_text_len() }, uncov),
        (n, if sv { n } else { 0 }),
        symbols,
        bm.filter(|_| sv),
        pinned,
        isa,
    )
}
fn map_core_npkg_err(
    NpkgCoreError {
        kind,
        code: _,
        message,
    }: NpkgCoreError,
) -> WitnessCheckError {
    use NpkgCoreErrorKind as K;
    werr(
        match kind {
            K::TooShort => "E_NPKG_TOO_SHORT",
            K::TooLarge => "E_NPKG_TOO_LARGE",
            K::BadMagic => "E_NPKG_BAD_MAGIC",
            K::BadVersion => "E_NPKG_BAD_VERSION",
            K::UnknownFlags => "E_NPKG_UNKNOWN_FLAGS",
            K::NonZeroReserved => "E_NPKG_NONZERO_RESERVED",
            K::FlagMismatch => "E_NPKG_FLAG_MISMATCH",
            K::LengthMismatch => "E_NPKG_LENGTH_MISMATCH",
            K::HeaderHashMismatch => "E_NPKG_HEADER_HASH_MISMATCH",
            K::BadSymtab => "E_NPKG_BAD_SYMTAB_ENTRY_SIZE",
            K::SectionOob => "E_NPKG_SECTION_OOB",
            K::Unaligned => "E_NPKG_UNALIGNED_SECTION",
            K::Overlap => "E_NPKG_OVERLAP",
            K::PaddingTamper => "E_NPKG_NONZERO_PADDING",
            K::SectionHashMismatch => "E_NPKG_SECTION_HASH_MISMATCH",
            K::ArtifactHashMismatch => "E_NPKG_ARTIFACT_HASH_MISMATCH",
            K::BadSymbol | K::SymbolForged => "E_NPKG_BAD_SYMBOL",
            K::DuplicateSymbol => "E_NPKG_DUPLICATE_SYMBOL",
            K::UnknownIsa => "E_NPKG_UNKNOWN_ISA",
            K::InvalidFat => "E_NPKG_INVALID_FAT",
            K::DuplicateIsaProfile => "E_NPKG_DUPLICATE_ISA",
            K::SliceHashMismatch => "E_NPKG_SLICE_HASH_MISMATCH",
            K::SpecIdMismatch => "E_NPKG_IDENTITY_MISMATCH",
            K::ExecTextHashMismatch => E_EXEC_MM,
            K::LmsSignatureInvalid => "E_NPKG_APPROVAL_INVALID",
        },
        message,
    )
}
fn resolve_embedded_or_override_json<'a>(
    emb: &'a [u8],
    ov: Option<&'a str>,
    lbl: &'static str,
    mm: &'static str,
    inv: &'static str,
) -> WRes<Option<&'a str>> {
    let e = (!emb.is_empty())
        .then(|| -> WRes<_> {
            let s = std::str::from_utf8(emb)
                .map_err(|e| werr(inv, format!("embedded {lbl} UTF-8: {e}")))?;
            Ok((s, parse_json(s, inv, lbl)?))
        })
        .transpose()?;
    let o = ov.map(|s| Ok((s, parse_json(s, inv, lbl)?))).transpose()?;
    match (e, o) {
        (Some((_, ev)), Some((os, ov))) => {
            req_wc!(ev == ov, mm, format!("override {lbl} mismatch"));
            Ok(Some(os))
        }
        (Some((s, _)), None) | (None, Some((s, _))) => Ok(Some(s)),
        (None, None) => Ok(None),
    }
}
pub fn parse_lms_pubkey_json(raw_json: &str) -> Result<LmsPublicKey, WitnessCheckError> {
    let (pe, mut found) = ("E_WITNESS_INVALID_PUBKEY_JSON", None::<&str>);
    let val = parse_json(raw_json, pe, "pubkey")?;
    let obj = val
        .as_object()
        .ok_or_else(|| werr(pe, "pubkey JSON must be object"))?;
    for k in ["lms_pubkey_hex", "pubkey_hex", "public_key_hex"] {
        if let Some(fv) = obj.get(k) {
            let t = fv
                .as_str()
                .ok_or_else(|| werr(pe, format!("`{k}` not string")))?
                .trim();
            req_wc!(found.is_none_or(|p| p == t), pe, "pubkey aliases disagree");
            found = Some(t);
        }
    }
    parse_lms_pubkey_hex(found.ok_or_else(|| werr(pe, "missing lms_pubkey_hex"))?)
}
fn verify_keyless_witness_bundle(
    raw_json: &str,
    cv: &noble_verify_core::npkg_core::NpkgStructuralView<'_>,
    actual_so: [u8; 32],
    exported: &BTreeMap<String, ([u8; 32], usize, u64)>,
    pinned: &PinnedSpecPolicy,
    req_rep: bool,
) -> WRes<BTreeMap<String, String>> {
    let (sr_miss, sr_sig, sr_parse) = (
        "E_WITNESS_SYMBOL_RECEIPT_MISSING",
        "E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED",
        "E_WITNESS_SYMBOL_RECEIPT_PARSE",
    );
    let UntrustedWitnessBundle {
        schema,
        spec_id,
        contract_id,
        abi_id,
        so_blake3,
        bundle_blake3,
        signature_kind,
        lms_signature_hex,
        symbols,
    } = from_json(
        parse_json(raw_json, "E_NPKG_WITNESS_INVALID", "witness")?,
        sr_parse,
        "witness",
    )?;
    let (policy, mut sym_specs) = (ReleasePolicy::pinned_435(), BTreeMap::new());
    dec32!(check bundle_blake3);
    req_all(&[
        (
            schema == SYMBOL_RECEIPT_BUNDLE_SCHEMA,
            "E_WITNESS_SYMBOL_RECEIPT_SCHEMA",
            "schema",
        ),
        (!symbols.is_empty(), sr_miss, "0 entries"),
        (
            signature_kind == "none" && lms_signature_hex.is_empty(),
            sr_sig,
            "keyless LMS",
        ),
        (
            dec32!(spec_id) == *cv.spec_id()
                && dec32!(contract_id) == *cv.contract_id()
                && dec32!(abi_id) == *cv.abi_id()
                && dec32!(so_blake3) == actual_so
                && (cv.is_fat_multi_isa() || *cv.artifact_blake3() == actual_so),
            "E_NPKG_IDENTITY_MISMATCH",
            "identity",
        ),
    ])?;
    let inputs: Vec<_> = symbols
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
    let recomputed = compute_symbol_receipt_bundle_blake3(
        &schema,
        &spec_id,
        &contract_id,
        &abi_id,
        &so_blake3,
        &inputs,
    );
    req_wc!(
        recomputed == bundle_blake3,
        "E_WITNESS_SYMBOL_RECEIPT_TAMPERED",
        "bundle_blake3 mismatch"
    );
    pinned.check_bundle(&recomputed)?;
    for e in &symbols {
        req_wc!(
            sym_specs.len() < NPKG_MAX_SYMBOLS as usize,
            "E_NPKG_TOO_MANY_SYMBOLS",
            "cap"
        );
        req_wc!(
            sym_specs
                .insert(e.symbol_name.clone(), dec32!(&e.spec_id, "spec_id"))
                .is_none(),
            "E_WITNESS_SYMBOL_RECEIPT_DUPLICATE",
            "dup"
        );
    }
    let vmap = verify_pinned_spec_coverage(exported, &sym_specs, pinned)?;
    req_wc!(
        !req_rep
            || symbols
                .iter()
                .all(|s| pinned.stmt_pin(&s.symbol_name).is_some()),
        "E_NPKG_PINNED_STMT_MISSING",
        "missing stmt_blake3 pin"
    );
    for UntrustedWitnessSymbolEntry {
        symbol_name,
        spec_id: _,
        abi_id: sabi,
        artifact_blake3,
        stmt_blake3,
        claim_id,
        independent_kernel_verified,
        release_receipt_blake3,
        release_receipt,
        lms_receipt_signature_hex,
        option_b_export_path,
        option_b_export,
    } in symbols
    {
        let _ = (option_b_export_path, option_b_export);
        req_wc!(!symbol_name.trim().is_empty(), sr_parse, "empty symbol");
        dec32!(check release_receipt_blake3);
        let (&(slice_b3, _, _), stmt_b3, cl) = (
            exported
                .get(&symbol_name)
                .ok_or_else(|| werr("E_WITNESS_SYMBOL_RECEIPT_EXTRA", "unexported"))?,
            dec32!(stmt_blake3),
            dec32!(claim_id),
        );
        req_all(&[
            (
                independent_kernel_verified,
                "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED",
                "unverified",
            ),
            (
                !lms_receipt_signature_hex
                    .as_deref()
                    .is_some_and(|s| !s.is_empty()),
                sr_sig,
                "per-symbol LMS",
            ),
            (
                pinned.stmt_pin(&symbol_name).is_none_or(|p| p == stmt_b3),
                "E_NPKG_PINNED_STMT_MISMATCH",
                "stmt_blake3",
            ),
            (
                axioms_permitted(&release_receipt.axioms),
                "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                "axiom",
            ),
            (
                dec32!(&sabi, "abi_id") == *cv.abi_id()
                    && dec32!(artifact_blake3) == slice_b3
                    && release_receipt
                        .revalidate_against(&policy, slice_b3, cl)?
                        .receipt_blake3()
                        == release_receipt_blake3,
                "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
                "receipt mismatch",
            ),
        ])?;
    }
    req_all(&[
        (
            sym_specs.len() == exported.len(),
            sr_miss,
            "missing exported symbol",
        ),
        (
            !req_rep,
            E_LIVE_REQ,
            "legacy .npkg v1/v2 live replay retired; use .npkg v3",
        ),
    ])?;
    Ok(vmap)
}
fn build_symbols_for_slice(
    flat: &[NpkgFlatSymbolEntry],
    exec_text: &[u8],
    filter_isa: Option<&str>,
    elf_exp: Option<(&BTreeMap<String, ([u8; 32], usize, u64)>, Option<u64>)>,
    raw_payload: Option<&[u8]>,
) -> WRes<(
    Vec<VerifiedNpkgSymbol>,
    BTreeMap<String, ([u8; 32], usize, u64)>,
)> {
    let (mut syms, mut exported, mut seen, mut spans) =
        (Vec::new(), BTreeMap::new(), BTreeSet::new(), Vec::new());
    for sym in flat
        .iter()
        .filter(|s| filter_isa.is_none_or(|r| s.isa() == r))
    {
        req_wc!(
            syms.len() < NPKG_MAX_SYMBOLS as usize,
            "E_NPKG_TOO_MANY_SYMBOLS",
            "cap"
        );
        req_wc!(seen.insert(sym.name()), "E_NPKG_DUPLICATE_SYMBOL", "dup");
        let (s, sz) = (sym.exec_offset() as usize, sym.size_bytes() as usize);
        let e = s
            .checked_add(sz)
            .filter(|&end| end <= exec_text.len())
            .ok_or_else(|| {
                werr(
                    if filter_isa.is_some() {
                        "E_NPKG_BAD_SYMBOL"
                    } else {
                        E_SYMTAB
                    },
                    "slice OOB",
                )
            })?;
        let sb3 = b3_bytes(&exec_text[s..e]);
        let vaddr = if let Some((em, text_va)) = elf_exp {
            let &(eb3, esz, ev) = em
                .get(sym.name())
                .ok_or_else(|| werr(E_SYMTAB, "missing .dynsym"))?;
            req_wc!(
                text_va.is_none_or(|tv| Some(u64::from(sym.exec_offset())) == ev.checked_sub(tv))
                    && sz == esz,
                E_SYMTAB,
                "offset/size"
            );
            req_wc!(sb3 == eb3, E_EXEC_MM, "exec_text != PF_X");
            ev
        } else {
            spans.push((s, e));
            u64::from(sym.exec_offset())
        };
        exported.insert(sym.name().into(), (sb3, sz, vaddr));
        syms.push(VerifiedNpkgSymbol::from_flat(sym, vaddr, &sb3));
    }
    req_wc!(
        !syms.is_empty(),
        if filter_isa.is_some() {
            E_ISA_MISS
        } else {
            E_SYMTAB
        },
        "0 symbols"
    );
    if let Some((em, _)) = elf_exp {
        req_wc!(seen.len() == em.len(), E_SYMTAB, ".dynsym count");
    } else if let Some(pay) = raw_payload {
        spans.sort_unstable();
        let (base, max_e) = (spans[0].0, spans.iter().map(|&(_, e)| e).max().unwrap_or(0));
        req_wc!(&exec_text[base..max_e] == pay, E_EXEC_MM, "fat raw != NFAT");
        let mut cur = base;
        for (s, e) in spans {
            req_wc!(s <= cur, "E_WITNESS_UNVERIFIED_EXEC_BYTES", "fat raw gap");
            cur = cur.max(e);
        }
        req_wc!(
            cur == max_e,
            "E_WITNESS_UNVERIFIED_EXEC_BYTES",
            "fat raw tail"
        );
    }
    syms.sort_by_key(|s| s.offset);
    Ok((syms, exported))
}
pub fn verify_npkg_bytes(
    req: &NpkgVerifyRequest<'_>,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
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
    target_isa: Option<&str>,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let (im, mm) = ("E_NPKG_INVALID_METADATA", "E_NPKG_METADATA_ID_MISMATCH");
    let NpkgVerifyPolicyRequest {
        npkg_bytes,
        ref auth,
        manifest_override_json,
        symbol_receipts_override_json,
        ref replay_policy,
    } = *req;
    let cv = verify_npkg_structural_bytes(npkg_bytes).map_err(map_core_npkg_err)?;
    req_wc!(
        (cv.symtab_count() == 0 || cv.symtab_off() == NPKG_HEADER_SIZE as u64)
            && cv.metadata_off().is_multiple_of(NPKG_SECTION_ALIGN)
            && (cv.witness_len() == 0 || cv.witness_off().is_multiple_of(NPKG_SECTION_ALIGN))
            && (cv.approval_len() == 0 || cv.approval_off().is_multiple_of(NPKG_SECTION_ALIGN)),
        "E_NPKG_UNALIGNED_SECTION",
        "section alignment"
    );
    let mv = parse_json(
        std::str::from_utf8(cv.metadata_slice()).map_err(|e| werr(im, format!("UTF-8: {e}")))?,
        im,
        "metadata",
    )?;
    for (f, exp) in [
        ("spec_id", cv.spec_id()),
        ("contract_id", cv.contract_id()),
        ("abi_id", cv.abi_id()),
    ] {
        let s = mv[f]
            .as_str()
            .ok_or_else(|| werr(im, format!("missing `{f}`")))?;
        req_wc!(s == encode_hex(exp), mm, format!("metadata `{f}` mismatch"));
    }
    let (text_vaddr, witness_json) = (
        match mv.get("text_vaddr") {
            None | Some(serde_json::Value::Null) => None,
            Some(v) => Some(v.as_u64().ok_or_else(|| werr(im, "text_vaddr not u64"))?),
        },
        resolve_embedded_or_override_json(
            cv.witness_slice(),
            symbol_receipts_override_json,
            "witness",
            "E_NPKG_WITNESS_MISMATCH",
            "E_NPKG_WITNESS_INVALID",
        )?,
    );
    let ex = cv.exec_text_slice();
    let (slice_payload, actual_so, syms, exported, out_isa) = if cv.is_fat_multi_isa() {
        let req_isa = target_isa.ok_or_else(|| {
            werr(
                "E_NPKG_TARGET_ISA_REQUIRED",
                "fat .npkg requires target_isa",
            )
        })?;
        let prof = NpkgCoreIsaProfile::parse_strict(req_isa)
            .ok_or_else(|| werr(E_ISA_MISS, "bad target_isa"))?;
        let sl = cv
            .fat_slices()
            .iter()
            .find(|s| s.isa_profile() == prof)
            .ok_or_else(|| werr(E_ISA_MISS, "missing NFAT slice"))?;
        let sp = sl.payload_slice();
        let elf_m = (!matches!(*auth, NpkgAuthPolicy::PinnedSpecZeroKey(_))
            || sp.starts_with(b"\x7fELF"))
        .then(|| audit_so_exported_symbols(sp))
        .transpose()?;
        let (s, e) = build_symbols_for_slice(
            cv.symbols(),
            ex,
            Some(req_isa),
            elf_m.as_ref().map(|m| (m, None)),
            Some(sp),
        )?;
        (sp, *sl.artifact_blake3(), s, e, Some(req_isa.to_string()))
    } else {
        let pay = cv.payload_slice();
        req_all(&[
            (
                target_isa.is_none_or(|r| {
                    !cv.symbols().is_empty() && cv.symbols().iter().all(|s| s.isa() == r)
                }),
                E_ISA_MISS,
                "single-ISA",
            ),
            (
                (cv.flags() & FLAG_ELF_DYN) != 0,
                "E_NPKG_UNSUPPORTED_ELF_KIND",
                "FLAG_ELF_DYN",
            ),
            (
                (cv.flags() & FLAG_HAS_EXEC_TEXT) != 0 && !ex.is_empty(),
                E_EXEC_MM,
                "empty exec_text",
            ),
        ])?;
        noble_pcc_elf_core::elf64_loader::parse_elf64_header(pay)
            .map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64: {e:?}")))?;
        let (_, _, seg, pf_x) = extract_single_wx_clean_pf_x(pay, E_EXEC_MM)?;
        req_all(&[
            (ex == pf_x, E_EXEC_MM, "exec_text != PF_X"),
            (
                text_vaddr.is_none_or(|tv| tv == seg.p_vaddr),
                mm,
                "text_vaddr != PF_X",
            ),
        ])?;
        let exp = audit_so_exported_symbols(pay)?;
        let (syms, _) = build_symbols_for_slice(
            cv.symbols(),
            ex,
            None,
            Some((&exp, Some(seg.p_vaddr))),
            None,
        )?;
        (
            pay,
            b3_bytes(pay),
            syms,
            exp,
            target_isa.map(ToOwned::to_owned),
        )
    };
    let (req_rep, (pk_opt, pin_opt)) = (
        matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)),
        auth.split(),
    );
    let resolve_approval = || {
        resolve_embedded_or_override_json(
            cv.approval_slice(),
            manifest_override_json,
            "approval",
            "E_NPKG_APPROVAL_MISMATCH",
            "E_NPKG_APPROVAL_INVALID",
        )
    };
    let check_pin = |p: &PinnedSpecPolicy| -> WRes {
        verify_pinned_artifacts(&syms, p)?;
        p.check_policy(cv.abi_id(), cv.contract_id(), witness_json.is_some())
    };
    let (auth_mode, pinned_spec_ids) = if let Some(pk) = pk_opt {
        req_wc!(
            !req_rep,
            E_LIVE_REQ,
            "legacy .npkg v1/v2 live replay retired"
        );
        let mjson = resolve_approval()?
            .ok_or_else(|| werr("E_NPKG_MISSING_APPROVAL", "missing approval"))?;
        let (_, inputs, _, _, _) = verify_package_so_base(slice_payload, mjson, pk, None)?;
        req_all(&[
            (
                *cv.spec_id() == inputs.spec_id
                    && *cv.contract_id() == inputs.contract_id
                    && *cv.abi_id() == inputs.abi_id,
                "E_NPKG_IDENTITY_MISMATCH",
                "header != LMS approval",
            ),
            (
                actual_so == inputs.so_blake3
                    && (cv.is_fat_multi_isa() || *cv.artifact_blake3() == inputs.so_blake3),
                "E_NPKG_ARTIFACT_HASH_MISMATCH",
                "artifact != LMS approval",
            ),
        ])?;
        if let Some(p) = pin_opt {
            check_pin(p)?;
        }
        (
            if pin_opt.is_some() {
                NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC
            } else {
                NPKG_AUTH_MODE_LMS_PUBKEY
            },
            None,
        )
    } else {
        let p = pin_opt.ok_or_else(|| werr("E_NPKG_AUTH_REQUIRED", "missing auth"))?;
        if manifest_override_json.is_some() {
            let _ = resolve_approval()?;
        }
        check_pin(p)?;
        (
            NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
            match witness_json {
                Some(raw) => Some(verify_keyless_witness_bundle(
                    raw, &cv, actual_so, &exported, p, req_rep,
                )?),
                None => {
                    req_wc!(
                        !req_rep,
                        E_LIVE_REQ,
                        "live replay requires witness or .npkg v3"
                    );
                    None
                }
            },
        )
    };
    Ok(build_witness(
        npkg_bytes,
        [
            cv.header_blake3(),
            cv.spec_id(),
            cv.contract_id(),
            cv.abi_id(),
            cv.artifact_blake3(),
            &actual_so,
            cv.exec_text_blake3(),
        ],
        (cv.exec_text_off(), cv.exec_text_len()),
        NPKG_STATIC_UNREPLAYED_STATUS,
        None,
        None,
        auth_mode,
        (false, false, false),
        (
            cv.exec_text_len(),
            uncovered_flat(cv.exec_text_len(), cv.symbols()),
        ),
        (0, 0),
        syms,
        None,
        pinned_spec_ids,
        out_isa,
    ))
}
