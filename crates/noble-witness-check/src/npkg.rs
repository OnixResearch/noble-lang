#![forbid(unsafe_code)]
//! Trusted `.npkg` container integrity, ELF64 `PF_X`/`.dynsym` equivalence, SP 800-208 LMS approval & keyless pins.
use std::collections::{BTreeMap, BTreeSet};
use noble_pcc::{pqc_lms::{encode_hex, LmsPublicKey}, release::{ReleasePolicy, UntrustedReceipt, RELEASE_PERMITTED_AXIOMS}};
use noble_pcc_elf_core::elf64_loader::parse_elf64_header;
use noble_verify_core::npkg_core::{verify_npkg_structural_bytes, NpkgCoreError, NpkgCoreErrorKind, NpkgCoreIsaProfile, NpkgFatSliceRecord, NPKG_FLAG_FAT_MULTI_ISA, NPKG_KNOWN_FLAGS_MASK, NPKG_MAGIC_V2, NPKG_VERSION_V2};
use serde::{Deserialize, Serialize};
use crate::{bound::CertifiedExecutionBound, decode_strict_hex_32, parse_lms_pubkey_hex, parse_strict_json, req_wc, wc_getters, werr, WitnessCheckError, package_so::{audit_so_exported_symbols, extract_single_wx_clean_pf_x, hash_len_prefixed_strs, verify_package_so_base, AUTHENTICATED_UNREPLAYED_STATUS}};

mod cli; pub use cli::{run_verify_npkg_cli, run_verify_npkg_cli_with_env};
mod pinned; use pinned::{verify_pinned_artifacts, verify_pinned_spec_coverage}; pub use pinned::{parse_pinned_spec_manifest_json, PinnedSpecPolicy, NPKG_PINNED_SPEC_MANIFEST_SCHEMA, NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1};
mod v3_helpers; pub(crate) use v3_helpers::{mint_v3_replayed_witness, mint_v3_symbol_entry, verify_v3_pinned_spec_policy, V3ReplayedWitnessArgs};

pub const NPKG_MAGIC: [u8; 8] = *b"NPKG\x01\x00\x00\x00"; pub const NPKG_MAGIC_FAT_V2: [u8; 8] = NPKG_MAGIC_V2; pub const NPKG_VERSION: u32 = 1; pub const NPKG_VERSION_FAT_V2: u32 = NPKG_VERSION_V2;
pub const NPKG_HEADER_SIZE: usize = 512; pub const NPKG_HEADER_HASH_COVERED: usize = 480; pub const NPKG_PAGE_SIZE: u64 = 4096; pub const NPKG_SECTION_ALIGN: u64 = 8; pub const NPKG_SYMTAB_ENTRY_SIZE: usize = 128; pub const NPKG_SYM_NAME_MAX: usize = 64;
pub const NPKG_MAX_SYMBOLS: u32 = 4096; pub const NPKG_MAX_METADATA_BYTES: u64 = 16 << 20; pub const NPKG_MAX_FILE_BYTES: u64 = 256 << 20;
pub const FLAG_HAS_EXEC_TEXT: u32 = 1 << 0; pub const FLAG_HAS_WITNESS: u32 = 1 << 1; pub const FLAG_HAS_APPROVAL: u32 = 1 << 2; pub const FLAG_ELF_EXEC: u32 = 1 << 3; pub const FLAG_ELF_DYN: u32 = 1 << 4; pub const FLAG_FAT_MULTI_ISA: u32 = NPKG_FLAG_FAT_MULTI_ISA; pub const KNOWN_FLAGS_MASK: u32 = NPKG_KNOWN_FLAGS_MASK;
pub const NPKG_WITNESS_SCHEMA: &str = "noble-witness-check-npkg/v1"; pub const NPKG_STATIC_UNREPLAYED_STATUS: &str = AUTHENTICATED_UNREPLAYED_STATUS;
pub const NPKG_AUTH_MODE_LMS_PUBKEY: &str = "lms_pubkey"; pub const NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY: &str = "pinned_spec_id_zero_key"; pub const NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC: &str = "lms_pubkey+pinned_spec_id";
pub const SYMBOL_RECEIPT_BUNDLE_SCHEMA: &str = "noble-symbol-receipt-bundle/v1"; pub const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN: &str = "noble-symbol-receipt-bundle-digest/v1";
const MAX_PUBKEY_JSON_BYTES: u64 = 64 << 10; const MAX_PINNED_SPEC_MANIFEST_BYTES: u64 = 1 << 20;

#[derive(Clone, Debug, PartialEq, Eq)] pub struct PackageSoLiveReplayConfig { pub symbol_exports_dir: Option<std::path::PathBuf>, pub lean_bin: std::path::PathBuf, pub nanoda_bin: Option<std::path::PathBuf>, pub con_ron_bin: Option<std::path::PathBuf>, pub leanchecker_paranoid_bin: Option<std::path::PathBuf>, pub timeout_ms: u64 }
#[derive(Clone, Debug, PartialEq, Eq)] pub enum NpkgReplayPolicy<'a> { StaticUnreplayed, RequireLiveReplay(&'a PackageSoLiveReplayConfig) }
#[derive(Clone, Debug)] pub enum NpkgAuthPolicy<'a> { LmsPubkey(&'a LmsPublicKey), PinnedSpecZeroKey(&'a PinnedSpecPolicy), LmsPubkeyAndPinnedSpec { pubkey: &'a LmsPublicKey, pinned_specs: &'a PinnedSpecPolicy } }
#[derive(Clone, Debug)] pub struct NpkgVerifyRequest<'a> { pub npkg_bytes: &'a [u8], pub pubkey: &'a LmsPublicKey, pub manifest_override_json: Option<&'a str>, pub symbol_receipts_override_json: Option<&'a str>, pub replay_policy: NpkgReplayPolicy<'a> }
#[derive(Clone, Debug)] pub struct NpkgVerifyPolicyRequest<'a> { pub npkg_bytes: &'a [u8], pub auth: NpkgAuthPolicy<'a>, pub manifest_override_json: Option<&'a str>, pub symbol_receipts_override_json: Option<&'a str>, pub replay_policy: NpkgReplayPolicy<'a> }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct SymbolReceiptDigestInput<'a> { pub symbol_name: &'a str, pub spec_id: &'a str, pub abi_id: &'a str, pub artifact_blake3: &'a str, pub stmt_blake3: &'a str, pub claim_id: &'a str, pub independent_kernel_verified: bool, pub release_receipt_blake3: &'a str, pub lms_receipt_signature_hex: Option<&'a str> }

pub fn compute_symbol_receipt_bundle_blake3(schema: &str, spec_id: &str, contract_id: &str, abi_id: &str, so_blake3: &str, entries: &[SymbolReceiptDigestInput<'_>]) -> String {
    let mut sorted = entries.to_vec(); sorted.sort_by(|a, b| a.symbol_name.cmp(b.symbol_name));
    let mut h = blake3::Hasher::new(); h.update(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes()); h.update(&[0u8]);
    hash_len_prefixed_strs(&mut h, &[schema, spec_id, contract_id, abi_id, so_blake3]); h.update(&(sorted.len() as u64).to_le_bytes());
    for SymbolReceiptDigestInput { symbol_name, spec_id: es, abi_id: ea, artifact_blake3, stmt_blake3, claim_id, independent_kernel_verified, release_receipt_blake3, lms_receipt_signature_hex } in sorted {
        hash_len_prefixed_strs(&mut h, &[symbol_name, es, ea, artifact_blake3, stmt_blake3, claim_id, release_receipt_blake3, lms_receipt_signature_hex.unwrap_or("")]); h.update(&[u8::from(independent_kernel_verified)]);
    }
    h.finalize().to_hex().to_string()
}

#[derive(Clone, Debug, Deserialize)] #[serde(deny_unknown_fields)] struct UntrustedWitnessSymbolEntry { symbol_name: String, spec_id: String, abi_id: String, artifact_blake3: String, stmt_blake3: String, claim_id: String, independent_kernel_verified: bool, release_receipt_blake3: String, release_receipt: UntrustedReceipt, lms_receipt_signature_hex: Option<String>, option_b_export_path: Option<String>, option_b_export: Option<serde_json::Value> }
#[derive(Clone, Debug, Deserialize)] #[serde(deny_unknown_fields)] struct UntrustedWitnessBundle { schema: String, spec_id: String, contract_id: String, abi_id: String, so_blake3: String, bundle_blake3: String, signature_kind: String, lms_signature_hex: String, symbols: Vec<UntrustedWitnessSymbolEntry> }
#[derive(Clone, Debug, PartialEq, Eq, Serialize)] pub struct VerifiedNpkgSymbol { name: String, offset: u32, size: u32, stack_bound: u32, isa: String, vaddr: u64, slice_blake3: String }
impl VerifiedNpkgSymbol { wc_getters!(str name: &str; copy offset: u32; copy size: u32; copy stack_bound: u32; str isa: &str; copy vaddr: u64; str slice_blake3: &str;); }
#[derive(Clone, Debug, PartialEq, Eq, Serialize)] pub struct VerifiedNpkgWitness { schema: &'static str, status: &'static str, #[serde(skip_serializing_if = "Option::is_none")] verification_depth: Option<&'static str>, #[serde(skip_serializing_if = "Option::is_none")] code_bound: Option<bool>, auth_mode: &'static str, authenticated: bool, admitted: bool, verified: bool, live_replayed: bool, independent_kernel_verified: bool, unverified_text_bytes: u64, uncovered_text_bytes: u64, wx_clean: bool, npkg_blake3: String, header_blake3: String, spec_id: String, contract_id: String, abi_id: String, artifact_blake3: String, so_blake3: String, exec_text_blake3: String, exec_text_off: u64, exec_text_len: u64, exported_symbol_count: usize, authenticated_symbol_count: usize, replayed_symbol_count: usize, verified_symbol_count: usize, symbols: Vec<VerifiedNpkgSymbol>, execution_model: Option<String>, exec_fn: Option<String>, peak_stack_fn: Option<String>, proven_execution_bound: Option<CertifiedExecutionBound>, pinned_spec_ids: Option<BTreeMap<String, String>>, #[serde(skip_serializing_if = "Option::is_none")] target_isa: Option<String> }
impl VerifiedNpkgWitness {
    wc_getters!(copy schema: &'static str; copy status: &'static str; copy verification_depth: Option<&'static str>; copy code_bound: Option<bool>; copy auth_mode: &'static str; copy authenticated: bool; copy admitted: bool; copy verified: bool; copy live_replayed: bool; copy independent_kernel_verified: bool; copy unverified_text_bytes: u64; copy uncovered_text_bytes: u64; copy wx_clean: bool; str npkg_blake3: &str; str header_blake3: &str; str spec_id: &str; str contract_id: &str; str abi_id: &str; str artifact_blake3: &str; str so_blake3: &str; str exec_text_blake3: &str; copy exec_text_off: u64; copy exec_text_len: u64; copy exported_symbol_count: usize; copy authenticated_symbol_count: usize; copy replayed_symbol_count: usize; copy verified_symbol_count: usize; slice symbols: VerifiedNpkgSymbol; opt_str execution_model: &str; opt_str exec_fn: &str; opt_str peak_stack_fn: &str; opt_ref proven_execution_bound: CertifiedExecutionBound; opt_ref pinned_spec_ids: BTreeMap<String, String>; opt_str target_isa: &str;);
    pub const fn unverified_symbol_bytes(&self) -> u64 { self.unverified_text_bytes.saturating_sub(self.uncovered_text_bytes) }
}

struct ParsedFlatSymbol { name: String, offset: u32, size: u32, stack_bound: u32, isa: String }
struct VerifiedNpkgContainer<'a> { is_fat_multi_isa: bool, flags: u32, spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], artifact_blake3: [u8; 32], exec_text_off: u64, exec_text_len: u64, exec_text_blake3: [u8; 32], header_blake3: [u8; 32], metadata_text_vaddr: Option<u64>, symbols: Vec<ParsedFlatSymbol>, fat_slices: Vec<NpkgFatSliceRecord<'a>>, exec_text: &'a [u8], payload: &'a [u8], witness: &'a [u8], approval: &'a [u8] }

pub(crate) fn uncovered_span_bytes(exec_text_len: u64, spans: impl Iterator<Item = (u32, u32)>) -> u64 {
    let mut ranges: Vec<_> = spans.map(|(o, s)| { let st = u64::from(o).min(exec_text_len); (st, st.saturating_add(u64::from(s)).min(exec_text_len)) }).collect(); ranges.sort_unstable();
    let (mut cov, mut reach) = (0u64, 0u64);
    for (s, e) in ranges { let lo = s.max(reach); if e > lo { cov = cov.saturating_add(e - lo); } reach = reach.max(e); }
    exec_text_len.saturating_sub(cov)
}
fn map_core_npkg_err(NpkgCoreError { kind, code: _, message }: NpkgCoreError) -> WitnessCheckError {
    use NpkgCoreErrorKind as K;
    werr(match kind {
        K::TooShort => "E_NPKG_TOO_SHORT", K::TooLarge => "E_NPKG_TOO_LARGE", K::BadMagic => "E_NPKG_BAD_MAGIC", K::BadVersion => "E_NPKG_BAD_VERSION", K::UnknownFlags => "E_NPKG_UNKNOWN_FLAGS", K::NonZeroReserved => "E_NPKG_NONZERO_RESERVED", K::FlagMismatch => "E_NPKG_FLAG_MISMATCH", K::LengthMismatch => "E_NPKG_LENGTH_MISMATCH", K::HeaderHashMismatch => "E_NPKG_HEADER_HASH_MISMATCH",
        K::BadSymtab => "E_NPKG_BAD_SYMTAB_ENTRY_SIZE", K::SectionOob => "E_NPKG_SECTION_OOB", K::Unaligned => "E_NPKG_UNALIGNED_SECTION", K::Overlap => "E_NPKG_OVERLAP", K::PaddingTamper => "E_NPKG_NONZERO_PADDING", K::SectionHashMismatch => "E_NPKG_SECTION_HASH_MISMATCH", K::ArtifactHashMismatch => "E_NPKG_ARTIFACT_HASH_MISMATCH", K::BadSymbol | K::SymbolForged => "E_NPKG_BAD_SYMBOL",
        K::DuplicateSymbol => "E_NPKG_DUPLICATE_SYMBOL", K::UnknownIsa => "E_NPKG_UNKNOWN_ISA", K::InvalidFat => "E_NPKG_INVALID_FAT", K::DuplicateIsaProfile => "E_NPKG_DUPLICATE_ISA", K::SliceHashMismatch => "E_NPKG_SLICE_HASH_MISMATCH", K::SpecIdMismatch => "E_NPKG_IDENTITY_MISMATCH", K::ExecTextHashMismatch => "E_NPKG_EXEC_TEXT_MISMATCH", K::LmsSignatureInvalid => "E_NPKG_APPROVAL_INVALID",
    }, message)
}

fn verify_npkg_container(bytes: &[u8]) -> Result<VerifiedNpkgContainer<'_>, WitnessCheckError> {
    let cv = verify_npkg_structural_bytes(bytes).map_err(map_core_npkg_err)?;
    req_wc!(cv.symtab_count() == 0 || cv.symtab_off() == u64::try_from(NPKG_HEADER_SIZE).map_err(|_| werr("E_NPKG_SECTION_OOB", "header size"))?, "E_NPKG_UNALIGNED_SECTION", "symtab offset != header size");
    req_wc!(cv.metadata_off().is_multiple_of(NPKG_SECTION_ALIGN) && (cv.witness_len() == 0 || cv.witness_off().is_multiple_of(NPKG_SECTION_ALIGN)) && (cv.approval_len() == 0 || cv.approval_off().is_multiple_of(NPKG_SECTION_ALIGN)), "E_NPKG_UNALIGNED_SECTION", "section not 8-byte aligned");
    let (spec_id, contract_id, abi_id) = (*cv.spec_id(), *cv.contract_id(), *cv.abi_id());
    let mv = parse_strict_json(std::str::from_utf8(cv.metadata_slice()).map_err(|e| werr("E_NPKG_INVALID_METADATA", format!("metadata UTF-8: {e}")))?, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_INVALID_METADATA", "npkg metadata")?;
    for (f, exp) in [("spec_id", &spec_id), ("contract_id", &contract_id), ("abi_id", &abi_id)] {
        let hex = mv.get(f).and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_NPKG_INVALID_METADATA", format!("metadata missing `{f}`")))?;
        req_wc!(decode_strict_hex_32(hex, f).map_err(|e| werr("E_NPKG_METADATA_ID_MISMATCH", e.message))? == *exp, "E_NPKG_METADATA_ID_MISMATCH", format!("metadata `{f}` mismatch"));
    }
    let metadata_text_vaddr = match mv.get("text_vaddr") { None | Some(serde_json::Value::Null) => None, Some(v) => Some(v.as_u64().ok_or_else(|| werr("E_NPKG_INVALID_METADATA", "text_vaddr must be u64"))?) };
    let symbols = cv.symbols().iter().map(|s| ParsedFlatSymbol { name: s.name().into(), offset: s.exec_offset(), size: s.size_bytes(), stack_bound: s.stack_bound_bytes(), isa: s.isa().into() }).collect();
    Ok(VerifiedNpkgContainer { is_fat_multi_isa: cv.is_fat_multi_isa(), flags: cv.flags(), spec_id, contract_id, abi_id, artifact_blake3: *cv.artifact_blake3(), exec_text_off: cv.exec_text_off(), exec_text_len: cv.exec_text_len(), exec_text_blake3: *cv.exec_text_blake3(), header_blake3: *cv.header_blake3(), metadata_text_vaddr, symbols, fat_slices: cv.fat_slices().to_vec(), exec_text: cv.exec_text_slice(), payload: cv.payload_slice(), witness: cv.witness_slice(), approval: cv.approval_slice() })
}

fn verify_symtab_matches_dynsym(flat: &[ParsedFlatSymbol], exec_text: &[u8], text_vaddr: u64, exported: &BTreeMap<String, ([u8; 32], usize, u64)>) -> Result<Vec<VerifiedNpkgSymbol>, WitnessCheckError> {
    req_wc!(!flat.is_empty() && flat.len() == exported.len(), "E_NPKG_SYMTAB_MISMATCH", "symtab count != .dynsym");
    let (mut out, mut seen) = (Vec::with_capacity(flat.len()), BTreeSet::new());
    for sym in flat {
        let &(elf_b3, elf_sz, elf_va) = exported.get(&sym.name).ok_or_else(|| werr("E_NPKG_SYMTAB_MISMATCH", format!("`{}` not in .dynsym", sym.name)))?;
        let (s, sz) = (usize::try_from(sym.offset).map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", "off"))?, usize::try_from(sym.size).map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", "sz"))?);
        req_wc!(Some(u64::from(sym.offset)) == elf_va.checked_sub(text_vaddr) && sz == elf_sz, "E_NPKG_SYMTAB_MISMATCH", "symtab offset/size mismatch");
        let e = s.checked_add(sz).filter(|&end| end <= exec_text.len()).ok_or_else(|| werr("E_NPKG_SYMTAB_MISMATCH", "slice OOB"))?;
        let sb3 = *blake3::hash(&exec_text[s..e]).as_bytes();
        req_wc!(sb3 == elf_b3, "E_NPKG_EXEC_TEXT_MISMATCH", "exec_text slice != ELF64 PF_X");
        seen.insert(sym.name.as_str()); out.push(VerifiedNpkgSymbol { name: sym.name.clone(), offset: sym.offset, size: sym.size, stack_bound: sym.stack_bound, isa: sym.isa.clone(), vaddr: elf_va, slice_blake3: encode_hex(&sb3) });
    }
    req_wc!(seen.len() == exported.len(), "E_NPKG_SYMTAB_MISMATCH", ".dynsym symbol missing from symtab");
    out.sort_by_key(|s| s.offset); Ok(out)
}
fn resolve_embedded_or_override_json<'a>(emb: &'a [u8], ov: Option<&'a str>, lbl: &'static str, mm: &'static str, inv: &'static str) -> Result<Option<&'a str>, WitnessCheckError> {
    let e = (!emb.is_empty()).then(|| -> Result<_, WitnessCheckError> { let s = std::str::from_utf8(emb).map_err(|e| werr(inv, format!("embedded {lbl} UTF-8: {e}")))?; Ok((s, parse_strict_json(s, "E_WITNESS_DUPLICATE_JSON_KEY", inv, lbl)?)) }).transpose()?;
    match (e, ov) {
        (Some((_, ev)), Some(o)) => { req_wc!(ev == parse_strict_json(o, "E_WITNESS_DUPLICATE_JSON_KEY", inv, lbl)?, mm, format!("CLI override {lbl} mismatch")); Ok(Some(o)) }
        (Some((es, _)), None) => Ok(Some(es)), (None, Some(o)) => { let _ = parse_strict_json(o, "E_WITNESS_DUPLICATE_JSON_KEY", inv, lbl)?; Ok(Some(o)) } (None, None) => Ok(None),
    }
}
pub fn parse_lms_pubkey_json(raw_json: &str) -> Result<LmsPublicKey, WitnessCheckError> {
    let val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_WITNESS_INVALID_PUBKEY_JSON", "pubkey")?;
    let obj = val.as_object().ok_or_else(|| werr("E_WITNESS_INVALID_PUBKEY_JSON", "pubkey JSON root must be object"))?;
    let mut found: Option<&str> = None;
    for key in ["lms_pubkey_hex", "pubkey_hex", "public_key_hex"] {
        if let Some(fv) = obj.get(key) {
            let t = fv.as_str().ok_or_else(|| werr("E_WITNESS_INVALID_PUBKEY_JSON", format!("`{key}` must be string")))?.trim();
            req_wc!(found.is_none_or(|p| p == t), "E_WITNESS_INVALID_PUBKEY_JSON", "pubkey JSON aliases disagree"); found = Some(t);
        }
    }
    parse_lms_pubkey_hex(found.ok_or_else(|| werr("E_WITNESS_INVALID_PUBKEY_JSON", "missing lms_pubkey_hex"))?)
}

fn verify_keyless_witness_bundle(raw_json: &str, c: &VerifiedNpkgContainer<'_>, actual_so: [u8; 32], exported: &BTreeMap<String, ([u8; 32], usize, u64)>, pinned: &PinnedSpecPolicy, replay: &NpkgReplayPolicy<'_>) -> Result<BTreeMap<String, String>, WitnessCheckError> {
    let val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_WITNESS_INVALID", "witness symbol receipts")?;
    let UntrustedWitnessBundle { schema, spec_id, contract_id, abi_id, so_blake3, bundle_blake3, signature_kind, lms_signature_hex, symbols } = serde_json::from_value(val).map_err(|e| werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", format!("witness bundle decode: {e}")))?;
    req_wc!(schema == SYMBOL_RECEIPT_BUNDLE_SCHEMA, "E_WITNESS_SYMBOL_RECEIPT_SCHEMA", "unexpected bundle schema");
    req_wc!(!symbols.is_empty(), "E_WITNESS_SYMBOL_RECEIPT_MISSING", "witness bundle has 0 entries");
    req_wc!(signature_kind == "none" && lms_signature_hex.is_empty(), "E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED", "keyless bundle forbids LMS signature");
    let d = decode_strict_hex_32;
    let (bs, bc, ba, bso, _) = (d(&spec_id, "spec_id")?, d(&contract_id, "contract_id")?, d(&abi_id, "abi_id")?, d(&so_blake3, "so_blake3")?, d(&bundle_blake3, "bundle_blake3")?);
    req_wc!(bs == c.spec_id && bc == c.contract_id && ba == c.abi_id && bso == actual_so && (c.is_fat_multi_isa || c.artifact_blake3 == actual_so), "E_NPKG_IDENTITY_MISMATCH", "witness bundle identity mismatch");
    let inputs: Vec<_> = symbols.iter().map(|s| { let UntrustedWitnessSymbolEntry { ref symbol_name, ref spec_id, ref abi_id, ref artifact_blake3, ref stmt_blake3, ref claim_id, independent_kernel_verified, ref release_receipt_blake3, release_receipt: _, ref lms_receipt_signature_hex, ref option_b_export_path, ref option_b_export } = *s; let _ = (option_b_export_path.as_deref(), option_b_export.as_ref()); SymbolReceiptDigestInput { symbol_name, spec_id, abi_id, artifact_blake3, stmt_blake3, claim_id, independent_kernel_verified, release_receipt_blake3, lms_receipt_signature_hex: lms_receipt_signature_hex.as_deref() } }).collect();
    let recomputed = compute_symbol_receipt_bundle_blake3(&schema, &spec_id, &contract_id, &abi_id, &so_blake3, &inputs);
    req_wc!(recomputed == bundle_blake3, "E_WITNESS_SYMBOL_RECEIPT_TAMPERED", "bundle_blake3 mismatch"); pinned.check_bundle(&recomputed)?;
    let (policy, mut sym_specs, mut seen) = (ReleasePolicy::pinned_435(), BTreeMap::new(), BTreeSet::new());
    for e in &symbols { req_wc!(sym_specs.len() < NPKG_MAX_SYMBOLS as usize, "E_NPKG_TOO_MANY_SYMBOLS", "symbol cap exceeded"); req_wc!(sym_specs.insert(e.symbol_name.clone(), d(&e.spec_id, "symbol.spec_id")?).is_none(), "E_WITNESS_SYMBOL_RECEIPT_DUPLICATE", "duplicate symbol"); }
    let (vmap, req_rep) = (verify_pinned_spec_coverage(exported, &sym_specs, pinned)?, matches!(replay, NpkgReplayPolicy::RequireLiveReplay(_)));
    req_wc!(!req_rep || symbols.iter().all(|s| pinned.stmt_pin(&s.symbol_name).is_some()), "E_NPKG_PINNED_STMT_MISSING", "pinned-spec manifest missing stmt_blake3");
    for UntrustedWitnessSymbolEntry { symbol_name, spec_id: _, abi_id: sabi, artifact_blake3, stmt_blake3, claim_id, independent_kernel_verified, release_receipt_blake3, release_receipt, lms_receipt_signature_hex, option_b_export_path, option_b_export } in symbols {
        let _ = (&option_b_export_path, &option_b_export);
        req_wc!(!symbol_name.trim().is_empty() && seen.insert(symbol_name.clone()), "E_WITNESS_SYMBOL_RECEIPT_PARSE", "invalid or duplicate symbol");
        let &(slice_b3, _, _) = exported.get(&symbol_name).ok_or_else(|| werr("E_WITNESS_SYMBOL_RECEIPT_EXTRA", "symbol not exported"))?;
        req_wc!(independent_kernel_verified, "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED", "symbol unverified");
        req_wc!(d(&sabi, "symbol.abi_id")? == c.abi_id, "E_WITNESS_SYMBOL_RECEIPT_MISMATCH", "symbol abi_id mismatch");
        let sstmt = d(&stmt_blake3, "symbol.stmt_blake3")?;
        req_wc!(!lms_receipt_signature_hex.as_deref().is_some_and(|s| !s.is_empty()), "E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED", "per-symbol LMS signature unsupported");
        req_wc!(pinned.stmt_pin(&symbol_name).is_none_or(|p| p == sstmt), "E_NPKG_PINNED_STMT_MISMATCH", "stmt_blake3 differs from pin");
        req_wc!(d(&artifact_blake3, "symbol.artifact_blake3")? == slice_b3, "E_WITNESS_SYMBOL_RECEIPT_MISMATCH", "PF_X slice BLAKE3 mismatch");
        let (cl, _) = (d(&claim_id, "symbol.claim_id")?, d(&release_receipt_blake3, "symbol.release_receipt_blake3")?);
        req_wc!(release_receipt.axioms.iter().all(|a| a != "sorryAx" && RELEASE_PERMITTED_AXIOMS.contains(&a.as_str())), "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", "forbidden axiom");
        req_wc!(release_receipt.revalidate_against(&policy, slice_b3, cl).map_err(WitnessCheckError::from_denial)?.receipt_blake3() == release_receipt_blake3, "E_WITNESS_SYMBOL_RECEIPT_MISMATCH", "receipt_blake3 mismatch");
    }
    req_wc!(seen.len() == exported.len(), "E_WITNESS_SYMBOL_RECEIPT_MISSING", "exported symbol missing from witness bundle");
    req_wc!(!req_rep, "E_WITNESS_LIVE_REPLAY_REQUIRED", "legacy .npkg v1/v2 live replay is retired; repackage as .npkg v3");
    Ok(vmap)
}

fn build_fat_slice_symbols(flat: &[ParsedFlatSymbol], exec_text: &[u8], target_isa: &str, slice_payload: &[u8], require_elf: bool) -> Result<(Vec<VerifiedNpkgSymbol>, BTreeMap<String, ([u8; 32], usize, u64)>), WitnessCheckError> {
    let elf_exp = (require_elf || slice_payload.starts_with(b"\x7fELF")).then(|| audit_so_exported_symbols(slice_payload)).transpose()?;
    let (mut syms, mut exported, mut seen, mut spans) = (Vec::new(), BTreeMap::new(), BTreeSet::new(), Vec::new());
    for sym in flat.iter().filter(|s| s.isa == target_isa) {
        req_wc!(syms.len() < NPKG_MAX_SYMBOLS as usize, "E_NPKG_TOO_MANY_SYMBOLS", "fat slice symbol cap"); req_wc!(seen.insert(sym.name.as_str()), "E_NPKG_DUPLICATE_SYMBOL", "duplicate symbol");
        let (s, sz) = (usize::try_from(sym.offset).map_err(|_| werr("E_NPKG_BAD_SYMBOL", "off"))?, usize::try_from(sym.size).map_err(|_| werr("E_NPKG_BAD_SYMBOL", "sz"))?);
        let e = s.checked_add(sz).filter(|&end| end <= exec_text.len()).ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", "slice OOB"))?;
        let sb3 = *blake3::hash(&exec_text[s..e]).as_bytes();
        let vaddr = if let Some(ref em) = elf_exp { let &(eb3, esz, ev) = em.get(&sym.name).ok_or_else(|| werr("E_NPKG_SYMTAB_MISMATCH", "fat symtab missing from ELF"))?; req_wc!(sz == esz && sb3 == eb3, "E_NPKG_EXEC_TEXT_MISMATCH", "fat exec_text != slice ELF"); ev } else { spans.push((s, e)); u64::from(sym.offset) };
        exported.insert(sym.name.clone(), (sb3, sz, vaddr)); syms.push(VerifiedNpkgSymbol { name: sym.name.clone(), offset: sym.offset, size: sym.size, stack_bound: sym.stack_bound, isa: sym.isa.clone(), vaddr, slice_blake3: encode_hex(&sb3) });
    }
    req_wc!(!syms.is_empty(), "E_NPKG_ISA_SLICE_NOT_FOUND", "0 symbols for target_isa");
    if let Some(ref em) = elf_exp { req_wc!(seen.len() == em.len(), "E_NPKG_SYMTAB_MISMATCH", "fat ELF .dynsym count mismatch"); }
    else {
        spans.sort_unstable(); let (base, max_e) = (spans[0].0, spans.iter().map(|&(_, e)| e).max().unwrap_or(0));
        req_wc!(&exec_text[base..max_e] == slice_payload, "E_NPKG_EXEC_TEXT_MISMATCH", "fat raw exec_text != NFAT slice");
        let mut cur = base; for (s, e) in spans { req_wc!(s <= cur, "E_WITNESS_UNVERIFIED_EXEC_BYTES", "uncovered gap in fat raw slice"); cur = cur.max(e); }
        req_wc!(cur == max_e, "E_WITNESS_UNVERIFIED_EXEC_BYTES", "uncovered tail in fat raw slice");
    }
    syms.sort_by_key(|s| s.offset); Ok((syms, exported))
}

pub fn verify_npkg_bytes(req: &NpkgVerifyRequest<'_>) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let NpkgVerifyRequest { npkg_bytes, pubkey, manifest_override_json, symbol_receipts_override_json, ref replay_policy } = *req;
    verify_npkg_bytes_with_policy_for_isa(&NpkgVerifyPolicyRequest { npkg_bytes, auth: NpkgAuthPolicy::LmsPubkey(pubkey), manifest_override_json, symbol_receipts_override_json, replay_policy: replay_policy.clone() }, None)
}
pub fn verify_npkg_bytes_with_policy(req: &NpkgVerifyPolicyRequest<'_>) -> Result<VerifiedNpkgWitness, WitnessCheckError> { verify_npkg_bytes_with_policy_for_isa(req, None) }

pub fn verify_npkg_bytes_with_policy_for_isa(req: &NpkgVerifyPolicyRequest<'_>, target_isa: Option<&str>) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let NpkgVerifyPolicyRequest { npkg_bytes, ref auth, manifest_override_json, symbol_receipts_override_json, ref replay_policy } = *req;
    let (c, npkg_blake3) = (verify_npkg_container(npkg_bytes)?, encode_hex(blake3::hash(npkg_bytes).as_bytes()));
    let witness_json = resolve_embedded_or_override_json(c.witness, symbol_receipts_override_json, "witness symbol receipts", "E_NPKG_WITNESS_MISMATCH", "E_NPKG_WITNESS_INVALID")?;
    let (slice_payload, actual_so, syms, exported, out_isa) = if c.is_fat_multi_isa {
        let req_isa = target_isa.ok_or_else(|| werr("E_NPKG_TARGET_ISA_REQUIRED", "fat multi-ISA .npkg requires target_isa"))?;
        let prof = NpkgCoreIsaProfile::parse_strict(req_isa).ok_or_else(|| werr("E_NPKG_ISA_SLICE_NOT_FOUND", "unsupported target_isa"))?;
        let slice = c.fat_slices.iter().find(|s| s.isa_profile() == prof).ok_or_else(|| werr("E_NPKG_ISA_SLICE_NOT_FOUND", "missing NFAT slice"))?;
        let (s, e) = build_fat_slice_symbols(&c.symbols, c.exec_text, req_isa, slice.payload_slice(), !matches!(*auth, NpkgAuthPolicy::PinnedSpecZeroKey(_)))?;
        (slice.payload_slice(), *slice.artifact_blake3(), s, e, Some(req_isa.to_string()))
    } else {
        req_wc!(target_isa.is_none_or(|r| !c.symbols.is_empty() && c.symbols.iter().all(|s| s.isa == r)), "E_NPKG_ISA_SLICE_NOT_FOUND", "single-ISA .npkg mismatch");
        req_wc!((c.flags & FLAG_ELF_DYN) != 0, "E_NPKG_UNSUPPORTED_ELF_KIND", "verify-npkg requires FLAG_ELF_DYN");
        req_wc!((c.flags & FLAG_HAS_EXEC_TEXT) != 0 && !c.exec_text.is_empty(), "E_NPKG_EXEC_TEXT_MISMATCH", "requires non-empty exec_text");
        let _ = parse_elf64_header(c.payload).map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64 header invalid: {e:?}")))?;
        let (_, _, seg, pf_x) = extract_single_wx_clean_pf_x(c.payload, "E_NPKG_EXEC_TEXT_MISMATCH")?;
        req_wc!(c.exec_text == pf_x, "E_NPKG_EXEC_TEXT_MISMATCH", "exec_text != ELF64 PF_X");
        req_wc!(c.metadata_text_vaddr.is_none_or(|tv| tv == seg.p_vaddr), "E_NPKG_METADATA_ID_MISMATCH", "metadata text_vaddr != PF_X p_vaddr");
        let exp = audit_so_exported_symbols(c.payload)?;
        let syms = verify_symtab_matches_dynsym(&c.symbols, c.exec_text, seg.p_vaddr, &exp)?;
        (c.payload, *blake3::hash(c.payload).as_bytes(), syms, exp, target_isa.map(ToOwned::to_owned))
    };
    let req_rep = matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_));
    let (auth_mode, pinned_spec_ids) = match *auth {
        NpkgAuthPolicy::PinnedSpecZeroKey(pinned) => {
            if manifest_override_json.is_some() { let _ = resolve_embedded_or_override_json(c.approval, manifest_override_json, "approval manifest", "E_NPKG_APPROVAL_MISMATCH", "E_NPKG_APPROVAL_INVALID")?; }
            verify_pinned_artifacts(&syms, pinned)?; pinned.check_policy(&c.abi_id, &c.contract_id, witness_json.is_some())?;
            let pm = match witness_json { Some(raw) => Some(verify_keyless_witness_bundle(raw, &c, actual_so, &exported, pinned, replay_policy)?), None => { req_wc!(!req_rep, "E_WITNESS_LIVE_REPLAY_REQUIRED", "live replay requires witness or .npkg v3"); None } };
            (NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY, pm)
        }
        NpkgAuthPolicy::LmsPubkey(pk) | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: pk, pinned_specs: _ } => {
            req_wc!(!req_rep, "E_WITNESS_LIVE_REPLAY_REQUIRED", "legacy .npkg v1/v2 live replay is retired");
            let opt_p = match *auth { NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: _, pinned_specs } => Some(pinned_specs), NpkgAuthPolicy::LmsPubkey(_) | NpkgAuthPolicy::PinnedSpecZeroKey(_) => None };
            let mjson = resolve_embedded_or_override_json(c.approval, manifest_override_json, "approval manifest", "E_NPKG_APPROVAL_MISMATCH", "E_NPKG_APPROVAL_INVALID")?.ok_or_else(|| werr("E_NPKG_MISSING_APPROVAL", "missing approval manifest"))?;
            let (_, inputs, _, _, _) = verify_package_so_base(slice_payload, mjson, pk, None)?;
            req_wc!(c.spec_id == inputs.spec_id && c.contract_id == inputs.contract_id && c.abi_id == inputs.abi_id, "E_NPKG_IDENTITY_MISMATCH", "header identity != LMS approval");
            req_wc!(actual_so == inputs.so_blake3 && (c.is_fat_multi_isa || c.artifact_blake3 == inputs.so_blake3), "E_NPKG_ARTIFACT_HASH_MISMATCH", "artifact_blake3 != LMS approval");
            if let Some(p) = opt_p { verify_pinned_artifacts(&syms, p)?; p.check_policy(&c.abi_id, &c.contract_id, witness_json.is_some())?; }
            (if opt_p.is_some() { NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC } else { NPKG_AUTH_MODE_LMS_PUBKEY }, None)
        }
    };
    let n = syms.len();
    Ok(VerifiedNpkgWitness { schema: NPKG_WITNESS_SCHEMA, status: NPKG_STATIC_UNREPLAYED_STATUS, verification_depth: None, code_bound: None, auth_mode, authenticated: true, admitted: false, verified: false, live_replayed: false, independent_kernel_verified: false, unverified_text_bytes: c.exec_text_len, uncovered_text_bytes: uncovered_span_bytes(c.exec_text_len, c.symbols.iter().map(|s| (s.offset, s.size))), wx_clean: true, npkg_blake3, header_blake3: encode_hex(&c.header_blake3), spec_id: encode_hex(&c.spec_id), contract_id: encode_hex(&c.contract_id), abi_id: encode_hex(&c.abi_id), artifact_blake3: encode_hex(&c.artifact_blake3), so_blake3: encode_hex(&actual_so), exec_text_blake3: encode_hex(&c.exec_text_blake3), exec_text_off: c.exec_text_off, exec_text_len: c.exec_text_len, exported_symbol_count: n, authenticated_symbol_count: n, replayed_symbol_count: 0, verified_symbol_count: 0, symbols: syms, execution_model: None, exec_fn: None, peak_stack_fn: None, proven_execution_bound: None, pinned_spec_ids, target_isa: out_isa })
}
