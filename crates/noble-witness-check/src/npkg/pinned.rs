#![forbid(unsafe_code)]
//! Consumer-pinned keyless `.npkg` admission policy (`noble-pinned-spec-manifest/v2`).
use std::collections::BTreeMap;
use noble_pcc::pqc_lms::encode_hex;
use serde::Deserialize;
use super::{VerifiedNpkgSymbol, NPKG_MAX_SYMBOLS, NPKG_SYM_NAME_MAX};
use crate::{decode_strict_hex_32, parse_strict_json, req_wc, werr, WitnessCheckError};

pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: &str = "noble-pinned-spec-manifest/v2"; pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1: &str = "noble-pinned-spec-manifest/v1";
#[derive(Clone, Debug, PartialEq, Eq)] struct PinnedSymbol { spec_id: Option<[u8; 32]>, stmt_blake3: Option<[u8; 32]>, artifact_blake3: [u8; 32], exec_offset: u32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] enum WitnessPin { BytesOnly, Receipts(Option<[u8; 32]>) }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct PinnedSpecPolicy { witness: WitnessPin, expected_abi_id: Option<[u8; 32]>, expected_contract_id: Option<[u8; 32]>, symbols: BTreeMap<String, PinnedSymbol> }
impl PinnedSpecPolicy {
    pub(super) fn stmt_pin(&self, sym: &str) -> Option<[u8; 32]> { self.symbols.get(sym).and_then(|s| s.stmt_blake3) }
    pub(super) fn check_policy(&self, abi: &[u8; 32], contract: &[u8; 32], has_witness: bool) -> Result<(), WitnessCheckError> {
        req_wc!(!self.expected_abi_id.is_some_and(|v| &v != abi) && !self.expected_contract_id.is_some_and(|v| &v != contract), "E_NPKG_PINNED_SPEC_MISMATCH", "ABI/contract mismatch");
        match (self.witness, has_witness) { (WitnessPin::Receipts(_), true) | (WitnessPin::BytesOnly, false) => Ok(()), (WitnessPin::Receipts(_), false) => Err(werr("E_NPKG_PINNED_SPEC_MISSING", "witness missing")), (WitnessPin::BytesOnly, true) => Err(werr("E_NPKG_UNEXPECTED_WITNESS", "unexpected witness")) }
    }
    pub(super) fn check_bundle(&self, digest: &str) -> Result<(), WitnessCheckError> { if let WitnessPin::Receipts(Some(exp)) = self.witness { req_wc!(digest == encode_hex(&exp), "E_NPKG_PINNED_SPEC_MISMATCH", "receipt bundle mismatch"); } Ok(()) }
}
#[derive(Clone, Debug, Deserialize)] #[serde(deny_unknown_fields)] struct UntrustedPinnedSpecManifest { schema: String, witness: Option<String>, symbol_receipts_blake3: Option<String>, abi_id: Option<String>, contract_id: Option<String>, symbols: BTreeMap<String, UntrustedPinnedSymbol> }
#[derive(Clone, Debug, Deserialize)] #[serde(deny_unknown_fields)] struct UntrustedPinnedSymbol { spec_id: Option<String>, stmt_blake3: Option<String>, artifact_blake3: String, exec_offset: u32 }

pub fn parse_pinned_spec_manifest_json(raw_json: &str) -> Result<PinnedSpecPolicy, WitnessCheckError> {
    let val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_PINNED_SPEC_INVALID", "pinned spec manifest")?;
    req_wc!(val["schema"].as_str() != Some(NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1), "E_NPKG_PINNED_SPEC_V1_REJECTED", format!("`{NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1}` retired"));
    let UntrustedPinnedSpecManifest { schema, witness, symbol_receipts_blake3, abi_id, contract_id, symbols } = serde_json::from_value(val).map_err(|e| werr("E_NPKG_PINNED_SPEC_INVALID", format!("manifest: {e}")))?;
    req_wc!(!symbols.is_empty(), "E_NPKG_PINNED_SPEC_MISSING", "symbols empty");
    req_wc!(schema == NPKG_PINNED_SPEC_MANIFEST_SCHEMA && symbols.len() <= NPKG_MAX_SYMBOLS as usize, "E_NPKG_PINNED_SPEC_INVALID", format!("bad schema `{schema}` or symbol cap"));
    let dec_opt = |v: Option<String>, f: &str| v.map(|s| decode_strict_hex_32(&s, f)).transpose();
    let witness = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) { (None, None) => WitnessPin::Receipts(None), (Some("none"), None) => WitnessPin::BytesOnly, (Some("symbol_receipts"), Some(h)) => WitnessPin::Receipts(Some(decode_strict_hex_32(h, "symbol_receipts_blake3")?)), _ => return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "invalid witness policy")) };
    let pinned = symbols.into_iter().map(|(sym, UntrustedPinnedSymbol { spec_id, stmt_blake3, artifact_blake3, exec_offset })| {
        let stmt_blake3 = dec_opt(stmt_blake3, "stmt_blake3")?;
        req_wc!(!sym.trim().is_empty() && sym == sym.trim() && sym.len() <= NPKG_SYM_NAME_MAX && spec_id.is_some() == matches!(witness, WitnessPin::Receipts(_)) && (stmt_blake3.is_none() || spec_id.is_some()), "E_NPKG_PINNED_SPEC_INVALID", format!("bad symbol `{sym}`"));
        Ok((sym, PinnedSymbol { spec_id: dec_opt(spec_id, "spec_id")?, stmt_blake3, artifact_blake3: decode_strict_hex_32(&artifact_blake3, "artifact_blake3")?, exec_offset }))
    }).collect::<Result<BTreeMap<_, _>, WitnessCheckError>>()?;
    Ok(PinnedSpecPolicy { witness, expected_abi_id: dec_opt(abi_id, "abi_id")?, expected_contract_id: dec_opt(contract_id, "contract_id")?, symbols: pinned })
}
pub(super) fn verify_pinned_artifacts(verified_symbols: &[VerifiedNpkgSymbol], pinned: &PinnedSpecPolicy) -> Result<(), WitnessCheckError> {
    req_wc!(verified_symbols.len() == pinned.symbols.len(), "E_NPKG_PINNED_SPEC_MISSING", "symbol count mismatch");
    for sym in verified_symbols {
        let p = pinned.symbols.get(sym.name()).ok_or_else(|| werr("E_NPKG_PINNED_SPEC_MISSING", format!("`{}` missing from pin", sym.name())))?;
        req_wc!(sym.slice_blake3() == encode_hex(&p.artifact_blake3) && sym.offset() == p.exec_offset, "E_NPKG_PINNED_ARTIFACT_MISMATCH", format!("`{}` disagrees with pin", sym.name()));
    }
    Ok(())
}
pub(super) fn verify_pinned_spec_coverage(exported: &BTreeMap<String, ([u8; 32], usize, u64)>, sym_specs: &BTreeMap<String, [u8; 32]>, pinned: &PinnedSpecPolicy) -> Result<BTreeMap<String, String>, WitnessCheckError> {
    req_wc!(exported.len() <= NPKG_MAX_SYMBOLS as usize && pinned.symbols.keys().all(|ps| exported.contains_key(ps)), if exported.len() > NPKG_MAX_SYMBOLS as usize { "E_NPKG_TOO_MANY_SYMBOLS" } else { "E_NPKG_PINNED_SPEC_MISSING" }, "pin coverage failed");
    exported.keys().map(|sym| {
        let (pin, actual) = (pinned.symbols.get(sym).ok_or_else(|| werr("E_NPKG_PINNED_SPEC_MISSING", format!("`{sym}` unpinned")))?, sym_specs.get(sym).ok_or_else(|| werr("E_NPKG_PINNED_SPEC_MISSING", format!("`{sym}` missing spec_id")))?);
        req_wc!(Some(*actual) == pin.spec_id, "E_NPKG_PINNED_SPEC_MISMATCH", format!("`{sym}` spec_id mismatch"));
        Ok((sym.clone(), encode_hex(actual)))
    }).collect()
}
