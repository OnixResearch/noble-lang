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
        req_wc!(!self.expected_abi_id.is_some_and(|v| &v != abi) && !self.expected_contract_id.is_some_and(|v| &v != contract), "E_NPKG_PINNED_SPEC_MISMATCH", "ABI or contract differs from pins");
        match (self.witness, has_witness) { (WitnessPin::Receipts(_), true) | (WitnessPin::BytesOnly, false) => Ok(()), (WitnessPin::Receipts(_), false) => Err(werr("E_NPKG_PINNED_SPEC_MISSING", "witness missing for consumer policy")), (WitnessPin::BytesOnly, true) => Err(werr("E_NPKG_UNEXPECTED_WITNESS", "non-empty witness when policy is witness=none")) }
    }
    pub(super) fn check_bundle(&self, digest: &str) -> Result<(), WitnessCheckError> { if let WitnessPin::Receipts(Some(exp)) = self.witness { req_wc!(digest == encode_hex(&exp), "E_NPKG_PINNED_SPEC_MISMATCH", "receipt bundle differs from consumer pin"); } Ok(()) }
}

#[derive(Clone, Debug, Deserialize)] #[serde(deny_unknown_fields)] struct UntrustedPinnedSpecManifest { schema: String, witness: Option<String>, symbol_receipts_blake3: Option<String>, abi_id: Option<String>, contract_id: Option<String>, symbols: BTreeMap<String, UntrustedPinnedSymbol> }
#[derive(Clone, Debug, Deserialize)] #[serde(deny_unknown_fields)] struct UntrustedPinnedSymbol { spec_id: Option<String>, stmt_blake3: Option<String>, artifact_blake3: String, exec_offset: u32 }

pub fn parse_pinned_spec_manifest_json(raw_json: &str) -> Result<PinnedSpecPolicy, WitnessCheckError> {
    let val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_PINNED_SPEC_INVALID", "pinned spec manifest")?;
    req_wc!(val.get("schema").and_then(serde_json::Value::as_str) != Some(NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1), "E_NPKG_PINNED_SPEC_V1_REJECTED", format!("`{NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1}` retired; regenerate as `{NPKG_PINNED_SPEC_MANIFEST_SCHEMA}`"));
    let UntrustedPinnedSpecManifest { schema, witness, symbol_receipts_blake3, abi_id, contract_id, symbols } = serde_json::from_value(val).map_err(|e| werr("E_NPKG_PINNED_SPEC_INVALID", format!("pinned spec manifest decode: {e}")))?;
    req_wc!(schema == NPKG_PINNED_SPEC_MANIFEST_SCHEMA, "E_NPKG_PINNED_SPEC_INVALID", format!("unexpected schema `{schema}`"));
    req_wc!(!symbols.is_empty(), "E_NPKG_PINNED_SPEC_MISSING", "pinned spec manifest `symbols` empty");
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS).map_err(|_| werr("E_NPKG_PINNED_SPEC_INVALID", "symbol cap overflow"))?;
    req_wc!(symbols.len() <= max_syms, "E_NPKG_PINNED_SPEC_INVALID", format!("symbols exceeds {NPKG_MAX_SYMBOLS}"));
    let (expected_abi_id, expected_contract_id) = (abi_id.map(|v| decode_strict_hex_32(&v, "abi_id")).transpose()?, contract_id.map(|v| decode_strict_hex_32(&v, "contract_id")).transpose()?);
    let witness = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) {
        (None, None) => WitnessPin::Receipts(None), (Some("none"), None) => WitnessPin::BytesOnly,
        (Some("symbol_receipts"), Some(hex)) => WitnessPin::Receipts(Some(decode_strict_hex_32(hex, "symbol_receipts_blake3")?)),
        _ => return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "invalid witness policy or missing receipt pin")),
    };
    let mut pinned = BTreeMap::new();
    for (sym, UntrustedPinnedSymbol { spec_id, stmt_blake3, artifact_blake3, exec_offset }) in symbols {
        req_wc!(pinned.len() < max_syms, "E_NPKG_PINNED_SPEC_INVALID", "exceeds NPKG_MAX_SYMBOLS");
        req_wc!(!sym.trim().is_empty() && sym == sym.trim() && sym.len() <= NPKG_SYM_NAME_MAX, "E_NPKG_PINNED_SPEC_INVALID", format!("invalid symbol `{sym}`"));
        req_wc!(spec_id.is_some() == matches!(witness, WitnessPin::Receipts(_)), "E_NPKG_PINNED_SPEC_INVALID", "spec_id presence disagrees with witness policy");
        let stmt_blake3 = stmt_blake3.map(|s| decode_strict_hex_32(&s, "stmt_blake3")).transpose()?;
        req_wc!(stmt_blake3.is_none() || spec_id.is_some(), "E_NPKG_PINNED_SPEC_INVALID", "stmt_blake3 pin requires spec_id");
        pinned.insert(sym, PinnedSymbol { spec_id: spec_id.map(|s| decode_strict_hex_32(&s, "spec_id")).transpose()?, stmt_blake3, artifact_blake3: decode_strict_hex_32(&artifact_blake3, "artifact_blake3")?, exec_offset });
    }
    Ok(PinnedSpecPolicy { witness, expected_abi_id, expected_contract_id, symbols: pinned })
}
pub(super) fn verify_pinned_artifacts(verified_symbols: &[VerifiedNpkgSymbol], pinned: &PinnedSpecPolicy) -> Result<(), WitnessCheckError> {
    let PinnedSpecPolicy { witness: _, expected_abi_id: _, expected_contract_id: _, ref symbols } = *pinned;
    req_wc!(verified_symbols.len() == symbols.len(), "E_NPKG_PINNED_SPEC_MISSING", format!(".npkg exports {} symbols, consumer pinned {}", verified_symbols.len(), symbols.len()));
    for sym in verified_symbols {
        let Some(PinnedSymbol { spec_id: _, stmt_blake3: _, ref artifact_blake3, exec_offset }) = symbols.get(sym.name()) else { return Err(werr("E_NPKG_PINNED_SPEC_MISSING", format!("symbol `{}` missing from pin", sym.name()))); };
        req_wc!(sym.slice_blake3() == encode_hex(artifact_blake3) && sym.offset() == *exec_offset, "E_NPKG_PINNED_ARTIFACT_MISMATCH", format!("symbol `{}` disagrees with pin", sym.name()));
    }
    Ok(())
}
pub(super) fn verify_pinned_spec_coverage(exported: &BTreeMap<String, ([u8; 32], usize, u64)>, sym_specs: &BTreeMap<String, [u8; 32]>, pinned: &PinnedSpecPolicy) -> Result<BTreeMap<String, String>, WitnessCheckError> {
    let (symbols, max_syms, mut vmap) = (&pinned.symbols, usize::try_from(NPKG_MAX_SYMBOLS).map_err(|_| werr("E_NPKG_PINNED_SPEC_INVALID", "symbol cap overflow"))?, BTreeMap::new());
    for sym in exported.keys() {
        req_wc!(vmap.len() < max_syms, "E_NPKG_TOO_MANY_SYMBOLS", "exported symbol count exceeds cap");
        let pin = symbols.get(sym).ok_or_else(|| werr("E_NPKG_PINNED_SPEC_MISSING", format!("symbol `{sym}` missing from pinned map")))?;
        let actual = sym_specs.get(sym).ok_or_else(|| werr("E_NPKG_PINNED_SPEC_MISSING", format!("symbol `{sym}` has no witness spec_id")))?;
        req_wc!(Some(*actual) == pin.spec_id, "E_NPKG_PINNED_SPEC_MISMATCH", format!("symbol `{sym}` spec_id differs from pin"));
        vmap.insert(sym.clone(), encode_hex(actual));
    }
    for ps in symbols.keys() { req_wc!(exported.contains_key(ps), "E_NPKG_PINNED_SPEC_MISSING", format!("pinned symbol `{ps}` not exported")); }
    Ok(vmap)
}
