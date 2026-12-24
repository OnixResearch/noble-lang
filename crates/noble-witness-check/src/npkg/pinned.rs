#![forbid(unsafe_code)]
//! Consumer-pinned keyless `.npkg` admission policy (`noble-pinned-spec-manifest/v2`).
//!
//! Pins per exported symbol: `spec_id`, exact `PF_X` slice `artifact_blake3`, and `exec_offset`
//! inside `exec_text`. v1 spec-only manifests are rejected fail-closed.

use std::collections::BTreeMap;

use noble_pcc::pqc_lms::encode_hex;
use serde::Deserialize;

use super::{VerifiedNpkgSymbol, NPKG_MAX_SYMBOLS, NPKG_SYM_NAME_MAX};
use crate::{decode_strict_hex_32, parse_strict_json, werr, WitnessCheckError};

pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: &str = "noble-pinned-spec-manifest/v2";
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1: &str = "noble-pinned-spec-manifest/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
struct PinnedSymbol {
    spec_id: Option<[u8; 32]>,
    stmt_blake3: Option<[u8; 32]>,
    artifact_blake3: [u8; 32],
    exec_offset: u32,
}

/// Consumer-pinned keyless policy. Private fields: built only by [`parse_pinned_spec_manifest_json`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedSpecPolicy {
    witness: WitnessPin,
    expected_abi_id: Option<[u8; 32]>,
    expected_contract_id: Option<[u8; 32]>,
    symbols: BTreeMap<String, PinnedSymbol>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WitnessPin {
    BytesOnly,
    Receipts(Option<[u8; 32]>),
}

impl PinnedSpecPolicy {
    pub(super) fn stmt_pin(&self, symbol: &str) -> Option<[u8; 32]> {
        self.symbols.get(symbol).and_then(|s| s.stmt_blake3)
    }

    pub(super) fn check_policy(&self, abi: &[u8; 32], contract: &[u8; 32], has_witness: bool) -> Result<(), WitnessCheckError> {
        if self.expected_abi_id.is_some_and(|v| &v != abi) || self.expected_contract_id.is_some_and(|v| &v != contract) {
            return Err(werr("E_NPKG_PINNED_SPEC_MISMATCH", "ABI or contract differs from pins"));
        }
        match (self.witness, has_witness) {
            (WitnessPin::Receipts(_), true) | (WitnessPin::BytesOnly, false) => Ok(()),
            (WitnessPin::Receipts(_), false) => Err(werr("E_NPKG_PINNED_SPEC_MISSING", "witness missing for consumer policy")),
            (WitnessPin::BytesOnly, true) => Err(werr("E_NPKG_UNEXPECTED_WITNESS", "non-empty witness when policy is witness=none")),
        }
    }

    pub(super) fn check_bundle(&self, digest: &str) -> Result<(), WitnessCheckError> {
        if let WitnessPin::Receipts(Some(expected)) = self.witness {
            if digest != encode_hex(&expected) {
                return Err(werr("E_NPKG_PINNED_SPEC_MISMATCH", "receipt bundle differs from consumer pin"));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedPinnedSpecManifest {
    schema: String,
    witness: Option<String>,
    symbol_receipts_blake3: Option<String>,
    abi_id: Option<String>,
    contract_id: Option<String>,
    symbols: BTreeMap<String, UntrustedPinnedSymbol>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedPinnedSymbol {
    spec_id: Option<String>,
    stmt_blake3: Option<String>,
    artifact_blake3: String,
    exec_offset: u32,
}

/// Parse a strict-JSON `--pinned-spec-manifest` (`noble-pinned-spec-manifest/v2`).
pub fn parse_pinned_spec_manifest_json(raw_json: &str) -> Result<PinnedSpecPolicy, WitnessCheckError> {
    let parsed_val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_PINNED_SPEC_INVALID", "pinned spec manifest")?;
    if parsed_val.get("schema").and_then(serde_json::Value::as_str) == Some(NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1) {
        return Err(werr(
            "E_NPKG_PINNED_SPEC_V1_REJECTED",
            format!("`{NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1}` pins only spec_id; regenerate as `{NPKG_PINNED_SPEC_MANIFEST_SCHEMA}`"),
        ));
    }
    let manifest: UntrustedPinnedSpecManifest = serde_json::from_value(parsed_val)
        .map_err(|e| werr("E_NPKG_PINNED_SPEC_INVALID", format!("pinned spec manifest decode failed: {e}")))?;
    let UntrustedPinnedSpecManifest { schema, witness, symbol_receipts_blake3, abi_id, contract_id, symbols } = manifest;
    if schema != NPKG_PINNED_SPEC_MANIFEST_SCHEMA {
        return Err(werr("E_NPKG_PINNED_SPEC_INVALID", format!("unexpected schema `{schema}`")));
    }
    if symbols.is_empty() { return Err(werr("E_NPKG_PINNED_SPEC_MISSING", "pinned spec manifest `symbols` map is empty")); }
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS).map_err(|_| werr("E_NPKG_PINNED_SPEC_INVALID", "symbol cap overflow"))?;
    if symbols.len() > max_syms { return Err(werr("E_NPKG_PINNED_SPEC_INVALID", format!("symbols exceeds {NPKG_MAX_SYMBOLS}"))); }
    let expected_abi_id = abi_id.map(|v| decode_strict_hex_32(&v, "pinned_spec_manifest.abi_id")).transpose()?;
    let expected_contract_id = contract_id.map(|v| decode_strict_hex_32(&v, "pinned_spec_manifest.contract_id")).transpose()?;
    let witness = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) {
        (None, None) => WitnessPin::Receipts(None),
        (Some("none"), None) => WitnessPin::BytesOnly,
        (Some("symbol_receipts"), Some(hex)) => WitnessPin::Receipts(Some(decode_strict_hex_32(hex, "pinned_spec_manifest.symbol_receipts_blake3")?)),
        _ => return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "invalid witness policy or missing receipt pin")),
    };
    let mut pinned_symbols = BTreeMap::new();
    for (sym, entry) in symbols {
        if pinned_symbols.len() >= max_syms { return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "exceeds NPKG_MAX_SYMBOLS")); }
        if sym.trim().is_empty() || sym != sym.trim() || sym.len() > NPKG_SYM_NAME_MAX {
            return Err(werr("E_NPKG_PINNED_SPEC_INVALID", format!("invalid symbol name `{sym}`")));
        }
        let UntrustedPinnedSymbol { spec_id, stmt_blake3, artifact_blake3, exec_offset } = entry;
        if spec_id.is_some() != matches!(witness, WitnessPin::Receipts(_)) {
            return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "spec_id presence disagrees with witness policy"));
        }
        let stmt_blake3 = stmt_blake3.map(|s| decode_strict_hex_32(&s, "pinned_spec_manifest.symbols.stmt_blake3")).transpose()?;
        if stmt_blake3.is_some() && spec_id.is_none() {
            return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "stmt_blake3 pin requires spec_id"));
        }
        pinned_symbols.insert(sym, PinnedSymbol {
            spec_id: spec_id.map(|s| decode_strict_hex_32(&s, "pinned_spec_manifest.symbols.spec_id")).transpose()?,
            stmt_blake3,
            artifact_blake3: decode_strict_hex_32(&artifact_blake3, "pinned_spec_manifest.symbols.artifact_blake3")?,
            exec_offset,
        });
    }
    Ok(PinnedSpecPolicy { witness, expected_abi_id, expected_contract_id, symbols: pinned_symbols })
}

/// Bind every exported symbol to the consumer's pins: identical symbol set, exact `PF_X` slice
/// BLAKE3, and exact `exec_text` offset.
pub(super) fn verify_pinned_artifacts(
    verified_symbols: &[VerifiedNpkgSymbol], pinned: &PinnedSpecPolicy,
) -> Result<(), WitnessCheckError> {
    let PinnedSpecPolicy { witness: _, expected_abi_id: _, expected_contract_id: _, ref symbols } = *pinned;
    if verified_symbols.len() != symbols.len() {
        return Err(werr("E_NPKG_PINNED_SPEC_MISSING", format!(".npkg exports {} symbols, consumer pinned {}", verified_symbols.len(), symbols.len())));
    }
    for sym in verified_symbols {
        let Some(pin) = symbols.get(sym.name()) else {
            return Err(werr("E_NPKG_PINNED_SPEC_MISSING", format!("symbol `{}` missing from pinned spec manifest", sym.name())));
        };
        let PinnedSymbol { spec_id: _, stmt_blake3: _, ref artifact_blake3, exec_offset } = *pin;
        let pinned_hex = encode_hex(artifact_blake3);
        if sym.slice_blake3() != pinned_hex || sym.offset() != exec_offset {
            return Err(werr("E_NPKG_PINNED_ARTIFACT_MISMATCH", format!("symbol `{}` offset/blake3 disagrees with consumer pin", sym.name())));
        }
    }
    Ok(())
}

/// Check that every exported symbol's receipt claims the consumer-pinned `spec_id`.
pub(super) fn verify_pinned_spec_coverage(
    exported_symbols: &BTreeMap<String, ([u8; 32], usize, u64)>,
    symbol_specs: &BTreeMap<String, [u8; 32]>,
    pinned: &PinnedSpecPolicy,
) -> Result<BTreeMap<String, String>, WitnessCheckError> {
    let symbols = &pinned.symbols;
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS).map_err(|_| werr("E_NPKG_PINNED_SPEC_INVALID", "symbol cap overflow"))?;
    let mut verified_map = BTreeMap::new();
    for sym in exported_symbols.keys() {
        if verified_map.len() >= max_syms { return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", "exported symbol count exceeds cap")); }
        let Some(pin) = symbols.get(sym) else { return Err(werr("E_NPKG_PINNED_SPEC_MISSING", format!("symbol `{sym}` missing from pinned map"))); };
        let Some(actual_spec) = symbol_specs.get(sym) else { return Err(werr("E_NPKG_PINNED_SPEC_MISSING", format!("symbol `{sym}` has no witness spec_id"))); };
        if Some(*actual_spec) != pin.spec_id { return Err(werr("E_NPKG_PINNED_SPEC_MISMATCH", format!("symbol `{sym}` spec_id differs from pin"))); }
        verified_map.insert(sym.clone(), encode_hex(actual_spec));
    }
    for pinned_sym in symbols.keys() {
        if !exported_symbols.contains_key(pinned_sym) {
            return Err(werr("E_NPKG_PINNED_SPEC_MISSING", format!("pinned symbol `{pinned_sym}` not exported by .npkg")));
        }
    }
    Ok(verified_map)
}
