#![forbid(unsafe_code)]
//! Consumer-pinned keyless `.npkg` admission policy (`noble-pinned-spec-manifest/v2`).
//!
//! Keyless mode has no signer, so the consumer's pins are the only trusted input. A `spec_id`
//! names a behavioral spec, is public, and can be copied into any package; every other digest in
//! an `.npkg` is unkeyed and can be recomputed by whoever builds it. A pin that authenticates code
//! must therefore name the exact executable bytes. v2 pins, per exported symbol:
//!
//! - `spec_id`: the spec claimed by its receipt, or null only for `witness: "none"`,
//! - `artifact_blake3`: BLAKE3 of the symbol's exact `PF_X` slice,
//! - `exec_offset`: the symbol's byte offset inside `exec_text`.
//!
//! Offsets are pinned because composed kernels reach each other through relative `call rel32`
//! displacements: identical symbol bytes moved by inserted `0xCC`/`0x90` padding would land those
//! calls mid-function. v1 manifests, which pin only `spec_id`, are rejected.

use std::collections::BTreeMap;

use noble_pcc::pqc_lms::encode_hex;
use serde::Deserialize;

use super::{VerifiedNpkgSymbol, NPKG_MAX_SYMBOLS, NPKG_SYM_NAME_MAX};
use crate::{decode_strict_hex_32, parse_strict_json, werr, WitnessCheckError};

pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: &str = "noble-pinned-spec-manifest/v2";
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1: &str = "noble-pinned-spec-manifest/v1";

/// One consumer-pinned exported symbol: behavioral `spec_id`, exact code bytes, and placement.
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

    pub(super) fn check_policy(
        &self, abi: &[u8; 32], contract: &[u8; 32], has_witness: bool,
    ) -> Result<(), WitnessCheckError> {
        if self.expected_abi_id.is_some_and(|v| &v != abi)
            || self.expected_contract_id.is_some_and(|v| &v != contract)
        {
            return Err(werr("E_NPKG_PINNED_SPEC_MISMATCH", "ABI or contract differs from pins"));
        }
        match (self.witness, has_witness) {
            (WitnessPin::Receipts(_), true) | (WitnessPin::BytesOnly, false) => Ok(()),
            (WitnessPin::Receipts(_), false) => Err(werr(
                "E_NPKG_PINNED_SPEC_MISSING",
                "witness missing for consumer policy",
            )),
            (WitnessPin::BytesOnly, true) => Err(werr(
                "E_NPKG_UNEXPECTED_WITNESS",
                "container carries non-empty witness section when consumer policy is witness=none",
            )),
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
///
/// Fails closed on v1 (`E_NPKG_PINNED_SPEC_V1_REJECTED`), unknown schemas or fields, duplicate
/// keys, empty or oversized symbol maps, bad symbol names, and non-canonical hex.
pub fn parse_pinned_spec_manifest_json(raw_json: &str) -> Result<PinnedSpecPolicy, WitnessCheckError> {
    let parsed_val = parse_strict_json(
        raw_json,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_NPKG_PINNED_SPEC_INVALID",
        "pinned spec manifest",
    )?;
    // Name v1 explicitly before decoding: its `symbols` values are bare spec_id strings.
    if parsed_val.get("schema").and_then(serde_json::Value::as_str) == Some(NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1) {
        return Err(werr(
            "E_NPKG_PINNED_SPEC_V1_REJECTED",
            format!(
                "`{NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1}` pins only spec_id, which any package can copy and which does not \
                 authenticate code bytes; regenerate the pins as `{NPKG_PINNED_SPEC_MANIFEST_SCHEMA}` with per-symbol \
                 `artifact_blake3` and `exec_offset`"
            ),
        ));
    }
    let manifest: UntrustedPinnedSpecManifest = serde_json::from_value(parsed_val).map_err(|e| {
        werr("E_NPKG_PINNED_SPEC_INVALID", format!("pinned spec manifest decoding failed: {e}"))
    })?;
    let UntrustedPinnedSpecManifest {
        schema,
        witness,
        symbol_receipts_blake3,
        abi_id,
        contract_id,
        symbols,
    } = manifest;
    if schema != NPKG_PINNED_SPEC_MANIFEST_SCHEMA {
        return Err(werr(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!("unexpected pinned spec manifest schema `{schema}` (expected `{NPKG_PINNED_SPEC_MANIFEST_SCHEMA}`)"),
        ));
    }
    if symbols.is_empty() {
        return Err(werr(
            "E_NPKG_PINNED_SPEC_MISSING",
            "pinned spec manifest `symbols` map must be non-empty",
        ));
    }
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS)
        .map_err(|_| werr("E_NPKG_PINNED_SPEC_INVALID", "symbol cap overflow"))?;
    if symbols.len() > max_syms {
        return Err(werr(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!("pinned spec manifest declares {} symbols (> {NPKG_MAX_SYMBOLS})", symbols.len()),
        ));
    }
    let expected_abi_id = abi_id.map(|v| decode_strict_hex_32(&v, "pinned_spec_manifest.abi_id")).transpose()?;
    let expected_contract_id = contract_id.map(|v| decode_strict_hex_32(&v, "pinned_spec_manifest.contract_id")).transpose()?;
    let witness = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) {
        // Original v2 pins require a receipt for every spec; absence never opts out.
        (None, None) => WitnessPin::Receipts(None),
        (Some("none"), None) => WitnessPin::BytesOnly,
        (Some("symbol_receipts"), Some(hex)) => WitnessPin::Receipts(Some(
            decode_strict_hex_32(hex, "pinned_spec_manifest.symbol_receipts_blake3")?,
        )),
        _ => return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "invalid witness policy or missing receipt pin")),
    };
    let mut pinned_symbols = BTreeMap::new();
    for (sym, entry) in symbols {
        if pinned_symbols.len() >= NPKG_MAX_SYMBOLS as usize { return Err(werr("E_NPKG_PINNED_SPEC_INVALID", format!("pinned spec manifest exceeds NPKG_MAX_SYMBOLS ({NPKG_MAX_SYMBOLS})"))); }
        if sym.trim().is_empty() || sym != sym.trim() || sym.len() > NPKG_SYM_NAME_MAX {
            return Err(werr("E_NPKG_PINNED_SPEC_INVALID", format!("invalid symbol name `{sym}` in pinned spec manifest")));
        }
        let UntrustedPinnedSymbol { spec_id, stmt_blake3, artifact_blake3, exec_offset } = entry;
        if spec_id.is_some() != matches!(witness, WitnessPin::Receipts(_)) {
            return Err(werr("E_NPKG_PINNED_SPEC_INVALID", "spec_id presence disagrees with witness policy"));
        }
        let stmt_blake3 = stmt_blake3
            .map(|s| decode_strict_hex_32(&s, "pinned_spec_manifest.symbols.stmt_blake3"))
            .transpose()?;
        if stmt_blake3.is_some() && spec_id.is_none() {
            return Err(werr(
                "E_NPKG_PINNED_SPEC_INVALID",
                "stmt_blake3 pin requires a spec_id witness pin",
            ));
        }
        let pin = PinnedSymbol {
            spec_id: spec_id.map(|s| decode_strict_hex_32(&s, "pinned_spec_manifest.symbols.spec_id")).transpose()?,
            stmt_blake3,
            artifact_blake3: decode_strict_hex_32(
                &artifact_blake3,
                "pinned_spec_manifest.symbols.artifact_blake3",
            )?,
            exec_offset,
        };
        pinned_symbols.insert(sym, pin);
    }
    Ok(PinnedSpecPolicy {
        witness,
        expected_abi_id,
        expected_contract_id,
        symbols: pinned_symbols,
    })
}

/// Bind every exported symbol to the consumer's pins: identical symbol set, exact `PF_X` slice
/// BLAKE3, and exact `exec_text` offset. In keyless mode this is the check that authenticates code.
pub(super) fn verify_pinned_artifacts(
    verified_symbols: &[VerifiedNpkgSymbol],
    pinned: &PinnedSpecPolicy,
) -> Result<(), WitnessCheckError> {
    let PinnedSpecPolicy {
        witness: _,
        expected_abi_id: _,
        expected_contract_id: _,
        ref symbols,
    } = *pinned;
    if verified_symbols.len() != symbols.len() {
        return Err(werr(
            "E_NPKG_PINNED_SPEC_MISSING",
            format!(
                ".npkg exports {} symbols but the consumer pinned {}",
                verified_symbols.len(),
                symbols.len()
            ),
        ));
    }
    for sym in verified_symbols {
        let Some(pin) = symbols.get(sym.name()) else {
            return Err(werr(
                "E_NPKG_PINNED_SPEC_MISSING",
                format!("exported .npkg symbol `{}` is missing from the consumer's pinned spec manifest", sym.name()),
            ));
        };
        let PinnedSymbol {
            spec_id: _,
            stmt_blake3: _,
            ref artifact_blake3,
            exec_offset,
        } = *pin;
        let pinned_hex = encode_hex(artifact_blake3);
        if sym.slice_blake3() != pinned_hex || sym.offset() != exec_offset {
            return Err(werr(
                "E_NPKG_PINNED_ARTIFACT_MISMATCH",
                format!(
                    "symbol `{}` (exec_offset={}, blake3 `{}`) != consumer-pinned (exec_offset={exec_offset}, blake3 `{pinned_hex}`)",
                    sym.name(),
                    sym.offset(),
                    sym.slice_blake3()
                ),
            ));
        }
    }
    Ok(())
}

/// Check the pinned `abi_id` / `contract_id` and that every exported symbol's receipt claims the
/// consumer-pinned `spec_id`. Returns the verified `symbol -> spec_id` map for the witness verdict.
pub(super) fn verify_pinned_spec_coverage(
    exported_symbols: &BTreeMap<String, ([u8; 32], usize, u64)>,
    symbol_specs: &BTreeMap<String, [u8; 32]>,
    pinned: &PinnedSpecPolicy,
) -> Result<BTreeMap<String, String>, WitnessCheckError> {
    let symbols = &pinned.symbols;
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS)
        .map_err(|_| werr("E_NPKG_PINNED_SPEC_INVALID", "symbol cap overflow"))?;
    let mut verified_map = BTreeMap::new();
    for sym in exported_symbols.keys() {
        if verified_map.len() >= max_syms {
            return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", format!("exported symbol count exceeds {NPKG_MAX_SYMBOLS}")));
        }
        let Some(pin) = symbols.get(sym) else {
            return Err(werr(
                "E_NPKG_PINNED_SPEC_MISSING",
                format!("exported .npkg symbol `{sym}` is missing from consumer's pinned spec_id map"),
            ));
        };
        let Some(actual_spec) = symbol_specs.get(sym) else {
            return Err(werr(
                "E_NPKG_PINNED_SPEC_MISSING",
                format!("exported .npkg symbol `{sym}` has no verified witness spec_id"),
            ));
        };
        if Some(*actual_spec) != pin.spec_id {
            return Err(werr("E_NPKG_PINNED_SPEC_MISMATCH", format!("symbol `{sym}` spec_id differs from consumer pin")));
        }
        verified_map.insert(sym.clone(), encode_hex(actual_spec));
    }
    for pinned_sym in symbols.keys() {
        if !exported_symbols.contains_key(pinned_sym) {
            return Err(werr("E_NPKG_PINNED_SPEC_MISSING", format!("consumer-pinned symbol `{pinned_sym}` is not exported by .npkg")));
        }
    }
    Ok(verified_map)
}
