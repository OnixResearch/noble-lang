use super::{VerifiedNpkgSymbol, NPKG_MAX_SYMBOLS, NPKG_SYM_NAME_MAX};
use crate::{
    b3_bytes, dec32, dec_opt32, from_json, parse_json, req_wc, werr, WRes, WitnessCheckError,
};
use noble_pcc::pqc_lms::encode_hex;
use noble_pcc_elf_core::npkg_v3_manifest_core::{
    verify_manifest_digest_nonzero, verify_manifest_entry_order_strict,
    verify_manifest_entry_witness, verify_manifest_v2_header, ERR_MANIFEST_EMPTY_ENTRIES,
    NPKG_V3_MANIFEST_VERSION_V2,
};
use serde::Deserialize;
use std::collections::BTreeMap;
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: &str = "noble-pinned-spec-manifest/v2";
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1: &str = "noble-pinned-spec-manifest/v1";
const INV: &str = "E_NPKG_PINNED_SPEC_INVALID";
const MISS: &str = "E_NPKG_PINNED_SPEC_MISSING";
const MM: &str = "E_NPKG_PINNED_SPEC_MISMATCH";
#[derive(Clone, Debug, PartialEq, Eq)]
struct PinnedSymbol {
    spec_id: Option<[u8; 32]>,
    stmt_blake3: Option<[u8; 32]>,
    artifact_blake3: [u8; 32],
    exec_offset: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WitnessPin {
    BytesOnly,
    Receipts(Option<[u8; 32]>),
}
#[doc = "```compile_fail,E0451\nuse std::collections::BTreeMap; use noble_witness_check::npkg::PinnedSpecPolicy; fn forge() -> PinnedSpecPolicy { PinnedSpecPolicy { witness: unreachable!(), expected_abi_id: None, expected_contract_id: None, symbols: BTreeMap::new() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedSpecPolicy {
    witness: WitnessPin,
    expected_abi_id: Option<[u8; 32]>,
    expected_contract_id: Option<[u8; 32]>,
    symbols: BTreeMap<String, PinnedSymbol>,
}
impl PinnedSpecPolicy {
    pub(super) fn stmt_pin(&self, sym: &str) -> Option<[u8; 32]> {
        self.symbols.get(sym).and_then(|s| s.stmt_blake3)
    }
    pub(super) fn check_bundle(&self, digest: &str) -> WRes {
        if let WitnessPin::Receipts(Some(exp)) = self.witness {
            req_wc!(digest == encode_hex(&exp), MM, "receipt bundle mismatch");
        }
        Ok(())
    }
    pub(super) fn check_policy(
        &self,
        abi: &[u8; 32],
        contract: &[u8; 32],
        has_witness: bool,
    ) -> WRes {
        req_wc!(
            self.expected_abi_id.is_none_or(|v| &v == abi)
                && self.expected_contract_id.is_none_or(|v| &v == contract),
            MM,
            "ABI/contract mismatch"
        );
        match (self.witness, has_witness) {
            (WitnessPin::Receipts(_), true) | (WitnessPin::BytesOnly, false) => Ok(()),
            (WitnessPin::Receipts(_), false) => Err(werr(MISS, "witness missing")),
            (WitnessPin::BytesOnly, true) => {
                Err(werr("E_NPKG_UNEXPECTED_WITNESS", "unexpected witness"))
            }
        }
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
pub fn parse_pinned_spec_manifest_json(
    raw_json: &str,
) -> Result<PinnedSpecPolicy, WitnessCheckError> {
    let val = parse_json(raw_json, INV, "pinned spec manifest")?;
    req_wc!(
        val["schema"].as_str() != Some(NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1),
        "E_NPKG_PINNED_SPEC_V1_REJECTED",
        format!("`{NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1}` retired")
    );
    let UntrustedPinnedSpecManifest {
        schema,
        witness,
        symbol_receipts_blake3,
        abi_id,
        contract_id,
        symbols,
    } = from_json(val, INV, "manifest")?;
    let count = verify_manifest_v2_header(
        if schema == NPKG_PINNED_SPEC_MANIFEST_SCHEMA {
            NPKG_V3_MANIFEST_VERSION_V2
        } else {
            0
        },
        symbols.len(),
    )
    .map_err(|c| {
        werr(
            if c == ERR_MANIFEST_EMPTY_ENTRIES {
                MISS
            } else {
                INV
            },
            format!("header ({c})"),
        )
    })?;
    let witness = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) {
        (None, None) => WitnessPin::Receipts(None),
        (Some("none"), None) => WitnessPin::BytesOnly,
        (Some("symbol_receipts"), Some(h)) => {
            WitnessPin::Receipts(Some(dec32!(h, "symbol_receipts_blake3")))
        }
        _ => return Err(werr(INV, "invalid witness policy")),
    };
    let symbols = symbols
        .into_iter()
        .enumerate()
        .map(
            |(
                idx,
                (
                    sym,
                    UntrustedPinnedSymbol {
                        spec_id,
                        stmt_blake3,
                        artifact_blake3,
                        exec_offset,
                    },
                ),
            )| {
                let stmt_blake3 = dec_opt32!(stmt_blake3);
                req_wc!(
                    !sym.trim().is_empty()
                        && sym == sym.trim()
                        && sym.len() <= NPKG_SYM_NAME_MAX
                        && spec_id.is_some() == matches!(witness, WitnessPin::Receipts(_))
                        && (stmt_blake3.is_none() || spec_id.is_some()),
                    INV,
                    format!("bad symbol `{sym}`")
                );
                let (spec_id, artifact_blake3) = (dec_opt32!(spec_id), dec32!(artifact_blake3));
                verify_manifest_digest_nonzero(&artifact_blake3)
                    .map_err(|c| werr(INV, format!("zero digest ({c})")))?;
                verify_manifest_entry_witness(
                    NPKG_V3_MANIFEST_VERSION_V2,
                    idx,
                    count,
                    artifact_blake3,
                    spec_id.unwrap_or(artifact_blake3),
                )
                .map_err(|c| werr(INV, format!("entry witness ({c})")))?;
                Ok((
                    sym,
                    PinnedSymbol {
                        spec_id,
                        stmt_blake3,
                        artifact_blake3,
                        exec_offset,
                    },
                ))
            },
        )
        .collect::<WRes<BTreeMap<_, _>>>()?;
    let mut keys: Vec<[u8; 32]> = symbols.keys().map(|s| b3_bytes(s.as_bytes())).collect();
    keys.sort_unstable();
    for pair in keys.windows(2) {
        verify_manifest_entry_order_strict(&pair[0], &pair[1])
            .map_err(|c| werr(INV, format!("key order ({c})")))?;
    }
    Ok(PinnedSpecPolicy {
        witness,
        expected_abi_id: dec_opt32!(abi_id),
        expected_contract_id: dec_opt32!(contract_id),
        symbols,
    })
}
pub(super) fn verify_pinned_artifacts(
    verified_symbols: &[VerifiedNpkgSymbol],
    pinned: &PinnedSpecPolicy,
) -> WRes {
    req_wc!(
        verified_symbols.len() == pinned.symbols.len(),
        MISS,
        "symbol count mismatch"
    );
    for sym in verified_symbols {
        let p = pinned
            .symbols
            .get(sym.name())
            .ok_or_else(|| werr(MISS, format!("`{}` missing from pin", sym.name())))?;
        req_wc!(
            sym.slice_blake3() == encode_hex(&p.artifact_blake3) && sym.offset() == p.exec_offset,
            "E_NPKG_PINNED_ARTIFACT_MISMATCH",
            format!("`{}` disagrees with pin", sym.name())
        );
    }
    Ok(())
}
pub(super) fn verify_pinned_spec_coverage(
    exported: &BTreeMap<String, ([u8; 32], usize, u64)>,
    sym_specs: &BTreeMap<String, [u8; 32]>,
    pinned: &PinnedSpecPolicy,
) -> WRes<BTreeMap<String, String>> {
    req_wc!(
        exported.len() <= NPKG_MAX_SYMBOLS as usize
            && pinned.symbols.keys().all(|ps| exported.contains_key(ps)),
        if exported.len() > NPKG_MAX_SYMBOLS as usize {
            "E_NPKG_TOO_MANY_SYMBOLS"
        } else {
            MISS
        },
        "pin coverage failed"
    );
    exported
        .keys()
        .map(|sym| {
            let (pin, actual) = (
                pinned
                    .symbols
                    .get(sym)
                    .ok_or_else(|| werr(MISS, format!("`{sym}` unpinned")))?,
                sym_specs
                    .get(sym)
                    .ok_or_else(|| werr(MISS, format!("`{sym}` missing spec_id")))?,
            );
            req_wc!(
                Some(*actual) == pin.spec_id,
                MM,
                format!("`{sym}` spec_id mismatch")
            );
            Ok((sym.clone(), encode_hex(actual)))
        })
        .collect()
}
