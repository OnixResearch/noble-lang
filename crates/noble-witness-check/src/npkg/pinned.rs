use super::{VerifiedNpkgSymbol, NPKG_MAX_SYMBOLS, NPKG_SYM_NAME_MAX};
use crate::{b3_bytes, chk, cs, from_json, h32, hex32, need, oh32, parse_json, st, werr, WRes};
use noble_pcc_elf_core::npkg_v3_manifest_core::*;
use serde::Deserialize;
use std::collections::BTreeMap;
type S = String;
type B3 = [u8; 32];
type O<T> = Option<T>;
type Map<T> = BTreeMap<S, T>;
cs!(pub
    NPKG_PINNED_SPEC_MANIFEST_SCHEMA = "noble-pinned-spec-manifest/v2",
    NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1 = "noble-pinned-spec-manifest/v1"
);
cs!(
    INV = "E_NPKG_PINNED_SPEC_INVALID",
    MISS = "E_NPKG_PINNED_SPEC_MISSING",
    MM = "E_NPKG_PINNED_SPEC_MISMATCH"
);
#[derive(Clone, Debug, PartialEq, Eq)]
struct PinnedSymbol(O<B3>, O<B3>, B3, u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WitnessPin {
    BytesOnly,
    Receipts(O<B3>),
}
#[doc = "```compile_fail,E0451\nuse std::collections::BTreeMap; use noble_witness_check::npkg::PinnedSpecPolicy; fn forge() -> PinnedSpecPolicy { PinnedSpecPolicy { witness: unreachable!(), expected_abi_id: None, expected_contract_id: None, symbols: BTreeMap::new() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedSpecPolicy {
    witness: WitnessPin,
    expected_abi_id: Option<[u8; 32]>,
    expected_contract_id: O<B3>,
    symbols: BTreeMap<String, PinnedSymbol>,
}
impl PinnedSpecPolicy {
    pub(super) fn stmt_pin(&self, s: &str) -> O<B3> {
        self.symbols.get(s).and_then(|p| p.1)
    }
    pub(super) fn check_bundle(&self, d: &str) -> WRes {
        if let WitnessPin::Receipts(Some(e)) = self.witness {
            chk(d == hex32(&e), MM)?;
        }
        Ok(())
    }
    pub(super) fn check_policy(&self, a: &B3, c: &B3, hw: bool) -> WRes {
        chk(
            self.expected_abi_id.is_none_or(|v| &v == a)
                && self.expected_contract_id.is_none_or(|v| &v == c),
            MM,
        )?;
        match (self.witness, hw) {
            (WitnessPin::Receipts(_), true) | (WitnessPin::BytesOnly, false) => Ok(()),
            (WitnessPin::Receipts(_), false) => Err(werr(MISS, MISS)),
            (WitnessPin::BytesOnly, true) => Err(werr("E_NPKG_UNEXPECTED_WITNESS", "unexpected")),
        }
    }
}
st!(#[derive(Deserialize)] #[serde(deny_unknown_fields)] RawMan {
    schema: S;
    witness, symbol_receipts_blake3, abi_id, contract_id: O<S>;
    symbols: Map<RawSym>;
});
st!(#[derive(Deserialize)] #[serde(deny_unknown_fields)] RawSym {
    spec_id, stmt_blake3: O<S>;
    artifact_blake3: S;
    exec_offset: u32;
});
fn ie(c: u32) -> crate::WitnessCheckError {
    werr(INV, format!("{c}"))
}
pub fn parse_pinned_spec_manifest_json(raw: &str) -> WRes<PinnedSpecPolicy> {
    let v = parse_json(raw, INV, "pin")?;
    chk(
        v["schema"].as_str() != Some(NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1),
        "E_NPKG_PINNED_SPEC_V1_REJECTED",
    )?;
    let RawMan {
        schema,
        witness,
        symbol_receipts_blake3,
        abi_id,
        contract_id,
        symbols,
    } = from_json(v, INV, "pin")?;
    let cnt = verify_manifest_v2_header(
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
            format!("{c}"),
        )
    })?;
    let witness = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) {
        (None, None) => WitnessPin::Receipts(None),
        (Some("none"), None) => WitnessPin::BytesOnly,
        (Some("symbol_receipts"), Some(h)) => WitnessPin::Receipts(Some(h32(h)?)),
        _ => return Err(werr(INV, INV)),
    };
    let symbols = symbols
        .into_iter()
        .enumerate()
        .map(|(i, (nm, r))| {
            let st = oh32(r.stmt_blake3.as_deref())?;
            chk(
                !nm.trim().is_empty()
                    && nm == nm.trim()
                    && nm.len() <= NPKG_SYM_NAME_MAX
                    && r.spec_id.is_some() == matches!(witness, WitnessPin::Receipts(_))
                    && (st.is_none() || r.spec_id.is_some()),
                INV,
            )?;
            let (sp, ab3) = (oh32(r.spec_id.as_deref())?, h32(&r.artifact_blake3)?);
            verify_manifest_digest_nonzero(&ab3).map_err(ie)?;
            verify_manifest_entry_witness(
                NPKG_V3_MANIFEST_VERSION_V2,
                i,
                cnt,
                ab3,
                sp.unwrap_or(ab3),
            )
            .map_err(ie)?;
            Ok((nm, PinnedSymbol(sp, st, ab3, r.exec_offset)))
        })
        .collect::<WRes<Map<_>>>()?;
    let mut ks: Vec<B3> = symbols.keys().map(|s| b3_bytes(s.as_bytes())).collect();
    ks.sort_unstable();
    for p in ks.windows(2) {
        verify_manifest_entry_order_strict(&p[0], &p[1]).map_err(ie)?;
    }
    Ok(PinnedSpecPolicy {
        witness,
        expected_abi_id: oh32(abi_id.as_deref())?,
        expected_contract_id: oh32(contract_id.as_deref())?,
        symbols,
    })
}
pub(super) fn verify_pinned_artifacts(vs: &[VerifiedNpkgSymbol], p: &PinnedSpecPolicy) -> WRes {
    chk(vs.len() == p.symbols.len(), MISS)?;
    for s in vs {
        let q = need(p.symbols.get(s.name()), MISS)?;
        chk(
            s.slice_blake3() == hex32(&q.2) && s.offset() == q.3,
            "E_NPKG_PINNED_ARTIFACT_MISMATCH",
        )?;
    }
    Ok(())
}
pub(super) fn verify_pinned_spec_coverage(
    ex: &Map<(B3, usize, u64)>,
    ss: &Map<B3>,
    p: &PinnedSpecPolicy,
) -> WRes<Map<S>> {
    chk(
        ex.len() <= NPKG_MAX_SYMBOLS as usize,
        "E_NPKG_TOO_MANY_SYMBOLS",
    )?;
    chk(p.symbols.keys().all(|k| ex.contains_key(k)), MISS)?;
    ex.keys()
        .map(|k| {
            let (q, a) = (need(p.symbols.get(k), MISS)?, need(ss.get(k), MISS)?);
            chk(Some(*a) == q.0, MM)?;
            Ok((k.clone(), hex32(a)))
        })
        .collect()
}
