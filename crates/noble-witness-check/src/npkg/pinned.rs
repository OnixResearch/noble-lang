use super::{VerifiedNpkgSymbol, NPKG_MAX_SYMBOLS, NPKG_SYM_NAME_MAX};
use crate::{b3_bytes, chk, dec32, dec_opt32, from_json, hex32, need, parse_json, werr, WRes};
use noble_pcc_elf_core::npkg_v3_manifest_core::*;
use serde::Deserialize;
use std::collections::BTreeMap;
type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type O<T> = Option<T>;
type Map<T> = BTreeMap<S, T>;
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: SS = "noble-pinned-spec-manifest/v2";
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1: SS = "noble-pinned-spec-manifest/v1";
const INV: SS = "E_NPKG_PINNED_SPEC_INVALID";
const MISS: SS = "E_NPKG_PINNED_SPEC_MISSING";
const MM: SS = "E_NPKG_PINNED_SPEC_MISMATCH";
#[derive(Clone, Debug, PartialEq, Eq)]
struct PinnedSymbol {
    spec_id: O<B3>,
    stmt_blake3: O<B3>,
    artifact_blake3: B3,
    exec_offset: u32,
}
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
        self.symbols.get(s).and_then(|p| p.stmt_blake3)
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
macro_rules! raw_st {
    ($($n:ident { $($($f:ident),+ : $t:ty;)+ })+) => {
        $(#[derive(Deserialize)] #[serde(deny_unknown_fields)] struct $n { $($($f: $t,)+)+ })+
    };
}
raw_st!(
    RawMan {
        schema: S;
        witness, symbol_receipts_blake3, abi_id, contract_id: O<S>;
        symbols: Map<RawSym>;
    }
    RawSym {
        spec_id, stmt_blake3: O<S>;
        artifact_blake3: S;
        exec_offset: u32;
    }
);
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
        (Some("symbol_receipts"), Some(h)) => WitnessPin::Receipts(Some(dec32!(h, "sr"))),
        _ => return Err(werr(INV, INV)),
    };
    let symbols = symbols
        .into_iter()
        .enumerate()
        .map(|(i, (nm, r))| {
            let stmt = r.stmt_blake3;
            let spec = r.spec_id;
            let art = r.artifact_blake3;
            let stmt_blake3 = dec_opt32!(stmt);
            chk(
                !nm.trim().is_empty()
                    && nm == nm.trim()
                    && nm.len() <= NPKG_SYM_NAME_MAX
                    && spec.is_some() == matches!(witness, WitnessPin::Receipts(_))
                    && (stmt_blake3.is_none() || spec.is_some()),
                INV,
            )?;
            let (spec_id, artifact_blake3) = (dec_opt32!(spec), dec32!(art));
            verify_manifest_digest_nonzero(&artifact_blake3).map_err(ie)?;
            verify_manifest_entry_witness(
                NPKG_V3_MANIFEST_VERSION_V2,
                i,
                cnt,
                artifact_blake3,
                spec_id.unwrap_or(artifact_blake3),
            )
            .map_err(ie)?;
            Ok((
                nm,
                PinnedSymbol {
                    spec_id,
                    stmt_blake3,
                    artifact_blake3,
                    exec_offset: r.exec_offset,
                },
            ))
        })
        .collect::<WRes<Map<_>>>()?;
    let mut ks: Vec<B3> = symbols.keys().map(|s| b3_bytes(s.as_bytes())).collect();
    ks.sort_unstable();
    for p in ks.windows(2) {
        verify_manifest_entry_order_strict(&p[0], &p[1]).map_err(ie)?;
    }
    Ok(PinnedSpecPolicy {
        witness,
        expected_abi_id: dec_opt32!(abi_id),
        expected_contract_id: dec_opt32!(contract_id),
        symbols,
    })
}
pub(super) fn verify_pinned_artifacts(vs: &[VerifiedNpkgSymbol], p: &PinnedSpecPolicy) -> WRes {
    chk(vs.len() == p.symbols.len(), MISS)?;
    for s in vs {
        let q = need(p.symbols.get(s.name()), MISS)?;
        chk(
            s.slice_blake3() == hex32(&q.artifact_blake3) && s.offset() == q.exec_offset,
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
            chk(Some(*a) == q.spec_id, MM)?;
            Ok((k.clone(), hex32(a)))
        })
        .collect()
}
