use super::VerifiedNpkgSymbol;
use crate::{chk, hex32, need, wps_e, WRes};
use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::{self as wps, *};
use std::collections::BTreeMap;
pub use wps::{NPKG_PINNED_SPEC_MANIFEST_SCHEMA, NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1};
type S = String;
type B3 = [u8; 32];
type O<T> = Option<T>;
type Map<T> = BTreeMap<S, T>;
type PinnedSymbol = CorePinnedSymbol;
type WitnessPin = CorePinnedWitnessMode;
const I: &str = E_NPKG_PINNED_SPEC_INVALID;
const M: &str = E_NPKG_PINNED_SPEC_MISSING;
fn we<T>(r: Result<T, WcPinSsaError>) -> WRes<T> {
    r.map_err(wps_e)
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
        we(verify_pinned_bundle_hex_core(self.witness, d.as_bytes()))
    }
    pub(super) fn check_policy(&self, a: &B3, c: &B3, hw: bool) -> WRes {
        we(verify_pinned_policy_core(
            self.witness,
            self.expected_abi_id,
            self.expected_contract_id,
            a,
            c,
            hw,
        ))
    }
}
pub fn parse_pinned_spec_manifest_json(raw: &str) -> WRes<PinnedSpecPolicy> {
    let mut o =
        vec![CoreParsedPinnedSymEntry::empty(); (raw.len() / 16 + 1).min(WC_PIN_MAX_SYMBOLS)];
    let (m, w) = we(parse_pinned_spec_manifest_v2_core(raw.as_bytes(), &mut o))?;
    chk(w.symbol_count() == m.sym_count, I)?;
    let symbols = o[..m.sym_count]
        .iter()
        .map(|e| {
            let n = &raw[e.name_start..e.name_end];
            chk(n == n.trim(), I)?;
            Ok((n.into(), e.sym))
        })
        .collect::<WRes<Map<_>>>()?;
    Ok(PinnedSpecPolicy {
        witness: m.witness,
        expected_abi_id: m.expected_abi_id,
        expected_contract_id: m.expected_contract_id,
        symbols,
    })
}
pub(super) fn verify_pinned_artifacts(vs: &[VerifiedNpkgSymbol], p: &PinnedSpecPolicy) -> WRes {
    we(verify_pinned_artifact_count_core(vs.len(), p.symbols.len()))?;
    for s in vs {
        let q = need(p.symbols.get(s.name()), M)?;
        we(verify_pinned_artifact_entry_core(
            s.slice_blake3().as_bytes(),
            s.offset(),
            q,
        ))?;
    }
    Ok(())
}
pub(super) fn verify_pinned_spec_coverage(
    ex: &Map<(B3, usize, u64)>,
    ss: &Map<B3>,
    p: &PinnedSpecPolicy,
) -> WRes<Map<S>> {
    we(verify_pinned_coverage_header_core(
        ex.len(),
        p.symbols.keys().all(|k| ex.contains_key(k)),
    ))?;
    ex.keys()
        .map(|k| {
            let (q, a) = (need(p.symbols.get(k), M)?, need(ss.get(k), M)?);
            we(verify_pinned_spec_entry_core(a, q))?;
            Ok((k.clone(), hex32(a)))
        })
        .collect()
}
