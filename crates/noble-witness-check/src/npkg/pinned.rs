use super::VerifiedNpkgSymbol;
use crate::{chk, hex32, need, str_slice_sub, trim_ascii, wps_e, WRes};
use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, vec, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::{self as wps, *};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub use wps::{NPKG_PINNED_SPEC_MANIFEST_SCHEMA, NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1};

type S = String;
type B3 = [u8; 32];
type O<T> = Option<T>;
type Map<T> = BTreeMap<S, T>;
type PinnedSymbol = CorePinnedSymbol;
type WitnessPin = CorePinnedWitnessMode;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const I: &'static str = E_NPKG_PINNED_SPEC_INVALID;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const M: &'static str = E_NPKG_PINNED_SPEC_MISSING;

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn we<T>(r: Result<T, WcPinSsaError>) -> WRes<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(wps_e(e)),
    }
}

/// ```compile_fail,E0451
/// use std::collections::BTreeMap;
/// use noble_witness_check::npkg::PinnedSpecPolicy;
/// fn forge() -> PinnedSpecPolicy {
///     PinnedSpecPolicy {
///         witness: unreachable!(),
///         expected_abi_id: None,
///         expected_contract_id: None,
///         expected_exec_text_blake3: None,
///         expected_artifact_blake3: None,
///         symbols: BTreeMap::new(),
///     }
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedSpecPolicy {
    witness: WitnessPin,
    expected_abi_id: Option<[u8; 32]>,
    expected_contract_id: O<B3>,
    expected_exec_text_blake3: O<B3>,
    expected_artifact_blake3: O<B3>,
    symbols: BTreeMap<String, PinnedSymbol>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PinnedSpecPolicy {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expected_exec_text_blake3(&self) -> O<B3> {
        self.expected_exec_text_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expected_artifact_blake3(&self) -> O<B3> {
        self.expected_artifact_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) fn stmt_pin(&self, s: &str) -> O<B3> {
        let k = s.to_owned();
        match self.symbols.get(&k) {
            Some(p) => p.stmt_blake3,
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) fn check_bundle(&self, d: &str) -> WRes {
        we(verify_pinned_bundle_hex_core(self.witness, d.as_bytes()))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_pinned_spec_manifest_json(raw: &str) -> WRes<PinnedSpecPolicy> {
    let est = (raw.len() / 16).saturating_add(1);
    let cap = if est < WC_PIN_MAX_SYMBOLS {
        est
    } else {
        WC_PIN_MAX_SYMBOLS
    };
    let mut o = vec![CoreParsedPinnedSymEntry::empty(); cap];
    let (m, w) = we(parse_pinned_spec_manifest_v2_core(
        raw.as_bytes(),
        o.as_mut_slice(),
    ))?;
    chk(w.symbol_count() == m.sym_count, I)?;
    let cnt = noble_verify_core::str_util::min_usize(m.sym_count, o.len());
    let mut symbols: Map<PinnedSymbol> = BTreeMap::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cnt <= o@.len(), decreases cnt - i))]
    while i < cnt {
        let e = &o[i];
        let n = str_slice_sub(raw, e.name_start, e.name_end);
        chk(n == trim_ascii(n), I)?;
        let _old = symbols.insert(n.to_owned(), e.sym);
        i = i + 1;
    }
    Ok(PinnedSpecPolicy {
        witness: m.witness,
        expected_abi_id: m.expected_abi_id,
        expected_contract_id: m.expected_contract_id,
        expected_exec_text_blake3: m.expected_exec_text_blake3,
        expected_artifact_blake3: m.expected_artifact_blake3,
        symbols,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn verify_pinned_artifacts(vs: &[VerifiedNpkgSymbol], p: &PinnedSpecPolicy) -> WRes {
    we(verify_pinned_artifact_count_core(vs.len(), p.symbols.len()))?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= vs@.len(), decreases vs@.len() - i))]
    while i < vs.len() {
        let s = &vs[i];
        let k = s.name().to_owned();
        let q = need(p.symbols.get(&k), M)?;
        we(verify_pinned_artifact_entry_core(
            s.slice_blake3().as_bytes(),
            s.offset(),
            q,
        ))?;
        i = i + 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn verify_pinned_spec_coverage(
    ex_keys: &[S],
    ex_len: usize,
    ss: &Map<B3>,
    p: &PinnedSpecPolicy,
) -> WRes<Vec<(S, S)>> {
    let mut all_matched = ex_len == p.symbols.len() && ex_keys.len() == ex_len;
    let mut ci: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= ex_keys@.len(), decreases ex_keys@.len() - ci))]
    while ci < ex_keys.len() {
        if !p.symbols.contains_key(&ex_keys[ci]) {
            all_matched = false;
        }
        ci = ci + 1;
    }
    we(verify_pinned_coverage_header_core(ex_len, all_matched))?;
    let mut out: Vec<(S, S)> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ex_keys@.len(), decreases ex_keys@.len() - i))]
    while i < ex_keys.len() {
        let k = &ex_keys[i];
        let q = need(p.symbols.get(k), M)?;
        let a = need(ss.get(k), M)?;
        we(verify_pinned_spec_entry_core(a, q))?;
        out.push((k.clone(), hex32(a)));
        i = i + 1;
    }
    Ok(out)
}
