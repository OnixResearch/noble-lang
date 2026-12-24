//! `.npkg` v3 witness minting & pinned-spec-policy helpers for `noble-witness-check`.

use std::collections::BTreeMap;

use super::{
    decode_strict_hex_32, verify_pinned_artifacts, verify_pinned_spec_coverage, werr,
    PinnedSpecPolicy, VerifiedNpkgSymbol, VerifiedNpkgWitness, WitnessCheckError,
    NPKG_WITNESS_SCHEMA,
};

pub(crate) fn mint_v3_symbol_entry(
    name: String, offset: u32, size: u32, stack_bound: u32, isa: String, vaddr: u64, slice_blake3: String,
) -> VerifiedNpkgSymbol {
    VerifiedNpkgSymbol { name, offset, size, stack_bound, isa, vaddr, slice_blake3 }
}

pub(crate) fn verify_v3_pinned_spec_policy(
    pinned: &PinnedSpecPolicy, abi_id: &[u8; 32], contract_id: &[u8; 32],
    witness_slice_nonempty: bool, proof_table_blake3_hex: &str,
    symbols: &[VerifiedNpkgSymbol], symbol_specs: &BTreeMap<String, [u8; 32]>,
) -> Result<Option<BTreeMap<String, String>>, WitnessCheckError> {
    verify_pinned_artifacts(symbols, pinned)?;
    if !witness_slice_nonempty && pinned.check_policy(abi_id, contract_id, false).is_ok() {
        return Ok(None);
    }
    pinned.check_policy(abi_id, contract_id, true)?;
    pinned.check_bundle(proof_table_blake3_hex)?;
    let mut exported_map: BTreeMap<String, ([u8; 32], usize, u64)> = BTreeMap::new();
    for sym in symbols {
        let slice_b3 = decode_strict_hex_32(sym.slice_blake3(), "v3.symbol.slice_blake3")?;
        let sz = usize::try_from(sym.size()).map_err(|_| werr("E_NPKG_BAD_SYMBOL", "symbol size exceeds usize"))?;
        exported_map.insert(sym.name().to_owned(), (slice_b3, sz, sym.vaddr()));
    }
    Ok(Some(verify_pinned_spec_coverage(&exported_map, symbol_specs, pinned)?))
}

pub(crate) struct V3ReplayedWitnessArgs {
    pub(crate) auth_mode: &'static str,
    pub(crate) statement_bound: bool,
    pub(crate) code_bound: bool,
    pub(crate) independent_kernel_verified: bool,
    pub(crate) npkg_blake3: String,
    pub(crate) header_blake3: String,
    pub(crate) spec_id: String,
    pub(crate) contract_id: String,
    pub(crate) abi_id: String,
    pub(crate) artifact_blake3: String,
    pub(crate) exec_text_blake3: String,
    pub(crate) exec_text_off: u64,
    pub(crate) exec_text_len: u64,
    pub(crate) symbols: Vec<VerifiedNpkgSymbol>,
    pub(crate) uncovered_text_bytes: u64,
    pub(crate) pinned_spec_ids: Option<BTreeMap<String, String>>,
    pub(crate) target_isa: Option<String>,
    pub(crate) execution_model: Option<String>,
    pub(crate) exec_fn: Option<String>,
    pub(crate) peak_stack_fn: Option<String>,
    pub(crate) proven_execution_bound: Option<crate::bound::CertifiedExecutionBound>,
}

pub(crate) fn mint_v3_replayed_witness(args: V3ReplayedWitnessArgs) -> VerifiedNpkgWitness {
    let V3ReplayedWitnessArgs {
        auth_mode, statement_bound, code_bound, independent_kernel_verified,
        npkg_blake3, header_blake3, spec_id, contract_id, abi_id, artifact_blake3,
        exec_text_blake3, exec_text_off, exec_text_len, symbols, uncovered_text_bytes,
        pinned_spec_ids, target_isa, execution_model, exec_fn, peak_stack_fn, proven_execution_bound,
    } = args;
    let n = symbols.len();
    let outside_covered = super::uncovered_span_bytes(exec_text_len, symbols.iter().map(|s| (s.offset(), s.size())));
    let spec_verified = statement_bound && code_bound;
    let status = match (spec_verified, statement_bound) {
        (true, _) => "verified_live_replayed",
        (false, true) => crate::npkg_v3::NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
        (false, false) => crate::npkg_v3::NPKG_REPLAYED_UNBOUND_STATUS,
    };
    VerifiedNpkgWitness {
        schema: NPKG_WITNESS_SCHEMA, status,
        verification_depth: spec_verified.then_some(crate::npkg_v3::NPKG_SPEC_VERIFIED_STATUS),
        code_bound: Some(code_bound), auth_mode, authenticated: true,
        admitted: spec_verified, verified: spec_verified, live_replayed: true,
        independent_kernel_verified,
        unverified_text_bytes: if spec_verified { outside_covered } else { exec_text_len },
        uncovered_text_bytes, wx_clean: true, npkg_blake3, header_blake3, spec_id, contract_id, abi_id,
        artifact_blake3: artifact_blake3.clone(), so_blake3: artifact_blake3, exec_text_blake3,
        exec_text_off, exec_text_len, exported_symbol_count: n, authenticated_symbol_count: n,
        replayed_symbol_count: n, verified_symbol_count: if spec_verified { n } else { 0 }, symbols,
        execution_model: if spec_verified { execution_model } else { None },
        exec_fn: if spec_verified { exec_fn } else { None },
        peak_stack_fn: if spec_verified { peak_stack_fn } else { None },
        proven_execution_bound: if spec_verified { proven_execution_bound } else { None },
        pinned_spec_ids, target_isa,
    }
}
