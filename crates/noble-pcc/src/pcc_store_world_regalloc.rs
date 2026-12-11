#![forbid(unsafe_code)]
//! Minimal StoreWorld v2 `SwImportId` derivation & receipt schema constants (`noble-pcc`).
//!
//! All Option A regalloc Lean source generation, role policies, alloc-map validation, and
//! callee-store `.olean` custody live in `noble-pcc-legacy::pcc_store_world_regalloc`.

use noble_ssa_ast::{
    blake3_domain, compute_portable_store_world_prog_blake3, Blake3Hex, OwnedEffectSet,
    ParamContractKind, PccElfError, PermitProductionSpec, PortableSwContract,
    StoreWorldSsaProgram, SwImportId,
};

pub const PCC_REGALLOC_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-regalloc-verify/v1";
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &str = "noble-sw-store-canonical-contract/v1";

fn ra_err(code: &'static str, msg: impl Into<String>) -> PccElfError {
    PccElfError::new(code, msg.into())
}

pub fn derive_canonical_sw_import_id_for_program(
    prog: &StoreWorldSsaProgram,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
        ra_err(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
        )
    })?;
    let spec_id = Blake3Hex::parse(&blake3_domain(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, &portable_prog_b3))
        .map_err(|e| ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("invalid derived portable spec_id: {e}")))?;
    let entry_pre = prog.entry_pre();
    let param_kinds = (0..prog.arity())
        .map(|arg_idx| {
            let max_in = |xs: &[(usize, u64)]| {
                xs.iter()
                    .filter_map(|&(a, n)| (a == arg_idx && n > 0 && n < (1u64 << 62)).then_some(n))
                    .max()
            };
            if let Some(byte_len) = max_in(&entry_pre.writable_const) {
                ParamContractKind::WritableBuffer { byte_len }
            } else if let Some(byte_len) = max_in(&entry_pre.readable_const) {
                ParamContractKind::ReadableBuffer { byte_len }
            } else {
                ParamContractKind::Scalar
            }
        })
        .collect();
    let contract = PortableSwContract {
        spec_id,
        contract_name: PCC_SW_STORE_CANONICAL_CONTRACT_NAME.to_string(),
        arity: prog.arity(),
        param_kinds,
        entry_pre: entry_pre.clone(),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
    };
    let owned_effects = OwnedEffectSet {
        owned_regions: Vec::new(),
        allows_mmio_volatile: false,
        exported_permits: Vec::new(),
        consumed_permits: Vec::new(),
        required_authorities: Vec::new(),
    };
    let import_id = SwImportId::derive(prog, &contract, &owned_effects).map_err(|e| {
        ra_err(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed deriving canonical SwImportId for `{}`: {e}", prog.fn_name()),
        )
    })?;
    Ok((import_id, contract, owned_effects))
}
