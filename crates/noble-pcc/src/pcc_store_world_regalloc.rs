#![forbid(unsafe_code)]
//! Minimal StoreWorld v2 `SwImportId` role-binding & receipt schema constants (`noble-pcc`).
//!
//! All Option A regalloc Lean source generation, alloc-map validation, and callee-store `.olean`
//! custody live in `noble-pcc-legacy::pcc_store_world_regalloc`.

use std::collections::BTreeMap;

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::Blake3Hex;
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, StoreWorldSsaProgram,
};
use noble_ssa::os_roles::{
    OwnedEffectSet, ParamContractKind, PermitConsumptionSpec, PermitProductionSpec,
    PortableSwContract, SwImportId,
};
use noble_ssa::pcc_ssa::PccElfError;

pub const PCC_REGALLOC_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-regalloc-verify/v1";
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &str = "noble-sw-store-canonical-contract/v1";

fn ra_err(code: &'static str, msg: impl Into<String>) -> PccElfError {
    PccElfError::new(code, msg.into())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwImportRoleBinding {
    pub spec_id_override: Option<Blake3Hex>,
    pub contract_name: Option<String>,
    pub param_kinds_override: Option<Vec<ParamContractKind>>,
    pub produces_permit: PermitProductionSpec,
    pub consumes_permit: Option<PermitConsumptionSpec>,
    pub owned_effects: OwnedEffectSet,
}

impl Default for SwImportRoleBinding {
    fn default() -> Self {
        Self {
            spec_id_override: None,
            contract_name: None,
            param_kinds_override: None,
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
            owned_effects: OwnedEffectSet {
                owned_regions: Vec::new(),
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: Vec::new(),
                required_authorities: Vec::new(),
            },
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SwImportRolePolicy {
    bindings_by_portable_prog: BTreeMap<[u8; 32], SwImportRoleBinding>,
    require_explicit_binding_for_all: bool,
}

impl SwImportRolePolicy {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn strict() -> Self {
        Self {
            bindings_by_portable_prog: BTreeMap::new(),
            require_explicit_binding_for_all: true,
        }
    }

    pub fn bind_program(
        &mut self,
        prog: &StoreWorldSsaProgram,
        binding: SwImportRoleBinding,
    ) -> Result<SwImportId, PccElfError> {
        let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
            ra_err(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
            )
        })?;
        let (import_id, _, _) = derive_sw_import_id_with_role_binding(prog, &binding)?;
        self.bind_portable_prog_blake3(portable_prog_b3, binding)?;
        Ok(import_id)
    }

    pub fn bind_portable_prog_blake3(
        &mut self,
        portable_prog_blake3: [u8; 32],
        binding: SwImportRoleBinding,
    ) -> Result<(), PccElfError> {
        if let Some(existing) = self.bindings_by_portable_prog.get(&portable_prog_blake3) {
            return if existing == &binding {
                Ok(())
            } else {
                Err(ra_err(
                    "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                    "conflicting SwImportRoleBinding registered for identical portable_prog_blake3",
                ))
            };
        }
        self.bindings_by_portable_prog.insert(portable_prog_blake3, binding);
        Ok(())
    }

    pub fn binding_for_portable_prog(
        &self,
        portable_prog_blake3: &[u8; 32],
    ) -> Option<&SwImportRoleBinding> {
        self.bindings_by_portable_prog.get(portable_prog_blake3)
    }

    pub fn is_strict(&self) -> bool {
        self.require_explicit_binding_for_all
    }

    pub fn len(&self) -> usize {
        self.bindings_by_portable_prog.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bindings_by_portable_prog.is_empty()
    }
}

pub fn derive_sw_import_id_with_role_binding(
    prog: &StoreWorldSsaProgram,
    binding: &SwImportRoleBinding,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    let SwImportRoleBinding {
        ref spec_id_override,
        ref contract_name,
        ref param_kinds_override,
        ref produces_permit,
        ref consumes_permit,
        ref owned_effects,
    } = *binding;

    let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
        ra_err(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
        )
    })?;
    let spec_id = match spec_id_override {
        Some(explicit) => explicit.clone(),
        None => Blake3Hex::parse(&blake3_domain(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, &portable_prog_b3))
            .map_err(|e| ra_err("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("invalid derived portable spec_id: {e}")))?,
    };
    let entry_pre = prog.entry_pre();
    let param_kinds = match param_kinds_override {
        Some(explicit) => explicit.clone(),
        None => (0..prog.arity())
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
            .collect(),
    };
    let contract = PortableSwContract {
        spec_id,
        contract_name: contract_name
            .clone()
            .unwrap_or_else(|| PCC_SW_STORE_CANONICAL_CONTRACT_NAME.to_string()),
        arity: prog.arity(),
        param_kinds,
        entry_pre: entry_pre.clone(),
        produces_permit: produces_permit.clone(),
        consumes_permit: consumes_permit.clone(),
    };
    let owned_effects_cloned = owned_effects.clone();
    let import_id = SwImportId::derive(prog, &contract, &owned_effects_cloned).map_err(|e| {
        ra_err(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed deriving canonical SwImportId for `{}`: {e}", prog.fn_name()),
        )
    })?;
    Ok((import_id, contract, owned_effects_cloned))
}

pub fn derive_canonical_sw_import_id_for_program(
    prog: &StoreWorldSsaProgram,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    derive_sw_import_id_with_role_binding(prog, &SwImportRoleBinding::default())
}
