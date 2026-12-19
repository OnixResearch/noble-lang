#![forbid(unsafe_code)]
//! NOS-3 Part B: Zero-C11, Zero-Clang, Zero-`ld.lld` Pure Noble PVH OS Linker.
//!
//! Compiles `kernels/os/os_pure_kernel.nssa` and all 7 certified Pure Noble OS `StoreWorld`
//! callees (`os_cap_arena`, `os_shell_parse`, `os_linear_ring`, `os_cafs_engine`,
//! `os_kv_engine`, `os_mesh_proto`, `os_sip_exec`) directly to exact Lean-proved x86-64
//! machine bytes (`41,219 B`, `raw_linked_text_blake3 =
//! c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191`), prepends a tiny
//! pure-Rust x86-64 PVH + 4 KiB hardware W^X + COM1 serial + VM poweroff trampoline
//! (`< 512 B`), and emits a complete, standalone, loader-view-clean PVH ELF64 binary
//! directly in pure Rust — with **ZERO** C11 lines, **ZERO** Clang invocations, and
//! **ZERO** `ld.lld` invocations.
//!
//! Boots natively on both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM.

use std::collections::BTreeMap;
use std::path::PathBuf;

use noble_pcc::pcc_elf::PccElfError;
use noble_pcc::pcc_store_world_regalloc::{
    PCC_SW_STORE_CANONICAL_CONTRACT_NAME, PCC_SW_STORE_PORTABLE_SPEC_DOMAIN,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::Blake3Hex;
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, StoreWorldSsaProgram,
};
use noble_ssa::os_roles::{
    OwnedEffectSet, ParamContractKind, PermitConsumptionSpec, PermitProductionSpec,
    PortableSwContract, SwImportId,
};
use serde::{Deserialize, Serialize};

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
            PccElfError::new(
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
                Err(PccElfError::new(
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
        PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
        )
    })?;
    let spec_id = match spec_id_override {
        Some(explicit) => explicit.clone(),
        None => Blake3Hex::parse(&blake3_domain(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, &portable_prog_b3))
            .map_err(|e| PccElfError::new("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("invalid derived portable spec_id: {e}")))?,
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
        PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed deriving canonical SwImportId for `{}`: {e}", prog.fn_name()),
        )
    })?;
    Ok((import_id, contract, owned_effects_cloned))
}



mod asm_bridge;
mod asm_nos;
mod asm_r5_hw;
mod composed_root;
mod elf_layout;
pub mod fastpath_image;
mod layout;
mod os_images;
mod r5_composed;
mod uefi_pe;
#[cfg(test)]
mod tests;

pub use asm_bridge::{assemble_nos4_trampoline, assemble_pvh_trampoline};
pub use composed_root::{
    build_pure_noble_os_composed_root_image, CompiledComposedRootOsImage,
    ComposedRootCalleePlacement,
};
pub use elf_layout::audit_pure_noble_os_pvh_elf;
pub use layout::*;
pub use os_images::{
    build_pure_noble_os_image, build_pure_noble_os_nos10_image, build_pure_noble_os_nos7_image,
    build_pure_noble_os_r5_hw_image, build_pure_noble_os_uefi_image,
    build_pure_noble_os_virtio_image, run_build_pure_noble_os, run_build_pure_noble_os_nos10,
    run_build_pure_noble_os_nos7, run_build_pure_noble_os_r5_hw, run_build_pure_noble_os_uefi,
    run_build_pure_noble_os_with_virtio,
};
pub use r5_composed::*;
pub use uefi_pe::{assemble_uefi_efi_main, audit_uefi_pe32_plus, emit_uefi_pe32_plus};

// ============================================================================
// Public Arguments, Receipts & Error Types
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildPureNobleOsArgs {
    pub output_path: PathBuf,
    pub nvme_queue_ssa: Option<PathBuf>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PureNobleOsCalleeSummary {
    pub name: String,
    pub fn_name: String,
    pub byte_len: usize,
    pub raw_text_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PureNobleOsBuildReceipt {
    pub status: String,
    pub built: bool,
    pub output_path: String,
    pub c_lines: usize,
    pub clang_invocations: usize,
    pub lld_invocations: usize,
    pub trampoline_bytes: usize,
    pub verified_noble_os_bytes: usize,
    pub verified_code_pct: f64,
    pub verified_kernels_count: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_size_bytes: usize,
    pub elf_blake3: String,
    pub pvh_phys32_entry_hex: String,
    pub kernel_entry_vaddr_hex: String,
    pub wx_enforced: bool,
    pub zero_wx_segments: bool,
    pub stack_guard_unmapped: bool,
    pub virtio_blk_driver_enabled: bool,
    pub virtio_net_mesh_enabled: bool,
    pub boot_rx_self_verify_enabled: bool,
    pub crypto_mesh_auth_enabled: bool,
    pub noble_core_policy_enabled: bool,
    pub code_over_wire_wx_enabled: bool,
    pub smp_sched_enabled: bool,
    #[serde(default)]
    pub nvme_driver_enabled: bool,
    #[serde(default)]
    pub gpu_framebuffer_enabled: bool,
    #[serde(default)]
    pub timer_irq_preemption_enabled: bool,
    pub idt_vectors: usize,
    pub callees: Vec<PureNobleOsCalleeSummary>,
}

/// Complete in-memory compiled Pure Noble OS image + metadata (before/after disk write).
#[derive(Clone, Debug)]
pub struct CompiledPureNobleOsImage {
    pub elf_bytes: Vec<u8>,
    pub trampoline_bytes: Vec<u8>,
    pub verified_kernel_bytes: Vec<u8>,
    pub net_frame_kernel_bytes: Option<Vec<u8>>,
    pub blk_ring_kernel_bytes: Option<Vec<u8>>,
    pub blake3_auth_kernel_bytes: Option<Vec<u8>>,
    pub cap_policy_kernel_bytes: Option<Vec<u8>>,
    pub smp_sched_kernel_bytes: Option<Vec<u8>>,
    pub aead_chacha_kernel_bytes: Option<Vec<u8>>,
    pub merkle_cafs_kernel_bytes: Option<Vec<u8>>,
    pub gossip_peer_kernel_bytes: Option<Vec<u8>>,
    pub nvme_queue_kernel_bytes: Option<Vec<u8>>,
    pub gpu_compositor_kernel_bytes: Option<Vec<u8>>,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_blake3: String,
    pub virtio_blk_driver_enabled: bool,
    pub virtio_net_mesh_enabled: bool,
    pub boot_rx_self_verify_enabled: bool,
    pub crypto_mesh_auth_enabled: bool,
    pub noble_core_policy_enabled: bool,
    pub code_over_wire_wx_enabled: bool,
    pub smp_sched_enabled: bool,
    pub nvme_driver_enabled: bool,
    pub gpu_framebuffer_enabled: bool,
    pub timer_irq_preemption_enabled: bool,
    pub idt_vectors: usize,
    pub callees: Vec<PureNobleOsCalleeSummary>,
}

