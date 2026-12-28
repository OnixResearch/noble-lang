#![forbid(unsafe_code)]
//! Step 2 Wave 2: Zero-Bypass Shipping PVH OS (`--r5-hw-composed`).

use noble_ssa::nssa_call_ir::{Blake3Hex, CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, CodeBodySubrange, SwLinkCalleeInput, SwLinkInputTable,
    UntrustedSwLinkSpec,
};
use noble_ssa::os_roles::{
    MailboxWordInvariant, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec, PermitKind,
    PermitProductionSpec, ProtectedRegionSpec, SuccessPredicate, SwImportId,
};
use serde::{Deserialize, Serialize};

use crate::x86_typed::{
    AluOp::*, BridgeCond, BridgeMem, CondCode::*, CtrlReg::*, DataSegReg::*, DispKind::*, Gpr::*,
    MemWidth::*, OsBridgeInst::*, PortIoWidth, ShiftOp::*, SibScale::*, StringOp::*, WordWidth::*,
};

use super::asm_bridge::{
    emit_nos4_com1_putc, emit_nos4_idt_stubs, emit_nos4_pci_helpers, emit_nos4_poweroff,
    nos4_idt_stub_delta, TrampolineAsm,
};
use super::composed_root::ComposedRootCalleePlacement;
use super::elf_layout::{
    emit_pvh_elf64_with_spec, write_u16_le, write_u32_le, write_u64_le, PvhElf64LayoutSpec,
};
use super::layout::*;
use super::{
    derive_sw_import_id_with_role_binding, BuildPureNobleOsArgs, SwImportRoleBinding,
    SwImportRolePolicy,
};
use crate::store_world_emit::compile_store_world_ssa_to_linked_elf;
use crate::store_world_regalloc::{
    compile_store_world_regalloc_ssa_with_link_table, RegallocCalleeAbiKind, RegallocEmitMode,
};

// ============================================================================
// 5. Step 2 Wave 2: Zero-Bypass Shipping PVH OS (`--r5-hw-composed`)
//    (`os_step_root_nvme_auth_exec` -> `os_cap_arena_exec` +
//     `os_gpu_compositor_auth_exec` + `os_nvme_boot_init_exec` +
//     `os_nvme_queue_v2_exec`)
// ============================================================================

/// Consumer-owned protected region specs + derived v2 `SwImportId`s for the 4 certified
/// Step 2 Wave 2 child leaves of `os_step_root_nvme_auth_exec`.
#[derive(Clone, Debug)]
pub struct R5ComposedRolePolicyBundle {
    pub cap_spec: ProtectedRegionSpec,
    pub gpu_spec: ProtectedRegionSpec,
    pub nvme_spec: ProtectedRegionSpec,
    pub cap_import_id: SwImportId,
    pub gpu_import_id: SwImportId,
    pub nvme_boot_init_import_id: SwImportId,
    pub nvme_queue_v2_import_id: SwImportId,
    pub role_policy: SwImportRolePolicy,
}

/// Default Step 2 Wave 2 `SwImportId` of `kernels/os/os_nvme_queue_v2.nssa` inside
/// `kernels/os/os_step_root_nvme_auth_v2.nssa`.
pub const R5C_DEFAULT_NVME_QUEUE_V2_IMPORT_ID_HEX: &str =
    "9e58b74d8cf7f87a5086d048ad1252c5d7ab582bb74cbcffe60fd85705c334cb";

/// Fixed caller & child offsets/limits inside the Step 2/3 `--r5-hw-composed` 16 KiB RX kernel window.
pub const R5C_ROOT_CALLER_LEN: usize = 2_966;
pub const R5C_CHILD0_BOOT_INIT_OFFSET: usize = 2_976;
pub const R5C_CHILD0_BOOT_INIT_LEN: usize = 569;
pub const R5C_CHILD1_CAP_ARENA_OFFSET: usize = 3_552;
pub const R5C_CHILD1_CAP_ARENA_LEN: usize = 3_088;
pub const R5C_CHILD2_GPU_AUTH_OFFSET: usize = 6_640;
pub const R5C_CHILD2_GPU_AUTH_LEN: usize = 4_072;
pub const R5C_CHILD3_NVME_QUEUE_OFFSET: usize = 10_720;
pub const R5C_CHILD3_NVME_QUEUE_VADDR: u64 =
    R5C_OS_STEP_VADDR + R5C_CHILD3_NVME_QUEUE_OFFSET as u64; // 0x0020_3880
pub const R5C_CHILD3_MAX_CODE_BYTES: usize = 4_096;
pub const R5C_CHILD3_MAX_STACK_BYTES: usize = 1_376;
pub const R5C_ROOT_MAX_STACK_BYTES: usize = 1_536;
pub const R5C_KERNEL_RX_WINDOW_BYTES: usize = R5C_RX_LOAD_SIZE - KERNEL_TEXT_OFFSET_IN_RX; // 16,384 B

pub(super) const R5C_INTER_FUNCTION_GAPS: [(usize, usize); 4] = [
    (R5C_ROOT_CALLER_LEN, R5C_CHILD0_BOOT_INIT_OFFSET),
    (
        R5C_CHILD0_BOOT_INIT_OFFSET + R5C_CHILD0_BOOT_INIT_LEN,
        R5C_CHILD1_CAP_ARENA_OFFSET,
    ),
    (
        R5C_CHILD1_CAP_ARENA_OFFSET + R5C_CHILD1_CAP_ARENA_LEN,
        R5C_CHILD2_GPU_AUTH_OFFSET,
    ),
    (
        R5C_CHILD2_GPU_AUTH_OFFSET + R5C_CHILD2_GPU_AUTH_LEN,
        R5C_CHILD3_NVME_QUEUE_OFFSET,
    ),
];

/// Build the strict consumer-owned [`SwImportRolePolicy`] and derive all 4 canonical v2
/// `SwImportId`s for the Step 2/3 shipping composed root (`os_step_root_nvme_auth_v2.nssa`),
/// parameterized over any candidate Child 3 NVMe queue `.nssa` source.
pub fn build_r5_composed_role_policy_bundle_with_nvme_ssa(
    nvme_queue_ssa: &str,
) -> Result<R5ComposedRolePolicyBundle, CallError> {
    use noble_ssa::os_roles::{
        check_os_node, CheckedNodeRoleKind, ExactImportCatalog, NodeRole, ParamRole,
        ProfileNodeRule,
    };

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let cap_prog = parse_store_world_ssa(OS_CAP_ARENA_SSA, &reg)?;
    let gpu_prog = parse_store_world_ssa(OS_GPU_COMPOSITOR_AUTH_SSA, &reg)?;
    let boot_init_prog = parse_store_world_ssa(OS_NVME_BOOT_INIT_SSA, &reg)?;
    let nvme_v2_prog = parse_store_world_ssa(nvme_queue_ssa, &reg)?;

    if nvme_v2_prog.arity() != 4 {
        return Err(CallError::new(
            "E_PURE_OS_CAND_ARITY",
            format!(
                "NVMe queue candidate `{}` arity {} != required 4",
                nvme_v2_prog.fn_name(),
                nvme_v2_prog.arity()
            ),
        ));
    }
    if !nvme_v2_prog.callees().is_empty()
        || !nvme_v2_prog.sw_callees().is_empty()
        || !nvme_v2_prog.sw_imports().is_empty()
    {
        return Err(CallError::new(
            "E_PURE_OS_CAND_CALLS",
            format!(
                "NVMe queue candidate `{}` must be a call-free Primitive leaf",
                nvme_v2_prog.fn_name()
            ),
        ));
    }
    let cand_pre = nvme_v2_prog.entry_pre();
    if !cand_pre.writable_const.contains(&(0, 4096))
        || !cand_pre.writable_const.contains(&(1, 128))
        || cand_pre.writable_const.len() != 2
        || !cand_pre.readable_const.is_empty()
    {
        return Err(CallError::new(
            "E_PURE_OS_CAND_PRE",
            format!(
                "NVMe queue candidate `{}` must declare exact `@pre writable_const 0 4096` and `@pre writable_const 1 128`",
                nvme_v2_prog.fn_name()
            ),
        ));
    }

    let cap_spec = ProtectedRegionSpec {
        region_id: "cap_arena".to_string(),
        authority_id: "cap_arena_authority".to_string(),
        byte_len: 2048,
        writable: true,
    };
    let gpu_spec = ProtectedRegionSpec {
        region_id: "gpu_disp".to_string(),
        authority_id: "gpu_compositor_authority".to_string(),
        byte_len: 4096,
        writable: true,
    };
    let nvme_spec = ProtectedRegionSpec {
        region_id: "nvme_state".to_string(),
        authority_id: "nvme_queue_authority".to_string(),
        byte_len: 4096,
        writable: true,
    };

    // Enforce `os_roles::check_os_node` on Candidate Child 3 as Primitive owning `nvme_state`.
    let nvme_cand_rule = ProfileNodeRule {
        node_name: nvme_v2_prog.fn_name().to_string(),
        role: NodeRole::Primitive {
            authority_id: "nvme_queue_authority".to_string(),
            exclusive_state_region: nvme_spec.clone(),
            allows_mmio_volatile: false,
            allowed_imports: Vec::new(),
            exported_permit_kind: None,
        },
        param_roles: vec![
            ParamRole::ProtectedRegion(nvme_spec.clone()),
            ParamRole::ScratchBuffer {
                len_bytes: 128,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };
    let empty_catalog = ExactImportCatalog::new();
    let checked_cand = check_os_node(&nvme_v2_prog, &nvme_cand_rule, &empty_catalog)
        .map_err(|e| CallError::new(e.code(), e.message().to_string()))?;
    if checked_cand.role_kind() != CheckedNodeRoleKind::Primitive {
        return Err(CallError::new(
            "E_PURE_OS_ROLE_POLICY",
            "NVMe queue candidate checked role is not Primitive",
        ));
    }

    let cap_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.cap_arena.check_op2_permit_producer".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(cap_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 64 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::ReturnValue {
            authority_id: "cap_arena_authority".to_string(),
            permit_kind: PermitKind::CapabilityGrant,
            success_pred: SuccessPredicate::ReturnEqZero,
            required_op_const: Some((2, 2)),
            required_mailbox_consts: vec![
                MailboxWordInvariant::exact(1, 16, 5),
                MailboxWordInvariant::in_range(1, 24, 1, 2),
            ],
            bound_request_arg_indices: vec![1],
        },
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![cap_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: vec![PermitKind::CapabilityGrant],
            consumed_permits: Vec::new(),
            required_authorities: vec!["cap_arena_authority".to_string()],
        },
    };

    let gpu_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.gpu.compositor.auth".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(gpu_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 64 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![gpu_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: Vec::new(),
            required_authorities: vec!["gpu_compositor_authority".to_string()],
        },
    };

    let boot_init_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.nvme.boot_init.event0_only".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(nvme_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 128 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![nvme_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: Vec::new(),
            required_authorities: vec!["nvme_queue_authority".to_string()],
        },
    };

    let mut role_policy = SwImportRolePolicy::strict();
    let cap_import_id = role_policy
        .bind_program(&cap_prog, cap_binding.clone())
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
    let (cap_check_id, _, _) = derive_sw_import_id_with_role_binding(&cap_prog, &cap_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
    if cap_import_id != cap_check_id {
        return Err(CallError::new(
            "E_PURE_OS_ROLE_POLICY",
            "derived cap_arena SwImportId mismatch",
        ));
    }

    let gpu_import_id = role_policy
        .bind_program(&gpu_prog, gpu_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
    let nvme_boot_init_import_id = role_policy
        .bind_program(&boot_init_prog, boot_init_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;

    let nvme_v2_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.nvme.queue.permit_consumer_arg3".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(nvme_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 128 },
            ParamContractKind::Scalar,
            ParamContractKind::AffinePermit {
                kind: PermitKind::CapabilityGrant,
            },
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: Some(PermitConsumptionSpec {
            permit_arg_idx: 3,
            required_kind: PermitKind::CapabilityGrant,
            required_authority_id: "cap_arena_authority".to_string(),
            required_authority_import_id: Some(cap_import_id),
            bound_request_arg_indices: vec![1],
        }),
        owned_effects: OwnedEffectSet {
            owned_regions: vec![nvme_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: vec![PermitKind::CapabilityGrant],
            required_authorities: vec!["cap_arena_authority".to_string()],
        },
    };
    let nvme_queue_v2_import_id = role_policy
        .bind_program(&nvme_v2_prog, nvme_v2_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;

    Ok(R5ComposedRolePolicyBundle {
        cap_spec,
        gpu_spec,
        nvme_spec,
        cap_import_id,
        gpu_import_id,
        nvme_boot_init_import_id,
        nvme_queue_v2_import_id,
        role_policy,
    })
}

/// Build the strict consumer-owned [`SwImportRolePolicy`] and derive all 4 canonical v2
/// `SwImportId`s for the Step 2 Wave 2 shipping composed root (`os_step_root_nvme_auth_v2.nssa`).
pub fn build_r5_composed_role_policy_bundle() -> Result<R5ComposedRolePolicyBundle, CallError> {
    build_r5_composed_role_policy_bundle_with_nvme_ssa(OS_NVME_QUEUE_V2_SSA)
}

/// Reconstruct `os_step_root_nvme_auth_v2.nssa` with ONLY Child 3's `SwImportId` substituted
/// to `nvme_import_id` (leaving all 14 call sites, indices, operands, and children 0..2 untouched).
pub fn render_r5_composed_root_ssa_for_nvme_import(
    nvme_import_id: SwImportId,
) -> Result<String, CallError> {
    let default_call =
        format!("call_sw @os_nvme_queue_v2_exec#{R5C_DEFAULT_NVME_QUEUE_V2_IMPORT_ID_HEX}(");
    let matches = OS_STEP_ROOT_NVME_AUTH_V2_SSA.matches(&default_call).count();
    if matches != 1 {
        return Err(CallError::new(
            "E_PURE_OS_ROOT_TEMPLATE",
            format!("expected exactly 1 Child 3 call_sw site in composed root template, found {matches}"),
        ));
    }
    let cand_hex = nvme_import_id.to_hex();
    if cand_hex == R5C_DEFAULT_NVME_QUEUE_V2_IMPORT_ID_HEX {
        return Ok(OS_STEP_ROOT_NVME_AUTH_V2_SSA.to_string());
    }
    let replacement = format!("call_sw @os_nvme_queue_v2_exec#{cand_hex}(");
    Ok(OS_STEP_ROOT_NVME_AUTH_V2_SSA.replacen(&default_call, &replacement, 1))
}

/// Compiled `CanonicalLinkedPcc` linked image for `os_step_root_nvme_auth_v2.nssa` + all 4
/// separately compiled certified children (`os_cap_arena_exec`, `os_gpu_compositor_auth_exec`,
/// `os_nvme_boot_init_exec`, and the bound Child 3 NVMe queue candidate).
#[derive(Clone, Debug)]
pub struct CompiledR5ComposedRootKernel {
    pub linked_text_bytes: Vec<u8>,
    pub caller_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub callees: Vec<ComposedRootCalleePlacement>,
    pub role_bundle: R5ComposedRolePolicyBundle,
}

pub(super) struct PreparedR5ComposedInputs {
    pub(super) role_bundle: R5ComposedRolePolicyBundle,
    pub(super) root_ssa: String,
    pub(super) link_table: SwLinkInputTable,
    pub(super) label_by_fn: std::collections::BTreeMap<String, String>,
    pub(super) cand_len: usize,
}

pub(super) fn prepare_r5_composed_inputs_with_nvme_ssa(
    nvme_queue_ssa: &str,
) -> Result<PreparedR5ComposedInputs, CallError> {
    use noble_ssa::nssa_store_world_ir::{
        compute_portable_store_world_prog_blake3, parse_store_world_ssa_with_exact_imports,
    };
    use noble_ssa::os_roles::{
        check_os_node, ArenaSubregion, ArenaSubregionKind, CheckedNodeRoleKind, EventDispatchSpec,
        ExactImportCatalog, NodeRole, ParamRole, ProfileNodeRule,
    };

    let role_bundle = build_r5_composed_role_policy_bundle_with_nvme_ssa(nvme_queue_ssa)?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut label_by_fn: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    let mut catalog = ExactImportCatalog::new();
    let mut cand_len: usize = 0;

    let children: [(&str, &str, SwImportId, bool); 4] = [
        (
            "os_cap_arena",
            OS_CAP_ARENA_SSA,
            role_bundle.cap_import_id,
            false,
        ),
        (
            "os_gpu_compositor_auth",
            OS_GPU_COMPOSITOR_AUTH_SSA,
            role_bundle.gpu_import_id,
            false,
        ),
        (
            "os_nvme_boot_init",
            OS_NVME_BOOT_INIT_SSA,
            role_bundle.nvme_boot_init_import_id,
            false,
        ),
        (
            "os_nvme_queue_v2",
            nvme_queue_ssa,
            role_bundle.nvme_queue_v2_import_id,
            true,
        ),
    ];

    for (module_label, src, import_id, is_cand) in children {
        let parsed = parse_store_world_ssa(src, &reg)?;
        let art = compile_store_world_ssa_to_linked_elf(src, None)?;
        if is_cand {
            if art.linked_text_bytes.is_empty()
                || art.linked_text_bytes.len() > R5C_CHILD3_MAX_CODE_BYTES
            {
                return Err(CallError::new(
                    "E_PURE_OS_CAND_CODE_SIZE",
                    format!(
                        "NVMe queue candidate `{}` compiled size {} B outside 1..={} B",
                        parsed.fn_name(),
                        art.linked_text_bytes.len(),
                        R5C_CHILD3_MAX_CODE_BYTES
                    ),
                ));
            }
            if art.linked_text_bytes.last() != Some(&0xC3) {
                return Err(CallError::new(
                    "E_PURE_OS_CAND_RET",
                    format!(
                        "NVMe queue candidate `{}` last byte is {:?}, required 0xC3 (ret)",
                        parsed.fn_name(),
                        art.linked_text_bytes.last()
                    ),
                ));
            }
            if art.static_stack_bound_bytes > R5C_CHILD3_MAX_STACK_BYTES {
                return Err(CallError::new(
                    "E_PURE_OS_CAND_STACK",
                    format!(
                        "NVMe queue candidate `{}` stack {} B exceeds max {} B",
                        parsed.fn_name(),
                        art.static_stack_bound_bytes,
                        R5C_CHILD3_MAX_STACK_BYTES
                    ),
                ));
            }
            cand_len = art.linked_text_bytes.len();
        }

        let p_b3 = compute_portable_store_world_prog_blake3(&parsed)?;
        let binding = role_bundle
            .role_policy
            .binding_for_portable_prog(&p_b3)
            .ok_or_else(|| {
                CallError::new(
                    "E_PURE_OS_ROLE_POLICY",
                    format!("missing SwImportRoleBinding for `{}`", parsed.fn_name()),
                )
            })?;
        let (recheck_id, contract, effects) =
            derive_sw_import_id_with_role_binding(&parsed, binding)
                .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
        if recheck_id != import_id {
            return Err(CallError::new(
                "E_PURE_OS_ROLE_POLICY",
                format!("SwImportId mismatch for `{}`", parsed.fn_name()),
            ));
        }
        catalog
            .register(parsed.fn_name(), &parsed, contract, effects)
            .map_err(|e| CallError::new(e.code(), e.message().to_string()))?;

        let import_b3 = Blake3Hex::parse(&import_id.to_hex())
            .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: art.linked_text_bytes,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_len as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: Some(import_b3),
        })?;
        label_by_fn.insert(parsed.fn_name().to_string(), module_label.to_string());
        link_table.register(link_in)?;
    }

    let root_ssa =
        render_r5_composed_root_ssa_for_nvme_import(role_bundle.nvme_queue_v2_import_id)?;
    let root_rule = ProfileNodeRule {
        node_name: "os_step_root_nvme_auth_exec".to_string(),
        role: NodeRole::Root {
            entry_event_dispatch: EventDispatchSpec {
                event_arg_idx: 2,
                required_event_ids: vec![0, 1, 2, 3],
            },
            allowed_imports: vec![
                role_bundle.cap_import_id,
                role_bundle.gpu_import_id,
                role_bundle.nvme_boot_init_import_id,
                role_bundle.nvme_queue_v2_import_id,
            ],
            required_services: vec![
                role_bundle.cap_import_id,
                role_bundle.gpu_import_id,
                role_bundle.nvme_boot_init_import_id,
                role_bundle.nvme_queue_v2_import_id,
            ],
        },
        param_roles: vec![
            ParamRole::WorldArena {
                len_bytes: 16384,
                subregions: vec![
                    ArenaSubregion {
                        start_offset: 0,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Protected(role_bundle.cap_spec.clone()),
                    },
                    ArenaSubregion {
                        start_offset: 2048,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Scratch { writable: true },
                    },
                    ArenaSubregion {
                        start_offset: 4096,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(role_bundle.gpu_spec.clone()),
                    },
                    ArenaSubregion {
                        start_offset: 8192,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(role_bundle.nvme_spec.clone()),
                    },
                ],
            },
            ParamRole::ScratchBuffer {
                len_bytes: 128,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };
    let root_prog = parse_store_world_ssa_with_exact_imports(&root_ssa, &reg, &catalog)?;
    let checked_root = check_os_node(&root_prog, &root_rule, &catalog)
        .map_err(|e| CallError::new(e.code(), e.message().to_string()))?;
    if checked_root.role_kind() != CheckedNodeRoleKind::Root
        || checked_root.consumed_permits().len() != 1
    {
        return Err(CallError::new(
            "E_PURE_OS_ROLE_POLICY",
            "reconstructed composed root failed Root role / single affine permit check",
        ));
    }

    Ok(PreparedR5ComposedInputs {
        role_bundle,
        root_ssa,
        link_table,
        label_by_fn,
        cand_len,
    })
}

/// Compile the 4 Step 2/3 certified child leaves (parameterized over Child 3 NVMe queue `.nssa`)
/// and link `os_step_root_nvme_auth_v2` strictly in `RegallocEmitMode::CanonicalLinkedPcc` via
/// consumer-owned v2 `SwImportId`s.
pub fn compile_r5_composed_root_kernel_with_nvme_ssa(
    os_step_vaddr: u64,
    nvme_queue_ssa: &str,
) -> Result<CompiledR5ComposedRootKernel, CallError> {
    let prep = prepare_r5_composed_inputs_with_nvme_ssa(nvme_queue_ssa)?;

    let canonical = compile_store_world_regalloc_ssa_with_link_table(
        &prep.root_ssa,
        None,
        &prep.link_table,
        RegallocCalleeAbiKind::StackStoreWorld,
        RegallocEmitMode::CanonicalLinkedPcc,
    )?;

    if canonical.caller_len != R5C_ROOT_CALLER_LEN {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_LAYOUT",
            format!(
                "expected composed root caller_len {}, got {}",
                R5C_ROOT_CALLER_LEN, canonical.caller_len
            ),
        ));
    }
    if canonical.static_stack_bound_bytes > R5C_ROOT_MAX_STACK_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_CAND_STACK",
            format!(
                "composed root static_stack_bound_bytes ({} B) exceeds ABI max {} B",
                canonical.static_stack_bound_bytes, R5C_ROOT_MAX_STACK_BYTES
            ),
        ));
    }
    if canonical.callees.len() != 4 {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_CALLEES",
            format!(
                "expected 4 linked callees in os_step_root_nvme_auth_exec, got {}",
                canonical.callees.len()
            ),
        ));
    }

    let expected_layout: [(usize, usize); 4] = [
        (R5C_CHILD0_BOOT_INIT_OFFSET, R5C_CHILD0_BOOT_INIT_LEN),
        (R5C_CHILD1_CAP_ARENA_OFFSET, R5C_CHILD1_CAP_ARENA_LEN),
        (R5C_CHILD2_GPU_AUTH_OFFSET, R5C_CHILD2_GPU_AUTH_LEN),
        (R5C_CHILD3_NVME_QUEUE_OFFSET, prep.cand_len),
    ];
    for (idx, (cw, &(exp_off, exp_len))) in canonical
        .callees
        .iter()
        .zip(expected_layout.iter())
        .enumerate()
    {
        if cw.target_offset != exp_off || cw.byte_len != exp_len {
            return Err(CallError::new(
                "E_PURE_OS_R5_COMPOSED_LAYOUT",
                format!(
                    "composed child[{idx}] `{}` placed at ({}, {} B) != expected ({exp_off}, {exp_len} B)",
                    cw.name, cw.target_offset, cw.byte_len
                ),
            ));
        }
    }

    // Verify ALL 4 inter-function gaps are exact 0xCC trap padding and Child 3 ends in 0xC3 (ret).
    for (gap_start, gap_end) in R5C_INTER_FUNCTION_GAPS {
        if !canonical.linked_text_bytes[gap_start..gap_end]
            .iter()
            .all(|&b| b == 0xCC)
        {
            return Err(CallError::new(
                "E_PURE_OS_R5_COMPOSED_PADDING",
                format!("inter-function gap [{gap_start}..{gap_end}) is not 100% 0xCC padding"),
            ));
        }
    }
    let expected_linked_len = R5C_CHILD3_NVME_QUEUE_OFFSET + prep.cand_len;
    if canonical.linked_text_bytes.len() != expected_linked_len
        || expected_linked_len > R5C_KERNEL_RX_WINDOW_BYTES
        || canonical.linked_text_bytes.last() != Some(&0xC3)
    {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_LAYOUT",
            format!(
                "linked root size {} B (expected {expected_linked_len} B <= {R5C_KERNEL_RX_WINDOW_BYTES} B) or non-0xC3 terminator",
                canonical.linked_text_bytes.len()
            ),
        ));
    }

    let mut callees = Vec::with_capacity(canonical.callees.len());
    for cw in &canonical.callees {
        let label = prep
            .label_by_fn
            .get(&cw.name)
            .cloned()
            .unwrap_or_else(|| cw.name.clone());
        callees.push(ComposedRootCalleePlacement {
            name: label,
            fn_name: cw.name.clone(),
            vaddr: os_step_vaddr + cw.target_offset as u64,
            target_offset_in_linked: cw.target_offset,
            byte_len: cw.byte_len,
            raw_text_blake3: cw.raw_text_blake3.clone(),
        });
    }

    Ok(CompiledR5ComposedRootKernel {
        linked_text_bytes: canonical.linked_text_bytes,
        caller_len: canonical.caller_len,
        frame_bytes: canonical.frame_bytes,
        static_stack_bound_bytes: canonical.static_stack_bound_bytes,
        raw_linked_text_blake3: canonical.raw_linked_text_blake3,
        linked_text_blake3: canonical.linked_text_blake3,
        callees,
        role_bundle: prep.role_bundle,
    })
}

/// Compile the 4 Step 2 Wave 2 certified child leaves and link `os_step_root_nvme_auth_v2.nssa`
/// strictly in `RegallocEmitMode::CanonicalLinkedPcc` via consumer-owned v2 `SwImportId`s.
pub fn compile_r5_composed_root_kernel(
    os_step_vaddr: u64,
) -> Result<CompiledR5ComposedRootKernel, CallError> {
    compile_r5_composed_root_kernel_with_nvme_ssa(os_step_vaddr, OS_NVME_QUEUE_V2_SSA)
}

// ----------------------------------------------------------------------------
// Fixed 4 KiB W^X Memory Map for `--r5-hw-composed` (Mirrored in Verus
// `crates/noble-pcc-core/src/pvh_pt_audit.rs::R5_COMPOSED_BOOT_LAYOUT`)
// ----------------------------------------------------------------------------

pub const R5C_RX_LOAD_PAGES: usize = 5; // Page 0 bridge + Pages 1..5 linked root (13,891 B)
pub const R5C_RX_LOAD_SIZE: usize = R5C_RX_LOAD_PAGES * PAGE_SIZE; // 20,480 B (0x5000)
pub const R5C_OS_STEP_VADDR: u64 = RX_LOAD_VADDR + PAGE_SIZE as u64; // 0x0020_1000
pub const R5C_RW_LOAD_VADDR: u64 = RX_LOAD_VADDR + R5C_RX_LOAD_SIZE as u64; // 0x0020_5000
pub const R5C_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + R5C_RX_LOAD_SIZE as u64; // 0x6000
pub const R5C_RW_LOAD_FILE_PAGES: usize = 5; // PML4, PDPT, PD, PT, GDT+IDT+strings
pub const R5C_RW_LOAD_FILESZ: usize = R5C_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 0x5000
pub const R5C_RW_LOAD_MEM_PAGES: usize = 26; // Pages 5..31
pub const R5C_RW_LOAD_MEMSZ: usize = R5C_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 0x1A000
pub const R5C_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + R5C_RX_LOAD_SIZE + R5C_RW_LOAD_FILESZ; // 0xB000

pub const R5C_PML4_VADDR: u64 = R5C_RW_LOAD_VADDR; // 0x0020_5000
pub const R5C_PDPT_VADDR: u64 = R5C_RW_LOAD_VADDR + PAGE_SIZE as u64; // 0x0020_6000
pub const R5C_PD_VADDR: u64 = R5C_RW_LOAD_VADDR + (2 * PAGE_SIZE) as u64; // 0x0020_7000
pub const R5C_PT_VADDR: u64 = R5C_RW_LOAD_VADDR + (3 * PAGE_SIZE) as u64; // 0x0020_8000
pub const R5C_GDT_IDT_VADDR: u64 = R5C_RW_LOAD_VADDR + (4 * PAGE_SIZE) as u64; // 0x0020_9000
pub const R5C_GDTR_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x18; // 0x0020_9018
pub const R5C_IDTR_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x28; // 0x0020_9028
pub const R5C_IDT_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x100; // 0x0020_9100
pub const R5C_STR_PAYLOAD_A_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x400; // 0x0020_9400
pub const R5C_STR_PAYLOAD_B_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x440; // 0x0020_9440
pub const R5C_STR_AUTH_OK_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x480; // 0x0020_9480
pub const R5C_STR_DENIED_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x4c0; // 0x0020_94C0
pub const R5C_STR_FAIL_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x500; // 0x0020_9500

pub const R5C_OS_WORLD_VADDR: u64 = R5C_RW_LOAD_VADDR + (5 * PAGE_SIZE) as u64; // 0x0020_A000 (4p)
pub const R5C_IO_BUF_VADDR: u64 = R5C_RW_LOAD_VADDR + (9 * PAGE_SIZE) as u64; // 0x0020_E000 (1p)
pub const R5C_BRIDGE_STATE_VADDR: u64 = R5C_RW_LOAD_VADDR + (10 * PAGE_SIZE) as u64; // 0x0020_F000 (1p)
pub const R5C_NVME_IOSQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (11 * PAGE_SIZE) as u64; // 0x0021_0000 (1p)
pub const R5C_NVME_IOCQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (12 * PAGE_SIZE) as u64; // 0x0021_1000 (1p)
pub const R5C_NVME_ASQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (13 * PAGE_SIZE) as u64; // 0x0021_2000 (1p)
pub const R5C_NVME_ACQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (14 * PAGE_SIZE) as u64; // 0x0021_3000 (1p)
pub const R5C_DMA_BUF0_VADDR: u64 = R5C_RW_LOAD_VADDR + (15 * PAGE_SIZE) as u64; // 0x0021_4000 (2p)
pub const R5C_MMIO_PT_POOL_VADDR: u64 = R5C_RW_LOAD_VADDR + (17 * PAGE_SIZE) as u64; // 0x0021_6000 (4p)
pub const R5C_MMIO_PT_POOL_END: u64 = R5C_RW_LOAD_VADDR + (21 * PAGE_SIZE) as u64; // 0x0021_A000
pub const R5C_STACK_GUARD_PAGE_IDX: usize = R5C_RX_LOAD_PAGES + 21; // Page 26 (0x0021_A000)
pub const R5C_STACK_GUARD_VADDR: u64 = R5C_RW_LOAD_VADDR + (21 * PAGE_SIZE) as u64; // 0x0021_A000 (P=0)
pub const R5C_STACK_VADDR: u64 = R5C_RW_LOAD_VADDR + (22 * PAGE_SIZE) as u64; // 0x0021_B000 (4p)
pub const R5C_STACK_TOP_VADDR: u64 = R5C_RW_LOAD_VADDR + (26 * PAGE_SIZE) as u64; // 0x0021_F000

pub(super) const R5C_ST_MMIO_PT_NEXT: i8 = 0x00;
pub(super) const R5C_ST_NVME_BAR0: i8 = 0x08;
pub(super) const R5C_ST_NVME_DB_STRIDE: i8 = 0x10;
pub(super) const R5C_ST_SAVED_CAP_SLOT: i8 = 0x18;
pub(super) const R5C_ST_SAVED_CAP_EPOCH: i8 = 0x20;

/// Distinctive authorized LBA 0 payload (written via `event=3, sub_op=1` before cap revocation).
pub const R5C_PAYLOAD_A_BYTES: &[u8] = b"NOBLE_AUTH_NVME_LBA0_OK_V2";
/// Distinctive forbidden payload (attempted via `event=3, sub_op=1` AFTER cap revocation; MUST NOT hit LBA 0!).
pub const R5C_PAYLOAD_B_BYTES: &[u8] = b"NOBLE_REVOKED_FORBIDDEN_PAYLOAD";

/// Complete in-memory compiled Step 2 Wave 2 `--r5-hw-composed` shipping PVH ELF64 image.
#[derive(Clone, Debug)]
pub struct CompiledR5ComposedOsImage {
    pub elf_bytes: Vec<u8>,
    pub bridge_bytes: Vec<u8>,
    pub pm32_boot_len: usize,
    pub runtime_loop_entry_vaddr: u64,
    pub os_step_vaddr: u64,
    pub linked_kernel_bytes: Vec<u8>,
    pub caller_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub total_exec_rx_bytes: u64,
    pub proven_body_union_bytes: u64,
    pub padding_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_blake3: String,
    pub callees: Vec<ComposedRootCalleePlacement>,
}

impl CompiledR5ComposedOsImage {
    /// Construct the exact [`crate::bridge_audit::ComposedNvmeBridgeSpec`] for this image
    /// so `crate::bridge_audit::audit_composed_nvme_bridge` audits every instruction and layout invariant.
    pub fn bridge_audit_spec(&self) -> crate::bridge_audit::ComposedNvmeBridgeSpec {
        use crate::bridge_audit::{ComposedNvmeBridgeSpec, VaddrRange};

        let mut admitted_nonroot_ranges = Vec::with_capacity(self.callees.len());
        let mut proven_body_ranges = Vec::with_capacity(1 + self.callees.len());
        proven_body_ranges.push(VaddrRange::new(self.os_step_vaddr, self.caller_len as u64));
        for c in &self.callees {
            let r = VaddrRange::new(c.vaddr, c.byte_len as u64);
            admitted_nonroot_ranges.push(r);
            proven_body_ranges.push(r);
        }

        ComposedNvmeBridgeSpec {
            bridge_rx_range: VaddrRange::new(RX_LOAD_VADDR, self.bridge_bytes.len() as u64),
            os_step_vaddr: self.os_step_vaddr,
            root_rx_range: VaddrRange::new(
                self.os_step_vaddr,
                self.linked_kernel_bytes.len() as u64,
            ),
            admitted_nonroot_ranges,
            proven_body_ranges,
            allow_int3_trap_padding: true,
            pml4_vaddr: R5C_PML4_VADDR,
            page_tables_range: VaddrRange::new(R5C_PML4_VADDR, (4 * PAGE_SIZE) as u64),
            gdt_idt_range: VaddrRange::new(R5C_GDT_IDT_VADDR, PAGE_SIZE as u64),
            mmio_pt_pool_range: VaddrRange::new(R5C_MMIO_PT_POOL_VADDR, (4 * PAGE_SIZE) as u64),
            stack_guard_range: VaddrRange::new(R5C_STACK_GUARD_VADDR, PAGE_SIZE as u64),
            stack_range: VaddrRange::new(R5C_STACK_VADDR, (4 * PAGE_SIZE) as u64),
            os_world_vaddr: R5C_OS_WORLD_VADDR,
            io_buf_vaddr: R5C_IO_BUF_VADDR,
            io_buf_len: PAGE_SIZE as u64,
            bridge_state_range: VaddrRange::new(R5C_BRIDGE_STATE_VADDR, PAGE_SIZE as u64),
            runtime_dma_ranges: vec![VaddrRange::new(R5C_DMA_BUF0_VADDR, (2 * PAGE_SIZE) as u64)],
            nvme_iosq_vaddr: R5C_NVME_IOSQ_VADDR,
            nvme_iocq_vaddr: R5C_NVME_IOCQ_VADDR,
            nvme_admin_queues_range: VaddrRange::new(R5C_NVME_ASQ_VADDR, (2 * PAGE_SIZE) as u64),
            runtime_loop_entry_vaddr: self.runtime_loop_entry_vaddr,
            state_off_nvme_bar0: R5C_ST_NVME_BAR0 as u64,
            state_off_nvme_db_stride: R5C_ST_NVME_DB_STRIDE as u64,
        }
    }
}

/// JSON build receipt emitted by `noble-lower build-pure-noble-os --r5-hw-composed --out <ELF>`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct R5ComposedOsBuildReceipt {
    pub schema: String,
    pub status: String,
    pub built: bool,
    pub output_path: String,
    pub elf_bytes: usize,
    pub elf_blake3: String,
    pub bridge_bytes: usize,
    pub pm32_boot_len: usize,
    pub runtime_loop_entry_vaddr_hex: String,
    pub os_step_vaddr_hex: String,
    pub pml4_vaddr_hex: String,
    pub stack_guard_vaddr_hex: String,
    pub stack_top_vaddr_hex: String,
    pub caller_len: usize,
    pub linked_kernel_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub total_exec_rx_bytes: u64,
    pub proven_body_union_bytes: u64,
    pub padding_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub wx_enforced: bool,
    pub zero_wx_segments: bool,
    pub stack_guard_unmapped: bool,
    pub callees: Vec<ComposedRootCalleePlacement>,
}

/// Emit compact `print_cstr(rsi = null_terminated_cstr)` calling `fn_com1_putc`.
pub(super) fn emit_r5c_print_cstr(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    let lp = a.pos();
    a.insts(&[
        StringInst {
            rep: false,
            op: Lods,
            width: U8,
        },
        TestRR {
            width: U8,
            lhs: Rax,
            rhs: Rax,
        },
    ])?;
    let jz_done = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jmp_rel8_to(lp)?;
    a.patch_rel8_here(jz_done)?;
    a.inst(Ret)?;
    Ok(fn_off)
}

/// Emit boot-only one-shot 2 MiB RW+NX MMIO mapper (`fn_map_mmio_2m(rdi = bar0_pa)`) with
/// explicit `pool_end` bounds check, `PS_2M`, `bts rax, 63` (`PTE_NX`), and safe CR3 reload.
pub(super) fn emit_r5c_map_mmio_2m(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rax,
            src: Rdi,
        },
        AluRaxImm32 {
            op: Band,
            imm32: 0xffe00000u32 as i32,
        },
        MovImm32Z {
            dst: R8,
            imm32: R5C_PML4_VADDR as u32,
        },
        MovImm8 {
            dst: R9,
            imm8: 0x27,
        },
    ])?;

    let lvl_loop = a.pos();
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rdx,
            src: Rax,
        },
        MovRR {
            width: U8,
            dst: Rcx,
            src: R9,
        },
        Shift64Cl { op: Shr, dst: Rdx },
        AluRI32 {
            is_64: false,
            op: Band,
            dst: Rdx,
            imm32: 0x1ff,
        },
        CmpR8Imm8 {
            lhs: R9,
            imm8: 0x15,
        },
    ])?;
    let je_pde = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::Sib {
                base: R8,
                idx: Rdx,
                scale: Scale8,
                disp: Zero,
            },
        },
        TestR8Imm8 { lhs: Rcx, imm8: 1 },
    ])?;
    let jnz_pres = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Ne))?;
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_MMIO_PT_NEXT),
            },
        },
        CmpRI32 {
            is_64: true,
            lhs: Rcx,
            imm32: (R5C_MMIO_PT_POOL_END as u32) as i32,
        },
    ])?;
    let jae_oom = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Uge))?;
    a.insts(&[
        AluMem32Imm32 {
            op: Add,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_MMIO_PT_NEXT),
            },
            imm32: 0x1000,
        },
        AluRI8 {
            width: W64,
            op: Bor,
            dst: Rcx,
            imm8: 3,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Sib {
                base: R8,
                idx: Rdx,
                scale: Scale8,
                disp: Zero,
            },
            src: Rcx,
        },
    ])?;
    a.patch_rel8_here(jnz_pres)?;
    a.insts(&[
        AluR16Imm16 {
            op: Band,
            dst: Rcx,
            imm16: 0xf000,
        },
        MovRR {
            width: U64,
            dst: R8,
            src: Rcx,
        },
        AluR8Imm8 {
            op: Sub,
            dst: R9,
            imm8: 9,
        },
    ])?;
    a.emit_jmp_rel8_to(lvl_loop)?;

    a.patch_rel8_here(je_pde)?;
    a.insts(&[
        AluAlImm8 {
            op: Bor,
            imm8: (PTE_PRESENT | PTE_WRITABLE | PTE_PWT_PCD | PTE_PS_2M) as u8,
        },
        Bts64Imm8 {
            dst: Rax,
            bit: 0x3f,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::Sib {
                base: R8,
                idx: Rdx,
                scale: Scale8,
                disp: Zero,
            },
            src: Rax,
        },
        MovFromCr { dst: Rax, cr: Cr3 },
        MovToCr { cr: Cr3, src: Rax },
        Ret,
    ])?;

    a.patch_rel8_here(jae_oom)?;
    let local_hlt = a.pos();
    a.insts(&[Cli, Hlt])?;
    a.emit_jmp_rel8_to(local_hlt)?;
    Ok(fn_off)
}

/// Emit boot-only PCI bus 0 NVMe scanner (`fn_pci_find_nvme() -> rax = 64-bit BAR0`).
/// Saves BAR0 in `[rbp + R5C_ST_NVME_BAR0]`. Pushes `rbx, r12` (stack-balanced).
pub(super) fn emit_r5c_pci_find_nvme(
    a: &mut TrampolineAsm,
    fn_pci_read32: usize,
    fn_pci_write32: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        PushReg(R12),
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rbx,
            src: Rbx,
        },
        MovImm32Z {
            dst: R12,
            imm32: 0x80000000,
        },
    ])?;

    let dev_loop = a.pos();
    a.inst(MovImm8 { dst: Rax, imm8: 0 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.inst(CmpRI8 {
        width: W32,
        lhs: Rax,
        imm8: -1,
    })?;
    let je_next = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;

    a.inst(MovImm8 { dst: Rax, imm8: 8 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        ShiftImm8 {
            is_64: false,
            op: Shr,
            dst: Rax,
            shamt: 8,
        },
        CmpEaxImm32(0x10802),
    ])?;
    let jne_next = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Enable PCI Memory Space + Bus Master (0x06)
    a.inst(MovImm8 { dst: Rax, imm8: 4 })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluRI8 {
            width: W32,
            op: Bor,
            dst: Rax,
            imm8: 6,
        },
        MovRR {
            width: U32,
            dst: Rdx,
            src: Rax,
        },
        MovImm8 { dst: Rax, imm8: 4 },
    ])?;
    a.emit_call_rel32_to(fn_pci_write32)?;

    // Read 64-bit BAR0 (reg 0x10 + 0x14)
    a.inst(MovImm8 {
        dst: Rax,
        imm8: 0x10,
    })?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        AluEaxImm32 {
            op: Band,
            imm32: -4096,
        },
        MovRR {
            width: U64,
            dst: Rbx,
            src: Rax,
        },
        MovImm8 {
            dst: Rax,
            imm8: 0x14,
        },
    ])?;
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.insts(&[
        ShiftImm8 {
            is_64: true,
            op: Shl,
            dst: Rax,
            shamt: 0x20,
        },
        AluRR {
            width: W64,
            op: Bor,
            dst: Rbx,
            src: Rax,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_BAR0),
            },
            src: Rbx,
        },
    ])?;
    let jmp_done = a.emit_jmp_rel32_placeholder()?;

    a.patch_call_rel32_here(je_next)?;
    a.patch_call_rel32_here(jne_next)?;
    a.inst(AluR16Imm16 {
        op: Add,
        dst: R12,
        imm16: 0x0800,
    })?;
    a.emit_jcc_rel32_to(BridgeCond::Cond(Ne), dev_loop)?;

    a.patch_call_rel32_here(jmp_done)?;
    a.insts(&[
        MovRR {
            width: U64,
            dst: Rax,
            src: Rbx,
        },
        PopReg(R12),
        PopReg(Rbx),
        Ret,
    ])?;
    Ok(fn_off)
}

/// Emit boot-only NVMe 1.4 Admin SQ0/CQ0 initialization creating I/O CQ1 + I/O SQ1.
/// Performs ZERO writes to `os_world` (delegated strictly to `os_nvme_boot_init_exec` via `event=0`).
pub(super) fn emit_r5c_nvme_admin_init(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.insts(&[
        PushReg(Rbx),
        LoadMem {
            width: U64,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_BAR0),
            },
        },
    ])?;

    // Read CAP (+0x00), compute doorbell stride = 4 << ((CAP >> 32) & 0xF)
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Zero,
            },
        },
        ShiftImm8 {
            is_64: true,
            op: Shr,
            dst: Rax,
            shamt: 0x20,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rax,
            imm8: 15,
        },
        MovRR {
            width: U8,
            dst: Rcx,
            src: Rax,
        },
        MovImm32Z { dst: Rax, imm32: 4 },
        Shift64Cl { op: Shl, dst: Rax },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_DB_STRIDE),
            },
            src: Rax,
        },
    ])?;

    // Disable NVMe controller: CC (+0x14) = 0, wait CSTS (+0x1C).RDY == 0
    a.inst(StoreMemImm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(20),
        },
        imm32: 0,
    })?;
    let wait_rdy0 = a.pos();
    a.inst(TestMem32Imm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(28),
        },
        imm32: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Ne), wait_rdy0)?;

    // Configure AQA (+0x24) = 0x000F_000F (16 entries), ASQ (+0x28), ACQ (+0x30)
    a.insts(&[
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(36),
            },
            imm32: 0x000f000f,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5C_NVME_ASQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(40),
            },
            src: Rax,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5C_NVME_ACQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp8(48),
            },
            src: Rax,
        },
    ])?;

    // Enable NVMe controller: CC (+0x14) = 0x0046_0001 (IOCQES=4, IOSQES=6, EN=1), wait CSTS.RDY == 1
    a.inst(StoreMemImm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(20),
        },
        imm32: 0x00460001,
    })?;
    let wait_rdy1 = a.pos();
    a.inst(TestMem32Imm32 {
        mem: BridgeMem::BaseDisp {
            base: Rbx,
            disp: Disp8(28),
        },
        imm32: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), wait_rdy1)?;

    // Admin Cmd 1: Create I/O CQ (qid=1, qsize=15, PC=1, PRP1=R5C_NVME_IOCQ_VADDR)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_NVME_ASQ_VADDR as u32,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 0x00010005,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5C_NVME_IOCQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            src: Rax,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(40),
            },
            imm32: 0x000f0001,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(44),
            },
            imm32: 1,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp32(0x1000),
            },
            imm32: 1,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: (R5C_NVME_ACQ_VADDR + 14) as u32,
        },
    ])?;
    let wait_acq0 = a.pos();
    a.inst(TestMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Zero,
        },
        imm8: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), wait_acq0)?;
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_DB_STRIDE),
            },
        },
        StoreMemImm32 {
            mem: BridgeMem::Sib {
                base: Rbx,
                idx: Rcx,
                scale: Scale1,
                disp: Disp32(0x1000),
            },
            imm32: 1,
        },
    ])?;

    // Admin Cmd 2: Create I/O SQ (qid=1, qsize=15, cqid=1, PC=1, PRP1=R5C_NVME_IOSQ_VADDR)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: (R5C_NVME_ASQ_VADDR + 64) as u32,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Zero,
            },
            imm32: 0x00020001,
        },
        MovImm32Z {
            dst: Rax,
            imm32: R5C_NVME_IOSQ_VADDR as u32,
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(24),
            },
            src: Rax,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(40),
            },
            imm32: 0x000f0001,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rdi,
                disp: Disp8(44),
            },
            imm32: 0x00010001,
        },
        StoreMemImm32 {
            mem: BridgeMem::BaseDisp {
                base: Rbx,
                disp: Disp32(0x1000),
            },
            imm32: 2,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: (R5C_NVME_ACQ_VADDR + 30) as u32,
        },
    ])?;
    let wait_acq1 = a.pos();
    a.inst(TestMem8Imm8 {
        mem: BridgeMem::BaseDisp {
            base: Rsi,
            disp: Zero,
        },
        imm8: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), wait_acq1)?;
    a.insts(&[
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_DB_STRIDE),
            },
        },
        StoreMemImm32 {
            mem: BridgeMem::Sib {
                base: Rbx,
                idx: Rcx,
                scale: Scale1,
                disp: Disp32(0x1000),
            },
            imm32: 2,
        },
    ])?;

    a.insts(&[PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

/// Emit frozen runtime NVMe SUBMIT + CQ1 POLL helper (`fn_nvme_exec_io() -> rax`).
///
/// Assumes caller has populated `io_buf[0]=slot, [8]=epoch, [32..72)=(opcode,nsid,slba,nlb,prp1)`.
/// Satisfies every check of `crate::bridge_audit::audit_composed_nvme_bridge`:
/// - Calls ONLY `R5C_OS_STEP_VADDR` (`os_step_root_nvme_auth_exec`) with exact `rdi=os_world, rsi=io_buf`.
/// - 64-bit `test rax, rax; jnz` skips SQE copy, SQ1 doorbell, and POLL on any non-zero SUBMIT rc.
/// - Strictly on `rax == 0`: loads `[io_buf + 112]` (`new_tail`), copies exact 64B SQE via `rep movsq`,
///   rings SQ1 doorbell ONCE.
/// - POLL copies exact 16B CQE ingress (`movsq; movsq`), calls `os_step(event=3, sub_op=2)`, and rings
///   CQ1 doorbell strictly on `rax == 0 || rax == -96` (loops on `1`, exits without doorbell on `-30`).
pub(super) fn emit_r5c_nvme_exec_io(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.inst(PushReg(Rbx))?;

    // --- SUBMIT TX ---
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        MovImm32Z { dst: Rdx, imm32: 3 },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(24),
            },
            imm32: 1,
        },
    ])?;
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_done = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?; // skip SQE copy, SQ1 DB, and POLL on != 0!

    // Strictly on rax == 0:
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        LoadMem {
            width: U32,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(112),
            },
        },
        MovRR {
            width: U32,
            dst: Rax,
            src: Rbx,
        },
        AluRI8 {
            width: W32,
            op: Sub,
            dst: Rax,
            imm8: 1,
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rax,
            imm8: 15,
        },
        ShiftImm8 {
            is_64: false,
            op: Shl,
            dst: Rax,
            shamt: 6,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Disp32(((R5C_OS_WORLD_VADDR + 8192 + 64) as u32) as i32),
            },
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Disp32((R5C_NVME_IOSQ_VADDR as u32) as i32),
            },
        },
        MovImm32Z { dst: Rcx, imm32: 8 },
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        LoadMem {
            width: U64,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_BAR0),
            },
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_DB_STRIDE),
            },
        },
        Lea {
            is_64: true,
            dst: Rdx,
            mem: BridgeMem::Sib {
                base: Rdx,
                idx: Rcx,
                scale: Scale2,
                disp: Disp32(0x1000),
            },
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            src: Rbx,
        },
    ])?;

    // --- CQ1 POLL & ACK TX ---
    let poll_loop = a.pos();
    a.insts(&[
        MovImm32Z {
            dst: Rax,
            imm32: R5C_OS_WORLD_VADDR as u32,
        },
        LoadMem {
            width: U32,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Disp32(8192 + 16),
            },
        },
        AluRI8 {
            width: W32,
            op: Band,
            dst: Rax,
            imm8: 15,
        },
        ShiftImm8 {
            is_64: false,
            op: Shl,
            dst: Rax,
            shamt: 4,
        },
        Lea {
            is_64: true,
            dst: Rsi,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Disp32((R5C_NVME_IOCQ_VADDR as u32) as i32),
            },
        },
        Lea {
            is_64: true,
            dst: Rdi,
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Disp32(((R5C_OS_WORLD_VADDR + 8192 + 1088) as u32) as i32),
            },
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U64,
        },
        StringInst {
            rep: false,
            op: Movs,
            width: U64,
        },
    ])?;

    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        MovImm32Z { dst: Rdx, imm32: 3 },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(24),
            },
            imm32: 2,
        },
    ])?;
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;

    // Ring CQ1 doorbell STRICTLY on rax == 0 || rax == -96 (NEVER 1 or -30)!
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jz_ack = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: -96,
    })?;
    let je_ack_neg96 = a.emit_jcc_rel8_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: 1,
    })?;
    a.emit_jcc_rel8_to(BridgeCond::Cond(Eq), poll_loop)?;
    let jmp_poll_done = a.emit_jmp_rel8_placeholder()?;

    a.patch_rel8_here(jz_ack)?;
    a.patch_rel8_here(je_ack_neg96)?;
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        LoadMem {
            width: U32,
            dst: Rbx,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(104),
            },
        },
        LoadMem {
            width: U64,
            dst: Rdx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_BAR0),
            },
        },
        LoadMem {
            width: U64,
            dst: Rcx,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_NVME_DB_STRIDE),
            },
        },
        Lea {
            is_64: true,
            dst: Rcx,
            mem: BridgeMem::Sib {
                base: Rcx,
                idx: Rcx,
                scale: Scale2,
                disp: Zero,
            },
        },
        Lea {
            is_64: true,
            dst: Rdx,
            mem: BridgeMem::Sib {
                base: Rdx,
                idx: Rcx,
                scale: Scale1,
                disp: Disp32(0x1000),
            },
        },
        StoreMem {
            width: U32,
            mem: BridgeMem::BaseDisp {
                base: Rdx,
                disp: Zero,
            },
            src: Rbx,
        },
    ])?;

    a.patch_call_rel32_here(jnz_done)?;
    a.patch_rel8_here(jmp_poll_done)?;
    a.insts(&[PopReg(Rbx), Ret])?;
    Ok(fn_off)
}

/// Assemble the complete Step 2 Wave 2 (`--r5-hw-composed`) zero-bypass PVH bridge.
/// Returns `(bridge_bytes, pm32_boot_len, runtime_loop_entry_vaddr, idt_stubs_off)`.
pub(super) fn assemble_r5_composed_pvh_bridge() -> Result<(Vec<u8>, usize, u64, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(2_048);

    // 1. PM32 Boot Prefix (`0x0020_0000..mode64_entry`)
    a.emit_pvh_pm32_entry(R5C_PML4_VADDR as u32, R5C_GDTR_VADDR as u32)?;
    let pm32_boot_len = a.pos();

    // 2. Mode64 Boot Prologue (stack, segs, IDT, zero BSS below guard, rbp=bridge_state, MMIO cursor, COM1)
    a.insts(&[
        MovImm32Z {
            dst: Rsp,
            imm32: R5C_STACK_TOP_VADDR as u32,
        },
        PushImm8(16),
        PopReg(Rax),
        MovSegFromReg { seg: Ds, src: Rax },
        MovSegFromReg { seg: Es, src: Rax },
        MovSegFromReg { seg: Ss, src: Rax },
        MovImm32Z {
            dst: Rax,
            imm32: R5C_IDTR_VADDR as u32,
        },
        LidtMem {
            mem: BridgeMem::BaseDisp {
                base: Rax,
                disp: Zero,
            },
        },
    ])?;

    // Zero BSS strictly below unmapped stack guard (`0x0020_A000..0x0021_A000` = 16 pages = 8,192 qwords)
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: ((R5C_STACK_GUARD_VADDR - R5C_OS_WORLD_VADDR) / 8) as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StringInst {
            rep: true,
            op: Stos,
            width: U64,
        },
    ])?;

    // Pin `rbp = R5C_BRIDGE_STATE_VADDR` (preserved across every certified call!)
    a.inst(MovImm32Z {
        dst: Rbp,
        imm32: R5C_BRIDGE_STATE_VADDR as u32,
    })?;
    // Init MMIO PT pool bump cursor at `[rbp + 0]`
    a.inst(StoreMemImm64S {
        mem: BridgeMem::BaseDisp {
            base: Rbp,
            disp: Disp8(R5C_ST_MMIO_PT_NEXT),
        },
        imm32: (R5C_MMIO_PT_POOL_VADDR as u32) as i32,
    })?;

    // COM1 init (115200 8N1 polling)
    a.inst(MovImm16 {
        dst: Rdx,
        imm16: 0x03f9,
    })?;
    for (dl, val) in [
        (0xf9u8, 0x00u8),
        (0xfb, 0x80),
        (0xf8, 0x01),
        (0xf9, 0x00),
        (0xfb, 0x03),
        (0xfa, 0xc7),
        (0xfc, 0x03),
    ] {
        a.insts(&[
            MovImm8 { dst: Rdx, imm8: dl },
            MovImm8 {
                dst: Rax,
                imm8: val,
            },
            OutDx {
                width: PortIoWidth::U8,
            },
        ])?;
    }

    // Boot-only PCIe NVMe discovery -> direct top-level boot call to `fn_map_mmio_2m` -> Admin SQ0/CQ0 init
    let boot_call_find_nvme = a.emit_call_rel32_placeholder()?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let boot_jz_no_nvme = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Eq))?;
    a.inst(MovRR {
        width: U64,
        dst: Rdi,
        src: Rax,
    })?;
    let boot_call_map_mmio = a.emit_call_rel32_placeholder()?;
    let boot_call_admin_init = a.emit_call_rel32_placeholder()?;

    // 3. Runtime Loop Entry (strict one-way boundary; boot helpers above are UNREACHABLE below!)
    let runtime_loop_entry_vaddr = RX_LOAD_VADDR + a.pos() as u64;

    // Step 3.1: Boot Init (`event = 0, arg = 2048`) via `os_step_root_nvme_auth_exec`
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_OS_WORLD_VADDR as u32,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rdx,
            src: Rdx,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000800,
        },
    ])?;
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_fail_boot = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Step 3.2: Mint BLK RW Capability (`event = 1, sub_op = 1, scheme = 5, rights = 3`)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(24),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(32),
            },
            imm32: 5,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(40),
            },
            imm32: 3,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_OS_WORLD_VADDR as u32,
        },
        MovImm32Z { dst: Rdx, imm32: 1 },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_fail_mint = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    // Save minted (slot, epoch) into bridge_state[+0x18, +0x20]
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(96),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_SLOT),
            },
            src: Rax,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(104),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_EPOCH),
            },
            src: Rax,
        },
    ])?;

    // Step 3.3: Authorized WRITE of Payload A to LBA 0 via frozen `fn_nvme_exec_io`
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_DMA_BUF0_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000040,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StringInst {
            rep: true,
            op: Stos,
            width: U64,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_STR_PAYLOAD_A_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_DMA_BUF0_VADDR as u32,
        },
        MovImm32Z { dst: Rcx, imm32: 8 },
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
    ])?;
    // Populate io_buf for SUBMIT WRITE LBA 0
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_SLOT),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            src: Rax,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_EPOCH),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            src: Rax,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(32),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(40),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(48),
            },
            imm32: 0,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(56),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(64),
            },
            imm32: (R5C_DMA_BUF0_VADDR as u32) as i32,
        },
    ])?;
    let rt_call_nvme_a = a.emit_call_rel32_placeholder()?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_fail_write_a = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: R5C_STR_AUTH_OK_VADDR as u32,
    })?;
    let rt_call_print_ok = a.emit_call_rel32_placeholder()?;

    // Step 3.4: Actual Capability Revocation (`event = 1, sub_op = 4` REVOKE)
    a.insts(&[
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_SLOT),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            src: Rax,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_EPOCH),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            src: Rax,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(24),
            },
            imm32: 4,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_OS_WORLD_VADDR as u32,
        },
        MovImm32Z { dst: Rdx, imm32: 1 },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rcx,
            src: Rcx,
        },
    ])?;
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.inst(TestRR {
        width: U64,
        lhs: Rax,
        rhs: Rax,
    })?;
    let jnz_fail_revoke = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;

    // Step 3.5: Attempted WRITE of different Payload B to LBA 0 using revoked cap -> MUST return -30!
    a.insts(&[
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_DMA_BUF0_VADDR as u32,
        },
        MovImm32Z {
            dst: Rcx,
            imm32: 0x00000040,
        },
        AluRR {
            width: W32,
            op: Bxor,
            dst: Rax,
            src: Rax,
        },
        StringInst {
            rep: true,
            op: Stos,
            width: U64,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_STR_PAYLOAD_B_VADDR as u32,
        },
        MovImm32Z {
            dst: Rdi,
            imm32: R5C_DMA_BUF0_VADDR as u32,
        },
        MovImm32Z { dst: Rcx, imm32: 8 },
        StringInst {
            rep: true,
            op: Movs,
            width: U64,
        },
        MovImm32Z {
            dst: Rsi,
            imm32: R5C_IO_BUF_VADDR as u32,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_SLOT),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Zero,
            },
            src: Rax,
        },
        LoadMem {
            width: U64,
            dst: Rax,
            mem: BridgeMem::BaseDisp {
                base: Rbp,
                disp: Disp8(R5C_ST_SAVED_CAP_EPOCH),
            },
        },
        StoreMem {
            width: U64,
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(8),
            },
            src: Rax,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(32),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(40),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(48),
            },
            imm32: 0,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(56),
            },
            imm32: 1,
        },
        StoreMemImm64S {
            mem: BridgeMem::BaseDisp {
                base: Rsi,
                disp: Disp8(64),
            },
            imm32: (R5C_DMA_BUF0_VADDR as u32) as i32,
        },
    ])?;
    let rt_call_nvme_b = a.emit_call_rel32_placeholder()?;
    a.inst(CmpRI8 {
        width: W64,
        lhs: Rax,
        imm8: -30,
    })?;
    let jne_fail_denied = a.emit_jcc_rel32_placeholder(BridgeCond::Cond(Ne))?;
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: R5C_STR_DENIED_VADDR as u32,
    })?;
    let rt_call_print_denied = a.emit_call_rel32_placeholder()?;
    let rt_jmp_poweroff_ok = a.emit_jmp_rel32_placeholder()?;

    // Runtime failure path: print marker and power off cleanly
    let rt_fail_label = a.pos();
    a.inst(MovImm32Z {
        dst: Rsi,
        imm32: R5C_STR_FAIL_VADDR as u32,
    })?;
    let rt_call_print_fail = a.emit_call_rel32_placeholder()?;
    let rt_jmp_poweroff_fail = a.emit_jmp_rel32_placeholder()?;

    // 4. Helpers (placed cleanly after runtime terminal poweroff jumps!)
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_print_cstr = emit_r5c_print_cstr(&mut a, fn_com1_putc)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let fn_pci_find_nvme = emit_r5c_pci_find_nvme(&mut a, fn_pci_read32, fn_pci_write32)?;
    let fn_map_mmio = emit_r5c_map_mmio_2m(&mut a)?;
    let fn_nvme_admin_init = emit_r5c_nvme_admin_init(&mut a)?;
    let fn_nvme_exec_io = emit_r5c_nvme_exec_io(&mut a)?;

    // Patch forward jumps & calls
    a.patch_call_rel32_to(boot_call_find_nvme, fn_pci_find_nvme)?;
    a.patch_call_rel32_to(boot_jz_no_nvme, fn_poweroff)?;
    a.patch_call_rel32_to(boot_call_map_mmio, fn_map_mmio)?;
    a.patch_call_rel32_to(boot_call_admin_init, fn_nvme_admin_init)?;

    a.patch_call_rel32_to(jnz_fail_boot, rt_fail_label)?;
    a.patch_call_rel32_to(jnz_fail_mint, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_nvme_a, fn_nvme_exec_io)?;
    a.patch_call_rel32_to(jnz_fail_write_a, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_print_ok, fn_print_cstr)?;
    a.patch_call_rel32_to(jnz_fail_revoke, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_nvme_b, fn_nvme_exec_io)?;
    a.patch_call_rel32_to(jne_fail_denied, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_print_denied, fn_print_cstr)?;
    a.patch_call_rel32_to(rt_jmp_poweroff_ok, fn_poweroff)?;
    a.patch_call_rel32_to(rt_call_print_fail, fn_print_cstr)?;
    a.patch_call_rel32_to(rt_jmp_poweroff_fail, fn_poweroff)?;

    // Hard overlap refusal before Page 0 PVH note at 0x0020_0F00 (3,840 B)!
    if a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "r5-hw-composed bridge size {} exceeds Page 0 PVH note offset {}",
                a.code.len(),
                PVH_NOTE_OFFSET_IN_RX
            ),
        ));
    }

    Ok((
        a.code,
        pm32_boot_len,
        runtime_loop_entry_vaddr,
        idt_stubs_off,
    ))
}

pub(super) fn populate_r5_composed_wx_page_tables_gdt_idt(
    rw_segment: &mut [u8],
    idt_stubs_off: usize,
) {
    debug_assert_eq!(rw_segment.len(), R5C_RW_LOAD_FILESZ);

    // Page 0: PML4 -> PDPT
    write_u64_le(rw_segment, 0, R5C_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);
    // Page 1: PDPT -> PD
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        R5C_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );
    // Page 2: PD (0..2 MiB RW+NX 2 MiB; 2..4 MiB -> 4 KiB PT)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        R5C_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3: 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..5: strict hardware R+X (P=1, RW=0, NX=0)
    for i in 0..R5C_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 5..26: strict hardware R+W+NX (P=1, RW=1, NX=1)
    for i in R5C_RX_LOAD_PAGES..R5C_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 26 (0x0021_A000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + R5C_STACK_GUARD_PAGE_IDX * 8, 0);
    // Pages 27..31 (0x0021_B000..0x0021_F000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (R5C_STACK_GUARD_PAGE_IDX + 1)..(R5C_RX_LOAD_PAGES + R5C_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4: GDT + GDTR + IDTR + 32-vector 64-bit IDT + read-only strings & payloads
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, R5C_GDT_IDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, R5C_IDT_VADDR);

    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Read-only static strings & payloads at +0x400..+0x540
    rw_segment[gdt_off + 0x400..gdt_off + 0x400 + R5C_PAYLOAD_A_BYTES.len()]
        .copy_from_slice(R5C_PAYLOAD_A_BYTES);
    rw_segment[gdt_off + 0x440..gdt_off + 0x440 + R5C_PAYLOAD_B_BYTES.len()]
        .copy_from_slice(R5C_PAYLOAD_B_BYTES);
    let s_ok = b"AUTH_NVME_WRITE_OK\n\0";
    rw_segment[gdt_off + 0x480..gdt_off + 0x480 + s_ok.len()].copy_from_slice(s_ok);
    let s_denied = b"UNAUTH_NVME_DENIED\n\0";
    rw_segment[gdt_off + 0x4c0..gdt_off + 0x4c0 + s_denied.len()].copy_from_slice(s_denied);
    let s_fail = b"R5_COMPOSED_FAIL\n\0";
    rw_segment[gdt_off + 0x500..gdt_off + 0x500 + s_fail.len()].copy_from_slice(s_fail);
}

pub(super) fn emit_r5_composed_pvh_elf64(
    bridge: &[u8],
    linked_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<Vec<u8>, CallError> {
    if bridge.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "r5-hw-composed bridge overlaps PVH note at 0x0020_0F00",
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + linked_kernel.len() > R5C_RX_LOAD_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "r5-hw-composed linked kernel ({} B) overflows PT_LOAD[0] ({} B)",
                linked_kernel.len(),
                R5C_RX_LOAD_SIZE - KERNEL_TEXT_OFFSET_IN_RX
            ),
        ));
    }

    Ok(emit_pvh_elf64_with_spec(
        &PvhElf64LayoutSpec {
            elf_total_bytes: R5C_ELF_TOTAL_BYTES,
            rx_load_size: R5C_RX_LOAD_SIZE,
            rw_load_file_offset: R5C_RW_LOAD_FILE_OFFSET,
            rw_load_vaddr: R5C_RW_LOAD_VADDR,
            rw_load_filesz: R5C_RW_LOAD_FILESZ,
            rw_load_memsz: R5C_RW_LOAD_MEMSZ,
            entry_bridge: bridge,
            rx_payloads: &[(KERNEL_TEXT_OFFSET_IN_RX, linked_kernel)],
        },
        |rw| populate_r5_composed_wx_page_tables_gdt_idt(rw, idt_stubs_off),
    ))
}

/// Build the complete Step 2/3 `--r5-hw-composed` zero-bypass PVH ELF64 shipping candidate
/// parameterized over any candidate Child 3 NVMe queue `.nssa` source, verifying exact `0xCC`
/// inter-function + trailing padding and `crate::bridge_audit::audit_composed_nvme_bridge`.
pub fn build_pure_noble_os_r5_composed_image_with_nvme_ssa(
    nvme_queue_ssa: &str,
) -> Result<CompiledR5ComposedOsImage, CallError> {
    let compiled =
        compile_r5_composed_root_kernel_with_nvme_ssa(R5C_OS_STEP_VADDR, nvme_queue_ssa)?;
    let (bridge_bytes, pm32_boot_len, runtime_loop_entry_vaddr, idt_stubs_off) =
        assemble_r5_composed_pvh_bridge()?;
    let elf_bytes =
        emit_r5_composed_pvh_elf64(&bridge_bytes, &compiled.linked_text_bytes, idt_stubs_off)?;

    // Explicitly verify ALL inter-function gaps AND ALL trailing RX bytes
    // `[10368 + cand_len .. 16384)` are exact `0xCC` in the emitted ELF so `noble-pcc` can
    // deterministically extract exact `cand_bytes` ending in `0xC3` with zero caller length hint.
    let kern_file_off = RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX;
    let kern_window = &elf_bytes[kern_file_off..kern_file_off + R5C_KERNEL_RX_WINDOW_BYTES];
    for (gap_start, gap_end) in R5C_INTER_FUNCTION_GAPS {
        if !kern_window[gap_start..gap_end].iter().all(|&b| b == 0xCC) {
            return Err(CallError::new(
                "E_PURE_OS_R5_COMPOSED_PADDING",
                format!("ELF inter-function gap [{gap_start}..{gap_end}) is not 0xCC"),
            ));
        }
    }
    let linked_end = compiled.linked_text_bytes.len();
    if linked_end == 0
        || kern_window[linked_end - 1] != 0xC3
        || !kern_window[linked_end..R5C_KERNEL_RX_WINDOW_BYTES]
            .iter()
            .all(|&b| b == 0xCC)
    {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_PADDING",
            format!(
                "ELF trailing RX window [{linked_end}..{R5C_KERNEL_RX_WINDOW_BYTES}) is not exact 0xCC after 0xC3"
            ),
        ));
    }

    let total_exec_rx_bytes = R5C_RX_LOAD_SIZE as u64;
    let proven_body_union_bytes: u64 = (compiled.caller_len as u64)
        + compiled
            .callees
            .iter()
            .map(|c| c.byte_len as u64)
            .sum::<u64>();
    let padding_bytes = total_exec_rx_bytes
        .saturating_sub(bridge_bytes.len() as u64)
        .saturating_sub(proven_body_union_bytes);
    let unverified_rx_bytes = total_exec_rx_bytes.saturating_sub(proven_body_union_bytes);
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    let img = CompiledR5ComposedOsImage {
        elf_bytes,
        bridge_bytes,
        pm32_boot_len,
        runtime_loop_entry_vaddr,
        os_step_vaddr: R5C_OS_STEP_VADDR,
        linked_kernel_bytes: compiled.linked_text_bytes,
        caller_len: compiled.caller_len,
        frame_bytes: compiled.frame_bytes,
        static_stack_bound_bytes: compiled.static_stack_bound_bytes,
        total_exec_rx_bytes,
        proven_body_union_bytes,
        padding_bytes,
        unverified_rx_bytes,
        raw_linked_text_blake3: compiled.raw_linked_text_blake3,
        linked_text_blake3: compiled.linked_text_blake3,
        elf_blake3,
        callees: compiled.callees,
    };

    // Fail-closed strict bridge audit (`crate::bridge_audit::audit_composed_nvme_bridge`)!
    let spec = img.bridge_audit_spec();
    let audit = crate::bridge_audit::audit_composed_nvme_bridge(&img.elf_bytes, &spec)
        .map_err(|e| CallError::new("E_PURE_OS_R5_COMPOSED_BRIDGE_AUDIT", e.to_string()))?;
    if audit.bridge_to_nonroot_subsystem_edges() != 0 {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_BYPASS",
            "bridge contains direct call to non-root subsystem",
        ));
    }
    if audit.unverified_rx_bytes() != img.unverified_rx_bytes {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_RX_MISMATCH",
            format!(
                "measured unverified_rx_bytes ({}) != bridge_audit ({})",
                img.unverified_rx_bytes,
                audit.unverified_rx_bytes()
            ),
        ));
    }

    Ok(img)
}

/// Build the complete Step 2 Wave 2 `--r5-hw-composed` zero-bypass PVH ELF64 shipping candidate,
/// verifying it against `crate::bridge_audit::audit_composed_nvme_bridge`.
pub fn build_pure_noble_os_r5_composed_image() -> Result<CompiledR5ComposedOsImage, CallError> {
    build_pure_noble_os_r5_composed_image_with_nvme_ssa(OS_NVME_QUEUE_V2_SSA)
}

/// Build and write the standalone Step 2/3 (`--r5-hw-composed`) zero-bypass PVH ELF64 image
/// to disk and return its structured build receipt.
/// When `args.nvme_queue_ssa` is `None`, defaults to embedded `kernels/os/os_nvme_queue_v2.nssa`
/// preserving Step 2 digests bit-for-bit.
pub fn run_build_pure_noble_os_r5_composed(
    args: &BuildPureNobleOsArgs,
) -> Result<R5ComposedOsBuildReceipt, CallError> {
    let img = if let Some(ref cand_path) = args.nvme_queue_ssa {
        let cand_src = std::fs::read_to_string(cand_path).map_err(|e| {
            CallError::new(
                "E_PURE_OS_IO",
                format!(
                    "failed reading --nvme-queue-ssa `{}`: {e}",
                    cand_path.display()
                ),
            )
        })?;
        build_pure_noble_os_r5_composed_image_with_nvme_ssa(&cand_src)?
    } else {
        build_pure_noble_os_r5_composed_image()?
    };
    if let Some(parent) = args.output_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| {
                CallError::new(
                    "E_PURE_OS_IO",
                    format!("failed creating output dir `{}`: {e}", parent.display()),
                )
            })?;
        }
    }
    std::fs::write(&args.output_path, &img.elf_bytes).map_err(|e| {
        CallError::new(
            "E_PURE_OS_IO",
            format!(
                "failed writing r5-hw-composed PVH ELF `{}`: {e}",
                args.output_path.display()
            ),
        )
    })?;

    Ok(R5ComposedOsBuildReceipt {
        schema: "noble-pure-os-r5-composed-build/v1".to_string(),
        status: "ok".to_string(),
        built: true,
        output_path: args.output_path.display().to_string(),
        elf_bytes: img.elf_bytes.len(),
        elf_blake3: img.elf_blake3,
        bridge_bytes: img.bridge_bytes.len(),
        pm32_boot_len: img.pm32_boot_len,
        runtime_loop_entry_vaddr_hex: format!("0x{:08x}", img.runtime_loop_entry_vaddr),
        os_step_vaddr_hex: format!("0x{:08x}", img.os_step_vaddr),
        pml4_vaddr_hex: format!("0x{R5C_PML4_VADDR:08x}"),
        stack_guard_vaddr_hex: format!("0x{R5C_STACK_GUARD_VADDR:08x}"),
        stack_top_vaddr_hex: format!("0x{R5C_STACK_TOP_VADDR:08x}"),
        caller_len: img.caller_len,
        linked_kernel_len: img.linked_kernel_bytes.len(),
        frame_bytes: img.frame_bytes,
        static_stack_bound_bytes: img.static_stack_bound_bytes,
        total_exec_rx_bytes: img.total_exec_rx_bytes,
        proven_body_union_bytes: img.proven_body_union_bytes,
        padding_bytes: img.padding_bytes,
        unverified_rx_bytes: img.unverified_rx_bytes,
        raw_linked_text_blake3: img.raw_linked_text_blake3,
        linked_text_blake3: img.linked_text_blake3,
        wx_enforced: true,
        zero_wx_segments: true,
        stack_guard_unmapped: true,
        callees: img.callees,
    })
}
