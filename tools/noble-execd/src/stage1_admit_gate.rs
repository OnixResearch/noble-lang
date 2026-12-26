#![forbid(unsafe_code)]
//! Production Stage-1 `.nssa` TCB Admission Gate, Pure `.nssa` Agent Firewall Policy Engine,
//! and Pure `.nssa` CAS Store-Routing & Subtyping Policy Bridge (`StrictNpkgV3Only`, ZERO Rust
//! Fallback).
//!
//! Connects `noble-execd` strictly through Stage 0's audited `.npkg` v3 funnel
//! ([`admit_stage1_tcb_kernel`] + [`Stage1SelfHostedTcbRegistry`]) to:
//! 1. [`ExecdStage1AdmissionGate`]: requires ALL 16 Stage-1 `.nssa` TCB kernels
//!    (`NpkgV3HeaderCheck`, `Nld1HeaderCheck`, `CicPolicyGate`, `LmsEnvelopeGate`,
//!    `NssaDefInitGate`, `ElfPvhGate`, `WxSealGate`, `ManifestPinGate`,
//!    `LinkedSubsumptionGate`, `OptionBCustodyGate`, `ResourceBoundGate`, `SandboxPolicyGate`,
//!    `WasmT2AdmitGate`, `ReceiptQuorumGate`, `PilotBindingGate`, `OsRolesGate`)
//!    to be admitted and RX-sealed before gating an incoming `.npkg` v3 + `NLD1` + CIC/LMS/SSA +
//!    static-PVH ELF64 + W^X seal + pinned-spec-manifest v2 + linked-callee subsumption + Option B
//!    custody + resource-bound + sandbox-policy + WASM T2 + receipt quorum + 4-layer pilot binding
//!    + `os_roles` admission envelope live on host silicon and minting a private-field
//!    [`Stage1PreAdmittedVerdict`] witness.
//! 2. [`Stage1AdmittedFirewallKernel`]: wraps a Stage-0-admitted, RX-sealed `noble_firewall_step`
//!    `.npkg` v3 kernel, evaluates agent requests live on host silicon with monotonic rate/byte
//!    budget accounting, mints a private-field linear [`FirewallAllowPermit`] witness on `ALLOW`,
//!    and supports atomic W^X hot-swap (`hot_swap_firewall_kernel`) revoking the displaced RX
//!    region via [`RevocableExecMemoryPort`].
//! 3. [`Stage1AdmittedStoreRouterKernel`]: wraps a Stage-0-admitted, RX-sealed
//!    `noble_store_route_step` `.npkg` v3 kernel, evaluates CAS store routing & hot-swap
//!    refinement-subtyping candidates live on host silicon, mints a private-field linear
//!    [`StoreRoutePermit`] witness on `ADMIT_ROUTE`, and supports atomic W^X hot-swap
//!    (`hot_swap_router_kernel`) revoking the displaced RX region via [`RevocableExecMemoryPort`].

use alloc::format;

use noble_embed::spec_hotswap::RevocableExecMemoryPort;
use noble_embed::stage1_store_boot::{
    admit_stage1_tcb_kernel, encode_stage1_linked_subsumption, encode_stage1_manifest_pin,
    encode_stage1_option_b_custody, encode_stage1_os_roles, encode_stage1_pilot_binding,
    encode_stage1_receipt_quorum, encode_stage1_resource_bound, encode_stage1_sandbox_policy,
    encode_stage1_wasm_t2_admit, encode_stage1_wx_seal, Stage1AdmittedKernelHandle, Stage1CallArgs,
    Stage1DispatchPolicy, Stage1HotSwapReceipt, Stage1LinkedSubsumptionInput,
    Stage1LmsEnvelopeInput, Stage1ManifestPinInput, Stage1NssaDefInitInput,
    Stage1OptionBCustodyInput, Stage1OsRolesInput, Stage1PilotBindingInput,
    Stage1ReceiptQuorumInput, Stage1ResourceBoundInput, Stage1SandboxPolicyInput,
    Stage1SealedExec4ArgPort, Stage1SelfHostedTcbRegistry, Stage1TcbRole, Stage1WasmT2AdmitInput,
    Stage1WxSealInput, E_STAGE1_TCB_IO_MUTATED, E_STAGE1_TCB_KERNEL_NOT_ADMITTED,
    E_STAGE1_TCB_REVOKE_FAILED, E_STAGE1_TCB_SEAL_STATE_INVALID,
};
use noble_pcc_core::tcb_parsers::stage1_boot_core::{
    verify_stage1_dispatch_frame_policy, verify_stage1_hotswap_cutover_policy,
};
use noble_verify_core::npkg_v3_core::{NpkgV3AdmissionPolicy, NpkgV3Auth};
use noble_verify_core::ports::{SealedExecRegion, WxPageState};

use crate::error::Failure;

/// Canonical `.nssa` symbol exported by `kernels/os/noble_firewall_step.nssa`.
pub const FIREWALL_STEP_SYMBOL: &str = "noble_firewall_step";

/// Magic header (`"NBFWREQ\x01"`) expected by `kernels/os/noble_firewall_step.nssa`.
pub const FIREWALL_REQ_MAGIC: u64 = 0x4E42_4657_5245_5101;

/// Fixed `%ctx` byte size (`@pre writable_const 0 512`) for `noble_firewall_step`.
pub const FIREWALL_CTX_BYTES: usize = 512;

/// Fixed `%io` byte size (`@pre readable_const 1 512`) for `noble_firewall_step`.
pub const FIREWALL_IO_BYTES: usize = 512;

/// Fixed request header byte length in `%io[0..80)` before relative path bytes.
pub const FIREWALL_REQ_HEADER_BYTES: usize = 80;

/// Maximum allowed relative path byte length enforced by `noble_firewall_step`.
pub const FIREWALL_MAX_PATH_BYTES: usize = 64;

/// Canonical `%op` code for firewall request evaluation (`OP_EVALUATE = 1`).
pub const FIREWALL_OP_EVALUATE: i64 = 1;

/// Exhaustive list of the 16 mandatory Stage-1 `.nssa` TCB kernel roles required by
/// [`ExecdStage1AdmissionGate`].
pub const REQUIRED_STAGE1_TCB_ROLES: [Stage1TcbRole; 16] = [
    Stage1TcbRole::NpkgV3HeaderCheck,
    Stage1TcbRole::Nld1HeaderCheck,
    Stage1TcbRole::CicPolicyGate,
    Stage1TcbRole::LmsEnvelopeGate,
    Stage1TcbRole::NssaDefInitGate,
    Stage1TcbRole::ElfPvhGate,
    Stage1TcbRole::WxSealGate,
    Stage1TcbRole::ManifestPinGate,
    Stage1TcbRole::LinkedSubsumptionGate,
    Stage1TcbRole::OptionBCustodyGate,
    Stage1TcbRole::ResourceBoundGate,
    Stage1TcbRole::SandboxPolicyGate,
    Stage1TcbRole::WasmT2AdmitGate,
    Stage1TcbRole::ReceiptQuorumGate,
    Stage1TcbRole::PilotBindingGate,
    Stage1TcbRole::OsRolesGate,
];

/// Returned when `tcb_npkg_v3_header_check` rejects an incoming `.npkg` v3 header live on silicon.
pub const E_STAGE1_GATE_NPKG_V3_HEADER_REJECTED: &str = "E_STAGE1_GATE_NPKG_V3_HEADER_REJECTED";

/// Returned when `tcb_nld1_header_check` rejects an incoming `NLD1` proof stream live on silicon.
pub const E_STAGE1_GATE_NLD1_HEADER_REJECTED: &str = "E_STAGE1_GATE_NLD1_HEADER_REJECTED";

/// Returned when `tcb_cic_policy_gate(op=0)` rejects replay budget bounds live on silicon.
pub const E_STAGE1_GATE_CIC_BUDGET_REJECTED: &str = "E_STAGE1_GATE_CIC_BUDGET_REJECTED";

/// Returned when `tcb_cic_policy_gate(op=1)` rejects overlay/axiom isolation live on silicon.
pub const E_STAGE1_GATE_CIC_OVERLAY_REJECTED: &str = "E_STAGE1_GATE_CIC_OVERLAY_REJECTED";

/// Returned when `tcb_cic_policy_gate(op=2)` rejects delta code-binding policy live on silicon.
pub const E_STAGE1_GATE_CIC_DELTA_REJECTED: &str = "E_STAGE1_GATE_CIC_DELTA_REJECTED";

/// Returned when `tcb_lms_envelope_gate` rejects an LMS/HSS custody envelope live on silicon.
pub const E_STAGE1_GATE_LMS_ENVELOPE_REJECTED: &str = "E_STAGE1_GATE_LMS_ENVELOPE_REJECTED";

/// Returned when `tcb_nssa_definit_gate` rejects an `.nssa` ABI/definit summary live on silicon.
pub const E_STAGE1_GATE_NSSA_DEFINIT_REJECTED: &str = "E_STAGE1_GATE_NSSA_DEFINIT_REJECTED";

/// Returned when `tcb_elf_pvh_gate` rejects a static-PVH ELF64 image live on silicon.
pub const E_STAGE1_GATE_ELF_PVH_REJECTED: &str = "E_STAGE1_GATE_ELF_PVH_REJECTED";

/// Returned when `tcb_wx_seal_gate` rejects a W^X seal transition or symbol-bounds frame live.
pub const E_STAGE1_GATE_WX_SEAL_REJECTED: &str = "E_STAGE1_GATE_WX_SEAL_REJECTED";

/// Returned when `tcb_manifest_pin_gate` rejects a pinned-spec-manifest v2 frame live on silicon.
pub const E_STAGE1_GATE_MANIFEST_PIN_REJECTED: &str = "E_STAGE1_GATE_MANIFEST_PIN_REJECTED";

/// Returned when `tcb_linked_subsumption_gate` rejects a linked-callee subsumption frame live.
pub const E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED: &str =
    "E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED";

/// Returned when `tcb_option_b_custody_gate` rejects an Option B triple-kernel custody frame live.
pub const E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED: &str = "E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED";

/// Returned when `tcb_resource_bound_gate` rejects a StoreWorld resource-bound frame live.
pub const E_STAGE1_GATE_RESOURCE_BOUND_REJECTED: &str = "E_STAGE1_GATE_RESOURCE_BOUND_REJECTED";

/// Returned when `tcb_sandbox_policy_gate` rejects an Option B OS sandbox isolation frame live.
pub const E_STAGE1_GATE_SANDBOX_POLICY_REJECTED: &str = "E_STAGE1_GATE_SANDBOX_POLICY_REJECTED";

/// Returned when `tcb_wasm_t2_admit_gate` rejects a WASM T2 admission frame live on silicon.
pub const E_STAGE1_GATE_WASM_T2_ADMIT_REJECTED: &str = "E_STAGE1_GATE_WASM_T2_ADMIT_REJECTED";

/// Returned when `tcb_receipt_quorum_gate` rejects a `ReleaseReceipt` quorum frame live.
pub const E_STAGE1_GATE_RECEIPT_QUORUM_REJECTED: &str = "E_STAGE1_GATE_RECEIPT_QUORUM_REJECTED";

/// Returned when `tcb_pilot_binding_gate` rejects a 4-layer pilot binding frame live on silicon.
pub const E_STAGE1_GATE_PILOT_BINDING_REJECTED: &str = "E_STAGE1_GATE_PILOT_BINDING_REJECTED";

/// Returned when `tcb_os_roles_gate` rejects an `.nssa` `os_roles` / `SwImportId` frame live.
pub const E_STAGE1_GATE_OS_ROLES_REJECTED: &str = "E_STAGE1_GATE_OS_ROLES_REJECTED";

/// Returned when a Stage-0 handle supplied to [`Stage1AdmittedFirewallKernel`] does not export
/// [`FIREWALL_STEP_SYMBOL`].
pub const E_FIREWALL_NPKG_SYMBOL_MISMATCH: &str = "E_FIREWALL_NPKG_SYMBOL_MISMATCH";

/// Returned when a Stage-0 handle lacks complete admission and code-binding evidence.
pub const E_FIREWALL_NPKG_NOT_ADMITTED: &str = "E_FIREWALL_NPKG_NOT_ADMITTED";

/// Returned when an incoming firewall request frame exceeds [`FIREWALL_IO_BYTES`].
pub const E_FIREWALL_FRAME_TOO_LARGE: &str = "E_FIREWALL_FRAME_TOO_LARGE";

/// Returned when a firewall kernel produces an inconsistent decision/reason header in `%ctx`.
pub const E_FIREWALL_MALFORMED_DECISION: &str = "E_FIREWALL_MALFORMED_DECISION";

/// Canonical `.nssa` symbol exported by `kernels/os/noble_store_route_step.nssa`.
pub const STORE_ROUTER_STEP_SYMBOL: &str = "noble_store_route_step";

/// Magic header (`"NBSRREQ\x01"`) expected by `kernels/os/noble_store_route_step.nssa`.
pub const STORE_ROUTER_REQ_MAGIC: u64 = 0x4E42_5352_5245_5101;

/// Fixed `%ctx` byte size (`@pre writable_const 0 512`) for `noble_store_route_step`.
pub const STORE_ROUTER_CTX_BYTES: usize = 512;

/// Fixed `%io` byte size (`@pre readable_const 1 512`) for `noble_store_route_step`.
pub const STORE_ROUTER_IO_BYTES: usize = 512;

/// Fixed candidate request frame byte length in `%io[0..128)` for `noble_store_route_step`.
pub const STORE_ROUTER_REQ_BYTES: usize = 128;

/// Canonical `%op` code for CAS store-route admission evaluation (`OP_ADMIT_ROUTE = 1`).
pub const STORE_ROUTER_OP_ADMIT_ROUTE: i64 = 1;

/// Returned when a Stage-0 handle supplied to [`Stage1AdmittedStoreRouterKernel`] does not export
/// [`STORE_ROUTER_STEP_SYMBOL`].
pub const E_STORE_ROUTER_NPKG_SYMBOL_MISMATCH: &str = "E_STORE_ROUTER_NPKG_SYMBOL_MISMATCH";

/// Returned when a Stage-0 handle supplied to [`Stage1AdmittedStoreRouterKernel`] lacks complete
/// admission and code-binding evidence.
pub const E_STORE_ROUTER_NPKG_NOT_ADMITTED: &str = "E_STORE_ROUTER_NPKG_NOT_ADMITTED";

/// Returned when a store-router request frame length overflows or exceeds [`STORE_ROUTER_IO_BYTES`].
pub const E_STORE_ROUTER_FRAME_TOO_LARGE: &str = "E_STORE_ROUTER_FRAME_TOO_LARGE";

/// Returned when a store-router kernel produces an inconsistent decision/state header in `%ctx`.
pub const E_STORE_ROUTER_MALFORMED_DECISION: &str = "E_STORE_ROUTER_MALFORMED_DECISION";

/// Typed input for `tcb_cic_policy_gate(op=0)` replay budget verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicBudgetPolicyInput {
    pub fuel: u64,
    pub arena_nodes: u64,
    pub max_whnf_depth: u32,
    pub max_universe_level: u32,
}

impl CicBudgetPolicyInput {
    /// Encodes into the deterministic 128-byte POD record expected by `tcb_cic_policy_gate(op=0)`.
    pub fn encode_pod_128(&self) -> [u8; 128] {
        let CicBudgetPolicyInput {
            fuel,
            arena_nodes,
            max_whnf_depth,
            max_universe_level,
        } = *self;
        let mut pod = [0u8; 128];
        pod[0..8].copy_from_slice(&fuel.to_le_bytes());
        pod[8..16].copy_from_slice(&arena_nodes.to_le_bytes());
        pod[16..20].copy_from_slice(&max_whnf_depth.to_le_bytes());
        pod[20..24].copy_from_slice(&max_universe_level.to_le_bytes());
        pod
    }
}

/// Typed input for `tcb_cic_policy_gate(op=1)` overlay/axiom isolation verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicOverlayPolicyInput {
    pub root_is_monomorphic_thm: bool,
    pub has_sorry: bool,
    pub has_native_axiom: bool,
    pub observed_axiom_mask: u32,
    pub base_closure_nonzero: bool,
    pub overlay_root_nonzero: bool,
    pub overlay_shadows_base: bool,
}

impl CicOverlayPolicyInput {
    /// Encodes into the deterministic 128-byte POD record expected by `tcb_cic_policy_gate(op=1)`.
    pub fn encode_pod_128(&self) -> [u8; 128] {
        let CicOverlayPolicyInput {
            root_is_monomorphic_thm,
            has_sorry,
            has_native_axiom,
            observed_axiom_mask,
            base_closure_nonzero,
            overlay_root_nonzero,
            overlay_shadows_base,
        } = *self;
        let mut pod = [0u8; 128];
        pod[0..4].copy_from_slice(&u32::from(root_is_monomorphic_thm).to_le_bytes());
        pod[4..8].copy_from_slice(&u32::from(has_sorry).to_le_bytes());
        pod[8..12].copy_from_slice(&u32::from(has_native_axiom).to_le_bytes());
        pod[12..16].copy_from_slice(&observed_axiom_mask.to_le_bytes());
        pod[16..20].copy_from_slice(&u32::from(base_closure_nonzero).to_le_bytes());
        pod[20..24].copy_from_slice(&u32::from(overlay_root_nonzero).to_le_bytes());
        pod[24..28].copy_from_slice(&u32::from(overlay_shadows_base).to_le_bytes());
        pod
    }
}

/// Typed input for `tcb_cic_policy_gate(op=2)` delta code-binding verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicDeltaBindingPolicyInput {
    pub code_len: u64,
    pub expected_code_nonzero: bool,
    pub meaning_closure_nonzero: bool,
    pub code_digest_eq: bool,
    pub meaning_closure_eq: bool,
    pub statement_eq: bool,
}

impl CicDeltaBindingPolicyInput {
    /// Encodes into the deterministic 128-byte POD record expected by `tcb_cic_policy_gate(op=2)`.
    pub fn encode_pod_128(&self) -> [u8; 128] {
        let CicDeltaBindingPolicyInput {
            code_len,
            expected_code_nonzero,
            meaning_closure_nonzero,
            code_digest_eq,
            meaning_closure_eq,
            statement_eq,
        } = *self;
        let mut pod = [0u8; 128];
        pod[0..8].copy_from_slice(&code_len.to_le_bytes());
        pod[8..12].copy_from_slice(&u32::from(expected_code_nonzero).to_le_bytes());
        pod[12..16].copy_from_slice(&u32::from(meaning_closure_nonzero).to_le_bytes());
        pod[16..20].copy_from_slice(&u32::from(code_digest_eq).to_le_bytes());
        pod[20..24].copy_from_slice(&u32::from(meaning_closure_eq).to_le_bytes());
        pod[24..28].copy_from_slice(&u32::from(statement_eq).to_le_bytes());
        pod
    }
}

/// Complete incoming `.npkg` v3 + `NLD1` + CIC + LMS + `.nssa` + static-PVH ELF64 + W^X seal +
/// pinned-spec-manifest v2 + linked-callee subsumption + Option B custody + resource-bound +
/// sandbox-policy + WASM T2 + receipt quorum + 4-layer pilot binding + `os_roles` envelope gated
/// by all 16 Stage-1 `.nssa` TCB kernels inside
/// [`ExecdStage1AdmissionGate::gate_incoming_envelope`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1AdmissionEnvelope<'a> {
    pub npkg_v3_header_wire: &'a [u8],
    pub nld1_header_wire: &'a [u8],
    pub cic_budget: CicBudgetPolicyInput,
    pub cic_overlay: CicOverlayPolicyInput,
    pub cic_delta: CicDeltaBindingPolicyInput,
    pub lms_envelope: Stage1LmsEnvelopeInput,
    pub nssa_definit: Stage1NssaDefInitInput,
    pub elf_pvh_image_wire: &'a [u8],
    pub wx_seal: Stage1WxSealInput,
    pub manifest_pin: Stage1ManifestPinInput,
    pub linked_subsumption: Stage1LinkedSubsumptionInput,
    pub option_b_custody: Stage1OptionBCustodyInput,
    pub resource_bound: Stage1ResourceBoundInput,
    pub sandbox_policy: Stage1SandboxPolicyInput,
    pub wasm_t2_admit: Stage1WasmT2AdmitInput,
    pub receipt_quorum: Stage1ReceiptQuorumInput,
    pub pilot_binding: Stage1PilotBindingInput,
    pub os_roles: Stage1OsRolesInput,
}

/// Private-field, non-forgeable linear witness minted exclusively by
/// [`ExecdStage1AdmissionGate::gate_incoming_envelope`] after all 16 Stage-1 `.nssa` TCB kernels
/// pass live on host silicon under [`Stage1DispatchPolicy::StrictNpkgV3Only`].
///
/// External callers cannot forge a verdict via struct literal construction:
///
/// ```compile_fail,E0451
/// use noble_embed::stage1_store_boot::Stage1DispatchPolicy;
/// use noble_execd::stage1_admit_gate::Stage1PreAdmittedVerdict;
/// let _forged = Stage1PreAdmittedVerdict {
///     policy: Stage1DispatchPolicy::StrictNpkgV3Only,
///     npkg_sym_count: 1,
///     npkg_total_rx_bytes: 64,
///     nld1_decl_count: 1,
///     nld1_node_count: 1,
///     nld1_payload_off: 43,
///     lms_tree_height: 5,
///     lms_leaf_index_q: 0,
///     nssa_claimed_join_mask: 1,
///     nssa_total_params: 4,
///     elf_pt_load_count: 2,
///     elf_rx_load_count: 1,
///     elf_entry_vaddr: 0x200000,
///     wx_next_state: 2,
///     wx_region_pages: 1,
///     wx_sym_end: 64,
///     manifest_entry_count: 4,
///     manifest_host_isa_id: 1,
///     manifest_verified_flag: 1,
///     linked_new_gen: 2,
///     linked_new_stack_bytes: 64,
///     linked_call_depth: 1,
///     option_b_nanoda_decls: 1000,
///     option_b_con_ron_decls: 1000,
///     option_b_con_ron_jobs: 1,
///     resource_composed_steps: 2560,
///     resource_composed_stack_bytes: 384,
///     resource_composed_call_depth: 3,
///     sandbox_cpu_seconds_cap: 60,
///     sandbox_wall_timeout_ms: 60_000,
///     sandbox_ro_mount_mask: 0x07,
///     wasm_t2_module_len: 1024,
///     wasm_t2_execution_tier: 1,
///     wasm_t2_required_residual_mask: 0x03,
///     receipt_observed_depth_rank: 3,
///     receipt_con_ron_decls: 5350,
///     receipt_vermilion_audited_obligations: 5477,
///     pilot_verification_tier: 1,
///     pilot_host_isa_wire_id: 1,
///     pilot_required_residual_mask: 0x03,
///     os_roles_total_arity: 4,
///     os_roles_callee_count: 4,
///     os_roles_defined_mask: 0x00FF,
///     verdict_blake3: [0u8; 32],
/// };
/// ```
///
/// External callers cannot destructure private fields of a verdict:
///
/// ```compile_fail,E0451
/// use noble_execd::stage1_admit_gate::Stage1PreAdmittedVerdict;
/// fn steal(v: Stage1PreAdmittedVerdict) -> [u8; 32] {
///     let Stage1PreAdmittedVerdict { verdict_blake3, .. } = v;
///     verdict_blake3
/// }
/// ```
///
/// Linear verdicts cannot be duplicated via `.clone()`:
///
/// ```compile_fail,E0599
/// use noble_execd::stage1_admit_gate::Stage1PreAdmittedVerdict;
/// fn dup(v: Stage1PreAdmittedVerdict) -> Stage1PreAdmittedVerdict {
///     v.clone()
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct Stage1PreAdmittedVerdict {
    policy: Stage1DispatchPolicy,
    npkg_sym_count: u64,
    npkg_total_rx_bytes: u64,
    nld1_decl_count: u64,
    nld1_node_count: u64,
    nld1_payload_off: u64,
    lms_tree_height: u64,
    lms_leaf_index_q: u64,
    nssa_claimed_join_mask: u64,
    nssa_total_params: u64,
    elf_pt_load_count: u64,
    elf_rx_load_count: u64,
    elf_entry_vaddr: u64,
    wx_next_state: u64,
    wx_region_pages: u64,
    wx_sym_end: u64,
    manifest_entry_count: u64,
    manifest_host_isa_id: u64,
    manifest_verified_flag: u64,
    linked_new_gen: u64,
    linked_new_stack_bytes: u64,
    linked_call_depth: u64,
    option_b_nanoda_decls: u64,
    option_b_con_ron_decls: u64,
    option_b_con_ron_jobs: u64,
    resource_composed_steps: u64,
    resource_composed_stack_bytes: u64,
    resource_composed_call_depth: u64,
    sandbox_cpu_seconds_cap: u64,
    sandbox_wall_timeout_ms: u64,
    sandbox_ro_mount_mask: u64,
    wasm_t2_module_len: u64,
    wasm_t2_execution_tier: u64,
    wasm_t2_required_residual_mask: u64,
    receipt_observed_depth_rank: u64,
    receipt_con_ron_decls: u64,
    receipt_vermilion_audited_obligations: u64,
    pilot_verification_tier: u64,
    pilot_host_isa_wire_id: u64,
    pilot_required_residual_mask: u64,
    os_roles_total_arity: u64,
    os_roles_callee_count: u64,
    os_roles_defined_mask: u64,
    verdict_blake3: [u8; 32],
}

impl Stage1PreAdmittedVerdict {
    pub const fn policy(&self) -> Stage1DispatchPolicy {
        self.policy
    }

    pub const fn npkg_sym_count(&self) -> u64 {
        self.npkg_sym_count
    }

    pub const fn npkg_total_rx_bytes(&self) -> u64 {
        self.npkg_total_rx_bytes
    }

    pub const fn nld1_decl_count(&self) -> u64 {
        self.nld1_decl_count
    }

    pub const fn nld1_node_count(&self) -> u64 {
        self.nld1_node_count
    }

    pub const fn nld1_payload_off(&self) -> u64 {
        self.nld1_payload_off
    }

    pub const fn lms_tree_height(&self) -> u64 {
        self.lms_tree_height
    }

    pub const fn lms_leaf_index_q(&self) -> u64 {
        self.lms_leaf_index_q
    }

    pub const fn nssa_claimed_join_mask(&self) -> u64 {
        self.nssa_claimed_join_mask
    }

    pub const fn nssa_total_params(&self) -> u64 {
        self.nssa_total_params
    }

    pub const fn elf_pt_load_count(&self) -> u64 {
        self.elf_pt_load_count
    }

    pub const fn elf_rx_load_count(&self) -> u64 {
        self.elf_rx_load_count
    }

    pub const fn elf_entry_vaddr(&self) -> u64 {
        self.elf_entry_vaddr
    }

    pub const fn wx_next_state(&self) -> u64 {
        self.wx_next_state
    }

    pub const fn wx_region_pages(&self) -> u64 {
        self.wx_region_pages
    }

    pub const fn wx_sym_end(&self) -> u64 {
        self.wx_sym_end
    }

    pub const fn manifest_entry_count(&self) -> u64 {
        self.manifest_entry_count
    }

    pub const fn manifest_host_isa_id(&self) -> u64 {
        self.manifest_host_isa_id
    }

    pub const fn manifest_verified_flag(&self) -> u64 {
        self.manifest_verified_flag
    }

    pub const fn linked_new_gen(&self) -> u64 {
        self.linked_new_gen
    }

    pub const fn linked_new_stack_bytes(&self) -> u64 {
        self.linked_new_stack_bytes
    }

    pub const fn linked_call_depth(&self) -> u64 {
        self.linked_call_depth
    }

    pub const fn option_b_nanoda_decls(&self) -> u64 {
        self.option_b_nanoda_decls
    }

    pub const fn option_b_con_ron_decls(&self) -> u64 {
        self.option_b_con_ron_decls
    }

    pub const fn option_b_con_ron_jobs(&self) -> u64 {
        self.option_b_con_ron_jobs
    }

    pub const fn resource_composed_steps(&self) -> u64 {
        self.resource_composed_steps
    }

    pub const fn resource_composed_stack_bytes(&self) -> u64 {
        self.resource_composed_stack_bytes
    }

    pub const fn resource_composed_call_depth(&self) -> u64 {
        self.resource_composed_call_depth
    }

    pub const fn sandbox_cpu_seconds_cap(&self) -> u64 {
        self.sandbox_cpu_seconds_cap
    }

    pub const fn sandbox_wall_timeout_ms(&self) -> u64 {
        self.sandbox_wall_timeout_ms
    }

    pub const fn sandbox_ro_mount_mask(&self) -> u64 {
        self.sandbox_ro_mount_mask
    }

    pub const fn wasm_t2_module_len(&self) -> u64 {
        self.wasm_t2_module_len
    }

    pub const fn wasm_t2_execution_tier(&self) -> u64 {
        self.wasm_t2_execution_tier
    }

    pub const fn wasm_t2_required_residual_mask(&self) -> u64 {
        self.wasm_t2_required_residual_mask
    }

    pub const fn receipt_observed_depth_rank(&self) -> u64 {
        self.receipt_observed_depth_rank
    }

    pub const fn receipt_con_ron_decls(&self) -> u64 {
        self.receipt_con_ron_decls
    }

    pub const fn receipt_vermilion_audited_obligations(&self) -> u64 {
        self.receipt_vermilion_audited_obligations
    }

    pub const fn pilot_verification_tier(&self) -> u64 {
        self.pilot_verification_tier
    }

    pub const fn pilot_host_isa_wire_id(&self) -> u64 {
        self.pilot_host_isa_wire_id
    }

    pub const fn pilot_required_residual_mask(&self) -> u64 {
        self.pilot_required_residual_mask
    }

    pub const fn os_roles_total_arity(&self) -> u64 {
        self.os_roles_total_arity
    }

    pub const fn os_roles_callee_count(&self) -> u64 {
        self.os_roles_callee_count
    }

    pub const fn os_roles_defined_mask(&self) -> u64 {
        self.os_roles_defined_mask
    }

    pub const fn verdict_blake3(&self) -> &[u8; 32] {
        &self.verdict_blake3
    }
}

/// Production Stage-1 `.nssa` TCB Admission Gate in `noble-execd`.
///
/// Wraps [`Stage1SelfHostedTcbRegistry`] strictly under
/// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback) and requires all 16 Stage-1
/// `.nssa` TCB kernels ([`REQUIRED_STAGE1_TCB_ROLES`]) to be Stage-0-admitted and RX-sealed
/// before minting [`Stage1PreAdmittedVerdict`].
#[derive(Debug)]
pub struct ExecdStage1AdmissionGate {
    registry: Stage1SelfHostedTcbRegistry,
}

impl ExecdStage1AdmissionGate {
    /// Creates an empty admission gate under [`Stage1DispatchPolicy::StrictNpkgV3Only`].
    pub const fn new() -> Self {
        Self {
            registry: Stage1SelfHostedTcbRegistry::new(),
        }
    }

    pub const fn policy(&self) -> Stage1DispatchPolicy {
        self.registry.policy()
    }

    pub fn installed_count(&self) -> usize {
        self.registry.installed_count()
    }

    pub fn is_role_admitted(&self, role: Stage1TcbRole) -> bool {
        self.registry.is_role_admitted(role)
    }

    pub fn role_generation(&self, role: Stage1TcbRole) -> Option<u64> {
        self.registry.role_generation(role)
    }

    /// Returns `true` iff all 16 mandatory Stage-1 `.nssa` TCB roles are admitted and RX-sealed.
    pub fn all_sixteen_roles_admitted(&self) -> bool {
        REQUIRED_STAGE1_TCB_ROLES
            .iter()
            .all(|&role| self.registry.is_role_admitted(role))
    }

    /// Admits and RX-seals a Stage-1 `.nssa` TCB kernel strictly through Stage 0's
    /// [`admit_stage1_tcb_kernel`] funnel and installs it into this gate.
    pub fn admit_and_install_tcb_role<P: Stage1SealedExec4ArgPort>(
        &mut self,
        port: &mut P,
        role: Stage1TcbRole,
        symbol_name: &str,
        npkg_bytes: &[u8],
        auth: &NpkgV3Auth<'_>,
        policy: &NpkgV3AdmissionPolicy<'_>,
    ) -> Result<(), Failure> {
        let handle = admit_stage1_tcb_kernel(port, role, symbol_name, npkg_bytes, auth, policy)
            .map_err(|err| Failure::new(err.code, err.message))?;
        self.install_admitted_tcb_handle(handle)
    }

    /// Installs an already Stage-0-admitted [`Stage1AdmittedKernelHandle`] into the gate.
    pub fn install_admitted_tcb_handle(
        &mut self,
        handle: Stage1AdmittedKernelHandle,
    ) -> Result<(), Failure> {
        match handle.policy() {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        self.registry
            .install_verified(handle)
            .map_err(|err| Failure::new(err.code, err.message))
    }

    /// Atomically hot-swaps an installed Stage-1 TCB role and immediately revokes the displaced
    /// RX region via [`RevocableExecMemoryPort`].
    pub fn hot_swap_tcb_role_and_revoke<P: Stage1SealedExec4ArgPort + RevocableExecMemoryPort>(
        &mut self,
        port: &mut P,
        new_handle: Stage1AdmittedKernelHandle,
    ) -> Result<Stage1HotSwapReceipt, Failure> {
        self.registry
            .hot_swap_verified_and_revoke(port, new_handle)
            .map_err(|err| Failure::new(err.code, err.message))
    }

    /// Gates an incoming `.npkg` v3 + `NLD1` + CIC/LMS/SSA + static-PVH ELF64 + W^X seal +
    /// pinned-spec-manifest v2 + linked-callee subsumption + Option B custody + resource-bound +
    /// sandbox-policy + WASM T2 + receipt quorum + 4-layer pilot binding + `os_roles` envelope by
    /// executing ALL 16 admitted Stage-1 `.nssa` TCB kernels live on `port` under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback).
    pub fn gate_incoming_envelope<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        envelope: &Stage1AdmissionEnvelope<'_>,
    ) -> Result<Stage1PreAdmittedVerdict, Failure> {
        match self.registry.policy() {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        for role in REQUIRED_STAGE1_TCB_ROLES {
            if !self.registry.is_role_admitted(role) {
                return Err(Failure::new(
                    E_STAGE1_TCB_KERNEL_NOT_ADMITTED,
                    format!(
                        "ExecdStage1AdmissionGate requires all 16 Stage-1 TCB roles admitted; missing `{role}`"
                    ),
                ));
            }
        }

        let Stage1AdmissionEnvelope {
            npkg_v3_header_wire,
            nld1_header_wire,
            cic_budget,
            cic_overlay,
            cic_delta,
            lms_envelope,
            nssa_definit,
            elf_pvh_image_wire,
            wx_seal,
            manifest_pin,
            linked_subsumption,
            option_b_custody,
            resource_bound,
            sandbox_policy,
            wasm_t2_admit,
            receipt_quorum,
            pilot_binding,
            os_roles,
        } = *envelope;

        // 1. Live `.npkg` v3 wire header + NPTB bijection + disjoint RX extents check.
        let (npkg_rc, npkg_sym_count, npkg_total_rx_bytes) = self
            .registry
            .dispatch_npkg_v3_header_check(port, npkg_v3_header_wire)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if npkg_rc != 0 {
            return Err(Failure::new(
                E_STAGE1_GATE_NPKG_V3_HEADER_REJECTED,
                format!("Stage-1 NpkgV3HeaderCheck refused wire header with rc={npkg_rc}"),
            ));
        }

        // 2. Live `NLD1` binary-delta header + canonical bounded ULEB128 framing check.
        let (nld1_rc, nld1_decl_count, nld1_node_count, nld1_payload_off) = self
            .registry
            .dispatch_nld1_header_check(port, nld1_header_wire)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if nld1_rc != 0 {
            return Err(Failure::new(
                E_STAGE1_GATE_NLD1_HEADER_REJECTED,
                format!("Stage-1 Nld1HeaderCheck refused NLD1 header with rc={nld1_rc}"),
            ));
        }

        // 3. Live CIC kernel replay budget, overlay/axiom isolation, and delta-binding checks.
        let budget_pod = cic_budget.encode_pod_128();
        let budget_rc = self
            .registry
            .dispatch_cic_policy_gate(port, 0, &budget_pod)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if budget_rc != 0 {
            return Err(Failure::new(
                E_STAGE1_GATE_CIC_BUDGET_REJECTED,
                format!("Stage-1 CicPolicyGate(op=0) refused replay budget with rc={budget_rc}"),
            ));
        }

        let overlay_pod = cic_overlay.encode_pod_128();
        let overlay_rc = self
            .registry
            .dispatch_cic_policy_gate(port, 1, &overlay_pod)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if overlay_rc != 0 {
            return Err(Failure::new(
                E_STAGE1_GATE_CIC_OVERLAY_REJECTED,
                format!(
                    "Stage-1 CicPolicyGate(op=1) refused overlay/axiom policy with rc={overlay_rc}"
                ),
            ));
        }

        let delta_pod = cic_delta.encode_pod_128();
        let delta_rc = self
            .registry
            .dispatch_cic_policy_gate(port, 2, &delta_pod)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if delta_rc != 0 {
            return Err(Failure::new(
                E_STAGE1_GATE_CIC_DELTA_REJECTED,
                format!("Stage-1 CicPolicyGate(op=2) refused delta binding with rc={delta_rc}"),
            ));
        }

        // 4. Live SP 800-208 LMS/HSS custody envelope gate.
        let (lms_rc, lms_tree_height, lms_leaf_index_q) = self
            .registry
            .dispatch_stage1_lms_envelope_gate(port, &lms_envelope)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if lms_rc != 0 {
            return Err(Failure::new(
                E_STAGE1_GATE_LMS_ENVELOPE_REJECTED,
                format!("Stage-1 LmsEnvelopeGate refused custody envelope with rc={lms_rc}"),
            ));
        }

        // 5. Live `.nssa` ABI, definite-assignment, and branch-join gate.
        let (definit_rc, nssa_claimed_join_mask, nssa_total_params) = self
            .registry
            .dispatch_stage1_nssa_definit_gate(port, &nssa_definit)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if definit_rc != 0 {
            return Err(Failure::new(
                E_STAGE1_GATE_NSSA_DEFINIT_REJECTED,
                format!("Stage-1 NssaDefInitGate refused SSA summary with rc={definit_rc}"),
            ));
        }

        // 6. Live static-PVH ELF64 header, W^X, identity-mapping & pairwise non-overlap gate.
        let elf_pvh = self
            .registry
            .dispatch_stage1_elf_pvh_gate(port, elf_pvh_image_wire)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !elf_pvh.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_ELF_PVH_REJECTED,
                format!(
                    "Stage-1 ElfPvhGate refused static-PVH ELF64 image with rc={}",
                    elf_pvh.status
                ),
            ));
        }

        // 7. Live W^X seal transition state-machine & symbol-bounds gate.
        let wx_summary = self
            .registry
            .dispatch_stage1_wx_seal_gate(port, &wx_seal)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !wx_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_WX_SEAL_REJECTED,
                format!(
                    "Stage-1 WxSealGate refused W^X transition frame with rc={}",
                    wx_summary.status
                ),
            ));
        }

        // 8. Live pinned-spec-manifest v2 schema, host-ISA parity & 4-layer identity gate.
        let manifest_summary = self
            .registry
            .dispatch_stage1_manifest_pin_gate(port, &manifest_pin)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !manifest_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_MANIFEST_PIN_REJECTED,
                format!(
                    "Stage-1 ManifestPinGate refused pinned-spec-manifest v2 frame with rc={}",
                    manifest_summary.status
                ),
            ));
        }

        // 9. Live linked-callee composition & hot-swap subsumption monotonicity gate.
        let linked_summary = self
            .registry
            .dispatch_stage1_linked_subsumption_gate(port, &linked_subsumption)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !linked_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_LINKED_SUBSUMPTION_REJECTED,
                format!(
                    "Stage-1 LinkedSubsumptionGate refused subsumption frame with rc={}",
                    linked_summary.status
                ),
            ));
        }

        // 10. Live Option B triple-kernel custody, 8 MiB nanoda stack & 6-digest gate.
        let option_b_summary = self
            .registry
            .dispatch_stage1_option_b_custody_gate(port, &option_b_custody)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !option_b_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_OPTION_B_CUSTODY_REJECTED,
                format!(
                    "Stage-1 OptionBCustodyGate refused custody frame with rc={}",
                    option_b_summary.status
                ),
            ));
        }

        // 11. Live StoreWorld / `.npkg` v3 resource-bound & zero-heap monotonicity gate.
        let resource_summary = self
            .registry
            .dispatch_stage1_resource_bound_gate(port, &resource_bound)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !resource_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_RESOURCE_BOUND_REJECTED,
                format!(
                    "Stage-1 ResourceBoundGate refused resource-bound frame with rc={}",
                    resource_summary.status
                ),
            ));
        }

        // 12. Live Option B OS sandbox isolation (`bwrap` + `prlimit` + cBPF seccomp) policy gate.
        let sandbox_summary = self
            .registry
            .dispatch_stage1_sandbox_policy_gate(port, &sandbox_policy)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !sandbox_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_SANDBOX_POLICY_REJECTED,
                format!(
                    "Stage-1 SandboxPolicyGate refused sandbox policy frame with rc={}",
                    sandbox_summary.status
                ),
            ));
        }

        // 13. Live WASM `T2_PORTABLE_BYTECODE` honest tier, import allowlist & LMS custody gate.
        let wasm_t2_summary = self
            .registry
            .dispatch_stage1_wasm_t2_admit_gate(port, &wasm_t2_admit)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !wasm_t2_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_WASM_T2_ADMIT_REJECTED,
                format!(
                    "Stage-1 WasmT2AdmitGate refused WASM T2 admission frame with rc={}",
                    wasm_t2_summary.status
                ),
            ));
        }

        // 14. Live Option B `ReleaseReceipt` triple-kernel quorum & Vermilion boundary gate.
        let receipt_summary = self
            .registry
            .dispatch_stage1_receipt_quorum_gate(port, &receipt_quorum)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !receipt_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_RECEIPT_QUORUM_REJECTED,
                format!(
                    "Stage-1 ReceiptQuorumGate refused receipt quorum frame with rc={}",
                    receipt_summary.status
                ),
            ));
        }

        // 15. Live 4-layer pilot binding, host ISA wire-ID & ResidualAssumption completeness gate.
        let pilot_summary = self
            .registry
            .dispatch_stage1_pilot_binding_gate(port, &pilot_binding)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !pilot_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_PILOT_BINDING_REJECTED,
                format!(
                    "Stage-1 PilotBindingGate refused pilot binding frame with rc={}",
                    pilot_summary.status
                ),
            ));
        }

        // 16. Live `.nssa` `os_roles` & v2 `SwImportId` authority invariants gate.
        let os_roles_summary = self
            .registry
            .dispatch_stage1_os_roles_gate(port, &os_roles)
            .map_err(|err| Failure::new(err.code, err.message))?;
        if !os_roles_summary.is_valid() {
            return Err(Failure::new(
                E_STAGE1_GATE_OS_ROLES_REJECTED,
                format!(
                    "Stage-1 OsRolesGate refused os_roles authority frame with rc={}",
                    os_roles_summary.status
                ),
            ));
        }

        let npkg_len_u64 = u64::try_from(npkg_v3_header_wire.len()).map_err(|_| {
            Failure::new(
                E_STAGE1_GATE_NPKG_V3_HEADER_REJECTED,
                "Stage-1 npkg_v3_header_wire length overflow",
            )
        })?;
        let nld1_len_u64 = u64::try_from(nld1_header_wire.len()).map_err(|_| {
            Failure::new(
                E_STAGE1_GATE_NLD1_HEADER_REJECTED,
                "Stage-1 nld1_header_wire length overflow",
            )
        })?;
        let elf_pvh_len_u64 = u64::try_from(elf_pvh_image_wire.len()).map_err(|_| {
            Failure::new(
                E_STAGE1_GATE_ELF_PVH_REJECTED,
                "Stage-1 elf_pvh_image_wire length overflow",
            )
        })?;
        let wx_frame = encode_stage1_wx_seal(&wx_seal);
        let manifest_frame = encode_stage1_manifest_pin(&manifest_pin);
        let linked_frame = encode_stage1_linked_subsumption(&linked_subsumption);
        let option_b_frame = encode_stage1_option_b_custody(&option_b_custody);
        let resource_frame = encode_stage1_resource_bound(&resource_bound);
        let sandbox_frame = encode_stage1_sandbox_policy(&sandbox_policy);
        let wasm_t2_frame = encode_stage1_wasm_t2_admit(&wasm_t2_admit);
        let receipt_frame = encode_stage1_receipt_quorum(&receipt_quorum);
        let pilot_frame = encode_stage1_pilot_binding(&pilot_binding);
        let os_roles_frame = encode_stage1_os_roles(&os_roles);
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"noble-execd-stage1-pre-admit-verdict/v6");
        hasher.update(&npkg_len_u64.to_le_bytes());
        hasher.update(npkg_v3_header_wire);
        hasher.update(&nld1_len_u64.to_le_bytes());
        hasher.update(nld1_header_wire);
        hasher.update(&budget_pod);
        hasher.update(&overlay_pod);
        hasher.update(&delta_pod);
        hasher.update(&elf_pvh_len_u64.to_le_bytes());
        hasher.update(elf_pvh_image_wire);
        hasher.update(&wx_frame);
        hasher.update(&manifest_frame);
        hasher.update(&linked_frame);
        hasher.update(&option_b_frame);
        hasher.update(&resource_frame);
        hasher.update(&sandbox_frame);
        hasher.update(&wasm_t2_frame);
        hasher.update(&receipt_frame);
        hasher.update(&pilot_frame);
        hasher.update(&os_roles_frame);
        hasher.update(&npkg_sym_count.to_le_bytes());
        hasher.update(&npkg_total_rx_bytes.to_le_bytes());
        hasher.update(&nld1_decl_count.to_le_bytes());
        hasher.update(&nld1_node_count.to_le_bytes());
        hasher.update(&nld1_payload_off.to_le_bytes());
        hasher.update(&lms_tree_height.to_le_bytes());
        hasher.update(&lms_leaf_index_q.to_le_bytes());
        hasher.update(&nssa_claimed_join_mask.to_le_bytes());
        hasher.update(&nssa_total_params.to_le_bytes());
        hasher.update(&elf_pvh.pt_load_count.to_le_bytes());
        hasher.update(&elf_pvh.rx_load_count.to_le_bytes());
        hasher.update(&elf_pvh.entry_vaddr.to_le_bytes());
        hasher.update(&wx_summary.next_state.to_le_bytes());
        hasher.update(&wx_summary.region_pages.to_le_bytes());
        hasher.update(&wx_summary.sym_end.to_le_bytes());
        hasher.update(&manifest_summary.entry_count.to_le_bytes());
        hasher.update(&manifest_summary.host_isa_id.to_le_bytes());
        hasher.update(&manifest_summary.verified_flag.to_le_bytes());
        hasher.update(&linked_summary.new_gen.to_le_bytes());
        hasher.update(&linked_summary.new_stack_bytes.to_le_bytes());
        hasher.update(&linked_summary.call_depth.to_le_bytes());
        hasher.update(&option_b_summary.nanoda_decls.to_le_bytes());
        hasher.update(&option_b_summary.con_ron_decls.to_le_bytes());
        hasher.update(&option_b_summary.con_ron_jobs.to_le_bytes());
        hasher.update(&resource_summary.composed_steps.to_le_bytes());
        hasher.update(&resource_summary.composed_stack_bytes.to_le_bytes());
        hasher.update(&resource_summary.composed_call_depth.to_le_bytes());
        hasher.update(&sandbox_summary.cpu_seconds_cap.to_le_bytes());
        hasher.update(&sandbox_summary.wall_timeout_ms.to_le_bytes());
        hasher.update(&sandbox_summary.ro_mount_mask.to_le_bytes());
        hasher.update(&wasm_t2_summary.module_len.to_le_bytes());
        hasher.update(&wasm_t2_summary.execution_tier.to_le_bytes());
        hasher.update(&wasm_t2_summary.required_residual_mask.to_le_bytes());
        hasher.update(&receipt_summary.observed_depth_rank.to_le_bytes());
        hasher.update(&receipt_summary.con_ron_decls.to_le_bytes());
        hasher.update(&receipt_summary.vermilion_audited_obligations.to_le_bytes());
        hasher.update(&pilot_summary.verification_tier.to_le_bytes());
        hasher.update(&pilot_summary.host_isa_wire_id.to_le_bytes());
        hasher.update(&pilot_summary.required_residual_mask.to_le_bytes());
        hasher.update(&os_roles_summary.total_arity.to_le_bytes());
        hasher.update(&os_roles_summary.callee_count.to_le_bytes());
        hasher.update(&os_roles_summary.defined_mask.to_le_bytes());

        Ok(Stage1PreAdmittedVerdict {
            policy: Stage1DispatchPolicy::StrictNpkgV3Only,
            npkg_sym_count,
            npkg_total_rx_bytes,
            nld1_decl_count,
            nld1_node_count,
            nld1_payload_off,
            lms_tree_height,
            lms_leaf_index_q,
            nssa_claimed_join_mask,
            nssa_total_params,
            elf_pt_load_count: elf_pvh.pt_load_count,
            elf_rx_load_count: elf_pvh.rx_load_count,
            elf_entry_vaddr: elf_pvh.entry_vaddr,
            wx_next_state: wx_summary.next_state,
            wx_region_pages: wx_summary.region_pages,
            wx_sym_end: wx_summary.sym_end,
            manifest_entry_count: manifest_summary.entry_count,
            manifest_host_isa_id: manifest_summary.host_isa_id,
            manifest_verified_flag: manifest_summary.verified_flag,
            linked_new_gen: linked_summary.new_gen,
            linked_new_stack_bytes: linked_summary.new_stack_bytes,
            linked_call_depth: linked_summary.call_depth,
            option_b_nanoda_decls: option_b_summary.nanoda_decls,
            option_b_con_ron_decls: option_b_summary.con_ron_decls,
            option_b_con_ron_jobs: option_b_summary.con_ron_jobs,
            resource_composed_steps: resource_summary.composed_steps,
            resource_composed_stack_bytes: resource_summary.composed_stack_bytes,
            resource_composed_call_depth: resource_summary.composed_call_depth,
            sandbox_cpu_seconds_cap: sandbox_summary.cpu_seconds_cap,
            sandbox_wall_timeout_ms: sandbox_summary.wall_timeout_ms,
            sandbox_ro_mount_mask: sandbox_summary.ro_mount_mask,
            wasm_t2_module_len: wasm_t2_summary.module_len,
            wasm_t2_execution_tier: wasm_t2_summary.execution_tier,
            wasm_t2_required_residual_mask: wasm_t2_summary.required_residual_mask,
            receipt_observed_depth_rank: receipt_summary.observed_depth_rank,
            receipt_con_ron_decls: receipt_summary.con_ron_decls,
            receipt_vermilion_audited_obligations: receipt_summary.vermilion_audited_obligations,
            pilot_verification_tier: pilot_summary.verification_tier,
            pilot_host_isa_wire_id: pilot_summary.host_isa_wire_id,
            pilot_required_residual_mask: pilot_summary.required_residual_mask,
            os_roles_total_arity: os_roles_summary.total_arity,
            os_roles_callee_count: os_roles_summary.callee_count,
            os_roles_defined_mask: os_roles_summary.defined_mask,
            verdict_blake3: *hasher.finalize().as_bytes(),
        })
    }
}

/// Persistent firewall policy configuration seeded into `%ctx` of `noble_firewall_step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FirewallPolicyConfig {
    pub prod_mode: bool,
    pub allowed_action_mask: u64,
    pub allowed_egress_class_mask: u64,
    pub allowed_egress_ports: [u64; 4],
    pub byte_budget_limit: u64,
    pub max_ops: u64,
}

/// Incoming agent firewall request evaluated live by `noble_firewall_step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FirewallRequest<'a> {
    pub action_class_bit: u64,
    pub dev_key_flag: bool,
    pub key_digest_prefix: u64,
    pub grant_rights_mask: u64,
    pub req_rights_mask: u64,
    pub egress_class_mask: u64,
    pub egress_port: u64,
    pub req_bytes: u64,
    pub path: &'a [u8],
}

/// Closed fail-closed denial reason decoded from `noble_firewall_step` return code & `%ctx[8..16)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirewallDenyReason {
    BadOp,
    BadFrame,
    DevKeyInProd,
    CapEscalation,
    PathConfinement,
    EgressNotAllowed,
    BudgetExhausted,
    ActionNotAllowed,
}

impl FirewallDenyReason {
    pub const fn as_u64(self) -> u64 {
        match self {
            Self::BadOp => 1,
            Self::BadFrame => 2,
            Self::DevKeyInProd => 3,
            Self::CapEscalation => 4,
            Self::PathConfinement => 5,
            Self::EgressNotAllowed => 6,
            Self::BudgetExhausted => 7,
            Self::ActionNotAllowed => 8,
        }
    }

    pub fn from_u64(raw: u64) -> Result<Self, Failure> {
        match raw {
            1 => Ok(Self::BadOp),
            2 => Ok(Self::BadFrame),
            3 => Ok(Self::DevKeyInProd),
            4 => Ok(Self::CapEscalation),
            5 => Ok(Self::PathConfinement),
            6 => Ok(Self::EgressNotAllowed),
            7 => Ok(Self::BudgetExhausted),
            8 => Ok(Self::ActionNotAllowed),
            other => Err(Failure::new(
                E_FIREWALL_MALFORMED_DECISION,
                format!("unknown firewall deny reason code {other}"),
            )),
        }
    }
}

/// Structured fail-closed denial returned when `noble_firewall_step` refuses a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FirewallDenyDecision {
    pub reason: FirewallDenyReason,
    pub raw_rc: i64,
    pub remaining_budget: u64,
    pub generation: u64,
}

/// Private-field, non-forgeable linear permit minted exclusively by
/// [`Stage1AdmittedFirewallKernel::evaluate_firewall_request`] when `noble_firewall_step`
/// returns `ALLOW (0)` live on host silicon under [`Stage1DispatchPolicy::StrictNpkgV3Only`].
///
/// External callers cannot forge an allow permit via struct literal construction:
///
/// ```compile_fail,E0451
/// use noble_execd::stage1_admit_gate::FirewallAllowPermit;
/// let _forged = FirewallAllowPermit {
///     package_blake3: [0u8; 32],
///     exec_text_blake3: [0u8; 32],
///     generation: 1,
///     action_class_bit: 1,
///     grant_rights_mask: 1,
///     req_rights_mask: 1,
///     egress_class_mask: 0,
///     egress_port: 0,
///     charged_bytes: 0,
///     remaining_budget: 1024,
///     request_blake3: [0u8; 32],
/// };
/// ```
///
/// External callers cannot destructure private fields of an allow permit:
///
/// ```compile_fail,E0451
/// use noble_execd::stage1_admit_gate::FirewallAllowPermit;
/// fn steal(permit: FirewallAllowPermit) -> u64 {
///     let FirewallAllowPermit { remaining_budget, .. } = permit;
///     remaining_budget
/// }
/// ```
///
/// Linear allow permits cannot be duplicated via `.clone()`:
///
/// ```compile_fail,E0599
/// use noble_execd::stage1_admit_gate::FirewallAllowPermit;
/// fn dup(permit: FirewallAllowPermit) -> FirewallAllowPermit {
///     permit.clone()
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct FirewallAllowPermit {
    package_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    generation: u64,
    action_class_bit: u64,
    grant_rights_mask: u64,
    req_rights_mask: u64,
    egress_class_mask: u64,
    egress_port: u64,
    charged_bytes: u64,
    remaining_budget: u64,
    request_blake3: [u8; 32],
}

impl FirewallAllowPermit {
    pub const fn package_blake3(&self) -> &[u8; 32] {
        &self.package_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn action_class_bit(&self) -> u64 {
        self.action_class_bit
    }

    pub const fn grant_rights_mask(&self) -> u64 {
        self.grant_rights_mask
    }

    pub const fn req_rights_mask(&self) -> u64 {
        self.req_rights_mask
    }

    pub const fn egress_class_mask(&self) -> u64 {
        self.egress_class_mask
    }

    pub const fn egress_port(&self) -> u64 {
        self.egress_port
    }

    pub const fn charged_bytes(&self) -> u64 {
        self.charged_bytes
    }

    pub const fn remaining_budget(&self) -> u64 {
        self.remaining_budget
    }

    pub const fn request_blake3(&self) -> &[u8; 32] {
        &self.request_blake3
    }
}

/// Closed evaluation result returned by [`Stage1AdmittedFirewallKernel::evaluate_firewall_request`].
#[derive(Debug, PartialEq, Eq)]
pub enum FirewallEvalOutcome {
    Allow(FirewallAllowPermit),
    Deny(FirewallDenyDecision),
}

/// Private-field, non-forgeable linear receipt minted exclusively by
/// [`Stage1AdmittedFirewallKernel::hot_swap_firewall_kernel`] after atomically replacing the
/// active RX-sealed `noble_firewall_step` handle and revoking the displaced RX region.
///
/// ```compile_fail,E0451
/// use noble_execd::stage1_admit_gate::FirewallHotSwapReceipt;
/// use noble_verify_core::ports::SealedExecRegion;
/// fn forge(r: SealedExecRegion) -> FirewallHotSwapReceipt {
///     FirewallHotSwapReceipt {
///         old_package_blake3: [0u8; 32],
///         new_package_blake3: [0u8; 32],
///         old_exec_text_blake3: [0u8; 32],
///         new_exec_text_blake3: [0u8; 32],
///         old_sealed_region: r,
///         new_sealed_region: r,
///         old_region_revoked: true,
///         generation: 2,
///     }
/// }
/// ```
///
/// ```compile_fail,E0599
/// use noble_execd::stage1_admit_gate::FirewallHotSwapReceipt;
/// fn dup(r: FirewallHotSwapReceipt) -> FirewallHotSwapReceipt {
///     r.clone()
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct FirewallHotSwapReceipt {
    old_package_blake3: [u8; 32],
    new_package_blake3: [u8; 32],
    old_exec_text_blake3: [u8; 32],
    new_exec_text_blake3: [u8; 32],
    old_sealed_region: SealedExecRegion,
    new_sealed_region: SealedExecRegion,
    old_region_revoked: bool,
    generation: u64,
}

impl FirewallHotSwapReceipt {
    pub const fn old_package_blake3(&self) -> &[u8; 32] {
        &self.old_package_blake3
    }

    pub const fn new_package_blake3(&self) -> &[u8; 32] {
        &self.new_package_blake3
    }

    pub const fn old_exec_text_blake3(&self) -> &[u8; 32] {
        &self.old_exec_text_blake3
    }

    pub const fn new_exec_text_blake3(&self) -> &[u8; 32] {
        &self.new_exec_text_blake3
    }

    pub const fn old_sealed_region(&self) -> SealedExecRegion {
        self.old_sealed_region
    }

    pub const fn new_sealed_region(&self) -> SealedExecRegion {
        self.new_sealed_region
    }

    pub const fn old_region_revoked(&self) -> bool {
        self.old_region_revoked
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }
}

/// Admits and RX-seals a `noble_firewall_step` `.npkg` v3 package strictly through Stage 0's
/// [`admit_stage1_tcb_kernel`] funnel (ZERO local admission or RX-sealing bypasses).
pub fn admit_stage0_firewall_kernel<P: Stage1SealedExec4ArgPort>(
    port: &mut P,
    role: Stage1TcbRole,
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<Stage1AdmittedKernelHandle, Failure> {
    admit_stage1_tcb_kernel(port, role, FIREWALL_STEP_SYMBOL, npkg_bytes, auth, policy)
        .map_err(|err| Failure::new(err.code, err.message))
}

/// Private-field, non-forgeable wrapper holding a Stage-0-admitted, RX-sealed
/// `noble_firewall_step` handle strictly under [`Stage1DispatchPolicy::StrictNpkgV3Only`] plus
/// its monotonic policy/budget `%ctx` state.
///
/// External callers cannot forge this kernel wrapper via struct literal construction:
///
/// ```compile_fail,E0451
/// use noble_embed::stage1_store_boot::Stage1AdmittedKernelHandle;
/// use noble_execd::stage1_admit_gate::{Stage1AdmittedFirewallKernel, FIREWALL_CTX_BYTES};
/// fn forge(handle: Stage1AdmittedKernelHandle) -> Stage1AdmittedFirewallKernel {
///     Stage1AdmittedFirewallKernel {
///         handle,
///         generation: 1,
///         ctx: [0u8; FIREWALL_CTX_BYTES],
///     }
/// }
/// ```
///
/// Linear kernel handles cannot be duplicated via `.clone()`:
///
/// ```compile_fail,E0599
/// use noble_execd::stage1_admit_gate::Stage1AdmittedFirewallKernel;
/// fn dup(k: Stage1AdmittedFirewallKernel) -> Stage1AdmittedFirewallKernel {
///     k.clone()
/// }
/// ```
#[derive(Debug)]
pub struct Stage1AdmittedFirewallKernel {
    handle: Stage1AdmittedKernelHandle,
    generation: u64,
    ctx: [u8; FIREWALL_CTX_BYTES],
}

impl Stage1AdmittedFirewallKernel {
    /// Binds a Stage-0-admitted, `WxPageState::RxClean` [`Stage1AdmittedKernelHandle`] exporting
    /// [`FIREWALL_STEP_SYMBOL`] and seeds its persistent policy state into `%ctx`.
    pub fn from_stage0_handle<P: Stage1SealedExec4ArgPort>(
        handle: Stage1AdmittedKernelHandle,
        port: &P,
        policy_cfg: &FirewallPolicyConfig,
    ) -> Result<Self, Failure> {
        validate_firewall_handle(&handle, port)?;
        let ctx = encode_firewall_policy_ctx(policy_cfg);
        Ok(Self {
            handle,
            generation: 1,
            ctx,
        })
    }

    pub const fn handle(&self) -> &Stage1AdmittedKernelHandle {
        &self.handle
    }

    pub const fn policy(&self) -> Stage1DispatchPolicy {
        self.handle.policy()
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn ctx_snapshot(&self) -> &[u8; FIREWALL_CTX_BYTES] {
        &self.ctx
    }

    pub fn remaining_budget(&self) -> Result<u64, Failure> {
        let limit = read_ctx_u64_le(&self.ctx, 40)?;
        let spent = read_ctx_u64_le(&self.ctx, 48)?;
        Ok(limit.saturating_sub(spent))
    }

    pub fn spent_bytes(&self) -> Result<u64, Failure> {
        read_ctx_u64_le(&self.ctx, 48)
    }

    pub fn allowed_op_count(&self) -> Result<u64, Failure> {
        read_ctx_u64_le(&self.ctx, 56)
    }

    pub fn denied_op_count(&self) -> Result<u64, Failure> {
        read_ctx_u64_le(&self.ctx, 112)
    }

    pub fn into_handle(self) -> Stage1AdmittedKernelHandle {
        self.handle
    }

    /// Evaluates one [`FirewallRequest`] live on `port` strictly through the sealed RX
    /// `noble_firewall_step` kernel (ZERO Rust fallback), minting [`FirewallAllowPermit`] on
    /// `ALLOW (0)` or returning [`FirewallDenyDecision`] on any fail-closed refusal.
    pub fn evaluate_firewall_request<P: Stage1SealedExec4ArgPort>(
        &mut self,
        port: &P,
        request: &FirewallRequest<'_>,
    ) -> Result<FirewallEvalOutcome, Failure> {
        validate_firewall_handle(&self.handle, port)?;

        let (io_orig, frame_len) = encode_firewall_request_io(request)?;
        let frame_len_i64 = i64::try_from(frame_len).map_err(|_| {
            Failure::new(
                E_FIREWALL_FRAME_TOO_LARGE,
                "firewall request frame length exceeds i64",
            )
        })?;
        let mut io_copy = io_orig;
        let mut ctx_next = self.ctx;

        let io_len_u64 = u64::try_from(io_copy.len()).map_err(|_| {
            Failure::new(
                E_FIREWALL_FRAME_TOO_LARGE,
                "firewall %io buffer length overflow",
            )
        })?;
        let ctx_len_u64 = u64::try_from(ctx_next.len()).map_err(|_| {
            Failure::new(
                E_FIREWALL_FRAME_TOO_LARGE,
                "firewall %ctx buffer length overflow",
            )
        })?;
        let _verus_dispatch_witness = verify_stage1_dispatch_frame_policy(
            self.handle.role().verus_role_id(),
            true,
            true,
            io_len_u64,
            ctx_len_u64,
            1,
        )
        .map_err(|e| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Verus stage1_boot_core dispatch frame rejected: {e:?}"),
            )
        })?;

        let mut args = Stage1CallArgs {
            buf0: &mut ctx_next,
            buf1: &mut io_copy,
            op: FIREWALL_OP_EVALUATE,
            arg: frame_len_i64,
        };
        let rc = port
            .invoke_sealed_4arg(
                self.handle.sealed_region(),
                self.handle.symbol_exec_offset(),
                self.handle.symbol_size_bytes(),
                &mut args,
            )
            .map_err(|err| Failure::new(err.code, err.message))?;

        if io_copy != io_orig {
            return Err(Failure::new(
                E_STAGE1_TCB_IO_MUTATED,
                "Stage-1 firewall kernel violated read-only %io immutability contract",
            ));
        }

        let decision_code = read_ctx_u64_le(&ctx_next, 0)?;
        let reason_code = read_ctx_u64_le(&ctx_next, 8)?;
        let remaining_budget = read_ctx_u64_le(&ctx_next, 16)?;

        self.ctx = ctx_next;

        if rc == 0 {
            if decision_code != 0 || reason_code != 0 {
                return Err(Failure::new(
                    E_FIREWALL_MALFORMED_DECISION,
                    format!(
                        "firewall returned rc=0 with non-ALLOW header (decision={decision_code}, reason={reason_code})"
                    ),
                ));
            }
            let request_blake3 = *blake3::hash(&io_orig[..frame_len]).as_bytes();
            let FirewallRequest {
                action_class_bit,
                dev_key_flag: _,
                key_digest_prefix: _,
                grant_rights_mask,
                req_rights_mask,
                egress_class_mask,
                egress_port,
                req_bytes,
                path: _,
            } = *request;
            return Ok(FirewallEvalOutcome::Allow(FirewallAllowPermit {
                package_blake3: *self.handle.package_blake3(),
                exec_text_blake3: *self.handle.exec_text_blake3(),
                generation: self.generation,
                action_class_bit,
                grant_rights_mask,
                req_rights_mask,
                egress_class_mask,
                egress_port,
                charged_bytes: req_bytes,
                remaining_budget,
                request_blake3,
            }));
        }

        let rc_u64 = u64::try_from(rc).map_err(|_| {
            Failure::new(
                E_FIREWALL_MALFORMED_DECISION,
                format!("firewall returned unexpected negative rc={rc}"),
            )
        })?;
        if decision_code != 1 || reason_code != rc_u64 {
            return Err(Failure::new(
                E_FIREWALL_MALFORMED_DECISION,
                format!(
                    "firewall deny header mismatch: rc={rc}, decision={decision_code}, reason={reason_code}"
                ),
            ));
        }
        let reason = FirewallDenyReason::from_u64(reason_code)?;
        Ok(FirewallEvalOutcome::Deny(FirewallDenyDecision {
            reason,
            raw_rc: rc,
            remaining_budget,
            generation: self.generation,
        }))
    }

    /// Atomically W^X hot-swaps the active `noble_firewall_step` kernel to a freshly
    /// Stage-0-admitted, `WxPageState::RxClean` replacement handle, revoking the displaced RX
    /// region to `GuardUnmapped` via [`RevocableExecMemoryPort`] while preserving monotonic
    /// policy/budget state in `%ctx`.
    pub fn hot_swap_firewall_kernel<P: Stage1SealedExec4ArgPort + RevocableExecMemoryPort>(
        &mut self,
        port: &mut P,
        new_handle: Stage1AdmittedKernelHandle,
    ) -> Result<FirewallHotSwapReceipt, Failure> {
        validate_firewall_handle(&new_handle, port)?;
        let cur_gen = self.generation;
        let next_gen = cur_gen.checked_add(1).ok_or_else(|| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "firewall kernel generation overflow",
            )
        })?;

        let old_region = self.handle.sealed_region();
        let new_region = new_handle.sealed_region();
        if old_region.region_id() == new_region.region_id() {
            return Err(Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "replacement firewall RX region must be distinct from incumbent region",
            ));
        }
        let new_sym_size_u64 = u64::try_from(new_handle.symbol_size_bytes()).map_err(|_| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "replacement firewall symbol size overflow",
            )
        })?;
        let _verus_cutover_witness = verify_stage1_hotswap_cutover_policy(
            self.handle.role().verus_role_id(),
            new_handle.role().verus_role_id(),
            cur_gen,
            next_gen,
            true,
            new_handle.binding().admitted(),
            new_sym_size_u64,
        )
        .map_err(|e| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Verus stage1_boot_core cutover rejected: {e:?}"),
            )
        })?;

        port.revoke_rx_region(old_region)
            .map_err(|err| Failure::new(E_STAGE1_TCB_REVOKE_FAILED, err.message))?;

        let new_package_blake3 = *new_handle.package_blake3();
        let new_exec_text_blake3 = *new_handle.exec_text_blake3();
        let old_handle = core::mem::replace(&mut self.handle, new_handle);
        self.generation = next_gen;

        Ok(FirewallHotSwapReceipt {
            old_package_blake3: *old_handle.package_blake3(),
            new_package_blake3,
            old_exec_text_blake3: *old_handle.exec_text_blake3(),
            new_exec_text_blake3,
            old_sealed_region: old_region,
            new_sealed_region: new_region,
            old_region_revoked: true,
            generation: next_gen,
        })
    }
}

fn validate_firewall_handle<P: Stage1SealedExec4ArgPort>(
    handle: &Stage1AdmittedKernelHandle,
    port: &P,
) -> Result<(), Failure> {
    match handle.policy() {
        Stage1DispatchPolicy::StrictNpkgV3Only => {}
    }
    let binding = handle.binding();
    if !binding.admitted()
        || !binding.spec_verified()
        || !binding.statement_bound()
        || !binding.code_bound()
        || !binding.authenticated()
        || handle.verus_genesis_witness_count() < 1
    {
        return Err(Failure::new(
            E_FIREWALL_NPKG_NOT_ADMITTED,
            "Stage-0 firewall handle lacks complete verified admission evidence",
        ));
    }
    if handle.symbol_name() != FIREWALL_STEP_SYMBOL {
        return Err(Failure::new(
            E_FIREWALL_NPKG_SYMBOL_MISMATCH,
            format!(
                "expected Stage-0 firewall symbol `{FIREWALL_STEP_SYMBOL}`, got `{}`",
                handle.symbol_name()
            ),
        ));
    }
    let sym_end = handle
        .symbol_exec_offset()
        .checked_add(handle.symbol_size_bytes())
        .ok_or_else(|| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "Stage-0 firewall symbol range overflow",
            )
        })?;
    if handle.symbol_size_bytes() == 0 || sym_end > handle.sealed_region().byte_len() {
        return Err(Failure::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-0 firewall symbol range out of sealed RX region bounds",
        ));
    }
    let state = port
        .region_state(handle.sealed_region().region_id())
        .map_err(|err| Failure::new(E_STAGE1_TCB_SEAL_STATE_INVALID, err.message))?;
    match state {
        WxPageState::RxClean => Ok(()),
        WxPageState::RwNx => Err(Failure::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-0 firewall region is not sealed WxPageState::RxClean",
        )),
    }
}

fn encode_firewall_policy_ctx(cfg: &FirewallPolicyConfig) -> [u8; FIREWALL_CTX_BYTES] {
    let FirewallPolicyConfig {
        prod_mode,
        allowed_action_mask,
        allowed_egress_class_mask,
        allowed_egress_ports,
        byte_budget_limit,
        max_ops,
    } = *cfg;
    let mut ctx = [0u8; FIREWALL_CTX_BYTES];
    ctx[0..8].copy_from_slice(&1u64.to_le_bytes());
    ctx[8..16].copy_from_slice(&1u64.to_le_bytes());
    ctx[16..24].copy_from_slice(&byte_budget_limit.to_le_bytes());
    ctx[24..32].copy_from_slice(&u64::from(prod_mode).to_le_bytes());
    ctx[32..40].copy_from_slice(&allowed_egress_class_mask.to_le_bytes());
    ctx[40..48].copy_from_slice(&byte_budget_limit.to_le_bytes());
    ctx[48..56].copy_from_slice(&0u64.to_le_bytes());
    ctx[56..64].copy_from_slice(&0u64.to_le_bytes());
    ctx[64..72].copy_from_slice(&max_ops.to_le_bytes());
    ctx[72..80].copy_from_slice(&allowed_action_mask.to_le_bytes());
    ctx[80..88].copy_from_slice(&allowed_egress_ports[0].to_le_bytes());
    ctx[88..96].copy_from_slice(&allowed_egress_ports[1].to_le_bytes());
    ctx[96..104].copy_from_slice(&allowed_egress_ports[2].to_le_bytes());
    ctx[104..112].copy_from_slice(&allowed_egress_ports[3].to_le_bytes());
    ctx[112..120].copy_from_slice(&0u64.to_le_bytes());
    ctx
}

fn encode_firewall_request_io(
    req: &FirewallRequest<'_>,
) -> Result<([u8; FIREWALL_IO_BYTES], usize), Failure> {
    let FirewallRequest {
        action_class_bit,
        dev_key_flag,
        key_digest_prefix,
        grant_rights_mask,
        req_rights_mask,
        egress_class_mask,
        egress_port,
        req_bytes,
        path,
    } = *req;
    let frame_len = FIREWALL_REQ_HEADER_BYTES
        .checked_add(path.len())
        .ok_or_else(|| {
            Failure::new(E_FIREWALL_FRAME_TOO_LARGE, "firewall frame length overflow")
        })?;
    if frame_len > FIREWALL_IO_BYTES {
        return Err(Failure::new(
            E_FIREWALL_FRAME_TOO_LARGE,
            format!("firewall request frame length {frame_len} exceeds {FIREWALL_IO_BYTES}"),
        ));
    }
    let path_len_u64 = u64::try_from(path.len())
        .map_err(|_| Failure::new(E_FIREWALL_FRAME_TOO_LARGE, "firewall path length overflow"))?;
    let mut io = [0u8; FIREWALL_IO_BYTES];
    io[0..8].copy_from_slice(&FIREWALL_REQ_MAGIC.to_le_bytes());
    io[8..16].copy_from_slice(&action_class_bit.to_le_bytes());
    io[16..24].copy_from_slice(&u64::from(dev_key_flag).to_le_bytes());
    io[24..32].copy_from_slice(&key_digest_prefix.to_le_bytes());
    io[32..40].copy_from_slice(&grant_rights_mask.to_le_bytes());
    io[40..48].copy_from_slice(&req_rights_mask.to_le_bytes());
    io[48..56].copy_from_slice(&egress_class_mask.to_le_bytes());
    io[56..64].copy_from_slice(&egress_port.to_le_bytes());
    io[64..72].copy_from_slice(&req_bytes.to_le_bytes());
    io[72..80].copy_from_slice(&path_len_u64.to_le_bytes());
    let dst = io
        .get_mut(FIREWALL_REQ_HEADER_BYTES..frame_len)
        .ok_or_else(|| {
            Failure::new(
                E_FIREWALL_FRAME_TOO_LARGE,
                "firewall request path slice out of bounds",
            )
        })?;
    dst.copy_from_slice(path);
    Ok((io, frame_len))
}

fn read_ctx_u64_le(ctx: &[u8; FIREWALL_CTX_BYTES], offset: usize) -> Result<u64, Failure> {
    let end = offset
        .checked_add(8)
        .ok_or_else(|| Failure::new(E_FIREWALL_MALFORMED_DECISION, "firewall %ctx offset wrap"))?;
    let bytes: [u8; 8] = ctx
        .get(offset..end)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| Failure::new(E_FIREWALL_MALFORMED_DECISION, "firewall %ctx u64 OOB"))?;
    Ok(u64::from_le_bytes(bytes))
}

/// Candidate CAS store-routing & hot-swap refinement request evaluated live by
/// `noble_store_route_step` strictly under [`Stage1DispatchPolicy::StrictNpkgV3Only`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreRouteCandidate {
    pub cand_gen: u64,
    pub cand_spec_id: [u8; 32],
    pub cand_stack_bound: u64,
    pub cand_ct_tier: u64,
    pub cand_dep_closure_hash: [u8; 32],
    pub cand_code_bytes: u64,
    pub max_code_bytes: u64,
    pub is_hotswap: bool,
    pub old_revoked: bool,
}

/// Closed fail-closed denial reason decoded from `noble_store_route_step` return code &
/// `%ctx[8..16)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreRouteDenyReason {
    BadOp,
    BadFrame,
    ZeroSpecId,
    SpecDrift,
    GenRollback,
    StackRegression,
    CtDowngrade,
    CodeSizeBounds,
    OldNotRevoked,
    ZeroDepClosure,
}

impl StoreRouteDenyReason {
    pub const fn as_u64(self) -> u64 {
        match self {
            Self::BadOp => 1,
            Self::BadFrame => 2,
            Self::ZeroSpecId => 3,
            Self::SpecDrift => 4,
            Self::GenRollback => 5,
            Self::StackRegression => 6,
            Self::CtDowngrade => 7,
            Self::CodeSizeBounds => 8,
            Self::OldNotRevoked => 9,
            Self::ZeroDepClosure => 10,
        }
    }

    pub fn from_u64(raw: u64) -> Result<Self, Failure> {
        match raw {
            1 => Ok(Self::BadOp),
            2 => Ok(Self::BadFrame),
            3 => Ok(Self::ZeroSpecId),
            4 => Ok(Self::SpecDrift),
            5 => Ok(Self::GenRollback),
            6 => Ok(Self::StackRegression),
            7 => Ok(Self::CtDowngrade),
            8 => Ok(Self::CodeSizeBounds),
            9 => Ok(Self::OldNotRevoked),
            10 => Ok(Self::ZeroDepClosure),
            other => Err(Failure::new(
                E_STORE_ROUTER_MALFORMED_DECISION,
                format!("unknown store-router deny reason code {other}"),
            )),
        }
    }
}

/// Structured fail-closed denial returned when `noble_store_route_step` refuses a candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreRouteDenyDecision {
    pub reason: StoreRouteDenyReason,
    pub raw_rc: i64,
    pub active_gen: u64,
    pub active_stack_bound: u64,
    pub active_ct_tier: u64,
    pub router_generation: u64,
}

/// Private-field, non-forgeable linear permit minted exclusively by
/// [`Stage1AdmittedStoreRouterKernel::evaluate_route_candidate`] when `noble_store_route_step`
/// returns `ADMIT_ROUTE (0)` live on host silicon under [`Stage1DispatchPolicy::StrictNpkgV3Only`].
///
/// External callers cannot forge a store-route permit via struct literal construction:
///
/// ```compile_fail,E0451
/// use noble_execd::stage1_admit_gate::StoreRoutePermit;
/// let _forged = StoreRoutePermit {
///     package_blake3: [0u8; 32],
///     exec_text_blake3: [0u8; 32],
///     router_generation: 1,
///     admitted_gen: 1,
///     spec_id: [1u8; 32],
///     stack_bound_bytes: 256,
///     ct_tier: 2,
///     dep_closure_hash: [2u8; 32],
///     code_bytes: 512,
///     route_count: 1,
///     is_hotswap: false,
///     request_blake3: [0u8; 32],
/// };
/// ```
///
/// Linear store-route permits cannot be duplicated via `.clone()`:
///
/// ```compile_fail,E0599
/// use noble_execd::stage1_admit_gate::StoreRoutePermit;
/// fn dup(permit: StoreRoutePermit) -> StoreRoutePermit {
///     permit.clone()
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct StoreRoutePermit {
    package_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    router_generation: u64,
    admitted_gen: u64,
    spec_id: [u8; 32],
    stack_bound_bytes: u64,
    ct_tier: u64,
    dep_closure_hash: [u8; 32],
    code_bytes: u64,
    route_count: u64,
    is_hotswap: bool,
    request_blake3: [u8; 32],
}

impl StoreRoutePermit {
    pub const fn package_blake3(&self) -> &[u8; 32] {
        &self.package_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn router_generation(&self) -> u64 {
        self.router_generation
    }

    pub const fn admitted_gen(&self) -> u64 {
        self.admitted_gen
    }

    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    pub const fn stack_bound_bytes(&self) -> u64 {
        self.stack_bound_bytes
    }

    pub const fn ct_tier(&self) -> u64 {
        self.ct_tier
    }

    pub const fn dep_closure_hash(&self) -> &[u8; 32] {
        &self.dep_closure_hash
    }

    pub const fn code_bytes(&self) -> u64 {
        self.code_bytes
    }

    pub const fn route_count(&self) -> u64 {
        self.route_count
    }

    pub const fn is_hotswap(&self) -> bool {
        self.is_hotswap
    }

    pub const fn request_blake3(&self) -> &[u8; 32] {
        &self.request_blake3
    }
}

/// Closed evaluation result returned by
/// [`Stage1AdmittedStoreRouterKernel::evaluate_route_candidate`].
#[derive(Debug, PartialEq, Eq)]
pub enum StoreRouteOutcome {
    Admit(StoreRoutePermit),
    Deny(StoreRouteDenyDecision),
}

/// Private-field, non-forgeable linear receipt minted exclusively by
/// [`Stage1AdmittedStoreRouterKernel::hot_swap_router_kernel`] after atomically replacing the
/// active RX-sealed `noble_store_route_step` handle and revoking the displaced RX region.
///
/// External callers cannot forge a hot-swap receipt via struct literal construction:
///
/// ```compile_fail,E0451
/// use noble_execd::stage1_admit_gate::StoreRouterHotSwapReceipt;
/// use noble_verify_core::ports::SealedExecRegion;
/// fn forge(r: SealedExecRegion) -> StoreRouterHotSwapReceipt {
///     StoreRouterHotSwapReceipt {
///         old_package_blake3: [0u8; 32],
///         new_package_blake3: [0u8; 32],
///         old_exec_text_blake3: [0u8; 32],
///         new_exec_text_blake3: [0u8; 32],
///         old_sealed_region: r,
///         new_sealed_region: r,
///         old_region_revoked: true,
///         generation: 2,
///     }
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct StoreRouterHotSwapReceipt {
    old_package_blake3: [u8; 32],
    new_package_blake3: [u8; 32],
    old_exec_text_blake3: [u8; 32],
    new_exec_text_blake3: [u8; 32],
    old_sealed_region: SealedExecRegion,
    new_sealed_region: SealedExecRegion,
    old_region_revoked: bool,
    generation: u64,
}

impl StoreRouterHotSwapReceipt {
    pub const fn old_package_blake3(&self) -> &[u8; 32] {
        &self.old_package_blake3
    }

    pub const fn new_package_blake3(&self) -> &[u8; 32] {
        &self.new_package_blake3
    }

    pub const fn old_exec_text_blake3(&self) -> &[u8; 32] {
        &self.old_exec_text_blake3
    }

    pub const fn new_exec_text_blake3(&self) -> &[u8; 32] {
        &self.new_exec_text_blake3
    }

    pub const fn old_sealed_region(&self) -> SealedExecRegion {
        self.old_sealed_region
    }

    pub const fn new_sealed_region(&self) -> SealedExecRegion {
        self.new_sealed_region
    }

    pub const fn old_region_revoked(&self) -> bool {
        self.old_region_revoked
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }
}

/// Admits and RX-seals a `noble_store_route_step` `.npkg` v3 package strictly through Stage 0's
/// [`admit_stage1_tcb_kernel`] funnel (ZERO local admission or RX-sealing bypasses).
pub fn admit_stage0_store_router_kernel<P: Stage1SealedExec4ArgPort>(
    port: &mut P,
    role: Stage1TcbRole,
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<Stage1AdmittedKernelHandle, Failure> {
    admit_stage1_tcb_kernel(
        port,
        role,
        STORE_ROUTER_STEP_SYMBOL,
        npkg_bytes,
        auth,
        policy,
    )
    .map_err(|err| Failure::new(err.code, err.message))
}

/// Private-field, non-forgeable wrapper holding a Stage-0-admitted, RX-sealed
/// `noble_store_route_step` handle strictly under [`Stage1DispatchPolicy::StrictNpkgV3Only`]
/// (ZERO Rust fallback) plus its monotonic active CAS slot `%ctx` state.
///
/// Linear store-router kernel handles cannot be duplicated via `.clone()`:
///
/// ```compile_fail,E0599
/// use noble_execd::stage1_admit_gate::Stage1AdmittedStoreRouterKernel;
/// fn dup(k: Stage1AdmittedStoreRouterKernel) -> Stage1AdmittedStoreRouterKernel {
///     k.clone()
/// }
/// ```
#[derive(Debug)]
pub struct Stage1AdmittedStoreRouterKernel {
    handle: Stage1AdmittedKernelHandle,
    generation: u64,
    ctx: [u8; STORE_ROUTER_CTX_BYTES],
}

impl Stage1AdmittedStoreRouterKernel {
    /// Binds a Stage-0-admitted, `WxPageState::RxClean` [`Stage1AdmittedKernelHandle`] exporting
    /// [`STORE_ROUTER_STEP_SYMBOL`] and initializes an empty active CAS routing slot in `%ctx`.
    pub fn from_stage0_handle<P: Stage1SealedExec4ArgPort>(
        handle: Stage1AdmittedKernelHandle,
        port: &P,
    ) -> Result<Self, Failure> {
        validate_store_router_handle(&handle, port)?;
        let mut ctx = [0u8; STORE_ROUTER_CTX_BYTES];
        ctx[0..8].copy_from_slice(&1u64.to_le_bytes());
        ctx[8..16].copy_from_slice(&1u64.to_le_bytes());
        Ok(Self {
            handle,
            generation: 1,
            ctx,
        })
    }

    pub const fn handle(&self) -> &Stage1AdmittedKernelHandle {
        &self.handle
    }

    pub const fn policy(&self) -> Stage1DispatchPolicy {
        self.handle.policy()
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn ctx_snapshot(&self) -> &[u8; STORE_ROUTER_CTX_BYTES] {
        &self.ctx
    }

    pub fn active_gen(&self) -> Result<u64, Failure> {
        read_router_ctx_u64_le(&self.ctx, 16)
    }

    pub fn active_spec_id(&self) -> Result<[u8; 32], Failure> {
        read_router_ctx_bytes32(&self.ctx, 24)
    }

    pub fn active_stack_bound(&self) -> Result<u64, Failure> {
        read_router_ctx_u64_le(&self.ctx, 56)
    }

    pub fn active_ct_tier(&self) -> Result<u64, Failure> {
        read_router_ctx_u64_le(&self.ctx, 64)
    }

    pub fn active_dep_closure_hash(&self) -> Result<[u8; 32], Failure> {
        read_router_ctx_bytes32(&self.ctx, 72)
    }

    pub fn route_count(&self) -> Result<u64, Failure> {
        read_router_ctx_u64_le(&self.ctx, 104)
    }

    pub fn denied_count(&self) -> Result<u64, Failure> {
        read_router_ctx_u64_le(&self.ctx, 112)
    }

    pub fn active_code_bytes(&self) -> Result<u64, Failure> {
        read_router_ctx_u64_le(&self.ctx, 120)
    }

    pub fn into_handle(self) -> Stage1AdmittedKernelHandle {
        self.handle
    }

    /// Evaluates one [`StoreRouteCandidate`] live on `port` strictly through the sealed RX
    /// `noble_store_route_step` kernel (ZERO Rust fallback), minting [`StoreRoutePermit`] on
    /// `ADMIT_ROUTE (0)` or returning [`StoreRouteDenyDecision`] on any fail-closed refusal.
    pub fn evaluate_route_candidate<P: Stage1SealedExec4ArgPort>(
        &mut self,
        port: &P,
        candidate: &StoreRouteCandidate,
    ) -> Result<StoreRouteOutcome, Failure> {
        validate_store_router_handle(&self.handle, port)?;

        let io_orig = encode_store_route_candidate_io(candidate);
        let req_len_i64 = i64::try_from(STORE_ROUTER_REQ_BYTES).map_err(|_| {
            Failure::new(
                E_STORE_ROUTER_FRAME_TOO_LARGE,
                "store-router request frame length exceeds i64",
            )
        })?;
        let mut io_copy = io_orig;
        let mut ctx_next = self.ctx;

        let io_len_u64 = u64::try_from(io_copy.len()).map_err(|_| {
            Failure::new(
                E_STORE_ROUTER_FRAME_TOO_LARGE,
                "store-router %io buffer length overflow",
            )
        })?;
        let ctx_len_u64 = u64::try_from(ctx_next.len()).map_err(|_| {
            Failure::new(
                E_STORE_ROUTER_FRAME_TOO_LARGE,
                "store-router %ctx buffer length overflow",
            )
        })?;
        let _verus_dispatch_witness = verify_stage1_dispatch_frame_policy(
            self.handle.role().verus_role_id(),
            true,
            true,
            io_len_u64,
            ctx_len_u64,
            1,
        )
        .map_err(|e| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Verus stage1_boot_core dispatch frame rejected: {e:?}"),
            )
        })?;

        let prev_route_count = read_router_ctx_u64_le(&self.ctx, 104)?;
        let mut args = Stage1CallArgs {
            buf0: &mut ctx_next,
            buf1: &mut io_copy,
            op: STORE_ROUTER_OP_ADMIT_ROUTE,
            arg: req_len_i64,
        };
        let rc = port
            .invoke_sealed_4arg(
                self.handle.sealed_region(),
                self.handle.symbol_exec_offset(),
                self.handle.symbol_size_bytes(),
                &mut args,
            )
            .map_err(|err| Failure::new(err.code, err.message))?;

        if io_copy != io_orig {
            return Err(Failure::new(
                E_STAGE1_TCB_IO_MUTATED,
                "Stage-1 store-router kernel violated read-only %io immutability contract",
            ));
        }

        let decision_code = read_router_ctx_u64_le(&ctx_next, 0)?;
        let reason_code = read_router_ctx_u64_le(&ctx_next, 8)?;
        let active_gen = read_router_ctx_u64_le(&ctx_next, 16)?;
        let active_spec_id = read_router_ctx_bytes32(&ctx_next, 24)?;
        let active_stack_bound = read_router_ctx_u64_le(&ctx_next, 56)?;
        let active_ct_tier = read_router_ctx_u64_le(&ctx_next, 64)?;
        let active_dep_closure_hash = read_router_ctx_bytes32(&ctx_next, 72)?;
        let route_count = read_router_ctx_u64_le(&ctx_next, 104)?;
        let active_code_bytes = read_router_ctx_u64_le(&ctx_next, 120)?;

        if rc == 0 {
            let StoreRouteCandidate {
                cand_gen,
                cand_spec_id,
                cand_stack_bound,
                cand_ct_tier,
                cand_dep_closure_hash,
                cand_code_bytes,
                max_code_bytes: _,
                is_hotswap,
                old_revoked: _,
            } = *candidate;
            let expected_route_count = prev_route_count.checked_add(1).ok_or_else(|| {
                Failure::new(
                    E_STORE_ROUTER_MALFORMED_DECISION,
                    "store-router route_count overflow on ADMIT_ROUTE",
                )
            })?;
            if decision_code != 0
                || reason_code != 0
                || active_gen != cand_gen
                || active_spec_id != cand_spec_id
                || active_stack_bound != cand_stack_bound
                || active_ct_tier != cand_ct_tier
                || active_dep_closure_hash != cand_dep_closure_hash
                || active_code_bytes != cand_code_bytes
                || route_count != expected_route_count
            {
                return Err(Failure::new(
                    E_STORE_ROUTER_MALFORMED_DECISION,
                    format!(
                        "store-router returned rc=0 with inconsistent %ctx state (decision={decision_code}, reason={reason_code})"
                    ),
                ));
            }
            self.ctx = ctx_next;
            let request_blake3 = *blake3::hash(&io_orig[..STORE_ROUTER_REQ_BYTES]).as_bytes();
            return Ok(StoreRouteOutcome::Admit(StoreRoutePermit {
                package_blake3: *self.handle.package_blake3(),
                exec_text_blake3: *self.handle.exec_text_blake3(),
                router_generation: self.generation,
                admitted_gen: active_gen,
                spec_id: active_spec_id,
                stack_bound_bytes: active_stack_bound,
                ct_tier: active_ct_tier,
                dep_closure_hash: active_dep_closure_hash,
                code_bytes: active_code_bytes,
                route_count,
                is_hotswap,
                request_blake3,
            }));
        }

        let rc_u64 = u64::try_from(rc).map_err(|_| {
            Failure::new(
                E_STORE_ROUTER_MALFORMED_DECISION,
                format!("store-router returned unexpected negative rc={rc}"),
            )
        })?;
        if decision_code != 1
            || reason_code != rc_u64
            || ctx_next[16..112] != self.ctx[16..112]
            || ctx_next[120..128] != self.ctx[120..128]
        {
            return Err(Failure::new(
                E_STORE_ROUTER_MALFORMED_DECISION,
                format!(
                    "store-router deny header or slot immutability mismatch: rc={rc}, decision={decision_code}, reason={reason_code}"
                ),
            ));
        }
        let reason = StoreRouteDenyReason::from_u64(reason_code)?;
        self.ctx = ctx_next;
        Ok(StoreRouteOutcome::Deny(StoreRouteDenyDecision {
            reason,
            raw_rc: rc,
            active_gen,
            active_stack_bound,
            active_ct_tier,
            router_generation: self.generation,
        }))
    }

    /// Atomically W^X hot-swaps the active `noble_store_route_step` kernel to a freshly
    /// Stage-0-admitted, `WxPageState::RxClean` replacement handle, revoking the displaced RX
    /// region to `GuardUnmapped` via [`RevocableExecMemoryPort`] while preserving monotonic
    /// active CAS slot state in `%ctx`.
    pub fn hot_swap_router_kernel<P: Stage1SealedExec4ArgPort + RevocableExecMemoryPort>(
        &mut self,
        port: &mut P,
        new_handle: Stage1AdmittedKernelHandle,
    ) -> Result<StoreRouterHotSwapReceipt, Failure> {
        validate_store_router_handle(&new_handle, port)?;
        let cur_gen = self.generation;
        let next_gen = cur_gen.checked_add(1).ok_or_else(|| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "store-router kernel generation overflow",
            )
        })?;

        let old_region = self.handle.sealed_region();
        let new_region = new_handle.sealed_region();
        if old_region.region_id() == new_region.region_id() {
            return Err(Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "replacement store-router RX region must be distinct from incumbent region",
            ));
        }
        let new_sym_size_u64 = u64::try_from(new_handle.symbol_size_bytes()).map_err(|_| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "replacement store-router symbol size overflow",
            )
        })?;
        let _verus_cutover_witness = verify_stage1_hotswap_cutover_policy(
            self.handle.role().verus_role_id(),
            new_handle.role().verus_role_id(),
            cur_gen,
            next_gen,
            true,
            new_handle.binding().admitted(),
            new_sym_size_u64,
        )
        .map_err(|e| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Verus stage1_boot_core cutover rejected: {e:?}"),
            )
        })?;

        port.revoke_rx_region(old_region)
            .map_err(|err| Failure::new(E_STAGE1_TCB_REVOKE_FAILED, err.message))?;

        let new_package_blake3 = *new_handle.package_blake3();
        let new_exec_text_blake3 = *new_handle.exec_text_blake3();
        let old_handle = core::mem::replace(&mut self.handle, new_handle);
        self.generation = next_gen;

        Ok(StoreRouterHotSwapReceipt {
            old_package_blake3: *old_handle.package_blake3(),
            new_package_blake3,
            old_exec_text_blake3: *old_handle.exec_text_blake3(),
            new_exec_text_blake3,
            old_sealed_region: old_region,
            new_sealed_region: new_region,
            old_region_revoked: true,
            generation: next_gen,
        })
    }
}

fn validate_store_router_handle<P: Stage1SealedExec4ArgPort>(
    handle: &Stage1AdmittedKernelHandle,
    port: &P,
) -> Result<(), Failure> {
    match handle.policy() {
        Stage1DispatchPolicy::StrictNpkgV3Only => {}
    }
    let binding = handle.binding();
    if !binding.admitted()
        || !binding.spec_verified()
        || !binding.statement_bound()
        || !binding.code_bound()
        || !binding.authenticated()
        || handle.verus_genesis_witness_count() < 1
    {
        return Err(Failure::new(
            E_STORE_ROUTER_NPKG_NOT_ADMITTED,
            "Stage-0 store-router handle lacks complete verified admission evidence",
        ));
    }
    if handle.symbol_name() != STORE_ROUTER_STEP_SYMBOL {
        return Err(Failure::new(
            E_STORE_ROUTER_NPKG_SYMBOL_MISMATCH,
            format!(
                "expected Stage-0 store-router symbol `{STORE_ROUTER_STEP_SYMBOL}`, got `{}`",
                handle.symbol_name()
            ),
        ));
    }
    let sym_end = handle
        .symbol_exec_offset()
        .checked_add(handle.symbol_size_bytes())
        .ok_or_else(|| {
            Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "Stage-0 store-router symbol range overflow",
            )
        })?;
    if handle.symbol_size_bytes() == 0 || sym_end > handle.sealed_region().byte_len() {
        return Err(Failure::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-0 store-router symbol range out of sealed RX region bounds",
        ));
    }
    let state = port
        .region_state(handle.sealed_region().region_id())
        .map_err(|err| Failure::new(E_STAGE1_TCB_SEAL_STATE_INVALID, err.message))?;
    match state {
        WxPageState::RxClean => Ok(()),
        WxPageState::RwNx => Err(Failure::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-0 store-router region is not sealed WxPageState::RxClean",
        )),
    }
}

fn encode_store_route_candidate_io(cand: &StoreRouteCandidate) -> [u8; STORE_ROUTER_IO_BYTES] {
    let StoreRouteCandidate {
        cand_gen,
        cand_spec_id,
        cand_stack_bound,
        cand_ct_tier,
        cand_dep_closure_hash,
        cand_code_bytes,
        max_code_bytes,
        is_hotswap,
        old_revoked,
    } = *cand;
    let mut io = [0u8; STORE_ROUTER_IO_BYTES];
    io[0..8].copy_from_slice(&STORE_ROUTER_REQ_MAGIC.to_le_bytes());
    io[8..16].copy_from_slice(&cand_gen.to_le_bytes());
    io[16..48].copy_from_slice(&cand_spec_id);
    io[48..56].copy_from_slice(&cand_stack_bound.to_le_bytes());
    io[56..64].copy_from_slice(&cand_ct_tier.to_le_bytes());
    io[64..96].copy_from_slice(&cand_dep_closure_hash);
    io[96..104].copy_from_slice(&cand_code_bytes.to_le_bytes());
    io[104..112].copy_from_slice(&max_code_bytes.to_le_bytes());
    io[112..120].copy_from_slice(&u64::from(is_hotswap).to_le_bytes());
    io[120..128].copy_from_slice(&u64::from(old_revoked).to_le_bytes());
    io
}

fn read_router_ctx_u64_le(
    ctx: &[u8; STORE_ROUTER_CTX_BYTES],
    offset: usize,
) -> Result<u64, Failure> {
    let end = offset.checked_add(8).ok_or_else(|| {
        Failure::new(
            E_STORE_ROUTER_MALFORMED_DECISION,
            "store-router %ctx offset wrap",
        )
    })?;
    let bytes: [u8; 8] = ctx
        .get(offset..end)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| {
            Failure::new(
                E_STORE_ROUTER_MALFORMED_DECISION,
                "store-router %ctx u64 OOB",
            )
        })?;
    Ok(u64::from_le_bytes(bytes))
}

fn read_router_ctx_bytes32(
    ctx: &[u8; STORE_ROUTER_CTX_BYTES],
    offset: usize,
) -> Result<[u8; 32], Failure> {
    let end = offset.checked_add(32).ok_or_else(|| {
        Failure::new(
            E_STORE_ROUTER_MALFORMED_DECISION,
            "store-router %ctx 32B offset wrap",
        )
    })?;
    let bytes: [u8; 32] = ctx
        .get(offset..end)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| {
            Failure::new(
                E_STORE_ROUTER_MALFORMED_DECISION,
                "store-router %ctx [u8; 32] OOB",
            )
        })?;
    Ok(bytes)
}
