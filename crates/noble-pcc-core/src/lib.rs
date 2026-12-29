#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
pub mod boot_attest_core;
pub mod ca_fs;
pub mod canonical_encode_core;
pub mod cap_arena;
pub mod ceremony_journal_core;
pub mod daemon_shell_trace_core;
pub mod dossier_gate_core;
pub mod egress_core;
pub mod execd_slot_core;
pub mod firewall_http_core;
pub mod gossip_peer_core;
pub mod hss_state_core;
#[cfg(not(verus_keep_ghost))]
pub use noble_pcc_elf_core::{
    admission_core, binary_delta_core, blake3_core, bound_dominance_core, dag_scc_core,
    elf64_loader, extent_math, interval_math, lean_kernel_arena_core, lean_kernel_ind_core,
    lean_kernel_level_core, lean_kernel_whnf_core, linked_window_core, meta_audit_core,
    nld1_nfat_core, npkg_header_core, npkg_v3_manifest_core, npkg_v3_seal_core, nssa_merkle_core,
    optb_stmt_core, option_b_base_stage_core, option_b_ndjson_core, option_b_receipt_core,
    option_b_sandbox_policy_core, ouroboros_binding_core, pqc_lms_core, receipt_admit_core,
    ssa_definit_core, store_link_core, tcb_parsers, text_early_cutoff, vc_cert_checker_core,
    wx_hotswap_core,
};
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/admission_core.rs"]
pub mod admission_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/binary_delta_core.rs"]
pub mod binary_delta_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/blake3_core.rs"]
pub mod blake3_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/bound_dominance_core.rs"]
pub mod bound_dominance_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/dag_scc_core.rs"]
pub mod dag_scc_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/elf64_loader.rs"]
pub mod elf64_loader;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/extent_math.rs"]
pub mod extent_math;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/interval_math.rs"]
pub mod interval_math;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/lean_kernel_arena_core.rs"]
pub mod lean_kernel_arena_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/lean_kernel_ind_core.rs"]
pub mod lean_kernel_ind_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/lean_kernel_level_core.rs"]
pub mod lean_kernel_level_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/lean_kernel_whnf_core.rs"]
pub mod lean_kernel_whnf_core;
pub mod linear_ring;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/linked_window_core.rs"]
pub mod linked_window_core;
pub mod mesh_proto;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/meta_audit_core.rs"]
pub mod meta_audit_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/nld1_nfat_core.rs"]
pub mod nld1_nfat_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/npkg_header_core.rs"]
pub mod npkg_header_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/npkg_v3_manifest_core.rs"]
pub mod npkg_v3_manifest_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/npkg_v3_seal_core.rs"]
pub mod npkg_v3_seal_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/nssa_merkle_core.rs"]
pub mod nssa_merkle_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/optb_stmt_core.rs"]
pub mod optb_stmt_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/option_b_base_stage_core.rs"]
pub mod option_b_base_stage_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/option_b_ndjson_core.rs"]
pub mod option_b_ndjson_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/option_b_receipt_core.rs"]
pub mod option_b_receipt_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/option_b_sandbox_policy_core.rs"]
pub mod option_b_sandbox_policy_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/ouroboros_binding_core.rs"]
pub mod ouroboros_binding_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/pqc_lms_core.rs"]
pub mod pqc_lms_core;
pub mod pvh_pt_audit;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/receipt_admit_core.rs"]
pub mod receipt_admit_core;
pub mod sip_loader;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/ssa_definit_core.rs"]
pub mod ssa_definit_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/store_link_core.rs"]
pub mod store_link_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/tcb_parsers/mod.rs"]
pub mod tcb_parsers;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/text_early_cutoff.rs"]
pub mod text_early_cutoff;
#[cfg(verus_keep_ghost)]
pub mod unit_proofs_elf;
#[cfg(verus_keep_ghost)]
pub mod unit_proofs_pcc;
#[cfg(verus_keep_ghost)]
pub mod unit_proofs_pvh;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/vc_cert_checker_core.rs"]
pub mod vc_cert_checker_core;
#[cfg(verus_keep_ghost)]
#[path = "../../noble-pcc-elf-core/src/wx_hotswap_core.rs"]
pub mod wx_hotswap_core;
