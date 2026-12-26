#![forbid(unsafe_code)]
//! Pinned Verus verification closure + static hygiene + in-process reviewed-property pins +
//! strict `noble-ci-gates verus-ast-audit` gate.
//!
//! Pure-Rust port of `scripts/verify-verus.sh` (zero Python/jq/bash dependencies).

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use crate::util;
use crate::verus_pins::{
    self, find_matching_delim, is_ident_cont, is_ident_start, normalize_path, DEFAULT_PINS_REL_PATH,
};

pub const PINNED_VERUS_ROOT: &str =
    "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce";
pub const PINNED_RUST_SYSROOT: &str =
    "/nix/store/ksynhkxwbvcw2mq1sshj3q6h0zylwnb3-rust-default-1.95.0";
pub const PINNED_VERUS_BIN: &str =
    "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/bin/verus";
pub const PINNED_VERUS_LIBEXEC: &str =
    "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus";

pub const MIN_VERIFIED_COUNT: u64 = 10680;
pub const MIN_VERIFIED_CORES_COUNT: u64 = 7;

/// Exact SHA-256 digests of the wrapper, real driver, verifier, solver, rustup shim,
/// vstd/builtin libraries, macro shared objects, and pinned Rust 1.95.0 compiler closure.
pub const PINNED_CLOSURE_SHA256: &[(&str, &str)] = &[
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/bin/verus",
        "e97fca26f0e211aa1680f867f07c25e1650c6fc97a05facc1288e57867918a4a",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/verus",
        "2de519fd8ea7324907f9648ae854bffc645bcaa99ca38c16dd6abb1a15353d30",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/rust_verify",
        "57997c535f322ab3d82c557986c92ffe0f2589f03f706aee21a64bdb09a01e5c",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/z3",
        "5748c782fcd0225c6e5f2145359204b5ac4c3c572fdb6841b312de2e8d47ad12",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/rustup",
        "205eab09fad051a7828556aea586e7e0ad1b4c75eb898e5dc0fc1783784f8520",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/libvstd.rlib",
        "dccbec88914b1805769454cf52e90eef7f0620dcaa795adce61f0ff6b7216835",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/vstd.vir",
        "49cedee5b952c796a9291967b5a0e23544456e8efd2edb1b4d1af08a28b1cc68",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/libverus_builtin.rlib",
        "e2d25264f811e6cc72d874480844b86b69f69bc69d5918fb90feaee4e08ec2e0",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/libverus_builtin_macros.so",
        "0ef472e6d3e923fdd89a7ab4c75fda473f10503439e65ccc69b52c4895b47aef",
    ),
    (
        "/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/libexec/verus/libverus_state_machines_macros.so",
        "2718d812b9dfdb34b6da37a5fd8572badf452e0350c4222ad2dfb5263db62558",
    ),
    (
        "/nix/store/ksynhkxwbvcw2mq1sshj3q6h0zylwnb3-rust-default-1.95.0/bin/rustc",
        "e87db02f49d7483be0af7f5aae9cc9a32147b769f8cd65410ff8c301e80a3184",
    ),
    (
        "/nix/store/ksynhkxwbvcw2mq1sshj3q6h0zylwnb3-rust-default-1.95.0/lib/librustc_driver-6108105cd7e839cf.so",
        "8d428cc4d88fc5976688e78e3c56e497c1abec1ea6b637c07cddba6202ebc0da",
    ),
    (
        "/nix/store/ksynhkxwbvcw2mq1sshj3q6h0zylwnb3-rust-default-1.95.0/lib/libLLVM.so.22.1-rust-1.95.0-stable",
        "55fbaa8304cf3ad5c4c1b7cc62af92d2215c6558c97cb577211c0941f2dbb10b",
    ),
];

/// Complete 690-item named production obligation roster for `noble-pcc-core` & `noble-pcc-elf-core`.
pub const REQUIRED_FUNCS: &[&str] = &[
    "lib::elf64_loader::read_u16_le",
    "lib::elf64_loader::read_u32_le",
    "lib::elf64_loader::read_u64_le",
    "lib::elf64_loader::parse_elf64_header",
    "lib::elf64_loader::validate_pt_load_geometry",
    "lib::elf64_loader::validate_pvh_physical_placement",
    "lib::elf64_loader::find_containing_pt_load",
    "lib::elf64_loader::elf_sysv_hash",
    "lib::elf64_loader::elf_gnu_hash",
    "lib::elf64_loader::validate_static_pvh_phdr_and_shdr",
    "lib::elf64_loader::validate_dynamic_carrier_header_and_pt_loads",
    "lib::dag_scc_core::validate_ind_block_membership",
    "lib::dag_scc_core::validate_quot_eq_single_ctor",
    "lib::dag_scc_core::is_valid_delta_str_segment",
    "lib::dag_scc_core::is_valid_struct_proj_target",
    "lib::dag_scc_core::lemma_valid_str_seg_never_hash_digits",
    "lib::bound_dominance_core::prove_affine_dominates_domain",
    "lib::bound_dominance_core::prove_affine_no_u64_overflow",
    "lib::bound_dominance_core::prove_nested_siblings_non_overlapping",
    "lib::interval_math::range_end_checked",
    "lib::interval_math::ranges_disjoint_checked",
    "lib::interval_math::ensure_ranges_disjoint",
    "lib::interval_math::merge_sorted_intervals_in_place",
    "lib::interval_math::validate_canonical_intervals",
    "lib::interval_math::point_in_canonical",
    "lib::interval_math::interval_contained_in_canonical",
    "lib::interval_math::compute_unverified_exec_bytes",
    "lib::interval_math::check_monotonic_unverified_gate",
    "lib::interval_math::lemma_canonical_pairwise_separated_pair",
    "lib::interval_math::lemma_canonical_pairwise_separated",
    "lib::interval_math::lemma_canonical_sum_bounded",
    "lib::interval_math::lemma_sorted_lo_monotonic",
    "lib::interval_math::lemma_canonical_interval_containment_equiv",
    "lib::interval_math::lemma_unverified_monotonic",
    "lib::extent_math::is_valid_pow2_align",
    "lib::extent_math::checked_nonnegative_i64",
    "lib::extent_math::half_open_ranges_disjoint",
    "lib::extent_math::check_ptr_nonnull_aligned_nowrap",
    "lib::extent_math::checked_const_access_end_bytes",
    "lib::extent_math::checked_loop_iter_extent_bytes",
    "lib::extent_math::checked_monotone_loop_acc_extent_bytes",
    "lib::extent_math::checked_stack_arena_range",
    "lib::extent_math::check_three_region_call_geometry",
    "lib::extent_math::lemma_half_open_disjoint_iff",
    "lib::extent_math::lemma_u128_stride_mul_no_overflow",
    "lib::extent_math::lemma_unbounded_constants_exact",
    "lib::extent_math::lemma_standard_pow2_aligns_valid",
    "lib::extent_math::lemma_loop_iter_exact_bound",
    "lib::extent_math::lemma_monotone_acc_le_step",
    "lib::extent_math::lemma_monotone_loop_acc_exact_bound",
    "lib::extent_math::lemma_three_region_valid_implies_pointwise_safety",
    "lib::linear_ring::init_linear_ring",
    "lib::linear_ring::ring_in_flight",
    "lib::linear_ring::ring_try_produce",
    "lib::linear_ring::ring_try_consume",
    "lib::linear_ring::validate_ring_ownership",
    "lib::linear_ring::lemma_owner_conservation",
    "lib::linear_ring::lemma_mask_in_bounds",
    "lib::linear_ring::lemma_wrapping_in_flight_produce",
    "lib::linear_ring::lemma_wrapping_in_flight_consume",
    "lib::linear_ring::lemma_full_cycle_preserves_conservation",
    "lib::cap_arena::attenuate_rights",
    "lib::cap_arena::validate_arena_table_disjoint",
    "lib::cap_arena::transfer_arena_ownership",
    "lib::cap_arena::lookup_cap_handle",
    "lib::cap_arena::delegate_cap_handle",
    "lib::cap_arena::revoke_cap_handle",
    "lib::cap_arena::scheme_kind_eq",
    "lib::cap_arena::validate_scheme_registry",
    "lib::cap_arena::lookup_scheme_provider",
    "lib::cap_arena::validate_cap_and_scheme_consistency",
    "lib::cap_arena::lemma_cap_right_constants_exact",
    "lib::cap_arena::lemma_attenuate_rights_monotone",
    "lib::cap_arena::lemma_delegate_rights_subset",
    "lib::cap_arena::lemma_valid_arena_table_unique_owner",
    "lib::cap_arena::lemma_transfer_preserves_arena_count",
    "lib::ca_fs::blocks_for_bytes",
    "lib::ca_fs::validate_superblock",
    "lib::ca_fs::validate_cafs_extents",
    "lib::ca_fs::plan_append_extent",
    "lib::ca_fs::lemma_append_disjoint_from_committed",
    "lib::mesh_proto::mesh_op_from_u8",
    "lib::mesh_proto::mesh_op_to_u8",
    "lib::mesh_proto::encode_mesh_header",
    "lib::mesh_proto::decode_mesh_header",
    "lib::mesh_proto::delegate_mesh_capability",
    "lib::mesh_proto::check_mesh_delegation_attenuated",
    "lib::mesh_proto::lemma_mesh_op_roundtrip",
    "lib::mesh_proto::lemma_mesh_header_roundtrip",
    "lib::mesh_proto::lemma_mesh_decode_canonical",
    "lib::mesh_proto::lemma_mesh_delegate_attenuates",
    "lib::mesh_proto::lemma_mesh_delegate_chain_subset",
    "lib::sip_loader::validate_sip_contract",
    "lib::sip_loader::validate_sip_admission",
    "lib::sip_loader::check_hotswap_subsumption",
    "lib::sip_loader::transition_migration_state",
    "lib::sip_loader::lemma_sip_arena_flags_exact",
    "lib::sip_loader::lemma_admitted_arenas_extend_valid_table",
    "lib::sip_loader::lemma_hotswap_subsumption_reflexive",
    "lib::sip_loader::lemma_hotswap_subsumption_transitive",
    "lib::sip_loader::lemma_no_skip_freeze",
    "lib::sip_loader::lemma_post_transfer_step_closed",
    "lib::sip_loader::lemma_no_split_brain_after_transfer",
    "lib::pvh_pt_audit::audit_r5_boot_image",
    "lib::pvh_pt_audit::audit_r5_embedded_page_tables",
    "lib::pvh_pt_audit::collect_and_validate_pt_loads",
    "lib::pvh_pt_audit::check_static_sections",
    "lib::pvh_pt_audit::scan_pt_note_stream",
    "lib::pvh_pt_audit::find_unique_xen_phys32_note",
    "lib::pvh_pt_audit::resolve_file_backed_table_page",
    "lib::pvh_pt_audit::require_file_backed_rx_range",
    "lib::pvh_pt_audit::walk_pt_level",
    "lib::pvh_pt_audit::walk_pd_level",
    "lib::pvh_pt_audit::walk_pdpt_level",
    "lib::pvh_pt_audit::walk_pml4_root",
    "lib::pvh_pt_audit::check_no_writable_exec_aliases",
    "lib::pvh_pt_audit::translate_4k_page",
    "lib::pvh_pt_audit::check_r5_required_exec_translations",
    "lib::pvh_pt_audit::lemma_va_indices_bounds",
    "lib::pvh_pt_audit::lemma_pte_addr_4k_bounds",
    "lib::pvh_pt_audit::lemma_pte_addr_2m_bounds",
    "lib::pvh_pt_audit::lemma_same_4k_page_indices",
    "lib::pvh_pt_audit::lemma_r5_rx_page_aligned_canonical",
    "lib::pvh_pt_audit::lemma_elf_static_pvh_loads_from_bound",
    "lib::pvh_pt_audit::lemma_unique_pt_load_file_backing_rec",
    "lib::pvh_pt_audit::lemma_global_wx_and_zero_writable_alias",
    "lib::pvh_pt_audit::is_valid_static_pvh_boot_layout",
    "lib::pvh_pt_audit::check_layout_exec_file_backing",
    "lib::pvh_pt_audit::check_interval_exec_translations",
    "lib::pvh_pt_audit::check_layout_exec_translations",
    "lib::pvh_pt_audit::audit_static_pvh_embedded_page_tables",
    "lib::pvh_pt_audit::audit_static_pvh_boot_image",
    "lib::pvh_pt_audit::audit_static_pvh_boot_image_strict_ro_pt",
    "lib::pvh_pt_audit::lemma_low_ram_page_aligned_canonical",
    "lib::pvh_pt_audit::lemma_exec_byte_in_exec_pages",
    "lib::pvh_pt_audit::lemma_valid_layout_exec_pages_disjoint_from_guard",
    "lib::pvh_pt_audit::lemma_r5_boot_layout_valid",
    "lib::pvh_pt_audit::lemma_r5_composed_boot_layout_valid",
    "lib::pvh_pt_audit::lemma_r5_boot_layout_equiv_r5_exec",
    "lib::pvh_pt_audit::lemma_va_from_indices_2m",
    "lib::pvh_pt_audit::lemma_va_from_indices_4k",
    "lib::pvh_pt_audit::check_exec_leaves_covered_by_layout",
    "lib::pvh_pt_audit::lemma_exact_exec_page_closure",
    "lib::admission_core::required_props_for_profile",
    "lib::admission_core::admit_policy_decision",
    "lib::admission_core::check_nested_leakage_monotonicity",
    "lib::admission_core::check_witness_leakage_coherence",
    "lib::admission_core::check_witness_leakage_coherence_full",
    "lib::admission_core::checked_bound_add_u64",
    "lib::admission_core::checked_bound_mul_u64",
    "lib::admission_core::checked_bound_eval_affine",
    "lib::admission_core::validate_stack_bound_against_evidence",
    "lib::admission_core::validate_receipt_bound_authority_coupling",
    "lib::admission_core::validate_proof_commit_offline_gate",
    "lib::admission_core::lemma_required_props_monotone",
    "lib::admission_core::lemma_release_rejects_bounded_domain",
    "lib::admission_core::lemma_nested_leakage_monotone_transitive",
    "lib::admission_core::lemma_witness_leakage_coherent_full_implies_basic",
    "lib::linked_window_core::validate_callee_placement_window",
    "lib::linked_window_core::check_composed_stack_budget",
    "lib::linked_window_core::check_inclusive_step_sum",
    "lib::linked_window_core::lemma_placement_window_pointwise_subset",
    "lib::npkg_header_core::validate_npkg_header_geometry",
    "lib::npkg_header_core::validate_npkg_v2_slice_entry",
    "lib::npkg_header_core::validate_npkg_file_sections_disjoint",
    "lib::npkg_header_core::lemma_npkg_header_geometry_contained",
    "lib::npkg_header_core::lemma_npkg_v2_slice_entry_contained",
    "lib::npkg_header_core::v3::validate_single_executable_container_magic",
    "lib::npkg_header_core::v3::parse_npkg_v3_dep_table_header",
    "lib::npkg_header_core::v3::lemma_secondary_container_magics_refuted",
    "lib::wx_hotswap_core::WxPageSlot::base_vaddr",
    "lib::wx_hotswap_core::WxPageSlot::num_pages",
    "lib::wx_hotswap_core::WxPageSlot::code_len",
    "lib::wx_hotswap_core::WxPageSlot::generation",
    "lib::wx_hotswap_core::WxPageSlot::perm",
    "lib::wx_hotswap_core::WxPageSlot::admission_verified",
    "lib::wx_hotswap_core::WxPageSlot::bytes_hash_matched",
    "lib::wx_hotswap_core::WxPageSlot::tlb_flushed",
    "lib::wx_hotswap_core::wx_begin_stage",
    "lib::wx_hotswap_core::wx_seal_rx_after_verify",
    "lib::wx_hotswap_core::wx_mark_tlb_flushed",
    "lib::wx_hotswap_core::wx_mark_tlb_flushed_checked",
    "lib::wx_hotswap_core::wx_commit_hotswap",
    "lib::wx_hotswap_core::wx_can_execute",
    "lib::wx_hotswap_core::lemma_wx_hotswap_monotone_generation",
    "lib::wx_hotswap_core::lemma_wx_never_writable_and_executable",
    "lib::wx_hotswap_core::lemma_wx_revoked_cannot_execute",
    "lib::nld1_nfat_core::nld1_effective_wire_cap",
    "lib::nld1_nfat_core::parse_nld1_header_envelope",
    "lib::nld1_nfat_core::validate_nld1_table_bounds",
    "lib::nld1_nfat_core::validate_nld1_base_decl_count",
    "lib::nld1_nfat_core::parse_and_validate_nld1_header",
    "lib::nld1_nfat_core::validate_nld1_section_layout",
    "lib::nld1_nfat_core::validate_nld1_cursor_advance",
    "lib::nld1_nfat_core::validate_nld1_stream_exhaustion",
    "lib::nld1_nfat_core::validate_nld1_contiguous_sections",
    "lib::nld1_nfat_core::parse_nfat_header",
    "lib::nld1_nfat_core::parse_nfat_slice_record",
    "lib::nld1_nfat_core::validate_nfat_slice_table",
    "lib::nld1_nfat_core::validate_nfat_directory_strict_16",
    "lib::nld1_nfat_core::check_zero_byte_span",
    "lib::nld1_nfat_core::verify_nfat_slice_table_and_zero_gaps",
    "lib::nld1_nfat_core::lemma_nld1_envelope_partition_disjoint",
    "lib::nld1_nfat_core::lemma_nld1_section_layout_disjoint_and_exhaustive",
    "lib::nld1_nfat_core::lemma_nld1_contiguous_ends_monotone_pair",
    "lib::nld1_nfat_core::lemma_nld1_contiguous_sections_pairwise_disjoint",
    "lib::nld1_nfat_core::lemma_nfat_dir_end_aligned16",
    "lib::nld1_nfat_core::lemma_nfat_increasing_pair_disjoint",
    "lib::nld1_nfat_core::lemma_nfat_slices_pairwise_disjoint",
    "lib::nld1_nfat_core::lemma_nfat_slice_sum_bounded",
    "lib::nld1_nfat_core::lemma_nfat_outside_slices_in_some_gap",
    "lib::nld1_nfat_core::lemma_nfat_strict16_implies_align8",
    "lib::store_link_core::parse_contract_id256",
    "lib::store_link_core::contract_id256_eq",
    "lib::store_link_core::validate_store_contract_ids_unique",
    "lib::store_link_core::validate_x86_trampoline_jmp_rel32",
    "lib::store_link_core::validate_a64_trampoline_b_imm26",
    "lib::store_link_core::validate_base_region",
    "lib::store_link_core::validate_base_table_disjoint_wx",
    "lib::store_link_core::resolve_base_table_slot_addr",
    "lib::store_link_core::check_entry_hotswap_subsumption",
    "lib::store_link_core::check_store_hotswap_subsumption",
    "lib::store_link_core::parse_store_dep_record",
    "lib::store_link_core::check_hotswap_dep_not_evicted",
    "lib::store_link_core::validate_store_dep_graph_acyclic",
    "lib::store_link_core::lemma_topological_rank_implies_no_directed_cycle",
    "lib::store_link_core::lemma_a64_b_encoding_roundtrip",
    "lib::store_link_core::lemma_x86_trampoline_direct_target_and_no_indirect_gadget",
    "lib::store_link_core::lemma_a64_trampoline_direct_target_and_brk_guard",
    "lib::store_link_core::lemma_base_table_4k_page_disjoint",
    "lib::store_link_core::lemma_base_slot_addr_in_region",
    "lib::store_link_core::lemma_hotswap_subsumption_reflexive",
    "lib::store_link_core::lemma_hotswap_subsumption_transitive",
    "lib::ouroboros_binding_core::ct_bytes_eq",
    "lib::ouroboros_binding_core::verify_genesis_delta_code_binding",
    "lib::ouroboros_binding_core::verify_ouroboros_step_refinement",
    "lib::ouroboros_binding_core::verify_ouroboros_four_way_fixedpoint",
    "lib::ouroboros_binding_core::lemma_refute_missing_code_reference",
    "lib::ouroboros_binding_core::lemma_refute_code_byte_mismatch",
    "lib::ouroboros_binding_core::lemma_refute_meaning_closure_mismatch",
    "lib::ouroboros_binding_core::lemma_refute_stack_widening",
    "lib::ouroboros_binding_core::lemma_refute_ct_downgrade",
    "lib::ouroboros_binding_core::lemma_refute_unanchored_circular_bootstrap",
    "lib::ouroboros_binding_core::lemma_refute_four_way_divergence",
    "lib::ouroboros_binding_core::lemma_ouroboros_step_refinement_transitive",
    "lib::ouroboros_binding_core::GenesisCodeBoundWitness::code_len",
    "lib::ouroboros_binding_core::GenesisCodeBoundWitness::dev_key_rejected",
    "lib::ouroboros_binding_core::GenesisCodeBoundWitness::meaning_closure_blake3",
    "lib::ouroboros_binding_core::GenesisCodeBoundWitness::single_container_npkg_v3",
    "lib::ouroboros_binding_core::GenesisCodeBoundWitness::thm_references_code_def",
    "lib::ouroboros_binding_core::OuroborosFixedPointWitness::fixedpoint_digest",
    "lib::ouroboros_binding_core::OuroborosFixedPointWitness::genesis_anchored",
    "lib::ouroboros_binding_core::OuroborosFixedPointWitness::self_admitted",
    "lib::ouroboros_binding_core::OuroborosStepWitness::ct_level",
    "lib::ouroboros_binding_core::OuroborosStepWitness::gen_new",
    "lib::ouroboros_binding_core::OuroborosStepWitness::gen_old",
    "lib::ouroboros_binding_core::OuroborosStepWitness::genesis_anchored",
    "lib::ouroboros_binding_core::OuroborosStepWitness::spec_id",
    "lib::ouroboros_binding_core::OuroborosStepWitness::stack_bytes",
    "lib::ouroboros_binding_core::OuroborosStepWitness::step_bound",
    "lib::ouroboros_binding_core::verify_ouroboros_dag_chain_composition",
    "lib::ouroboros_binding_core::verify_ouroboros_multi_isa_parity",
    "lib::ouroboros_binding_core::lemma_refute_dag_chain_insufficient_nodes",
    "lib::ouroboros_binding_core::lemma_refute_dag_chain_nonzero_parent_reproofs",
    "lib::ouroboros_binding_core::lemma_refute_multi_isa_confusion_or_empty_slice",
    "lib::ouroboros_binding_core::OuroborosDagChainWitness::genesis_anchored",
    "lib::ouroboros_binding_core::OuroborosDagChainWitness::min_ct_level",
    "lib::ouroboros_binding_core::OuroborosDagChainWitness::node_count",
    "lib::ouroboros_binding_core::OuroborosDagChainWitness::parent_reproofs_required",
    "lib::ouroboros_binding_core::OuroborosDagChainWitness::total_stack_bytes",
    "lib::ouroboros_binding_core::OuroborosDagChainWitness::total_steps",
    "lib::ouroboros_binding_core::OuroborosMultiIsaWitness::aarch64_wire_id",
    "lib::ouroboros_binding_core::OuroborosMultiIsaWitness::isa_count",
    "lib::ouroboros_binding_core::OuroborosMultiIsaWitness::riscv64_wire_id",
    "lib::ouroboros_binding_core::OuroborosMultiIsaWitness::spec_id",
    "lib::ouroboros_binding_core::OuroborosMultiIsaWitness::x86_wire_id",
    "lib::ouroboros_binding_core::verify_ouroboros_manifest_merkle_root",
    "lib::ouroboros_binding_core::lemma_ouroboros_manifest_missing_node_refuted",
    "lib::ouroboros_binding_core::OuroborosManifestRootWitness::node_count",
    "lib::ouroboros_binding_core::OuroborosManifestRootWitness::min_required_nodes",
    "lib::ouroboros_binding_core::OuroborosManifestRootWitness::root_merkle_blake3",
    "lib::ouroboros_binding_core::OuroborosManifestRootWitness::all_nodes_admitted",
    "lib::binary_delta_core::verify_nld1_header_envelope",
    "lib::binary_delta_core::decode_uleb128_bounded",
    "lib::binary_delta_core::lemma_nld1_bad_magic_rejected",
    "lib::binary_delta_core::lemma_nld1_truncated_payload_rejected",
    "lib::binary_delta_core::lemma_uleb128_overflow_rejected",
    "lib::binary_delta_core::VerifiedNld1Header::version",
    "lib::binary_delta_core::VerifiedNld1Header::flags",
    "lib::binary_delta_core::VerifiedNld1Header::section_count",
    "lib::binary_delta_core::VerifiedNld1Header::header_len",
    "lib::binary_delta_core::VerifiedNld1Header::payload_len",
    "lib::binary_delta_core::VerifiedNld1Header::total_bytes",
    "lib::option_b_ndjson_core::verify_ndjson_line_frame",
    "lib::option_b_ndjson_core::scan_json_string_literal_bounded",
    "lib::option_b_ndjson_core::check_unique_key_not_present",
    "lib::option_b_ndjson_core::is_ascii_hex_digit",
    "lib::option_b_ndjson_core::is_simple_json_escape",
    "lib::option_b_ndjson_core::key_hash_eq_32",
    "lib::option_b_ndjson_core::lemma_ndjson_non_object_rejected",
    "lib::option_b_ndjson_core::lemma_ndjson_oversized_or_nul_rejected",
    "lib::option_b_ndjson_core::lemma_json_unescaped_ctrl_rejected",
    "lib::option_b_ndjson_core::lemma_duplicate_key_hash_rejected",
    "lib::option_b_ndjson_core::VerifiedNdjsonLineFrame::line_len",
    "lib::option_b_ndjson_core::VerifiedNdjsonLineFrame::max_line_bytes",
    "lib::option_b_ndjson_core::VerifiedNdjsonLineFrame::object_start",
    "lib::option_b_ndjson_core::VerifiedNdjsonLineFrame::object_end",
    "lib::npkg_v3_seal_core::verify_npkg_v3_seal_preconditions",
    "lib::npkg_v3_seal_core::verify_npkg_v3_symbol_in_exec_bounds",
    "lib::npkg_v3_seal_core::verify_sealed_rx_digest_parity",
    "lib::npkg_v3_seal_core::seal_digest_eq_32",
    "lib::npkg_v3_seal_core::lemma_seal_wrong_host_isa_rejected",
    "lib::npkg_v3_seal_core::lemma_seal_unadmitted_or_zero_len_rejected",
    "lib::npkg_v3_seal_core::lemma_seal_symbol_oob_rejected",
    "lib::npkg_v3_seal_core::lemma_seal_post_digest_tamper_rejected",
    "lib::npkg_v3_seal_core::VerifiedSealPreconditionWitness::host_isa_id",
    "lib::npkg_v3_seal_core::VerifiedSealPreconditionWitness::exec_len",
    "lib::npkg_v3_seal_core::VerifiedSealPreconditionWitness::max_exec_bytes",
    "lib::npkg_v3_seal_core::VerifiedSealPreconditionWitness::page_size",
    "lib::npkg_v3_seal_core::VerifiedSealPreconditionWitness::aligned_len",
    "lib::npkg_v3_seal_core::VerifiedSealPreconditionWitness::digest",
    "lib::ssa_definit_core::verify_ssa_buffers_first_abi",
    "lib::ssa_definit_core::verify_ssa_definit_step",
    "lib::ssa_definit_core::verify_ssa_branch_definit_join",
    "lib::ssa_definit_core::lemma_ssa_interleaved_abi_rejected",
    "lib::ssa_definit_core::lemma_ssa_uninitialized_read_rejected",
    "lib::ssa_definit_core::lemma_ssa_branch_only_init_not_in_join",
    "lib::ssa_definit_core::lemma_ssa_nesting_overflow_rejected",
    "lib::ssa_definit_core::VerifiedSsaDefInitWitness::joined_mask",
    "lib::ssa_definit_core::VerifiedSsaDefInitWitness::then_mask",
    "lib::ssa_definit_core::VerifiedSsaDefInitWitness::else_mask",
    "lib::ssa_definit_core::VerifiedSsaDefInitWitness::nesting_depth",
    "lib::ssa_definit_core::VerifiedSsaDefInitWitness::max_nesting",
    "lib::npkg_v3_manifest_core::verify_manifest_v2_header",
    "lib::npkg_v3_manifest_core::verify_manifest_digest_nonzero",
    "lib::npkg_v3_manifest_core::verify_manifest_entry_order_strict",
    "lib::npkg_v3_manifest_core::verify_manifest_entry_witness",
    "lib::npkg_v3_manifest_core::lemma_manifest_wrong_version_rejected",
    "lib::npkg_v3_manifest_core::lemma_manifest_zero_digest_rejected",
    "lib::npkg_v3_manifest_core::lemma_manifest_duplicate_or_unsorted_id_rejected",
    "lib::npkg_v3_manifest_core::lemma_manifest_entry_count_overflow_rejected",
    "lib::npkg_v3_manifest_core::VerifiedManifestEntryWitness::version",
    "lib::npkg_v3_manifest_core::VerifiedManifestEntryWitness::entry_index",
    "lib::npkg_v3_manifest_core::VerifiedManifestEntryWitness::max_entries",
    "lib::npkg_v3_manifest_core::VerifiedManifestEntryWitness::symbol_digest",
    "lib::npkg_v3_manifest_core::VerifiedManifestEntryWitness::meaning_digest",
    "lib::option_b_receipt_core::verify_option_b_digest_nonzero",
    "lib::option_b_receipt_core::verify_option_b_triple_kernel_quorum",
    "lib::option_b_receipt_core::verify_option_b_custody_digests",
    "lib::option_b_receipt_core::verify_option_b_receipt_witness",
    "lib::option_b_receipt_core::lemma_receipt_wrong_nanoda_stack_rejected",
    "lib::option_b_receipt_core::lemma_receipt_missing_kernel_quorum_rejected",
    "lib::option_b_receipt_core::lemma_receipt_excess_axioms_rejected",
    "lib::option_b_receipt_core::lemma_receipt_zero_custody_digest_rejected",
    "lib::option_b_receipt_core::VerifiedOptionBReceiptWitness::nanoda_stack_bytes",
    "lib::option_b_receipt_core::VerifiedOptionBReceiptWitness::nanoda_decls",
    "lib::option_b_receipt_core::VerifiedOptionBReceiptWitness::con_ron_decls",
    "lib::option_b_receipt_core::VerifiedOptionBReceiptWitness::axiom_count",
    "lib::option_b_receipt_core::VerifiedOptionBReceiptWitness::artifact_blake3",
    "lib::option_b_receipt_core::VerifiedOptionBReceiptWitness::export_blake3",
    "lib::option_b_receipt_core::VerifiedOptionBReceiptWitness::base_closure_blake3",
    "lib::option_b_base_stage_core::verify_base_stage_digest_nonzero",
    "lib::option_b_base_stage_core::verify_base_stage_permissions",
    "lib::option_b_base_stage_core::verify_staged_lean_path_order",
    "lib::option_b_base_stage_core::verify_base_stage_module_count",
    "lib::option_b_base_stage_core::verify_base_stage_policy_witness",
    "lib::option_b_base_stage_core::lemma_base_stage_exact_mode_bit_invariants",
    "lib::option_b_base_stage_core::lemma_base_stage_writable_or_world_perms_rejected",
    "lib::option_b_base_stage_core::lemma_lean_path_wrong_order_or_raw_leak_rejected",
    "lib::option_b_base_stage_core::lemma_base_stage_zero_closure_or_bad_count_rejected",
    "lib::option_b_base_stage_core::VerifiedBaseStagePolicyWitness::dir_mode",
    "lib::option_b_base_stage_core::VerifiedBaseStagePolicyWitness::file_mode",
    "lib::option_b_base_stage_core::VerifiedBaseStagePolicyWitness::module_count",
    "lib::option_b_base_stage_core::VerifiedBaseStagePolicyWitness::closure_blake3",
    "lib::option_b_sandbox_policy_core::verify_sandbox_custody_digest_nonzero",
    "lib::option_b_sandbox_policy_core::verify_sandbox_isolation_flags",
    "lib::option_b_sandbox_policy_core::verify_sandbox_mount_disjointness",
    "lib::option_b_sandbox_policy_core::verify_sandbox_resource_limits",
    "lib::option_b_sandbox_policy_core::verify_sandbox_policy_witness",
    "lib::option_b_sandbox_policy_core::lemma_sandbox_mount_bit_invariants",
    "lib::option_b_sandbox_policy_core::lemma_sandbox_network_or_seccomp_bypass_rejected",
    "lib::option_b_sandbox_policy_core::lemma_sandbox_rw_overlap_or_protected_write_rejected",
    "lib::option_b_sandbox_policy_core::lemma_sandbox_unbounded_or_zero_limits_rejected",
    "lib::option_b_sandbox_policy_core::lemma_sandbox_zero_custody_digest_rejected",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::cpu_seconds_cap",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::address_space_bytes_cap",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::nproc_cap",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::work_tmpfs_bytes_cap",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::out_tmpfs_bytes_cap",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::wall_timeout_ms",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::max_export_bytes",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::ro_mount_mask",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::rw_mount_mask",
    "lib::option_b_sandbox_policy_core::VerifiedSandboxPolicyWitness::custody_blake3",
    "lib::tcb_parsers::option_b_custody_core::CustodyDepthRank::as_u8",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapEffectWitness::arg_len",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapEffectWitness::effect_op",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapEffectWitness::requires_host_grant",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapEffectWitness::slot",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapGrantWitness::active_grants_after",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapGrantWitness::ops_mask",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapGrantWitness::slot",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapKeyWitness::confined_relative_ascii",
    "lib::tcb_parsers::cap_trampoline_core::VerifiedCapKeyWitness::key_len",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_effect_arg_len_exceeded_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_effect_authorization_valid_implies_all_invariants",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_effect_terminal_op_needs_no_host_grant",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_effect_ungranted_slot_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_effect_unknown_op_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_effect_unpermitted_bit_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_grant_admission_valid_implies_all_invariants",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_grant_duplicate_slot_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_grant_empty_ops_mask_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_grant_table_full_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_grant_unknown_ops_bits_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_key_backslash_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_key_confinement_valid_implies_all_six_invariants",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_key_dotdot_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_key_leading_slash_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_key_length_exceeded_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_key_non_ascii_rejected",
    "lib::tcb_parsers::cap_trampoline_core::lemma_cap_key_nul_rejected",
    "lib::tcb_parsers::cap_trampoline_core::verify_cap_effect_authorization",
    "lib::tcb_parsers::cap_trampoline_core::verify_cap_grant_admission",
    "lib::tcb_parsers::cap_trampoline_core::verify_cap_key_confinement",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCoverageWitness::exported_symbol_count",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCoverageWitness::trailing_padding_bytes",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCoverageWitness::unverified_text_bytes",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCoverageWitness::verified_symbol_count",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCustodyWitness::artifact_digest_nonzero",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCustodyWitness::lms_verified",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCustodyWitness::so_digest_nonzero",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoCustodyWitness::static_only_no_dlopen",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoWxWitness::dt_needed_count",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoWxWitness::exec_pt_load_count",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoWxWitness::static_no_interp",
    "lib::tcb_parsers::elf_so_audit_core::VerifiedElfSoWxWitness::wx_clean",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_coverage_abs_or_ifunc_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_coverage_invalid_exported_count_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_coverage_padding_gap_exceeded_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_coverage_symbol_gap_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_coverage_unverified_text_nonzero_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_custody_dynamic_load_not_disabled_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_custody_lms_unverified_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_custody_not_admitted_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_custody_zero_digest_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_envelope_custody_valid_implies_all_seven_invariants",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_segment_wx_valid_implies_all_six_invariants",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_symbol_gap_valid_implies_full_zero_gap_coverage",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_wx_dt_needed_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_wx_exec_gnu_stack_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_wx_memsz_filesz_mismatch_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_wx_pt_interp_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_wx_writable_exec_rejected",
    "lib::tcb_parsers::elf_so_audit_core::lemma_elf_so_wx_wrong_exec_pt_load_rejected",
    "lib::tcb_parsers::elf_so_audit_core::verify_elf_so_envelope_custody",
    "lib::tcb_parsers::elf_so_audit_core::verify_elf_so_segment_wx_policy",
    "lib::tcb_parsers::elf_so_audit_core::verify_elf_so_symbol_gap_policy",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicBudgetWitness::arena_nodes",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicBudgetWitness::fuel",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicBudgetWitness::max_universe_level",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicBudgetWitness::max_whnf_depth",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicDeltaBindingWitness::code_digest_eq",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicDeltaBindingWitness::code_len",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicDeltaBindingWitness::meaning_closure_eq",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicDeltaBindingWitness::statement_eq",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicOverlayWitness::base_closure_nonzero",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicOverlayWitness::observed_axiom_mask",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicOverlayWitness::overlay_root_nonzero",
    "lib::tcb_parsers::lean_kernel_policy_core::VerifiedCicOverlayWitness::root_is_monomorphic_thm",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_budget_invalid_arena_nodes_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_budget_invalid_fuel_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_budget_invalid_whnf_depth_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_budget_universe_level_exceeded_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_delta_binding_valid_implies_all_six_invariants",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_delta_code_digest_mismatch_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_delta_invalid_code_len_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_delta_meaning_closure_mismatch_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_delta_statement_mismatch_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_delta_zero_digest_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_overlay_axiom_valid_implies_all_seven_invariants",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_overlay_native_axiom_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_overlay_non_monomorphic_root_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_overlay_shadows_base_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_overlay_sorry_axiom_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_overlay_unpermitted_axiom_bit_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_overlay_zero_digest_rejected",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_permitted_axiom_mask_equiv",
    "lib::tcb_parsers::lean_kernel_policy_core::lemma_cic_replay_budget_valid_implies_all_bounds",
    "lib::tcb_parsers::lean_kernel_policy_core::verify_cic_delta_binding_policy",
    "lib::tcb_parsers::lean_kernel_policy_core::verify_cic_overlay_axiom_policy",
    "lib::tcb_parsers::lean_kernel_policy_core::verify_cic_replay_budget_policy",
    "lib::tcb_parsers::linked_admission_core::VerifiedHotswapSubsumptionWitness::new_ct_level",
    "lib::tcb_parsers::linked_admission_core::VerifiedHotswapSubsumptionWitness::new_generation",
    "lib::tcb_parsers::linked_admission_core::VerifiedHotswapSubsumptionWitness::new_stack_bytes",
    "lib::tcb_parsers::linked_admission_core::VerifiedLinkedCalleeWitness::call_depth_after",
    "lib::tcb_parsers::linked_admission_core::VerifiedLinkedCalleeWitness::code_len",
    "lib::tcb_parsers::linked_admission_core::VerifiedLinkedCalleeWitness::composed_stack_bytes",
    "lib::tcb_parsers::linked_admission_core::VerifiedQuorumUpgradeWitness::independent_kernels",
    "lib::tcb_parsers::linked_admission_core::VerifiedQuorumUpgradeWitness::live_replayed",
    "lib::tcb_parsers::linked_admission_core::VerifiedQuorumUpgradeWitness::profile_rank",
    "lib::tcb_parsers::linked_admission_core::lemma_hotswap_ct_downgrade_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_hotswap_generation_non_monotonic_or_overflow_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_hotswap_spec_id_mismatch_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_hotswap_stack_budget_regression_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_hotswap_unadmitted_code_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_linked_callee_call_depth_exceeded_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_linked_callee_invalid_code_len_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_linked_callee_invalid_max_depth_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_linked_callee_stack_budget_exceeded_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_linked_callee_window_policy_valid_implies_all_invariants",
    "lib::tcb_parsers::linked_admission_core::lemma_linked_callee_zero_code_digest_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_quorum_dev_ci_key_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_quorum_insufficient_kernels_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_quorum_invalid_profile_rank_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_quorum_not_live_replayed_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_quorum_unpermitted_axioms_rejected",
    "lib::tcb_parsers::linked_admission_core::lemma_receipt_quorum_upgrade_valid_implies_all_invariants",
    "lib::tcb_parsers::linked_admission_core::lemma_store_hotswap_subsumption_valid_implies_all_invariants",
    "lib::tcb_parsers::linked_admission_core::verify_linked_callee_window_policy",
    "lib::tcb_parsers::linked_admission_core::verify_receipt_quorum_upgrade_policy",
    "lib::tcb_parsers::linked_admission_core::verify_store_hotswap_subsumption_policy",
    "lib::tcb_parsers::option_b_custody_core::VerifiedConRonJobsWitness::jobs",
    "lib::tcb_parsers::option_b_custody_core::VerifiedDepthWitness::observed_rank",
    "lib::tcb_parsers::option_b_custody_core::VerifiedDepthWitness::required_rank",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::artifact_matches_expected",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::artifact_nonzero",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::base_nonzero",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::claim_matches_expected",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::claim_nonzero",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::export_nonzero",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::receipt_nonzero",
    "lib::tcb_parsers::option_b_custody_core::VerifiedOptionBCustodyWitness::source_nonzero",
    "lib::tcb_parsers::option_b_custody_core::VerifiedStatementAuthorityWitness::is_consumer_generated",
    "lib::tcb_parsers::option_b_custody_core::VerifiedStatementAuthorityWitness::require_consumer",
    "lib::tcb_parsers::option_b_custody_core::depth_rank",
    "lib::tcb_parsers::option_b_custody_core::lemma_con_ron_jobs_out_of_bounds_rejected",
    "lib::tcb_parsers::option_b_custody_core::lemma_custody_pin_mismatch_rejected",
    "lib::tcb_parsers::option_b_custody_core::lemma_custody_valid_chain_implies_all_eight_invariants",
    "lib::tcb_parsers::option_b_custody_core::lemma_custody_zero_digest_rejected",
    "lib::tcb_parsers::option_b_custody_core::lemma_depth_meets_minimum_reflexive_and_transitive",
    "lib::tcb_parsers::option_b_custody_core::lemma_depth_rank_strict_total_order",
    "lib::tcb_parsers::option_b_custody_core::lemma_depth_regression_or_unknown_rejected",
    "lib::tcb_parsers::option_b_custody_core::lemma_legacy_statement_authority_rejected_when_consumer_required",
    "lib::tcb_parsers::option_b_custody_core::verify_con_ron_jobs",
    "lib::tcb_parsers::option_b_custody_core::verify_depth_meets_minimum",
    "lib::tcb_parsers::option_b_custody_core::verify_option_b_custody_chain",
    "lib::tcb_parsers::option_b_custody_core::verify_statement_authority_policy",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness::irrelevant_cache_hit",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness::irrelevant_lean_stripped",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness::irrelevant_output_eq",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness::receipt_nonzero",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness::required_missing_rejected",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness::required_tamper_rejected",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedDepCutAblationWitness::spec_nonzero",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness::ct_level_after",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness::ct_level_before",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness::original_non_ws_bytes",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness::promoted_non_ws_bytes",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness::saved_non_ws_bytes",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedPromotionGainWitness::stack_after_bytes",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedWhyProvenanceWitness::copies",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedWhyProvenanceWitness::est_removable_non_ws_bytes",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedWhyProvenanceWitness::has_counterexample_if_removed",
    "lib::tcb_parsers::reflective_promotion_core::VerifiedWhyProvenanceWitness::has_motivating_friction",
    "lib::tcb_parsers::reflective_promotion_core::lemma_dep_cut_ablation_valid_implies_all_seven_invariants",
    "lib::tcb_parsers::reflective_promotion_core::lemma_dep_cut_irrelevant_input_failure_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_dep_cut_required_dep_failure_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_dep_cut_zero_digest_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_promotion_byte_bloat_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_promotion_ct_downgrade_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_promotion_differential_parity_failed_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_promotion_gain_valid_implies_exact_savings_and_bounds",
    "lib::tcb_parsers::reflective_promotion_core::lemma_promotion_stack_overflow_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_promotion_zero_digest_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_why_insufficient_copies_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_why_missing_evidence_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_why_non_subtractive_bytes_rejected",
    "lib::tcb_parsers::reflective_promotion_core::lemma_why_provenance_valid_implies_all_six_invariants",
    "lib::tcb_parsers::reflective_promotion_core::lemma_why_zero_digest_rejected",
    "lib::tcb_parsers::reflective_promotion_core::verify_dependency_cut_ablation",
    "lib::tcb_parsers::reflective_promotion_core::verify_reflective_promotion_gain",
    "lib::tcb_parsers::reflective_promotion_core::verify_why_provenance_record",
    "lib::tcb_parsers::elf_view_core::ElfViewCoreError::error_code",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::e_machine",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::e_phoff",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::e_type",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::phdr_table_bytes",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::phnum",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::shentsize",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::shnum",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::shoff",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::shstr_len",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::shstr_off",
    "lib::tcb_parsers::elf_view_core::VerifiedElfSectionTableWitness::shstrndx",
    "lib::tcb_parsers::elf_view_core::VerifiedPtDynamicPolicyWitness::dyn_filesz",
    "lib::tcb_parsers::elf_view_core::VerifiedPtDynamicPolicyWitness::dyn_memsz",
    "lib::tcb_parsers::elf_view_core::VerifiedPtDynamicPolicyWitness::dyn_vaddr",
    "lib::tcb_parsers::elf_view_core::VerifiedPtDynamicPolicyWitness::mapped_bytes_equal",
    "lib::tcb_parsers::elf_view_core::VerifiedPtDynamicPolicyWitness::tags",
    "lib::tcb_parsers::elf_view_core::VerifiedStaticPvhPolicyWitness::all_paddr_eq_vaddr",
    "lib::tcb_parsers::elf_view_core::VerifiedStaticPvhPolicyWitness::e_type",
    "lib::tcb_parsers::elf_view_core::VerifiedStaticPvhPolicyWitness::physical_non_overlap_verified",
    "lib::tcb_parsers::elf_view_core::VerifiedStaticPvhPolicyWitness::pt_load_count",
    "lib::tcb_parsers::elf_view_core::audit_loaded_section_policy",
    "lib::tcb_parsers::elf_view_core::audit_phdr_table_policy",
    "lib::tcb_parsers::elf_view_core::check_reloc_target_policy",
    "lib::tcb_parsers::elf_view_core::is_exported_dyn_sym",
    "lib::tcb_parsers::elf_view_core::lemma_pt_dynamic_exec_flags_rejected",
    "lib::tcb_parsers::elf_view_core::lemma_pt_dynamic_memsz_mismatch_rejected",
    "lib::tcb_parsers::elf_view_core::lemma_static_pvh_non_exec_rejected",
    "lib::tcb_parsers::elf_view_core::lemma_static_pvh_paddr_mismatch_rejected",
    "lib::tcb_parsers::elf_view_core::lemma_static_pvh_policy_implies_physical_isolation",
    "lib::tcb_parsers::elf_view_core::map_pt_load_geometry_err",
    "lib::tcb_parsers::elf_view_core::parse_elf64_phdr_entry",
    "lib::tcb_parsers::elf_view_core::parse_elf64_shdr_entry",
    "lib::tcb_parsers::elf_view_core::parse_elf64_sym",
    "lib::tcb_parsers::elf_view_core::parse_gnu_hash_meta",
    "lib::tcb_parsers::elf_view_core::parse_sysv_hash_meta",
    "lib::tcb_parsers::elf_view_core::resolve_mapped_slice",
    "lib::tcb_parsers::elf_view_core::resolve_sym_section_index",
    "lib::tcb_parsers::elf_view_core::resolve_verified_exec_symbol_span",
    "lib::tcb_parsers::elf_view_core::scan_dynamic_table",
    "lib::tcb_parsers::elf_view_core::scan_reloc_table",
    "lib::tcb_parsers::elf_view_core::scan_symtab_no_ifunc",
    "lib::tcb_parsers::elf_view_core::validate_cstr_utf8_match",
    "lib::tcb_parsers::elf_view_core::validate_extracted_text_section",
    "lib::tcb_parsers::elf_view_core::validate_gnu_hash_chains",
    "lib::tcb_parsers::elf_view_core::validate_symtab_count",
    "lib::tcb_parsers::elf_view_core::validate_sysv_hash_acyclic",
    "lib::tcb_parsers::elf_view_core::validate_target_fn_sym",
    "lib::tcb_parsers::elf_view_core::verify_elf64_shdr_table_bounds",
    "lib::tcb_parsers::elf_view_core::verify_file_range_mapped_metadata_overlap",
    "lib::tcb_parsers::elf_view_core::verify_gnu_hash_lookup",
    "lib::tcb_parsers::elf_view_core::verify_pt_dynamic_disjoint_from_metadata",
    "lib::tcb_parsers::elf_view_core::verify_pt_dynamic_perms",
    "lib::tcb_parsers::elf_view_core::verify_pt_dynamic_table",
    "lib::tcb_parsers::elf_view_core::verify_static_pvh_vaddr_policy",
    "lib::tcb_parsers::elf_view_core::verify_sysv_hash_lookup",
    "lib::tcb_parsers::binary_delta_table_core::BaseProfileAllowlistEntryDesc::of",
    "lib::tcb_parsers::binary_delta_table_core::BinaryDeltaTableCoreError::error_code",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedBaseProfileAllowlistWitness::all_digests_nonzero",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedBaseProfileAllowlistWitness::all_versions_ge_min",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedBaseProfileAllowlistWitness::entry_count",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedBaseProfileAllowlistWitness::strictly_ascending_ids",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedBaseProfileAllowlistWitness::unique_closures",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::base_decl_count",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::delta_decl_count",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::expr_table_len",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::flags",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::header_len",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::level_table_len",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::name_table_len",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::payload_len",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::string_table_len",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::table_lens",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::to_header",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::total_len",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness::version",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedProducerLeanVersionWitness::major",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedProducerLeanVersionWitness::minor",
    "lib::tcb_parsers::binary_delta_table_core::VerifiedProducerLeanVersionWitness::patch",
    "lib::tcb_parsers::binary_delta_table_core::admit_delta_profile_index",
    "lib::tcb_parsers::binary_delta_table_core::check_nld1_depth",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_bool",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_ctor_tail",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_decl_prefix",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_def_tail",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_expr_entry",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_idx",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_ind_tail_prefix",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_ind_tail_suffix",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_level_entry",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_list_len",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_name_entry",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_quot_tail",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_rec_rule",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_rec_tail_mid",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_string_entry",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_u8",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_v32",
    "lib::tcb_parsers::binary_delta_table_core::decode_nld1_v64",
    "lib::tcb_parsers::binary_delta_table_core::digest32_eq",
    "lib::tcb_parsers::binary_delta_table_core::extract_nld1_envelope_bounds",
    "lib::tcb_parsers::binary_delta_table_core::is_nonzero_digest32",
    "lib::tcb_parsers::binary_delta_table_core::map_binary_delta_core_error",
    "lib::tcb_parsers::binary_delta_table_core::map_nld1_nfat_error",
    "lib::tcb_parsers::binary_delta_table_core::parse_producer_lean_version_strict",
    "lib::tcb_parsers::binary_delta_table_core::producer_version_ge",
    "lib::tcb_parsers::binary_delta_table_core::validate_base_profile_allowlist_len",
    "lib::tcb_parsers::binary_delta_table_core::validate_pinned_base_profile",
    "lib::tcb_parsers::binary_delta_table_core::validate_sem_profile_id",
    "lib::tcb_parsers::binary_delta_table_core::verify_base_profile_allowlist",
    "lib::tcb_parsers::binary_delta_table_core::verify_nld1_table_bounds_and_envelope",
    "lib::tcb_parsers::binary_delta_table_core::verify_nld1_table_section_exhaustion",
    "lib::tcb_parsers::binary_delta_table_core::verify_producer_lean_version",
    "lib::tcb_parsers::ssa_merkle_roles_core::BuiltinCalleeKind::canonical_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::BuiltinCalleeKind::from_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::LoadWidth::byte_len",
    "lib::tcb_parsers::ssa_merkle_roles_core::LoadWidth::canonical_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::LoadWidth::from_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::LoadWidth::lean_ctor",
    "lib::tcb_parsers::ssa_merkle_roles_core::MailboxWordInvariant::exact",
    "lib::tcb_parsers::ssa_merkle_roles_core::MailboxWordInvariant::in_range",
    "lib::tcb_parsers::ssa_merkle_roles_core::MemRegionClass::canonical_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::MemRegionClass::lean_ctor",
    "lib::tcb_parsers::ssa_merkle_roles_core::ScalarBinOp::canonical_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::ScalarBinOp::from_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::ScalarBinOp::lean_ctor",
    "lib::tcb_parsers::ssa_merkle_roles_core::SsaMerkleRolesCoreError::error_code",
    "lib::tcb_parsers::ssa_merkle_roles_core::StoreWidth::byte_len",
    "lib::tcb_parsers::ssa_merkle_roles_core::StoreWidth::canonical_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::StoreWidth::from_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::StoreWidth::lean_ctor",
    "lib::tcb_parsers::ssa_merkle_roles_core::map_nssa_parser_error_code",
    "lib::tcb_parsers::toolchain_loader_core::AnchorPathMode::is_relocated",
    "lib::tcb_parsers::toolchain_loader_core::LeanPostPinPlan::apfx",
    "lib::tcb_parsers::toolchain_loader_core::LeanPostPinPlan::init_apfx",
    "lib::tcb_parsers::toolchain_loader_core::LeanPostPinPlan::init_exp",
    "lib::tcb_parsers::toolchain_loader_core::LeanPostPinPlan::lib_exp",
    "lib::tcb_parsers::toolchain_loader_core::LeanPrePinPlan::lean_exp",
    "lib::tcb_parsers::toolchain_loader_core::ToolchainLoaderError::code",
    "lib::tcb_parsers::toolchain_loader_core::ToolchainLoaderError::pin_tag",
    "lib::tcb_parsers::toolchain_loader_core::ToolchainToolKind::code",
    "lib::tcb_parsers::toolchain_loader_core::ToolchainToolKind::index",
    "lib::tcb_parsers::toolchain_loader_core::ToolchainToolKind::is_shared_lib",
    "lib::tcb_parsers::toolchain_loader_core::ToolchainToolKind::label",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness::abi_id",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness::contract_id",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness::digests",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness::dossier_blake3",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness::schema_verified",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness::signature_kind_verified",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedDossierApprovalPolicyWitness::spec_id",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness::file_offset",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness::len",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness::pt_load_index",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness::slice_end",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness::slice_start",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedLoaderRxRangeWitness::vaddr",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedToolchainPinWitness::actual_blake3_hex",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedToolchainPinWitness::actual_sha256_hex",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedToolchainPinWitness::enforced_pin",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedToolchainPinWitness::matches_release_pin",
    "lib::tcb_parsers::toolchain_loader_core::VerifiedToolchainPinWitness::tool_kind",
    "lib::tcb_parsers::toolchain_loader_core::anchor_path_mode",
    "lib::tcb_parsers::toolchain_loader_core::bytes_eq_slice",
    "lib::tcb_parsers::toolchain_loader_core::bytes_starts_with",
    "lib::tcb_parsers::toolchain_loader_core::check_canon_anchor",
    "lib::tcb_parsers::toolchain_loader_core::check_reloc_chain",
    "lib::tcb_parsers::toolchain_loader_core::check_rx_slice",
    "lib::tcb_parsers::toolchain_loader_core::checked_loader_image_slice_bounds",
    "lib::tcb_parsers::toolchain_loader_core::ct_bytes_eq_fixed_32",
    "lib::tcb_parsers::toolchain_loader_core::ct_bytes_eq_fixed_64",
    "lib::tcb_parsers::toolchain_loader_core::ct_slice_eq_64",
    "lib::tcb_parsers::toolchain_loader_core::encode_hex32_lower",
    "lib::tcb_parsers::toolchain_loader_core::evaluate_lean_pin_policy",
    "lib::tcb_parsers::toolchain_loader_core::finalize_loader_pt_loads",
    "lib::tcb_parsers::toolchain_loader_core::fs_node_meta",
    "lib::tcb_parsers::toolchain_loader_core::lean_post_plan",
    "lib::tcb_parsers::toolchain_loader_core::lean_pre_plan",
    "lib::tcb_parsers::toolchain_loader_core::load_pt_loads",
    "lib::tcb_parsers::toolchain_loader_core::map_loader_elf_core_error",
    "lib::tcb_parsers::toolchain_loader_core::norm_hex64",
    "lib::tcb_parsers::toolchain_loader_core::parse_loader_phdr_entry",
    "lib::tcb_parsers::toolchain_loader_core::parse_strict_lower_hex64",
    "lib::tcb_parsers::toolchain_loader_core::path_has_parent_dir",
    "lib::tcb_parsers::toolchain_loader_core::peek_phnum",
    "lib::tcb_parsers::toolchain_loader_core::proc_status_euid",
    "lib::tcb_parsers::toolchain_loader_core::sha256_bytes",
    "lib::tcb_parsers::toolchain_loader_core::sha256_compress_block",
    "lib::tcb_parsers::toolchain_loader_core::trim_ascii_bounds",
    "lib::tcb_parsers::toolchain_loader_core::verify_dossier_approval_policy",
    "lib::tcb_parsers::toolchain_loader_core::verify_elf_carrier_dynamic_safety_policy",
    "lib::tcb_parsers::toolchain_loader_core::verify_loader_elf_header",
    "lib::tcb_parsers::toolchain_loader_core::verify_loader_rx_range",
    "lib::tcb_parsers::toolchain_loader_core::verify_relocated_ancestor_dir_policy",
    "lib::tcb_parsers::toolchain_loader_core::verify_relocated_file_policy",
    "lib::tcb_parsers::toolchain_loader_core::verify_toolchain_pin_policy",
    "lib::tcb_parsers::witness_backstop_core::CoreWitnessBackstopError::witness_error_code",
    "lib::tcb_parsers::witness_backstop_core::VerifiedConRonBackstopWitness::con_ron_sha256_valid",
    "lib::tcb_parsers::witness_backstop_core::VerifiedConRonBackstopWitness::decls_checked",
    "lib::tcb_parsers::witness_backstop_core::VerifiedConRonBackstopWitness::expected_symbol_count",
    "lib::tcb_parsers::witness_backstop_core::VerifiedConRonBackstopWitness::replayed_symbol_count",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNld1NdjsonRemapWitness::expr_base_offset",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNld1NdjsonRemapWitness::level_base_offset",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNld1NdjsonRemapWitness::name_base_offset",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNld1NdjsonRemapWitness::output_bytes",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNld1NdjsonRemapWitness::total_decl_count",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness::envelope_version",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness::exported_symbol_count",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness::lmots_typecode",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness::lms_leaf_index_q",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness::lms_typecode",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness::trailing_padding_bytes",
    "lib::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness::wx_clean",
    "lib::tcb_parsers::witness_backstop_core::audit_so_dynamic_phdrs",
    "lib::tcb_parsers::witness_backstop_core::audit_so_dynsym_entry",
    "lib::tcb_parsers::witness_backstop_core::audit_so_hash_and_dynsym_tables",
    "lib::tcb_parsers::witness_backstop_core::binder_info_str",
    "lib::tcb_parsers::witness_backstop_core::classify_envelope_schema",
    "lib::tcb_parsers::witness_backstop_core::encode_boundary_signing_message_into",
    "lib::tcb_parsers::witness_backstop_core::is_nonzero_digest32",
    "lib::tcb_parsers::witness_backstop_core::is_valid_approval_signature_kind",
    "lib::tcb_parsers::witness_backstop_core::is_valid_lowercase_hex64",
    "lib::tcb_parsers::witness_backstop_core::lookup_remapped_id",
    "lib::tcb_parsers::witness_backstop_core::map_so_vaddr_bounds",
    "lib::tcb_parsers::witness_backstop_core::reconstruct_nld1_delta_ndjson_into",
    "lib::tcb_parsers::witness_backstop_core::remap_delta_id",
    "lib::tcb_parsers::witness_backstop_core::resolve_single_wx_clean_pf_x",
    "lib::tcb_parsers::witness_backstop_core::scan_ndjson_max_ids",
    "lib::tcb_parsers::witness_backstop_core::slices_equal",
    "lib::tcb_parsers::witness_backstop_core::verify_con_ron_backstop_verdict",
    "lib::tcb_parsers::witness_backstop_core::verify_nld1_ndjson_remap",
    "lib::tcb_parsers::witness_backstop_core::verify_npkg_approval_policy",
    "lib::tcb_parsers::witness_backstop_core::verify_so_exec_padding_gaps",
    "lib::tcb_parsers::ssa_merkle_roles_core::classify_close_brace_line",
    "lib::tcb_parsers::ssa_merkle_roles_core::decode_hex_pair",
    "lib::tcb_parsers::ssa_merkle_roles_core::derive_sw_import_id_digest",
    "lib::tcb_parsers::ssa_merkle_roles_core::encode_hex_byte",
    "lib::tcb_parsers::ssa_merkle_roles_core::encode_verified_merkle_v2_header",
    "lib::tcb_parsers::ssa_merkle_roles_core::is_valid_param_kind_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::param_kind_is_buffer",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_asgn_rhs_split",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_binop_stmt_spans",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_call_selector_and_args_span",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_call_stmt_full",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_fn_header_full",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_fn_header_spans",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_fn_param_span",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_for_header_spans",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_if_cond_span",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_mem_access_full",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_mem_access_header",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_mem_width_tok",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_pre_arg_idx_tok",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_pre_directive",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_pre_directive_kind",
    "lib::tcb_parsers::ssa_merkle_roles_core::parse_scalar_binop_tok",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_arg_bounds",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_blake3_hex_lower",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_call_sw_write_compat",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_de_bruijn_slot_index",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_extent_len_lt62",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_merkle_v2_call_edge_binding",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_nesting_and_stmt_budget",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_nonempty_role_label",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_nssa_source_full",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_pre_arg_index",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_role_buffer_len",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_role_entry_pre_backing",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_role_mailbox_invariant",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_role_mailbox_word",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_role_permit_consumption",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_role_permit_production",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_stmt_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::validate_writable_table_extent",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_role_params_no_interleaved_buffers",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_ssa_bitset_branch_join",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_ssa_bitset_define",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_ssa_bitset_read",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_ssa_builtin_call",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_ssa_merkle_header",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_ssa_merkle_node_digests",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_ssa_merkle_node_envelope",
    "lib::tcb_parsers::ssa_merkle_roles_core::verify_sw_import_role_contract",
    "lib::tcb_parsers::binary_delta_table_core::lemma_allowlist_ascending_pair_lt",
    "lib::tcb_parsers::binary_delta_table_core::lemma_cyclic_backedge_rejected",
    "lib::tcb_parsers::binary_delta_table_core::lemma_downgrade_version_rejected",
    "lib::tcb_parsers::binary_delta_table_core::lemma_nld1_table_const_parity",
    "lib::tcb_parsers::binary_delta_table_core::lemma_slice_bytes_lt_implies_ne",
    "lib::tcb_parsers::binary_delta_table_core::lemma_slice_bytes_lt_trans",
    "lib::tcb_parsers::binary_delta_table_core::lemma_strictly_ascending_ids_pairwise_unique",
    "lib::tcb_parsers::binary_delta_table_core::lemma_zero_digest_profile_rejected",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::arity",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::builtin_kind",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::callee_idx",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::canonical_name",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::kind_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::leaf_idx",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::raw_text_blake3_bytes",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::ssa_blake3_bytes",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness::static_stack_bytes",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaMerkleHeaderWitness::arity",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaMerkleHeaderWitness::edge_count",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaMerkleHeaderWitness::frame_bytes",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaMerkleHeaderWitness::num_slots",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaMerkleHeaderWitness::ret_slot",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness::arity",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness::has_permit_consume",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness::permit_prod_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness::readable_buf_count",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness::role_version_tag",
    "lib::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness::writable_buf_count",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_callee_mutates_without_caller_write_rejected",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_de_bruijn_slot_oob_rejected",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_interleaved_role_params_rejected",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_readonly_extent_cannot_back_writable_role",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_role_param_kinds_partition",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_ssa_merkle_header_bad_arity_rejected",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_ssa_merkle_header_ret_slot_oob_rejected",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_ssa_merkle_header_slot_overflow_rejected",
    "lib::tcb_parsers::ssa_merkle_roles_core::lemma_stmt_tags_distinct_and_bounded",
    "lib::tcb_parsers::toolchain_loader_core::lemma_elf_carrier_dynamic_safety_forbids_dt_needed_interp_rpath",
    "lib::tcb_parsers::toolchain_loader_core::lemma_relocated_symlink_rejected",
    "lib::tcb_parsers::toolchain_loader_core::lemma_relocated_writable_dir_within_strict_depth_rejected",
    "lib::tcb_parsers::toolchain_loader_core::lemma_relocated_writable_file_rejected",
    "lib::tcb_parsers::toolchain_loader_core::lemma_rx_range_empty_rejected",
    "lib::tcb_parsers::witness_backstop_core::lemma_con_ron_backstop_violations_rejected",
    "lib::tcb_parsers::witness_backstop_core::lemma_npkg_approval_policy_valid_implies_all_invariants",
    "lib::tcb_parsers::witness_backstop_core::lemma_npkg_approval_policy_violations_rejected",
    "lib::tcb_parsers::witness_backstop_core::lemma_remap_decl_parity_or_size_cap_rejected",
    "lib::tcb_parsers::witness_backstop_core::lemma_remap_overflow_rejected",
    "lib::tcb_parsers::npkg_v3_parse_core::NpkgV3ErrorKind::code",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::elf_kind_wire",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::flags",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::header_hashes_verified",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::is_fat_multi_isa",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::proof_table_blake3",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::proof_table_len",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::proof_table_off",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::section_spans",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::symtab_count",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::total_file_len",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::verification_depth",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::version",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3HeaderLayoutWitness::zero_gaps_verified",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::authenticated",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::code_binding_count",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::container_version",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::dev_key_allowed",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::exec_symbol_count",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::host_arch_present",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::isa_refinement_only",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::proof_profile_rank",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3PolicyBindingWitness::stmt_count",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::all_symbols_in_bounds",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::arch_slice_count",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::dep_count",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::exec_gaps_clean",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::exec_text_len",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::no_duplicate_arches",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::no_duplicate_symbols",
    "lib::tcb_parsers::npkg_v3_parse_core::VerifiedNpkgV3SymtabDepWitness::symbol_count",
    "lib::tcb_parsers::npkg_v3_parse_core::build_npkg_v3_lms_signing_message",
    "lib::tcb_parsers::npkg_v3_parse_core::check_npkg_v3_arch_presence",
    "lib::tcb_parsers::npkg_v3_parse_core::check_zero_gap_bytes",
    "lib::tcb_parsers::npkg_v3_parse_core::compute_v3_ext_header_blake3",
    "lib::tcb_parsers::npkg_v3_parse_core::copy_npkg_v3_arch_exec_image",
    "lib::tcb_parsers::npkg_v3_parse_core::decode_nul_padded_utf8_len",
    "lib::tcb_parsers::npkg_v3_parse_core::is_nonzero_digest_32",
    "lib::tcb_parsers::npkg_v3_parse_core::lemma_duplicate_arch_rejected",
    "lib::tcb_parsers::npkg_v3_parse_core::lemma_legacy_and_unpkg_rejected",
    "lib::tcb_parsers::npkg_v3_parse_core::lemma_nonzero_section_gap_rejected",
    "lib::tcb_parsers::npkg_v3_parse_core::lemma_policy_dev_key_in_prod_rejected",
    "lib::tcb_parsers::npkg_v3_parse_core::lemma_policy_incomplete_or_unauth_rejected",
    "lib::tcb_parsers::npkg_v3_parse_core::map_custody_binding_error",
    "lib::tcb_parsers::npkg_v3_parse_core::map_delta_replay_error_code",
    "lib::tcb_parsers::npkg_v3_parse_core::map_npkg_v3_core_error",
    "lib::tcb_parsers::npkg_v3_parse_core::map_ouroboros_binding_error",
    "lib::tcb_parsers::npkg_v3_parse_core::npkg_v3_arch_id_of_isa_wire",
    "lib::tcb_parsers::npkg_v3_parse_core::npkg_v3_arch_machine_and_trap",
    "lib::tcb_parsers::npkg_v3_parse_core::npkg_v3_host_arch_id",
    "lib::tcb_parsers::npkg_v3_parse_core::parse_and_verify_npkg_v3_proof_table_dir",
    "lib::tcb_parsers::npkg_v3_parse_core::parse_narc_exec_dir",
    "lib::tcb_parsers::npkg_v3_parse_core::parse_npkg_v3_dep_table",
    "lib::tcb_parsers::npkg_v3_parse_core::parse_npkg_v3_header_and_zero_gaps",
    "lib::tcb_parsers::npkg_v3_parse_core::parse_npkg_v3_proof_entry_geom",
    "lib::tcb_parsers::npkg_v3_parse_core::parse_npkg_v3_sym_entry",
    "lib::tcb_parsers::npkg_v3_parse_core::read_bytes_32",
    "lib::tcb_parsers::npkg_v3_parse_core::reject_legacy_v1_v2_npkg",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_default_spec_verified_mode",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_auth_pins",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_custody",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_elf64_carrier",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_exec_gap",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_exec_text_gaps",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_header_and_sections_from_bytes",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_header_layout_witness",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_host_staged_seal_plan",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_nfat_slice_span",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_policy_and_binding",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_policy_mode",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_pre_admit_flags",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_proof_entry_digests",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_proof_entry_hashes",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_replay_receipt_counts",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_staged_code_seal_plan",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_npkg_v3_symtab_dep_and_arch_dir",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_seal_permit_provenance",
    "lib::tcb_parsers::npkg_v3_parse_core::verify_sealed_rx_len_and_digest",
    "lib::tcb_parsers::option_b_dag_core::BeEvalMachine::new_check_list",
    "lib::tcb_parsers::option_b_dag_core::BeEvalMachine::new_decode",
    "lib::tcb_parsers::option_b_dag_core::BeEvalMachine::new_with_task",
    "lib::tcb_parsers::option_b_dag_core::BeEvalMachine::step",
    "lib::tcb_parsers::option_b_dag_core::BeNodeView::const_node",
    "lib::tcb_parsers::option_b_dag_core::BeTask::check_list",
    "lib::tcb_parsers::option_b_dag_core::BeTask::decode_list",
    "lib::tcb_parsers::option_b_dag_core::BinderInfo::from_tag",
    "lib::tcb_parsers::option_b_dag_core::ExportDeclKind::as_str",
    "lib::tcb_parsers::option_b_dag_core::ExportDeclKind::requires_value_expr",
    "lib::tcb_parsers::option_b_dag_core::ExportDeclKind::tag",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::bytes",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::expect_byte",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::expect_eof",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::line_no",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::new",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::next_container",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::open_container",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::parse_bool",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::parse_decl_obj",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::parse_int_span",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::parse_null",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::parse_rec_rule_obj",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::parse_u64",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::parse_u64_pair",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::peek",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::pos",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::scan_object_key_and_colon",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::scan_string_inner",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::set_pos",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::skip_value",
    "lib::tcb_parsers::option_b_dag_core::JsonCursorCore::skip_ws",
    "lib::tcb_parsers::option_b_dag_core::OptionBDagCoreError::error_code",
    "lib::tcb_parsers::option_b_dag_core::ParsedDeclScalars::empty",
    "lib::tcb_parsers::option_b_dag_core::QuotKind::expected_name",
    "lib::tcb_parsers::option_b_dag_core::QuotKind::parse_opt",
    "lib::tcb_parsers::option_b_dag_core::QuotKind::tag",
    "lib::tcb_parsers::option_b_dag_core::QuotKind::tag_str",
    "lib::tcb_parsers::option_b_dag_core::ReducibilityHint::hash_tags",
    "lib::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness::axiom_mask",
    "lib::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness::closure_complete",
    "lib::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness::decl_count",
    "lib::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness::top_level_decl_count",
    "lib::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness::value_bound_defs",
    "lib::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness::verified_base_decls",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagDeclWitness::decl_kind",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagDeclWitness::has_value_expr",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagDeclWitness::is_monomorphic",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagDeclWitness::level_param_count",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagDeclWitness::safe_verified",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagMetaWitness::max_export_bytes",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagMetaWitness::raw_export_bytes",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagMetaWitness::version_major",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagMetaWitness::version_minor",
    "lib::tcb_parsers::option_b_dag_core::VerifiedExportDagMetaWitness::version_patch",
    "lib::tcb_parsers::option_b_dag_core::check_byte_list_output_budget",
    "lib::tcb_parsers::option_b_dag_core::check_byte_list_step_budget",
    "lib::tcb_parsers::option_b_dag_core::check_export_expr_depth",
    "lib::tcb_parsers::option_b_dag_core::check_export_raw_len",
    "lib::tcb_parsers::option_b_dag_core::check_level_nat_bound",
    "lib::tcb_parsers::option_b_dag_core::classify_be_const_tag",
    "lib::tcb_parsers::option_b_dag_core::classify_binder_field_key",
    "lib::tcb_parsers::option_b_dag_core::classify_byte_list_step",
    "lib::tcb_parsers::option_b_dag_core::classify_decl_field_key",
    "lib::tcb_parsers::option_b_dag_core::classify_ndjson_top_key",
    "lib::tcb_parsers::option_b_dag_core::classify_ofnat_type_inst",
    "lib::tcb_parsers::option_b_dag_core::classify_pinned_lean_syntax_decl",
    "lib::tcb_parsers::option_b_dag_core::classify_u8_decode_step",
    "lib::tcb_parsers::option_b_dag_core::decode_json_escape_step",
    "lib::tcb_parsers::option_b_dag_core::decode_json_small_str_buf",
    "lib::tcb_parsers::option_b_dag_core::encode_utf8_scalar",
    "lib::tcb_parsers::option_b_dag_core::hash_json_string_decoded",
    "lib::tcb_parsers::option_b_dag_core::lemma_audit_rejects_forbidden_axiom_or_unbound_const",
    "lib::tcb_parsers::option_b_dag_core::lemma_surrogate_pair_is_unicode_scalar",
    "lib::tcb_parsers::option_b_dag_core::lemma_unsafe_or_duplicate_decl_rejected",
    "lib::tcb_parsers::option_b_dag_core::lemma_unsupported_meta_version_rejected",
    "lib::tcb_parsers::option_b_dag_core::optb_be_nat_hash",
    "lib::tcb_parsers::option_b_dag_core::optb_be_nat_view",
    "lib::tcb_parsers::option_b_dag_core::optb_bytes_eq",
    "lib::tcb_parsers::option_b_dag_core::optb_check_be_expect",
    "lib::tcb_parsers::option_b_dag_core::optb_check_u8_bitvec_width",
    "lib::tcb_parsers::option_b_dag_core::optb_check_unique_key",
    "lib::tcb_parsers::option_b_dag_core::optb_classify_axiom_pin",
    "lib::tcb_parsers::option_b_dag_core::optb_cmp_bytes",
    "lib::tcb_parsers::option_b_dag_core::optb_cmp_seg_elem",
    "lib::tcb_parsers::option_b_dag_core::optb_digest32_nonzero",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_ctor_nums",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_def_hint",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_detail_leaf",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_detail_tag",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_expr_domain_tag",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_ind_head",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_ind_tail",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_level_param_prefix",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_name_seg_header",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_quot_detail",
    "lib::tcb_parsers::option_b_dag_core::optb_encode_rec_scalars",
    "lib::tcb_parsers::option_b_dag_core::optb_frame_ndjson_line",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_expr_bin",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_expr_bvar",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_expr_let",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_expr_lit",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_expr_sort",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_level_binary",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_level_succ",
    "lib::tcb_parsers::option_b_dag_core::optb_hash_level_zero",
    "lib::tcb_parsers::option_b_dag_core::optb_ind_member_desc",
    "lib::tcb_parsers::option_b_dag_core::optb_match_level_step",
    "lib::tcb_parsers::option_b_dag_core::optb_parse_ndjson_line_record",
    "lib::tcb_parsers::option_b_dag_core::optb_tdig_dep_tag",
    "lib::tcb_parsers::option_b_dag_core::optb_u32_slice_contains",
    "lib::tcb_parsers::option_b_dag_core::optb_u32_slice_eq",
    "lib::tcb_parsers::option_b_dag_core::optb_u64_le_bytes",
    "lib::tcb_parsers::option_b_dag_core::optb_unescape_json_bytes",
    "lib::tcb_parsers::option_b_dag_core::optb_unescape_next_chunk",
    "lib::tcb_parsers::option_b_dag_core::optb_verify_const_levels_match",
    "lib::tcb_parsers::option_b_dag_core::optb_verify_dep_in_closure",
    "lib::tcb_parsers::option_b_dag_core::parse_binder_info_tag",
    "lib::tcb_parsers::option_b_dag_core::parse_canonical_u16_component",
    "lib::tcb_parsers::option_b_dag_core::parse_export_meta_format_version",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_binder_obj",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_const_obj_spans",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_decl_obj",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_decl_scalar_field",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_framed_object",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_hints_value",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_inductive_obj",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_meta_version_span",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_name_str_obj",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_rec_rule_obj",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_req_u64s_1_to_3",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_simple_node",
    "lib::tcb_parsers::option_b_dag_core::parse_ndjson_u64_pair",
    "lib::tcb_parsers::option_b_dag_core::parse_quot_kind_bytes",
    "lib::tcb_parsers::option_b_dag_core::parse_reducibility_hint_str",
    "lib::tcb_parsers::option_b_dag_core::parse_u8_nat_val_strict",
    "lib::tcb_parsers::option_b_dag_core::scan_json_bool",
    "lib::tcb_parsers::option_b_dag_core::scan_json_container_next",
    "lib::tcb_parsers::option_b_dag_core::scan_json_container_open",
    "lib::tcb_parsers::option_b_dag_core::scan_json_expect_byte",
    "lib::tcb_parsers::option_b_dag_core::scan_json_null",
    "lib::tcb_parsers::option_b_dag_core::scan_json_number_any",
    "lib::tcb_parsers::option_b_dag_core::scan_json_string_inner_span",
    "lib::tcb_parsers::option_b_dag_core::scan_json_u64",
    "lib::tcb_parsers::option_b_dag_core::skip_json_value_no_dup",
    "lib::tcb_parsers::option_b_dag_core::verify_base_closure_audit",
    "lib::tcb_parsers::option_b_dag_core::verify_base_closure_audit_summary",
    "lib::tcb_parsers::option_b_dag_core::verify_ctor_cross_check_fields",
    "lib::tcb_parsers::option_b_dag_core::verify_ctor_parent_cross",
    "lib::tcb_parsers::option_b_dag_core::verify_decl_audit_header",
    "lib::tcb_parsers::option_b_dag_core::verify_decl_checked",
    "lib::tcb_parsers::option_b_dag_core::verify_decl_scalars_admission",
    "lib::tcb_parsers::option_b_dag_core::verify_decoded_artifact_bytes_match",
    "lib::tcb_parsers::option_b_dag_core::verify_export_dag_decl_admission",
    "lib::tcb_parsers::option_b_dag_core::verify_export_dag_meta_record",
    "lib::tcb_parsers::option_b_dag_core::verify_export_dag_ref_acyclic",
    "lib::tcb_parsers::option_b_dag_core::verify_ind_block_header",
    "lib::tcb_parsers::option_b_dag_core::verify_ind_cross_check_fields",
    "lib::tcb_parsers::option_b_dag_core::verify_ind_ctor_cross",
    "lib::tcb_parsers::option_b_dag_core::verify_ind_sib_cross",
    "lib::tcb_parsers::option_b_dag_core::verify_json_nat_val_string",
    "lib::tcb_parsers::option_b_dag_core::verify_name_record_insert",
    "lib::tcb_parsers::option_b_dag_core::verify_ndjson_record_slot",
    "lib::tcb_parsers::option_b_dag_core::verify_pinned_axiom_name_and_digest",
    "lib::tcb_parsers::option_b_dag_core::verify_pinned_base_decl_digest",
    "lib::tcb_parsers::option_b_dag_core::verify_protected_namespace_access",
    "lib::tcb_parsers::option_b_dag_core::verify_rec_cross_check_fields",
    "lib::tcb_parsers::option_b_dag_core::verify_rec_parent_cross",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanManifestDigestHasher::finalize",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanManifestDigestHasher::new",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanManifestDigestHasher::update_cstr",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanManifestDigestHasher::update_kv",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanManifestWitnessInput::new_sealed",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanSourceClosureHasher::finalize",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanSourceClosureHasher::new",
    "lib::tcb_parsers::stmt_stage_core::BaseOleanSourceClosureHasher::update_file",
    "lib::tcb_parsers::stmt_stage_core::ConsumerStmtSpecFlags::new_raw",
    "lib::tcb_parsers::stmt_stage_core::StmtStageCoreError::error_code",
    "lib::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness::dir_mode",
    "lib::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness::file_mode",
    "lib::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness::is_v2",
    "lib::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness::lean_path_verified",
    "lib::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness::manifest_digest_verified",
    "lib::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness::module_count",
    "lib::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness::schema_version_tag",
    "lib::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness::artifact_len",
    "lib::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness::is_chunked",
    "lib::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness::is_linked",
    "lib::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness::is_spec_verified",
    "lib::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness::max_stack_bytes",
    "lib::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness::requires_caller_def",
    "lib::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness::uses_companion_prog_eq",
    "lib::tcb_parsers::stmt_stage_core::VerifiedLinkedCalleeStmtWitness::callee_kind_tag",
    "lib::tcb_parsers::stmt_stage_core::VerifiedLinkedCalleeStmtWitness::needs_sound_companion",
    "lib::tcb_parsers::stmt_stage_core::VerifiedLinkedCalleeStmtWitness::placed_bytes_len",
    "lib::tcb_parsers::stmt_stage_core::VerifiedLinkedCalleeStmtWitness::target_offset",
    "lib::tcb_parsers::stmt_stage_core::audit_stage_file_meta_checked",
    "lib::tcb_parsers::stmt_stage_core::classify_stage_dir_entry_bit",
    "lib::tcb_parsers::stmt_stage_core::closure_pinned_bytes_by_tag",
    "lib::tcb_parsers::stmt_stage_core::closure_pinned_source_blake3_by_tag",
    "lib::tcb_parsers::stmt_stage_core::emit_builtin_callee_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_k1_sound_companion_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_entry_pre_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_nonvacuous_companion_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_pcc_sound_stmt_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_prog_eq_companion_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_prog_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_spec_eq_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_stmt_binop_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_stmt_call_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_stmt_ctrl_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_stmt_load_ops",
    "lib::tcb_parsers::stmt_stage_core::emit_sw_stmt_store_ops",
    "lib::tcb_parsers::stmt_stage_core::encode_base_olean_manifest_v2_json",
    "lib::tcb_parsers::stmt_stage_core::lemma_dot_edge_or_double_dot_lean_ident_rejected",
    "lib::tcb_parsers::stmt_stage_core::lemma_empty_or_oversized_lean_ident_rejected",
    "lib::tcb_parsers::stmt_stage_core::lemma_linked_companion_prog_eq_rejected",
    "lib::tcb_parsers::stmt_stage_core::lemma_linked_stack_budget_exceeded_rejected",
    "lib::tcb_parsers::stmt_stage_core::lemma_manifest_policy_or_pin_violation_rejected",
    "lib::tcb_parsers::stmt_stage_core::lemma_manifest_valid_implies_all_invariants",
    "lib::tcb_parsers::stmt_stage_core::lemma_path_traversal_module_name_rejected",
    "lib::tcb_parsers::stmt_stage_core::lemma_unsupported_callee_kind_rejected",
    "lib::tcb_parsers::stmt_stage_core::load_width_full_sym",
    "lib::tcb_parsers::stmt_stage_core::map_base_olean_stage_core_error",
    "lib::tcb_parsers::stmt_stage_core::map_optb_stmt_core_error",
    "lib::tcb_parsers::stmt_stage_core::map_stage_meta_err",
    "lib::tcb_parsers::stmt_stage_core::mem_region_full_sym",
    "lib::tcb_parsers::stmt_stage_core::parse_and_verify_base_olean_manifest_json",
    "lib::tcb_parsers::stmt_stage_core::scalar_binop_full_sym",
    "lib::tcb_parsers::stmt_stage_core::stmt_sym_str",
    "lib::tcb_parsers::stmt_stage_core::store_width_full_sym",
    "lib::tcb_parsers::stmt_stage_core::sw_stmt_ctor_sym",
    "lib::tcb_parsers::stmt_stage_core::validate_base_olean_module_name",
    "lib::tcb_parsers::stmt_stage_core::validate_closure_module_names",
    "lib::tcb_parsers::stmt_stage_core::validate_lean_identifier",
    "lib::tcb_parsers::stmt_stage_core::validate_stage_dir_entry_mask",
    "lib::tcb_parsers::stmt_stage_core::verify_ast_ops_stack_safe",
    "lib::tcb_parsers::stmt_stage_core::verify_base_olean_manifest_witness",
    "lib::tcb_parsers::stmt_stage_core::verify_consumer_stmt_spec_witness",
    "lib::tcb_parsers::stmt_stage_core::verify_consumer_stmt_spec_witness_arr",
    "lib::tcb_parsers::stmt_stage_core::verify_linked_callee_stmt_witness",
    "lib::tcb_parsers::stmt_stage_core::verify_linked_callee_table_acyclic",
    "lib::tcb_parsers::stmt_stage_core::verify_regalloc_linked_quarantined",
    "lib::tcb_parsers::stmt_stage_core::verify_stage_cold_build_policy",
    "lib::tcb_parsers::cic_kernel_exec_core::CicAeqVm::new",
    "lib::tcb_parsers::cic_kernel_exec_core::CicAeqVm::step",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExecCoreError::error_code",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::app",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::bvar",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::const_ref",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::fvar",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::is_sort_or_pi",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::lam",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::let_expr",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::nat_ref",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::pi",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::proj",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::raw",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::sort",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::str_ref",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprNodeCore::with_meta",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprTag::tag_u8",
    "lib::tcb_parsers::cic_kernel_exec_core::CicExprTag::to_arena_kind",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::admit_ctor_meta",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::admit_ctor_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::admit_ind",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::admit_ind_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::admit_rec_hdr",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::admit_rec_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::alloc_fvar",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::ax_pay",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::budget",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::cbud",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_app",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_ca",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_cf",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_cr",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_iall",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_ict",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_isib",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_let",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_lit",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_lps",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_pbi",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_pi",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_pno",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_proj",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_qeq",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_qhdr",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_rr",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chk_rtgt",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::chkd",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::clamp_d",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dec_nat",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::deq_c",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::deq_fast",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::deq_lazy",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::deq_pirr",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::deq_retry",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dfast",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dfuel",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dheads",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dlazy",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dpair",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dretry",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::dsame_c",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::enat_st",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::eta_eq",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::fast",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::ilv_st",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::inf_chk",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::inf_enter",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::k_elig",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::k_fire",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::k_head",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::memo_ins",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::memo_ok",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::memo_plan",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::mnt_st",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::nat_op",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::new",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::nlit_act",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::nlit_step",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::nrec_ok",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::nrec_sum",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::opi_d",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::plan_wca",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::proj_pf",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::q_pay",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::qop",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::qstep",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::r_eta",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rd",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rec_acc",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rec_lams",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rlam_st",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rprep",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rwo_c",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rwo_pre",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::rwo_st",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::sd",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::sp_app",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::sp_arr",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::sp_none",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::stp",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::sub_fast",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::sub_pre",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::swh",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::val_pay",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::verify_env",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::wc_proj",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::wc_st",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::wca_step",
    "lib::tcb_parsers::cic_kernel_exec_core::CicKernelState::wh_budget",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::new_eq",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::new_imax",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::new_inst",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::new_leq",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::new_max",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::pop_val",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::push_frame",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::push_val",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::step",
    "lib::tcb_parsers::cic_kernel_exec_core::CicLevelVm::supply",
    "lib::tcb_parsers::cic_kernel_exec_core::KernelCheckLimits::default_nostd",
    "lib::tcb_parsers::cic_kernel_exec_core::KernelCheckLimits::to_driver_limits",
    "lib::tcb_parsers::cic_kernel_exec_core::KernelEvalMode::uses_memos_and_fastpaths",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicDefEqStepWitness::action_tag",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicDefEqStepWitness::depth",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicDefEqStepWitness::steps_after",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicDefEqStepWitness::structural_match",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness::ctor_count",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness::decl_name",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness::is_rec",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness::mutual_count",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness::num_nested",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicInductiveDeclWitness::num_params",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness::checked_decls",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness::checked_defs",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness::checked_theorems",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness::expr_nodes_allocated",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness::permitted_axiom_mask",
    "lib::tcb_parsers::cic_kernel_exec_core::VerifiedCicTypeCheckEnvWitness::steps_used",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_alloc_expr_core",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_ax_bit_from_name",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_axiom_admission_flags",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_axiom_decl_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_base_decl_expr_ids",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_base_decl_ids_and_count",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_base_id_no_delta_bit",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_base_name_no_delta_bit",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_ctor_field_guard",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_ctor_result_shape",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_decl_level_params",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_ind_ctor_entry",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_ind_param_idx_depth",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_ind_sibling",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_k_like_eligible",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_nested_rec_fast",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_pinned_builtin_shape",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_proj_prop_guard",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_rec_rule_entry",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_rec_target_header",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_sentinel",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_strict_pos_applied_head",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_strict_pos_arrow",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_topo_roots",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_check_whnf_budget",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_clamp_u64_depth",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_aeq_pair",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_def_eq_heads",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_def_eq_pair",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_def_eq_pair_full",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_delta_name_segment",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_enat_node",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_level_inst",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_classify_nat_lit_expand",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_collect_lam_chain",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_compute_env_epochs",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_compute_hashcons_grow_cap",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_count_decl_kind",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_ctor_decl_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_decode_delta_id",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_decode_delta_name",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_decrement_decimal_nat_in_place",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_def_eq_fast_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_def_eq_lazy_delta_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_def_eq_retry_whnf_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_deq_pair_key",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_deq_should_cache",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_dequ_same_const_eligible",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_dequ_unfold_side",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_eq_expected_recipe",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_eval_nat_op_by_index",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_eval_quot_op",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_expr_children",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_expr_node_pod_eq",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_extract_const_name",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_extract_pi",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_extract_sort",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_finalize_decl_driver",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_find_empty_hashcons_slot",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_find_imax_param",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_find_u32_in_multi",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_get_layered_expr",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_get_layered_level",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_get_layered_lit_bytes",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_guard_k_like_fire",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_guard_quot_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_guard_struct_eta_eq",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hash_expr_core",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hash_lit_bytes",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hash_mix",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hash_proj",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hash_u32_1",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hash_u32_2",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hash_u32_3",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hashcons_advance",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hashcons_decode_slot",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hashcons_lookup",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hashcons_probe_init",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_hint_to_core",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_ilv_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_ind_block_root",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_ind_decl_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_inf_check_enter",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_inf_extract_pi",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_infer_enter_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_is_fvar_id",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_is_ind_family_kind",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_level_is_nonzero",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_level_is_zero_dispatch",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_level_leq_dispatch",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_level_zero_fast",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_lookup_local",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_map_driver_err_code",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_map_level_err_code",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_map_whnf_err",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_memo_insert_plan",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_memo_kind_idx",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_memo_lookup_admissible",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_mnt_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_nat_op_by_index",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_nested_rec_summary",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_node_lit_bytes",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_node_us",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_observer_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_parse_canonical_u128",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_prepare_expr_alloc",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_prepare_rec_reduction",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_propagate_scc_axiom_masks",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_quot_decl_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_quot_expected_recipe",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_quot_to_core",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_quot_to_driver",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rebuild_expr_children",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rec_accum_minors",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rec_check_rule_lam_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rec_decl_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rec_rule_lam_depth",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rehash_arena_table",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rehash_insert_slot",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_resolve_layered_slot",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rrec_k_head_ok",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rrec_need_struct_eta",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rwo_bvar_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rwo_next_offset",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rwo_preflight",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rwo_should_cache",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_rwo_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_scc_check_dep_edge",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_scc_emit_dep",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_scc_is_ind_block",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_scc_kind_rank",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_set_node_pool_offsets",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_slice_u32_eq",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_slice_u8_eq",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_sm64",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_strip_rec_suffix",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_subsingleton_precheck",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_topo_accumulate_decls",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_topo_need_push",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_topo_visit_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_validate_ctor_meta",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_validate_kernel_limits",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_value_decl_payload",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_app_typing",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_const_arity",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_def_eq_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_def_eq_structural_tail",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_inductive_decl_admission",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_let_typing",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_lit_typing",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_nat_op_pin",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_pi_typing_and_predicativity",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_proj_header",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_proj_header_args",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_quot_eq_and_refl_meta",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_quot_header",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_rec_full_header",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_rec_header_and_elim",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_sort_succ_post",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_sort_typing",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_verify_type_check_env",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_wc_step",
    "lib::tcb_parsers::cic_kernel_exec_core::cic_whnf_app_step",
    "lib::tcb_parsers::cic_kernel_exec_core::lemma_cic_env_witness_sound",
    "lib::tcb_parsers::cic_kernel_exec_core::lemma_cic_quot_recipe_op_acyclic",
    "lib::tcb_parsers::cic_kernel_exec_core::lemma_cic_scc_non_ind_self_cycle_rejected",
    "lib::tcb_parsers::evidence_admit_core::AdmittedTargetModel::as_str",
    "lib::tcb_parsers::evidence_admit_core::AdmittedTargetModel::digest_tag",
    "lib::tcb_parsers::evidence_admit_core::BridgeTransferredProperty::as_str",
    "lib::tcb_parsers::evidence_admit_core::BridgeTransferredProperty::bit",
    "lib::tcb_parsers::evidence_admit_core::BridgeTransferredProperty::required_for_profile",
    "lib::tcb_parsers::evidence_admit_core::BridgedSourceModel::as_str",
    "lib::tcb_parsers::evidence_admit_core::BuiltinCalleeKind::canonical_name",
    "lib::tcb_parsers::evidence_admit_core::BuiltinCalleeKind::canonical_tag",
    "lib::tcb_parsers::evidence_admit_core::BuiltinCalleeKind::default_required_isa_mask",
    "lib::tcb_parsers::evidence_admit_core::BuiltinCalleeKind::lean_contract_ident",
    "lib::tcb_parsers::evidence_admit_core::EvidenceAdmitCoreError::code",
    "lib::tcb_parsers::evidence_admit_core::LeakagePolicyKind::as_str",
    "lib::tcb_parsers::evidence_admit_core::LeakagePolicyKind::observer_and_rank",
    "lib::tcb_parsers::evidence_admit_core::LinkedMemoryEffect::canonical_tag",
    "lib::tcb_parsers::evidence_admit_core::ObserverModel::as_str",
    "lib::tcb_parsers::evidence_admit_core::ObserverModel::canonical_tag",
    "lib::tcb_parsers::evidence_admit_core::PropertyProjection::as_choices",
    "lib::tcb_parsers::evidence_admit_core::PropertyProjection::keep_all",
    "lib::tcb_parsers::evidence_admit_core::PropertyStatus::as_established",
    "lib::tcb_parsers::evidence_admit_core::PropertyStatus::is_established",
    "lib::tcb_parsers::evidence_admit_core::PropertyStatus::project_choice",
    "lib::tcb_parsers::evidence_admit_core::ReleaseProfile::as_str",
    "lib::tcb_parsers::evidence_admit_core::ReleaseProfile::rank",
    "lib::tcb_parsers::evidence_admit_core::ReleaseProfile::to_core",
    "lib::tcb_parsers::evidence_admit_core::SecrecyLabel::canonical_tag",
    "lib::tcb_parsers::evidence_admit_core::VerifiedEvidenceCustodyWitness::consumer_owned_statement",
    "lib::tcb_parsers::evidence_admit_core::VerifiedEvidenceCustodyWitness::independent_kernels",
    "lib::tcb_parsers::evidence_admit_core::VerifiedEvidenceCustodyWitness::nanoda_stack_size_bytes",
    "lib::tcb_parsers::evidence_admit_core::VerifiedEvidenceCustodyWitness::observed_depth_rank",
    "lib::tcb_parsers::evidence_admit_core::VerifiedEvidenceCustodyWitness::required_depth_rank",
    "lib::tcb_parsers::evidence_admit_core::VerifiedLinkedDagCompositionWitness::composed_memory_effect",
    "lib::tcb_parsers::evidence_admit_core::VerifiedLinkedDagCompositionWitness::composed_stack_bytes",
    "lib::tcb_parsers::evidence_admit_core::VerifiedLinkedDagCompositionWitness::depth",
    "lib::tcb_parsers::evidence_admit_core::VerifiedLinkedDagCompositionWitness::effective_isa_mask",
    "lib::tcb_parsers::evidence_admit_core::VerifiedTheoremBindingWitness::checked_decls",
    "lib::tcb_parsers::evidence_admit_core::VerifiedTheoremBindingWitness::checked_theorems",
    "lib::tcb_parsers::evidence_admit_core::VerifiedTheoremBindingWitness::statement_blake3",
    "lib::tcb_parsers::evidence_admit_core::admit_evidence_policy_core",
    "lib::tcb_parsers::evidence_admit_core::build_admission_policy_input_core",
    "lib::tcb_parsers::evidence_admit_core::check_callable_callee_profile_core",
    "lib::tcb_parsers::evidence_admit_core::check_caller_leakage_context_monotone_core",
    "lib::tcb_parsers::evidence_admit_core::check_execution_model_compat_core",
    "lib::tcb_parsers::evidence_admit_core::check_monotone_repackage_mask",
    "lib::tcb_parsers::evidence_admit_core::check_param_domain_subsumes",
    "lib::tcb_parsers::evidence_admit_core::check_param_domain_subsumes_opt",
    "lib::tcb_parsers::evidence_admit_core::checked_u128_add_opt",
    "lib::tcb_parsers::evidence_admit_core::checked_u128_mul_opt",
    "lib::tcb_parsers::evidence_admit_core::checked_u128_mul_pow",
    "lib::tcb_parsers::evidence_admit_core::compose_linked_memory_effect",
    "lib::tcb_parsers::evidence_admit_core::compute_execution_model_digest_core",
    "lib::tcb_parsers::evidence_admit_core::decode_call_rel32_core",
    "lib::tcb_parsers::evidence_admit_core::encode_call_rel32_core",
    "lib::tcb_parsers::evidence_admit_core::eq_ignore_ascii_case_bytes",
    "lib::tcb_parsers::evidence_admit_core::execution_model_direct_source_core",
    "lib::tcb_parsers::evidence_admit_core::execution_model_label_core",
    "lib::tcb_parsers::evidence_admit_core::hash_admission_capability_core",
    "lib::tcb_parsers::evidence_admit_core::hash_linked_bundle_digest_core",
    "lib::tcb_parsers::evidence_admit_core::hash_linked_graph_digest_core",
    "lib::tcb_parsers::evidence_admit_core::is_ascii_graphic_bytes",
    "lib::tcb_parsers::evidence_admit_core::is_digest32_nonzero",
    "lib::tcb_parsers::evidence_admit_core::lemma_compose_memory_effect_monotone",
    "lib::tcb_parsers::evidence_admit_core::lemma_custody_depth_authority_or_adapter_violation_rejected",
    "lib::tcb_parsers::evidence_admit_core::lemma_custody_quorum_stack_or_axiom_violation_rejected",
    "lib::tcb_parsers::evidence_admit_core::lemma_linked_dag_smuggled_builtin_depth_stack_or_isa_rejected",
    "lib::tcb_parsers::evidence_admit_core::lemma_theorem_replay_zero_or_invalid_rejected",
    "lib::tcb_parsers::evidence_admit_core::map_admission_core_error_code",
    "lib::tcb_parsers::evidence_admit_core::map_linked_admission_core_error",
    "lib::tcb_parsers::evidence_admit_core::map_linked_window_error_code",
    "lib::tcb_parsers::evidence_admit_core::prove_affine_dominates_mapped_core",
    "lib::tcb_parsers::evidence_admit_core::prove_poly_surplus_deficit_core",
    "lib::tcb_parsers::evidence_admit_core::start_callee_binding_hasher_core",
    "lib::tcb_parsers::evidence_admit_core::update_callee_binding_leakage_core",
    "lib::tcb_parsers::evidence_admit_core::update_callee_nested_header_core",
    "lib::tcb_parsers::evidence_admit_core::update_callee_nested_site_core",
    "lib::tcb_parsers::evidence_admit_core::verify_adapter_soundness_core",
    "lib::tcb_parsers::evidence_admit_core::verify_affine_no_u64_ovf_core",
    "lib::tcb_parsers::evidence_admit_core::verify_and_hash_delta_theorem_ref_core",
    "lib::tcb_parsers::evidence_admit_core::verify_and_hash_export_theorem_ref_core",
    "lib::tcb_parsers::evidence_admit_core::verify_authorize_pre_and_leakage_core",
    "lib::tcb_parsers::evidence_admit_core::verify_call_site_leakage_core",
    "lib::tcb_parsers::evidence_admit_core::verify_caller_visible_mem_core",
    "lib::tcb_parsers::evidence_admit_core::verify_edge_unlabeled_secret_refusal_core",
    "lib::tcb_parsers::evidence_admit_core::verify_evidence_custody_policy",
    "lib::tcb_parsers::evidence_admit_core::verify_linked_bundle_binding_core",
    "lib::tcb_parsers::evidence_admit_core::verify_linked_caller_header_core",
    "lib::tcb_parsers::evidence_admit_core::verify_linked_dag_composition",
    "lib::tcb_parsers::evidence_admit_core::verify_linked_edge_decode_and_dag_core",
    "lib::tcb_parsers::evidence_admit_core::verify_linked_edge_placement_and_dag_core",
    "lib::tcb_parsers::evidence_admit_core::verify_linked_edge_preconditions_core",
    "lib::tcb_parsers::evidence_admit_core::verify_linked_graph_finalize_core",
    "lib::tcb_parsers::evidence_admit_core::verify_peak_stack_binding_core",
    "lib::tcb_parsers::evidence_admit_core::verify_research_evidence_core",
    "lib::tcb_parsers::evidence_admit_core::verify_resolved_callee_core",
    "lib::tcb_parsers::evidence_admit_core::verify_resolved_callee_nested_core",
    "lib::tcb_parsers::evidence_admit_core::verify_theorem_ref_fields",
    "lib::tcb_parsers::evidence_admit_core::verify_theorem_replay_authority_match",
    "lib::tcb_parsers::evidence_admit_core::verify_theorem_replay_binding",
    "lib::tcb_parsers::evidence_admit_core::verify_trusted_bridge_rule_core",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedLeanPreflightWitness::checked_bytes",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedLeanPreflightWitness::line_count",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedLeanPreflightWitness::max_comment_depth_seen",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedLeanPreflightWitness::preflight_passed",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedSandboxCrossingWitness::crossing_clean",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedSandboxCrossingWitness::file_count",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedSandboxCrossingWitness::max_bytes",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedSandboxCrossingWitness::verified_bytes",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedTripleKernelReplayWitness::con_ron_decls",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedTripleKernelReplayWitness::con_ron_jobs",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedTripleKernelReplayWitness::leanchecker_paranoid_passed",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedTripleKernelReplayWitness::nanoda_decls",
    "lib::tcb_parsers::sandbox_preflight_core::VerifiedTripleKernelReplayWitness::nanoda_stack_size_bytes",
    "lib::tcb_parsers::sandbox_preflight_core::classify_sandbox_exit_is_rlim",
    "lib::tcb_parsers::sandbox_preflight_core::compute_safe_con_ron_jobs",
    "lib::tcb_parsers::sandbox_preflight_core::compute_safe_con_ron_jobs_from_limits",
    "lib::tcb_parsers::sandbox_preflight_core::decode_base85_digest32",
    "lib::tcb_parsers::sandbox_preflight_core::lemma_base_closure_namespace_and_nonbase_closure_enforced",
    "lib::tcb_parsers::sandbox_preflight_core::lemma_preflight_forbidden_keywords_rejected",
    "lib::tcb_parsers::sandbox_preflight_core::lemma_preflight_source_over_cap_rejected",
    "lib::tcb_parsers::sandbox_preflight_core::lemma_sandbox_crossing_violation_rejected",
    "lib::tcb_parsers::sandbox_preflight_core::lemma_triple_kernel_replay_violation_rejected",
    "lib::tcb_parsers::sandbox_preflight_core::parse_proc_as_limit_bytes",
    "lib::tcb_parsers::sandbox_preflight_core::preflight_reject_label_idx",
    "lib::tcb_parsers::sandbox_preflight_core::verify_behavioral_spec_def_policy",
    "lib::tcb_parsers::sandbox_preflight_core::verify_byte_list_binding",
    "lib::tcb_parsers::sandbox_preflight_core::verify_expected_def_binding_policy",
    "lib::tcb_parsers::sandbox_preflight_core::verify_nonbase_const_bound",
    "lib::tcb_parsers::sandbox_preflight_core::verify_nonbase_constant_closure",
    "lib::tcb_parsers::sandbox_preflight_core::verify_option_b_identifier",
    "lib::tcb_parsers::sandbox_preflight_core::verify_option_b_lean_source_preflight",
    "lib::tcb_parsers::sandbox_preflight_core::verify_paranoid_stdout_stderr",
    "lib::tcb_parsers::sandbox_preflight_core::verify_protected_namespace_isolation",
    "lib::tcb_parsers::sandbox_preflight_core::verify_replay_counts_witness",
    "lib::tcb_parsers::sandbox_preflight_core::verify_sandbox_con_ron_jobs",
    "lib::tcb_parsers::sandbox_preflight_core::verify_sandbox_crossing_output",
    "lib::tcb_parsers::sandbox_preflight_core::verify_sandbox_sealed_file_metadata",
    "lib::tcb_parsers::sandbox_preflight_core::verify_spec_binding_connected",
    "lib::tcb_parsers::sandbox_preflight_core::verify_triple_kernel_replay_witness",
    "lib::tcb_parsers::witness_verify_core::CoreKeylessSymEntry::empty",
    "lib::tcb_parsers::witness_verify_core::CoreWitnessVerifyError::witness_error_code",
    "lib::tcb_parsers::witness_verify_core::V3PolicySymEntry::empty",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::auth_mode_code",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::auth_mode_str",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::exec_text_len",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::live_replay_required",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::static_unreplayed",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::status_str",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::symbol_count",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgPolicy::uncovered_text_bytes",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::auth_mode_code",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::auth_mode_str",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::code_bound",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::dev_key_rejected",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::exported_symbol_count",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::independent_kernel_verified",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::release_mode",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::spec_verified",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::statement_bound",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessNpkgV3Gate::verified_symbol_count",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::artifact_def_bound",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::base_closure_matched",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::live_replayed",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::manifest_ids_matched",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::nanoda_stack_size_bytes",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::status_str",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::theorem_ast_matched",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::triple_kernel_quorum",
    "lib::tcb_parsers::witness_verify_core::VerifiedWitnessOptionBGate::verification_mode_str",
    "lib::tcb_parsers::witness_verify_core::auth_mode_code_to_str",
    "lib::tcb_parsers::witness_verify_core::bytes_eq_hex32",
    "lib::tcb_parsers::witness_verify_core::classify_v3_ast_tag",
    "lib::tcb_parsers::witness_verify_core::classify_v3_code_layout",
    "lib::tcb_parsers::witness_verify_core::classify_v3_execution_model",
    "lib::tcb_parsers::witness_verify_core::classify_v3_policy_schema",
    "lib::tcb_parsers::witness_verify_core::compute_symbol_receipt_bundle_digest",
    "lib::tcb_parsers::witness_verify_core::compute_uncovered_span_bytes",
    "lib::tcb_parsers::witness_verify_core::decode_hex32_nostd",
    "lib::tcb_parsers::witness_verify_core::extract_lms_pubkey_hex_from_json",
    "lib::tcb_parsers::witness_verify_core::extract_v3_approval_sig_hex_from_json",
    "lib::tcb_parsers::witness_verify_core::hash_len_prefixed_field",
    "lib::tcb_parsers::witness_verify_core::is_npkg_v3_magic",
    "lib::tcb_parsers::witness_verify_core::lemma_npkg_policy_violations_rejected",
    "lib::tcb_parsers::witness_verify_core::lemma_npkg_v3_gate_violations_rejected",
    "lib::tcb_parsers::witness_verify_core::lemma_option_b_gate_violations_rejected",
    "lib::tcb_parsers::witness_verify_core::lemma_safe_nld1_path_traversal_rejected",
    "lib::tcb_parsers::witness_verify_core::map_npkg_core_error_code",
    "lib::tcb_parsers::witness_verify_core::parse_keyless_bundle_json",
    "lib::tcb_parsers::witness_verify_core::parse_npkg_metadata_json",
    "lib::tcb_parsers::witness_verify_core::parse_optb_cli_args",
    "lib::tcb_parsers::witness_verify_core::parse_v3_admission_policy_json",
    "lib::tcb_parsers::witness_verify_core::trim_ascii_ws_span",
    "lib::tcb_parsers::witness_verify_core::u64_to_le_bytes_nostd",
    "lib::tcb_parsers::witness_verify_core::v3_witness_status",
    "lib::tcb_parsers::witness_verify_core::validate_npkg_slice_span",
    "lib::tcb_parsers::witness_verify_core::validate_safe_nld1_path_component",
    "lib::tcb_parsers::witness_verify_core::verify_keyless_bundle_and_digest",
    "lib::tcb_parsers::witness_verify_core::verify_keyless_bundle_complete",
    "lib::tcb_parsers::witness_verify_core::verify_keyless_bundle_entry",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_approval_identity_binding",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_elf_header_and_nx_stack",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_elf_symbol_match",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_header_and_metadata",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_raw_payload_spans",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_section_alignment",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_single_elf_flags",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_single_elf_match",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_single_elf_precheck",
    "lib::tcb_parsers::witness_verify_core::verify_npkg_slice_symbols",
    "lib::tcb_parsers::witness_verify_core::verify_optb_manifest_artifact_pins",
    "lib::tcb_parsers::witness_verify_core::verify_optb_pre_export",
    "lib::tcb_parsers::witness_verify_core::verify_optb_standalone_precheck",
    "lib::tcb_parsers::witness_verify_core::verify_v3_cli_entry_gate",
    "lib::tcb_parsers::witness_verify_core::verify_v3_dispatch_precheck",
    "lib::tcb_parsers::witness_verify_core::verify_v3_release_key_custody",
    "lib::tcb_parsers::witness_verify_core::verify_witness_npkg_policy",
    "lib::tcb_parsers::witness_verify_core::verify_witness_npkg_v3_gate",
    "lib::tcb_parsers::witness_verify_core::verify_witness_option_b_gate",
    "lib::tcb_parsers::cic_typecheck_core::CicCtorInfo::new",
    "lib::tcb_parsers::cic_typecheck_core::CicDeclHead::new",
    "lib::tcb_parsers::cic_typecheck_core::CicDeltaCheckError::error_code",
    "lib::tcb_parsers::cic_typecheck_core::CicIndInfo::new",
    "lib::tcb_parsers::cic_typecheck_core::CicRecInfo::new",
    "lib::tcb_parsers::cic_typecheck_core::CicRecRuleInfo::new",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::base_closure_blake3",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::base_decl_count",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::code_binding_verified",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::delta_checked_decls",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::delta_checked_defs",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::delta_checked_theorems",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::delta_expr_nodes",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::delta_payload_blake3",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::meaning_closure_blake3",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::permitted_axiom_mask",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::steps_used",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicDeltaCheckWitness::total_expr_nodes",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicInferWitness::checked_mode",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicInferWitness::depth",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicInferWitness::expr_id",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicInferWitness::inferred_type_id",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicInferWitness::steps_after",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::decl_name",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::k_like",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::nested_pinned_fast",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::num_indices",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::num_minors",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::num_motives",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::num_params",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::prop_only_elim",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::rules_checked",
    "lib::tcb_parsers::cic_typecheck_core::VerifiedCicRecursorWitness::target_ind",
    "lib::tcb_parsers::cic_typecheck_core::cic_adeq_spans",
    "lib::tcb_parsers::cic_typecheck_core::cic_aeq_exprs",
    "lib::tcb_parsers::cic_typecheck_core::cic_apply_args_range",
    "lib::tcb_parsers::cic_typecheck_core::cic_apply_ib_fvs",
    "lib::tcb_parsers::cic_typecheck_core::cic_apply_rec_rhs",
    "lib::tcb_parsers::cic_typecheck_core::cic_axiom_mask_is_permitted",
    "lib::tcb_parsers::cic_typecheck_core::cic_axiom_mask_union_permitted",
    "lib::tcb_parsers::cic_typecheck_core::cic_build_ind_motive_prefix",
    "lib::tcb_parsers::cic_typecheck_core::cic_build_rec_ctor_arm",
    "lib::tcb_parsers::cic_typecheck_core::cic_bytes_exact_eq",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_ctor_decl",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_decl_body",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_ind_app",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_ind_decl",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_ind_param_idx_bounds",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_param_telescope",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_proj_header_info",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_proj_prop_field",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_quot_decl",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_rec_decl",
    "lib::tcb_parsers::cic_typecheck_core::cic_check_strict_pos",
    "lib::tcb_parsers::cic_typecheck_core::cic_checked_add_usize",
    "lib::tcb_parsers::cic_typecheck_core::cic_checked_inc_usize",
    "lib::tcb_parsers::cic_typecheck_core::cic_checked_sub_usize",
    "lib::tcb_parsers::cic_typecheck_core::cic_checkpoint_require_nonempty_roots",
    "lib::tcb_parsers::cic_typecheck_core::cic_const_us_eq",
    "lib::tcb_parsers::cic_typecheck_core::cic_ctor_matches_ind_header",
    "lib::tcb_parsers::cic_typecheck_core::cic_ctor_result_arity_ok",
    "lib::tcb_parsers::cic_typecheck_core::cic_decl_is_monomorphic_def",
    "lib::tcb_parsers::cic_typecheck_core::cic_decl_is_monomorphic_thm",
    "lib::tcb_parsers::cic_typecheck_core::cic_decl_kind_is_value_bearing",
    "lib::tcb_parsers::cic_typecheck_core::cic_decl_kind_mc_has_value",
    "lib::tcb_parsers::cic_typecheck_core::cic_decl_lp_level",
    "lib::tcb_parsers::cic_typecheck_core::cic_decl_lps_eq_lv_span",
    "lib::tcb_parsers::cic_typecheck_core::cic_def_eq",
    "lib::tcb_parsers::cic_typecheck_core::cic_def_eq_head_needs_args",
    "lib::tcb_parsers::cic_typecheck_core::cic_def_eq_unfolded",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_alloc_local_name_id",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_check_base_header",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_check_code_def_decl",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_check_exact_code_bytes",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_check_ord_post_push",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_check_topo_budget",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_mc_step_decl",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_reject_base_collision",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_require_binding_target_and_stmt",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_require_code_referenced",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_tag_id",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_target_ax_step",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_validate_decl_overlay",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_validate_overlay_final",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_validate_target_root",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_verify_topo_edges",
    "lib::tcb_parsers::cic_typecheck_core::cic_delta_wrap_exec_err",
    "lib::tcb_parsers::cic_typecheck_core::cic_digest32_is_nonzero",
    "lib::tcb_parsers::cic_typecheck_core::cic_ea_plan_alloc",
    "lib::tcb_parsers::cic_typecheck_core::cic_ea_total_len",
    "lib::tcb_parsers::cic_typecheck_core::cic_empty_arg_span",
    "lib::tcb_parsers::cic_typecheck_core::cic_empty_binder_span",
    "lib::tcb_parsers::cic_typecheck_core::cic_ensure_sort",
    "lib::tcb_parsers::cic_typecheck_core::cic_eta_struct_eq",
    "lib::tcb_parsers::cic_typecheck_core::cic_eta_struct_expand",
    "lib::tcb_parsers::cic_typecheck_core::cic_eval_nat",
    "lib::tcb_parsers::cic_typecheck_core::cic_eval_quot_recipe",
    "lib::tcb_parsers::cic_typecheck_core::cic_expand_nat_lit",
    "lib::tcb_parsers::cic_typecheck_core::cic_extend_binder_span",
    "lib::tcb_parsers::cic_typecheck_core::cic_find_nat_op_idx",
    "lib::tcb_parsers::cic_typecheck_core::cic_host_arg",
    "lib::tcb_parsers::cic_typecheck_core::cic_host_ib",
    "lib::tcb_parsers::cic_typecheck_core::cic_host_lb",
    "lib::tcb_parsers::cic_typecheck_core::cic_host_node",
    "lib::tcb_parsers::cic_typecheck_core::cic_id_absent_from_sorted",
    "lib::tcb_parsers::cic_typecheck_core::cic_id_is_base_export",
    "lib::tcb_parsers::cic_typecheck_core::cic_ilv",
    "lib::tcb_parsers::cic_typecheck_core::cic_ilv_decl_expr",
    "lib::tcb_parsers::cic_typecheck_core::cic_ind_all_at",
    "lib::tcb_parsers::cic_typecheck_core::cic_ind_app_has_params",
    "lib::tcb_parsers::cic_typecheck_core::cic_ind_check_block_nonempty_and_nested",
    "lib::tcb_parsers::cic_typecheck_core::cic_ind_check_ctor_alignment",
    "lib::tcb_parsers::cic_typecheck_core::cic_ind_ctor_at",
    "lib::tcb_parsers::cic_typecheck_core::cic_ind_info_is_nonrec_struct",
    "lib::tcb_parsers::cic_typecheck_core::cic_ind_is_struct",
    "lib::tcb_parsers::cic_typecheck_core::cic_infer_binder_abs",
    "lib::tcb_parsers::cic_typecheck_core::cic_infer_lit",
    "lib::tcb_parsers::cic_typecheck_core::cic_infer_proj",
    "lib::tcb_parsers::cic_typecheck_core::cic_infer_type",
    "lib::tcb_parsers::cic_typecheck_core::cic_infer_type_witnessed",
    "lib::tcb_parsers::cic_typecheck_core::cic_infer_whnf",
    "lib::tcb_parsers::cic_typecheck_core::cic_infer_whnf_sort",
    "lib::tcb_parsers::cic_typecheck_core::cic_intern_level",
    "lib::tcb_parsers::cic_typecheck_core::cic_is_empty_hashcons_slot",
    "lib::tcb_parsers::cic_typecheck_core::cic_is_prop",
    "lib::tcb_parsers::cic_typecheck_core::cic_is_subsingleton",
    "lib::tcb_parsers::cic_typecheck_core::cic_is_zero_offset",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_balance_shift",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_check_sort_succ_distinct",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_checked_offset_add",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_const_leq_with_bal",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_eq_reflexive_fast",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_imax_const_u32",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_leq_reflexive_fast",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_lookup_param_arg",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_max_u32",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_offset_gap",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_verify_arity_parity",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_verify_ctor_field_order",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_verify_mutual_ind_level_eq",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_verify_pi_imax_order",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_verify_rec_elim_universe",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_verify_thm_prop",
    "lib::tcb_parsers::cic_typecheck_core::cic_level_zero_is_bottom",
    "lib::tcb_parsers::cic_typecheck_core::cic_lleq_spans",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_eq",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_is_nonzero",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_is_zero",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_leq",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_pi_imax",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_run",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_run_bool",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_run_level",
    "lib::tcb_parsers::cic_typecheck_core::cic_lv_succ_sort",
    "lib::tcb_parsers::cic_typecheck_core::cic_make_binders",
    "lib::tcb_parsers::cic_typecheck_core::cic_map_delta_driver_err",
    "lib::tcb_parsers::cic_typecheck_core::cic_map_delta_level_err",
    "lib::tcb_parsers::cic_typecheck_core::cic_map_driver_err_to_exec",
    "lib::tcb_parsers::cic_typecheck_core::cic_map_exec_err_code_for_mode",
    "lib::tcb_parsers::cic_typecheck_core::cic_names_both_base",
    "lib::tcb_parsers::cic_typecheck_core::cic_nat_op_name",
    "lib::tcb_parsers::cic_typecheck_core::cic_next_checked_depth",
    "lib::tcb_parsers::cic_typecheck_core::cic_open_ind_params_level",
    "lib::tcb_parsers::cic_typecheck_core::cic_open_pi",
    "lib::tcb_parsers::cic_typecheck_core::cic_open_pis",
    "lib::tcb_parsers::cic_typecheck_core::cic_open_rec_ctor_fields",
    "lib::tcb_parsers::cic_typecheck_core::cic_open_sort",
    "lib::tcb_parsers::cic_typecheck_core::cic_pbi",
    "lib::tcb_parsers::cic_typecheck_core::cic_peel_pis_args",
    "lib::tcb_parsers::cic_typecheck_core::cic_peel_pis_ib",
    "lib::tcb_parsers::cic_typecheck_core::cic_pno",
    "lib::tcb_parsers::cic_typecheck_core::cic_proj_checked_arg_offset",
    "lib::tcb_parsers::cic_typecheck_core::cic_proj_checked_field_index",
    "lib::tcb_parsers::cic_typecheck_core::cic_proj_reduce_arg_idx",
    "lib::tcb_parsers::cic_typecheck_core::cic_proof_irrel",
    "lib::tcb_parsers::cic_typecheck_core::cic_push_binder",
    "lib::tcb_parsers::cic_typecheck_core::cic_push_const_us",
    "lib::tcb_parsers::cic_typecheck_core::cic_push_decl_lps",
    "lib::tcb_parsers::cic_typecheck_core::cic_push_local",
    "lib::tcb_parsers::cic_typecheck_core::cic_quot_check_header_arity",
    "lib::tcb_parsers::cic_typecheck_core::cic_quot_expected_lps_len",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_all_at",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_checked_major_idx",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_checked_pm_end",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_checked_rule_lams",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_checked_tail_slice",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_ih_index_slice_len",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_iota_field_slice",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_k_like_shape_ok",
    "lib::tcb_parsers::cic_typecheck_core::cic_rec_matches_ind_header",
    "lib::tcb_parsers::cic_typecheck_core::cic_reduce_nat_op",
    "lib::tcb_parsers::cic_typecheck_core::cic_reduce_quot",
    "lib::tcb_parsers::cic_typecheck_core::cic_reduce_rec",
    "lib::tcb_parsers::cic_typecheck_core::cic_require_checked_infer_witness",
    "lib::tcb_parsers::cic_typecheck_core::cic_resolve_quot_const",
    "lib::tcb_parsers::cic_typecheck_core::cic_struct_eta_expand_eligible",
    "lib::tcb_parsers::cic_typecheck_core::cic_u32_slice_all_distinct",
    "lib::tcb_parsers::cic_typecheck_core::cic_u32_slice_position",
    "lib::tcb_parsers::cic_typecheck_core::cic_u32_slices_equal",
    "lib::tcb_parsers::cic_typecheck_core::cic_u64_to_usize",
    "lib::tcb_parsers::cic_typecheck_core::cic_unfold_def",
    "lib::tcb_parsers::cic_typecheck_core::cic_verify_delta_check_admission",
    "lib::tcb_parsers::cic_typecheck_core::cic_verify_infer_witness",
    "lib::tcb_parsers::cic_typecheck_core::cic_verify_recursor_witness",
    "lib::tcb_parsers::cic_typecheck_core::cic_whnf",
    "lib::tcb_parsers::cic_typecheck_core::cic_whnf_and_dc",
    "lib::tcb_parsers::cic_typecheck_core::cic_whnf_app",
    "lib::tcb_parsers::cic_typecheck_core::cic_whnf_core",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_axiom_mask_closed",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_base_delta_id_disjoint",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_base_delta_name_disjoint",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_ctor_field_predicative",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_delta_code_binding_nonempty",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_delta_local_name_bit31",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_delta_tag_id_bit63",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_delta_witness_axiom_mask_bounded",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_infer_witness_checked_mode_required",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_infer_witness_rejects_bvar",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_k_like_requires_singleton_zero_field",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_level_const_leq_preorder",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_level_imax_zero_right",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_level_max_assoc",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_level_max_comm_idem",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_level_zero_bottom",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_pi_impredicative_prop",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_proj_offset_in_bounds",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_prop_large_elim_requires_subsingleton",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_rec_slices_disjoint",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_recursor_nested_fast_forbids_delta",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_recursor_witness_requires_type_def_eq",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_sort_no_self_typing",
    "lib::tcb_parsers::cic_typecheck_core::lemma_cic_thm_must_be_prop",
    "lib::tcb_parsers::npkg_res_cli_core::BoundComparisonTrackerCore::empty",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgContainerFormat::is_fat_multi_isa",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgContainerFormat::layout_mode",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgCoreErrorKind::code",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgCoreIsaProfile::as_str",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgCoreIsaProfile::from_wire_id",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgCoreIsaProfile::parse_relaxed",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgCoreIsaProfile::parse_strict",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgCoreIsaProfile::wire_id",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgElfKind::wire_byte",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgFatLayoutMode::from_is_fat_flag",
    "lib::tcb_parsers::npkg_res_cli_core::NpkgFatLayoutMode::wire_byte",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNfatEntryCore::empty",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::elf_kind",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::format",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::header_digest_verified",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::layout",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::nfat_slice_count",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::section_spans",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::symtab_count",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::total_file_len",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness::zero_gaps_verified",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness::accounting_rule_code",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness::domain_param_count",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness::max_expr_depth",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness::no_placeholder_verified",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness::theorem_ref_non_empty",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness::unit_code",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness::vars_declared_verified",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness::all_expected_pins_supplied",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness::axioms_permitted",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness::lms_envelope_required",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness::manifest_closure_bound",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness::nanoda_stack_size_bytes",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness::schema_kind",
    "lib::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness::wrapper_recheck_verified",
    "lib::tcb_parsers::npkg_res_cli_core::bound_json_allowed_keys_for_op",
    "lib::tcb_parsers::npkg_res_cli_core::bytes32_all_zero",
    "lib::tcb_parsers::npkg_res_cli_core::bytes8_eq",
    "lib::tcb_parsers::npkg_res_cli_core::bytes_contains_subslice",
    "lib::tcb_parsers::npkg_res_cli_core::bytes_eq_slice",
    "lib::tcb_parsers::npkg_res_cli_core::bytes_starts_with",
    "lib::tcb_parsers::npkg_res_cli_core::check_and_step_bound_depth_core",
    "lib::tcb_parsers::npkg_res_cli_core::check_bound_expr_depth_core",
    "lib::tcb_parsers::npkg_res_cli_core::check_bounded_read_len_core",
    "lib::tcb_parsers::npkg_res_cli_core::check_npkg_section_flags_and_sizes_core",
    "lib::tcb_parsers::npkg_res_cli_core::check_poly_term_cap_core",
    "lib::tcb_parsers::npkg_res_cli_core::check_witness_cli_required_flags_core",
    "lib::tcb_parsers::npkg_res_cli_core::checked_section_span_core",
    "lib::tcb_parsers::npkg_res_cli_core::classify_bound_order_core",
    "lib::tcb_parsers::npkg_res_cli_core::classify_receipt_schema_bytes",
    "lib::tcb_parsers::npkg_res_cli_core::compute_affine_crossing_candidates_core",
    "lib::tcb_parsers::npkg_res_cli_core::compute_param_probe_vals_core",
    "lib::tcb_parsers::npkg_res_cli_core::decode_elf_kind_from_flags_core",
    "lib::tcb_parsers::npkg_res_cli_core::decode_hex32_strict_bytes_core",
    "lib::tcb_parsers::npkg_res_cli_core::decode_lower_hex_nibble_core",
    "lib::tcb_parsers::npkg_res_cli_core::decode_npkg_format_core",
    "lib::tcb_parsers::npkg_res_cli_core::encode_npkg_lms_signing_message_v1_core",
    "lib::tcb_parsers::npkg_res_cli_core::encode_npkg_lms_signing_message_v2_core",
    "lib::tcb_parsers::npkg_res_cli_core::eval_affine_crossing_row_core",
    "lib::tcb_parsers::npkg_res_cli_core::eval_bound_affine2_u64_core",
    "lib::tcb_parsers::npkg_res_cli_core::eval_bound_max_u64_core",
    "lib::tcb_parsers::npkg_res_cli_core::expected_unit_code_for_rule_code",
    "lib::tcb_parsers::npkg_res_cli_core::feed_proven_bound_param_core",
    "lib::tcb_parsers::npkg_res_cli_core::finish_proven_bound_hasher_core",
    "lib::tcb_parsers::npkg_res_cli_core::has_isa_plus_prefix",
    "lib::tcb_parsers::npkg_res_cli_core::i128_abs_u128_core",
    "lib::tcb_parsers::npkg_res_cli_core::init_proven_bound_hasher_core",
    "lib::tcb_parsers::npkg_res_cli_core::is_ascii_alnum_us_byte",
    "lib::tcb_parsers::npkg_res_cli_core::is_crossing_same_sign_core",
    "lib::tcb_parsers::npkg_res_cli_core::is_permitted_release_axiom_bytes",
    "lib::tcb_parsers::npkg_res_cli_core::is_valid_bound_var_name_bytes",
    "lib::tcb_parsers::npkg_res_cli_core::isa_profile_code_align_target",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_bound_order_exhaustive",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_elf_kind_flags_mutually_exclusive",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_elf_kind_neither_flag_rejected",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_lms_message_lengths_exact",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_lower_hex_rejects_uppercase",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_mid_in_range",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_option_b_manifest_requires_base_closure",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_param_range_inverted_bounds_rejected",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_param_range_max_sentinel_rejected",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_param_range_unbounded_max_min_rejected",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_wrapper_recheck_requires_8mib_stack",
    "lib::tcb_parsers::npkg_res_cli_core::lemma_wrapper_recheck_requires_con_ron",
    "lib::tcb_parsers::npkg_res_cli_core::map_admission_error_to_bound_code",
    "lib::tcb_parsers::npkg_res_cli_core::map_common_section_err_code",
    "lib::tcb_parsers::npkg_res_cli_core::map_nfat_core_error_to_npkg_kind",
    "lib::tcb_parsers::npkg_res_cli_core::map_npkg_header_core_error_to_npkg_kind",
    "lib::tcb_parsers::npkg_res_cli_core::map_section_flag_err_code",
    "lib::tcb_parsers::npkg_res_cli_core::map_symtab_err_code",
    "lib::tcb_parsers::npkg_res_cli_core::param_range_contains_core",
    "lib::tcb_parsers::npkg_res_cli_core::parse_and_verify_wrapper_receipt_json_core",
    "lib::tcb_parsers::npkg_res_cli_core::parse_bound_expr_json_core",
    "lib::tcb_parsers::npkg_res_cli_core::parse_bound_json_op_core",
    "lib::tcb_parsers::npkg_res_cli_core::parse_bound_u64_decimal_bytes",
    "lib::tcb_parsers::npkg_res_cli_core::parse_isa_relaxed_bytes",
    "lib::tcb_parsers::npkg_res_cli_core::parse_isa_strict_bytes",
    "lib::tcb_parsers::npkg_res_cli_core::parse_npkg_base_header_core",
    "lib::tcb_parsers::npkg_res_cli_core::parse_receipt_envelope_header_core",
    "lib::tcb_parsers::npkg_res_cli_core::poly_checked_add_u128_core",
    "lib::tcb_parsers::npkg_res_cli_core::poly_checked_mul_u128_core",
    "lib::tcb_parsers::npkg_res_cli_core::poly_degree_checked_add_u32_core",
    "lib::tcb_parsers::npkg_res_cli_core::prevalidate_bound_json_doc_core",
    "lib::tcb_parsers::npkg_res_cli_core::range_all_zero",
    "lib::tcb_parsers::npkg_res_cli_core::read_bytes_32",
    "lib::tcb_parsers::npkg_res_cli_core::read_bytes_8",
    "lib::tcb_parsers::npkg_res_cli_core::record_bound_comparison_sample_core",
    "lib::tcb_parsers::npkg_res_cli_core::scan_bound_json_u64_token_core",
    "lib::tcb_parsers::npkg_res_cli_core::scan_nul_padded_utf8_len_core",
    "lib::tcb_parsers::npkg_res_cli_core::slice_all_zero",
    "lib::tcb_parsers::npkg_res_cli_core::synth_domain_points_core",
    "lib::tcb_parsers::npkg_res_cli_core::validate_bound_leaf_no_placeholder_core",
    "lib::tcb_parsers::npkg_res_cli_core::validate_param_range_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_bound_comparison_preconditions_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_common_npkg_sections_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_manifest_closure_binding_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_nfat_entries_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_npkg_keyless_pins_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_npkg_symtab_entry_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_npkg_v1_v2_container_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_proven_bound_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_receipt_policy_compact_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_self_disclosure_invariants_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_sorted_regions_zero_gaps_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_witness_receipt_and_cli_policy_core",
    "lib::tcb_parsers::npkg_res_cli_core::verify_wrapper_recheck_policy_core",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::finish",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::new",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::next_arr_elem",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::next_delim",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::next_obj_kv",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::next_tok",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::open_delim",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::scan_bool",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::scan_int",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::scan_key",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::scan_null",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::scan_str",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::start_value",
    "lib::tcb_parsers::optb_dag_env_core::StrictJsonScanner::step_delim",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::decl_count",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::expr_count",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::level_count",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::max_bytes",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::name_count",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::raw_blake3",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::raw_len",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagExprTableWitness::top_level_decl_count",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagTheoremShapeWitness::closure_complete",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagTheoremShapeWitness::thm_name_id",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagTheoremShapeWitness::thm_type_blake3",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagTheoremShapeWitness::thm_type_expr",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedDagTheoremShapeWitness::value_bound_defs",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedWitnessEnvelopeWitness::has_allocation",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedWitnessEnvelopeWitness::has_dependency",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedWitnessEnvelopeWitness::has_layout",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedWitnessEnvelopeWitness::has_rewrite",
    "lib::tcb_parsers::optb_dag_env_core::VerifiedWitnessEnvelopeWitness::validated_sections",
    "lib::tcb_parsers::optb_dag_env_core::WitnessEnvCoreError::error_code",
    "lib::tcb_parsers::optb_dag_env_core::dag_art_ok",
    "lib::tcb_parsers::optb_dag_env_core::dag_ast_bin_tag",
    "lib::tcb_parsers::optb_dag_env_core::dag_ast_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_audit_all",
    "lib::tcb_parsers::optb_dag_env_core::dag_audit_row",
    "lib::tcb_parsers::optb_dag_env_core::dag_ax_bit",
    "lib::tcb_parsers::optb_dag_env_core::dag_ax_bit_for_index",
    "lib::tcb_parsers::optb_dag_env_core::dag_ax_cls",
    "lib::tcb_parsers::optb_dag_env_core::dag_ax_or",
    "lib::tcb_parsers::optb_dag_env_core::dag_base_pin",
    "lib::tcb_parsers::optb_dag_env_core::dag_be_caps",
    "lib::tcb_parsers::optb_dag_env_core::dag_be_grow_let",
    "lib::tcb_parsers::optb_dag_env_core::dag_be_grow_task",
    "lib::tcb_parsers::optb_dag_env_core::dag_be_next_buf_cap",
    "lib::tcb_parsers::optb_dag_env_core::dag_be_unfold",
    "lib::tcb_parsers::optb_dag_env_core::dag_check_binder_fields",
    "lib::tcb_parsers::optb_dag_env_core::dag_check_decl_and_unpack",
    "lib::tcb_parsers::optb_dag_env_core::dag_check_expr_ref_acyclic",
    "lib::tcb_parsers::optb_dag_env_core::dag_check_name_insert",
    "lib::tcb_parsers::optb_dag_env_core::dag_check_name_intern_index",
    "lib::tcb_parsers::optb_dag_env_core::dag_check_raw_bounds",
    "lib::tcb_parsers::optb_dag_env_core::dag_checked_pool_range",
    "lib::tcb_parsers::optb_dag_env_core::dag_classify_ind_block_member",
    "lib::tcb_parsers::optb_dag_env_core::dag_cmp_nm",
    "lib::tcb_parsers::optb_dag_env_core::dag_cur_array_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_cur_decl",
    "lib::tcb_parsers::optb_dag_env_core::dag_cur_rule",
    "lib::tcb_parsers::optb_dag_env_core::dag_cur_u64",
    "lib::tcb_parsers::optb_dag_env_core::dag_cursor_err_detail",
    "lib::tcb_parsers::optb_dag_env_core::dag_cursor_next_delim",
    "lib::tcb_parsers::optb_dag_env_core::dag_cursor_open_delim",
    "lib::tcb_parsers::optb_dag_env_core::dag_decl_core",
    "lib::tcb_parsers::optb_dag_env_core::dag_decode_binder",
    "lib::tcb_parsers::optb_dag_env_core::dag_dense_idx",
    "lib::tcb_parsers::optb_dag_env_core::dag_dep_ok",
    "lib::tcb_parsers::optb_dag_env_core::dag_det_bytes",
    "lib::tcb_parsers::optb_dag_env_core::dag_detail_names_before_scalars",
    "lib::tcb_parsers::optb_dag_env_core::dag_dr_ctor",
    "lib::tcb_parsers::optb_dag_env_core::dag_dr_ind",
    "lib::tcb_parsers::optb_dag_env_core::dag_dr_leaf",
    "lib::tcb_parsers::optb_dag_env_core::dag_dr_rec",
    "lib::tcb_parsers::optb_dag_env_core::dag_encode_decl_detail_head",
    "lib::tcb_parsers::optb_dag_env_core::dag_encode_decl_detail_tail",
    "lib::tcb_parsers::optb_dag_env_core::dag_encode_detail_bytes",
    "lib::tcb_parsers::optb_dag_env_core::dag_err_is_dup_key",
    "lib::tcb_parsers::optb_dag_env_core::dag_err_is_line_too_long",
    "lib::tcb_parsers::optb_dag_env_core::dag_err_str",
    "lib::tcb_parsers::optb_dag_env_core::dag_expr_be_view",
    "lib::tcb_parsers::optb_dag_env_core::dag_expr_bin_tag",
    "lib::tcb_parsers::optb_dag_env_core::dag_expr_cdeps_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_expr_hash_core",
    "lib::tcb_parsers::optb_dag_env_core::dag_expr_kids",
    "lib::tcb_parsers::optb_dag_env_core::dag_expr_kids_pack",
    "lib::tcb_parsers::optb_dag_env_core::dag_expr_vast_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_find_audit_row",
    "lib::tcb_parsers::optb_dag_env_core::dag_finish_audit_summary",
    "lib::tcb_parsers::optb_dag_env_core::dag_fmt_into",
    "lib::tcb_parsers::optb_dag_env_core::dag_fmt_len",
    "lib::tcb_parsers::optb_dag_env_core::dag_hash_expr_simple",
    "lib::tcb_parsers::optb_dag_env_core::dag_hash_level_el",
    "lib::tcb_parsers::optb_dag_env_core::dag_hash_level_nonparam",
    "lib::tcb_parsers::optb_dag_env_core::dag_hash_name_core",
    "lib::tcb_parsers::optb_dag_env_core::dag_inc_cnt",
    "lib::tcb_parsers::optb_dag_env_core::dag_ind_mem",
    "lib::tcb_parsers::optb_dag_env_core::dag_ingest_level_record",
    "lib::tcb_parsers::optb_dag_env_core::dag_is_valid_binder_kind",
    "lib::tcb_parsers::optb_dag_env_core::dag_is_valid_seg_kind",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_has_rec_rules",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_is_axiom",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_is_ctor",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_is_def",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_is_ind",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_is_opaque",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_is_quot",
    "lib::tcb_parsers::optb_dag_env_core::dag_kind_is_thm",
    "lib::tcb_parsers::optb_dag_env_core::dag_level_nat_match_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_level_nat_succ",
    "lib::tcb_parsers::optb_dag_env_core::dag_lit_nm",
    "lib::tcb_parsers::optb_dag_env_core::dag_lvl_ingest",
    "lib::tcb_parsers::optb_dag_env_core::dag_lvl_nat",
    "lib::tcb_parsers::optb_dag_env_core::dag_match_ast_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_match_dot",
    "lib::tcb_parsers::optb_dag_env_core::dag_match_level_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_mdata_unwrap_step",
    "lib::tcb_parsers::optb_dag_env_core::dag_meta_ok",
    "lib::tcb_parsers::optb_dag_env_core::dag_mono_ok",
    "lib::tcb_parsers::optb_dag_env_core::dag_name_chain_into",
    "lib::tcb_parsers::optb_dag_env_core::dag_name_entry",
    "lib::tcb_parsers::optb_dag_env_core::dag_name_entry_bytes",
    "lib::tcb_parsers::optb_dag_env_core::dag_name_plan",
    "lib::tcb_parsers::optb_dag_env_core::dag_nest_kind",
    "lib::tcb_parsers::optb_dag_env_core::dag_nest_pin",
    "lib::tcb_parsers::optb_dag_env_core::dag_prot_ns",
    "lib::tcb_parsers::optb_dag_env_core::dag_ref_dig",
    "lib::tcb_parsers::optb_dag_env_core::dag_req_val",
    "lib::tcb_parsers::optb_dag_env_core::dag_root_nm",
    "lib::tcb_parsers::optb_dag_env_core::dag_row_ref",
    "lib::tcb_parsers::optb_dag_env_core::dag_seg_is_str",
    "lib::tcb_parsers::optb_dag_env_core::dag_tbl_ok",
    "lib::tcb_parsers::optb_dag_env_core::dag_tdig_enter",
    "lib::tcb_parsers::optb_dag_env_core::dag_tdig_memo",
    "lib::tcb_parsers::optb_dag_env_core::dag_thm_fin",
    "lib::tcb_parsers::optb_dag_env_core::dag_trim_trailing_dots_len",
    "lib::tcb_parsers::optb_dag_env_core::dag_verify_decl_build_scalars",
    "lib::tcb_parsers::optb_dag_env_core::dag_verify_expr_table_final",
    "lib::tcb_parsers::optb_dag_env_core::dag_verify_table_and_meta",
    "lib::tcb_parsers::optb_dag_env_core::dag_verify_theorem_shape_and_closure",
    "lib::tcb_parsers::optb_dag_env_core::dag_wire_into",
    "lib::tcb_parsers::optb_dag_env_core::dag_wire_len",
    "lib::tcb_parsers::optb_dag_env_core::env_callee_ok",
    "lib::tcb_parsers::optb_dag_env_core::env_check_key_count_bound",
    "lib::tcb_parsers::optb_dag_env_core::env_check_slot_key_count",
    "lib::tcb_parsers::optb_dag_env_core::env_classify_json_start",
    "lib::tcb_parsers::optb_dag_env_core::env_classify_slot_location_kind",
    "lib::tcb_parsers::optb_dag_env_core::env_combine_alloc_flags",
    "lib::tcb_parsers::optb_dag_env_core::env_combine_rewrite_flags",
    "lib::tcb_parsers::optb_dag_env_core::env_copy_into_buf",
    "lib::tcb_parsers::optb_dag_env_core::env_copy_n_into_buf",
    "lib::tcb_parsers::optb_dag_env_core::env_custody",
    "lib::tcb_parsers::optb_dag_env_core::env_digest",
    "lib::tcb_parsers::optb_dag_env_core::env_esc_into",
    "lib::tcb_parsers::optb_dag_env_core::env_esc_len",
    "lib::tcb_parsers::optb_dag_env_core::env_escape_json_byte",
    "lib::tcb_parsers::optb_dag_env_core::env_extract_dup_key_span",
    "lib::tcb_parsers::optb_dag_env_core::env_format_slot_prefix",
    "lib::tcb_parsers::optb_dag_env_core::env_frag_ok",
    "lib::tcb_parsers::optb_dag_env_core::env_id_ok",
    "lib::tcb_parsers::optb_dag_env_core::env_is_ascii_hex_byte",
    "lib::tcb_parsers::optb_dag_env_core::env_is_hex64",
    "lib::tcb_parsers::optb_dag_env_core::env_is_schema_v1",
    "lib::tcb_parsers::optb_dag_env_core::env_lower_hex_nibble",
    "lib::tcb_parsers::optb_dag_env_core::env_map_strict_json_err_class",
    "lib::tcb_parsers::optb_dag_env_core::env_parse_strict_u32_classify",
    "lib::tcb_parsers::optb_dag_env_core::env_section_count",
    "lib::tcb_parsers::optb_dag_env_core::env_slot_allowed_keys",
    "lib::tcb_parsers::optb_dag_env_core::env_slot_is_unit",
    "lib::tcb_parsers::optb_dag_env_core::env_slot_json_prefix",
    "lib::tcb_parsers::optb_dag_env_core::env_slot_kind_str",
    "lib::tcb_parsers::optb_dag_env_core::env_slot_needs_close_brace",
    "lib::tcb_parsers::optb_dag_env_core::env_slot_tag",
    "lib::tcb_parsers::optb_dag_env_core::env_u64_cls",
    "lib::tcb_parsers::optb_dag_env_core::env_u64_to_dec",
    "lib::tcb_parsers::optb_dag_env_core::env_validate_strict_json_preflight",
    "lib::tcb_parsers::optb_dag_env_core::env_verify_schema_v1",
    "lib::tcb_parsers::optb_dag_env_core::env_verify_witness_envelope_custody",
    "lib::tcb_parsers::pcc_receipt_ledger_core::CoreZ3UsageTag::digest_byte",
    "lib::tcb_parsers::pcc_receipt_ledger_core::CoreZ3UsageTag::from_option_bool",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::finalize_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::finalize_hex64",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::new_with_domain",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_bool_flags3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_boundary_ledger_counts",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_boundary_ledger_header",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_boundary_ledger_vermilion_head",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_cstr",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_lstr0",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_opt_lstr0",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_raw",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_u64_le",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccDomainHasher::update_vermilion_flags",
    "lib::tcb_parsers::pcc_receipt_ledger_core::PccReceiptLedgerError::error_code",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness::declared_axiom_mask",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness::digest_verified",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness::is_option_b",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness::live_replayed",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness::nanoda_stack_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness::offline_digest_verified_only",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedBoundaryLedgerWitness::vermilion_all_verified",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::artifact_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::authority_rank",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::base_closure_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::claim_id",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::depth_rank",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::export_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::has_certified_bound",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::live_replayed",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::nanoda_stack_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::offline_non_live_authentication",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::receipt_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReceiptCustodyWitness::source_closure_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::artifact_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::axiom_count",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::base_closure_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::con_ron_decls_checked",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::consumer_stack_bound_eligible",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::export_blake3",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::nanoda_decls_checked",
    "lib::tcb_parsers::pcc_receipt_ledger_core::VerifiedReleaseCheckWitness::nanoda_stack_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::authority_rank_to_core",
    "lib::tcb_parsers::pcc_receipt_ledger_core::axiom_mask_contains",
    "lib::tcb_parsers::pcc_receipt_ledger_core::build_proven_bound_input",
    "lib::tcb_parsers::pcc_receipt_ledger_core::classify_subject_kind_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::compute_option_b_export_claim_id",
    "lib::tcb_parsers::pcc_receipt_ledger_core::compute_store_world_claim_id",
    "lib::tcb_parsers::pcc_receipt_ledger_core::compute_store_world_regalloc_claim_id",
    "lib::tcb_parsers::pcc_receipt_ledger_core::decode_lower_hex_nibble",
    "lib::tcb_parsers::pcc_receipt_ledger_core::decode_strict_lower_hex32_nostd",
    "lib::tcb_parsers::pcc_receipt_ledger_core::decode_trimmed_hex32_nostd",
    "lib::tcb_parsers::pcc_receipt_ledger_core::depth_rank_to_core",
    "lib::tcb_parsers::pcc_receipt_ledger_core::encode_hex_lower_32",
    "lib::tcb_parsers::pcc_receipt_ledger_core::encode_lower_hex_nibble",
    "lib::tcb_parsers::pcc_receipt_ledger_core::is_ascii_trim_ws",
    "lib::tcb_parsers::pcc_receipt_ledger_core::is_nonzero_32",
    "lib::tcb_parsers::pcc_receipt_ledger_core::is_option_b_subject_kind_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::is_receipt_evidence_kind_admitted",
    "lib::tcb_parsers::pcc_receipt_ledger_core::is_release_permitted_axiom_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::is_valid_subject_kind_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_authority_ranks_distinct",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_axiom_mask_or_bounded",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_bad_hex_byte_rejects_digest",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_boundary_quorum_con_ron_false_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_boundary_quorum_paranoid_false_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_boundary_quorum_wrong_stack_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_cutover_paranoid_false_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_cutover_unpermitted_axiom_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_cutover_wrong_stack_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_depth_ranks_distinct_and_ordered",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_digest_eq_reflexive",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_digest_eq_symmetric",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_empty_axiom_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_empty_lms_schema_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_empty_lms_sig_kind_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_empty_subject_kind_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_export_manifest_ast_mismatch_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_hex_nibble_decode_encode_roundtrip",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_hex_nibble_encode_decode_roundtrip",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_legacy_token_rejects_consumer_verified",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_legacy_token_rejects_non_optb",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_non_64_len_hex_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_of_reduce_bool_bit_zero",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_offline_boundary_witness_never_live",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_optb_consumer_verified_accepted",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_optb_is_valid_subject_kind",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_optb_non_legacy_rejects_legacy_authority",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_optb_non_legacy_rejects_missing_authority",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_optb_non_legacy_rejects_statement_checked",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_permitted_axiom_bit_iff_permitted",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_pipeline_manifest_closure_mismatch_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_pipeline_manifest_spec_mismatch_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_sorry_ax_bit_zero",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_trust_compiler_bit_zero",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_uppercase_hex_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_audited_gt_passed_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_empty_status_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_full_verified_zero_fns_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_full_verified_zero_obligations_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_no_smt_empty_modules_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_passed_gt_total_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_smt_without_z3_true_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_unknown_with_z3_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_vermilion_z3_false_rejected",
    "lib::tcb_parsers::pcc_receipt_ledger_core::lemma_zero_digest_not_nonzero",
    "lib::tcb_parsers::pcc_receipt_ledger_core::map_custody_core_err",
    "lib::tcb_parsers::pcc_receipt_ledger_core::map_proven_bound_non_forgery_err",
    "lib::tcb_parsers::pcc_receipt_ledger_core::map_receipt_bound_core_err",
    "lib::tcb_parsers::pcc_receipt_ledger_core::map_release_checker_core_err",
    "lib::tcb_parsers::pcc_receipt_ledger_core::parse_statement_authority_rank",
    "lib::tcb_parsers::pcc_receipt_ledger_core::parse_verification_depth_rank",
    "lib::tcb_parsers::pcc_receipt_ledger_core::parse_vermilion_provenance_bytes",
    "lib::tcb_parsers::pcc_receipt_ledger_core::pcc_domain_hasher_new",
    "lib::tcb_parsers::pcc_receipt_ledger_core::permitted_axiom_bit",
    "lib::tcb_parsers::pcc_receipt_ledger_core::validate_boundary_trust_quorum",
    "lib::tcb_parsers::pcc_receipt_ledger_core::validate_legacy_statement_token_policy",
    "lib::tcb_parsers::pcc_receipt_ledger_core::validate_lms_receipt_envelope_header",
    "lib::tcb_parsers::pcc_receipt_ledger_core::validate_permitted_axiom_and_set_bit",
    "lib::tcb_parsers::pcc_receipt_ledger_core::validate_pinned_axiom_entries",
    "lib::tcb_parsers::pcc_receipt_ledger_core::validate_pinned_axiom_entry",
    "lib::tcb_parsers::pcc_receipt_ledger_core::validate_vermilion_summary_core",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_bound_cutover_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_bound_obligation_cutover",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_audit_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_audit_ledger_build",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_audit_tuple",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_claim_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_claim_binding",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_claim_with_manifest",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_json_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_json_tuple",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_boundary_ledger_json_core",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_export_manifest_arr",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_lms_receipt_envelope_custody",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_pipeline_manifest_arr",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_proven_bound_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_receipt_mint_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_receipt_mint_custody",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_receipt_proven_bound_custody",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_release_check_admission",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_release_check_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_release_consumer_stack_match",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_release_export_manifest_binding",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_release_no_olean_cache",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_release_pipeline_manifest_binding",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_release_stack_bound_mint_gate",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_untrusted_receipt_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_untrusted_receipt_custody",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_vermilion_args",
    "lib::tcb_parsers::pcc_receipt_ledger_core::verify_vermilion_tuple",
    "lib::tcb_parsers::pcc_receipt_ledger_core::z3_usage_from_option_bool",
    "lib::tcb_parsers::cic_ev_wc_core::CoreAdapterSoundnessMeta::is_entry_inhabited",
    "lib::tcb_parsers::cic_ev_wc_core::CoreAdapterSoundnessMeta::validate_code",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCalleeLeakageContract::check_compat",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCalleeLeakageContract::tup",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerLinkedSpec::verify_hdr_and_digests",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerVisibleMemoryObligations::fields",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerVisibleMemoryObligations::none_established",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerVisibleMemoryObligations::ok_code",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerVisibleMemoryObligations::proj_with",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerVisibleMemoryObligations::sb",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerVisibleMemoryObligations::unit_ok",
    "lib::tcb_parsers::cic_ev_wc_core::CoreCallerVisibleMemoryObligations::validate_units_code",
    "lib::tcb_parsers::cic_ev_wc_core::CoreDeclaredCallSite::tup",
    "lib::tcb_parsers::cic_ev_wc_core::CoreDeltaVerifyPolicy::default_nostd",
    "lib::tcb_parsers::cic_ev_wc_core::CoreDeltaVerifyPolicy::for_target_root",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEntryPreconditionBinding::tup",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEstablishedProperties::hash_cap_core",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEstablishedProperties::prepare_auth_input",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEstablishedProperties::project_evidence",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEstablishedProperties::verify_and_project_repackage",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEstablishedProperties::verify_for_new",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEstablishedProperties::verify_repackage_monotone",
    "lib::tcb_parsers::cic_ev_wc_core::CoreEvidenceIdentities::tup",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecFnBinding::tup",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::as_direct_admitted_target",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::as_direct_bridged_source",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::bridged",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::compat",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::digest_blake3",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::effective_admitted_model",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::is_model_only",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::label",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::matches_bound_model",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::matches_stack_bound_model",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::same_model",
    "lib::tcb_parsers::cic_ev_wc_core::CoreExecutionModel::split",
    "lib::tcb_parsers::cic_ev_wc_core::CoreLinkedCalleeBindingSpec::hash_binding_head",
    "lib::tcb_parsers::cic_ev_wc_core::CoreLinkedCalleeBindingSpec::verify_edge_against",
    "lib::tcb_parsers::cic_ev_wc_core::CoreLinkedCalleeBindingSpec::verify_from_witness",
    "lib::tcb_parsers::cic_ev_wc_core::CoreNestedCalleeLayout::tup",
    "lib::tcb_parsers::cic_ev_wc_core::CoreNpkgAuthPolicy::split",
    "lib::tcb_parsers::cic_ev_wc_core::CoreNpkgReleaseCliOptions::dispatch_precheck",
    "lib::tcb_parsers::cic_ev_wc_core::CoreNpkgReleaseCliOptions::entry_gate",
    "lib::tcb_parsers::cic_ev_wc_core::CoreNpkgReleaseCliOptions::finish_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::CoreNpkgReplayPolicy::live",
    "lib::tcb_parsers::cic_ev_wc_core::CoreNpkgVerifyRequest::into_policy",
    "lib::tcb_parsers::cic_ev_wc_core::CoreOptionBStandaloneRequest::from_cli_parsed",
    "lib::tcb_parsers::cic_ev_wc_core::CoreOptionBStandaloneRequest::precheck",
    "lib::tcb_parsers::cic_ev_wc_core::CoreOptionBStandaloneRequest::verify_manifest_pins",
    "lib::tcb_parsers::cic_ev_wc_core::CorePeakStackFnBinding::concrete_name_and_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::CorePeakStackFnBinding::static_peak_stack_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::checked_decls",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::checked_defs",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::checked_theorems",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::depth_reached",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::expr_nodes",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::is_base_checkpoint",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::max_depth",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::max_steps",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::permitted_axiom_mask",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::steps_used",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedCicWhnfStepWitness::whnf_cache_epoch",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::checker_digest",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::composed_stack_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::effective_isa_mask",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::is_linked_graph",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::leakage_checked",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::max_stack_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::profile",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::proof_scope",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::property_flags",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::repackage_mask",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness::statement_blake3",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::admitted",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::auth_mode",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::code_bound",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::exec_text_len",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::exported_symbol_count",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::independent_kernel_verified",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::live_replayed",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::replayed_symbol_count",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::spec_verified",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::statement_bound",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::status",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::uncovered_text_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::unverified_text_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::verification_depth_label",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::verification_mode",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::verified",
    "lib::tcb_parsers::cic_ev_wc_core::VerifiedWitnessAuditVerdict::verified_symbol_count",
    "lib::tcb_parsers::cic_ev_wc_core::cic_bound_dominates_endpoints",
    "lib::tcb_parsers::cic_ev_wc_core::cic_bound_expr_policy_scalar",
    "lib::tcb_parsers::cic_ev_wc_core::cic_build_bin_expr_node",
    "lib::tcb_parsers::cic_ev_wc_core::cic_bytes_eq_slice",
    "lib::tcb_parsers::cic_ev_wc_core::cic_cache_get_mode",
    "lib::tcb_parsers::cic_ev_wc_core::cic_cache_put_plan",
    "lib::tcb_parsers::cic_ev_wc_core::cic_check_batch_site_dedup",
    "lib::tcb_parsers::cic_ev_wc_core::cic_check_bound_depth",
    "lib::tcb_parsers::cic_ev_wc_core::cic_check_domain_subsumption_batch",
    "lib::tcb_parsers::cic_ev_wc_core::cic_check_ind_member_unique",
    "lib::tcb_parsers::cic_ev_wc_core::cic_check_keyless_bundle_final",
    "lib::tcb_parsers::cic_ev_wc_core::cic_classify_dual_json",
    "lib::tcb_parsers::cic_ev_wc_core::cic_classify_v3_policy_layout",
    "lib::tcb_parsers::cic_ev_wc_core::cic_convert_bvar_u64",
    "lib::tcb_parsers::cic_ev_wc_core::cic_corner_enum_count",
    "lib::tcb_parsers::cic_ev_wc_core::cic_corner_pick_u64",
    "lib::tcb_parsers::cic_ev_wc_core::cic_decl_loop_accumulate",
    "lib::tcb_parsers::cic_ev_wc_core::cic_dq_step_plan",
    "lib::tcb_parsers::cic_ev_wc_core::cic_ea_init_capacity",
    "lib::tcb_parsers::cic_ev_wc_core::cic_ea_write_hashcons_slot",
    "lib::tcb_parsers::cic_ev_wc_core::cic_eval_bound_max_opt",
    "lib::tcb_parsers::cic_ev_wc_core::cic_eval_linear_leaf_u128",
    "lib::tcb_parsers::cic_ev_wc_core::cic_eval_monomial_u128",
    "lib::tcb_parsers::cic_ev_wc_core::cic_eval_spec_agreement_flags",
    "lib::tcb_parsers::cic_ev_wc_core::cic_eval_u128_to_u64",
    "lib::tcb_parsers::cic_ev_wc_core::cic_exec_be_dom",
    "lib::tcb_parsers::cic_ev_wc_core::cic_exec_be_eval",
    "lib::tcb_parsers::cic_ev_wc_core::cic_exec_nested_dom",
    "lib::tcb_parsers::cic_ev_wc_core::cic_exec_topo_dfs",
    "lib::tcb_parsers::cic_ev_wc_core::cic_finalize_icr_rec_check",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_check_ind_pre",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_dc_push",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_dq_step",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_finalize_axiom",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_finalize_icr",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_finish_run",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_ie",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_mnt",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_prep_ctor",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_prep_rec",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_probe_base_and_finish",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_rd",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_run_base_decls",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_run_export_decls",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_rwo",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_unfold_guard",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_validate_lps_and_intern",
    "lib::tcb_parsers::cic_ev_wc_core::cic_kc_vlps",
    "lib::tcb_parsers::cic_ev_wc_core::cic_ks_from_base",
    "lib::tcb_parsers::cic_ev_wc_core::cic_map_rwo_step_result",
    "lib::tcb_parsers::cic_ev_wc_core::cic_mentions_mode_flags",
    "lib::tcb_parsers::cic_ev_wc_core::cic_nat_op_name",
    "lib::tcb_parsers::cic_ev_wc_core::cic_npkg_auth_kind_code",
    "lib::tcb_parsers::cic_ev_wc_core::cic_optb_ast_depth_ok",
    "lib::tcb_parsers::cic_ev_wc_core::cic_optb_check_discovery_grew",
    "lib::tcb_parsers::cic_ev_wc_core::cic_optb_fold_expected_byte_defs",
    "lib::tcb_parsers::cic_ev_wc_core::cic_optb_is_def_decl",
    "lib::tcb_parsers::cic_ev_wc_core::cic_optb_is_thm_decl",
    "lib::tcb_parsers::cic_ev_wc_core::cic_optb_should_replay_live",
    "lib::tcb_parsers::cic_ev_wc_core::cic_optb_store_world_type_str",
    "lib::tcb_parsers::cic_ev_wc_core::cic_pack_prop_flags_8",
    "lib::tcb_parsers::cic_ev_wc_core::cic_prepare_evidence_authorize_input",
    "lib::tcb_parsers::cic_ev_wc_core::cic_rec_first_all",
    "lib::tcb_parsers::cic_ev_wc_core::cic_resolve_layered_node",
    "lib::tcb_parsers::cic_ev_wc_core::cic_reverse_u32_slice",
    "lib::tcb_parsers::cic_ev_wc_core::cic_rwo_step_w",
    "lib::tcb_parsers::cic_ev_wc_core::cic_starts_with_elf_magic",
    "lib::tcb_parsers::cic_ev_wc_core::cic_topo_dfs_classify_edge",
    "lib::tcb_parsers::cic_ev_wc_core::cic_topo_root_done",
    "lib::tcb_parsers::cic_ev_wc_core::cic_unfold_guard_plan",
    "lib::tcb_parsers::cic_ev_wc_core::cic_unverified_symbol_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::cic_v3_auth_verdict_kind",
    "lib::tcb_parsers::cic_ev_wc_core::cic_v3_pin_can_skip",
    "lib::tcb_parsers::cic_ev_wc_core::cic_validate_nat_lit_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_base_ids_no_delta",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_bound_no_u64_ovf",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_consumer_authority_mint",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_evidence_policy_witness",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_kernel_run_witness",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_linked_bundle_policy",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_linked_edge_full",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_linked_graph_policy",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_npkg_audit_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_npkg_auth_dispatch",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_npkg_fat_precheck",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_npkg_policy_and_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_npkg_single_elf_all",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_npkg_v3_audit_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_npkg_v3_nostd_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_optb_audit_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_optb_gate_and_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_pinned_axiom_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_repackage_bits",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_resolved_callee_full",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_rwo_step_witness",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_trusted_bridge_match",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_v3_ast_ops_stack",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_v3_cli_gate_and_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_v3_filtered_syms_nonempty",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_v3_sig_nonempty",
    "lib::tcb_parsers::cic_ev_wc_core::cic_verify_whnf_step_witness",
    "lib::tcb_parsers::cic_ev_wc_core::ev_auth_in",
    "lib::tcb_parsers::cic_ev_wc_core::la_bind_bundle",
    "lib::tcb_parsers::cic_ev_wc_core::la_callee_full",
    "lib::tcb_parsers::cic_ev_wc_core::la_callee_ok",
    "lib::tcb_parsers::cic_ev_wc_core::la_edge",
    "lib::tcb_parsers::cic_ev_wc_core::la_edge_full",
    "lib::tcb_parsers::cic_ev_wc_core::la_hash_callee_head",
    "lib::tcb_parsers::cic_ev_wc_core::la_val_ps",
    "lib::tcb_parsers::cic_ev_wc_core::proof_base_id_no_delta_bit_clears_msb",
    "lib::tcb_parsers::cic_ev_wc_core::proof_batch_dedup_first_visit_inserts",
    "lib::tcb_parsers::cic_ev_wc_core::proof_batch_dedup_nested_conflict_rejected",
    "lib::tcb_parsers::cic_ev_wc_core::proof_batch_dedup_nested_same_target_ok",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_depth_64_admitted",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_depth_65_rejected",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_dominates_endpoints_reflexive",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_dominates_endpoints_transitive",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_max_opt_commutative",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_max_opt_ge_both",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_scalar_const_preserved",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_scalar_nonconst_is_zero",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bound_scalar_placeholder_saturates",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bvar_u64_narrowing_exact",
    "lib::tcb_parsers::cic_ev_wc_core::proof_bvar_u64_rejects_above_u32_max",
    "lib::tcb_parsers::cic_ev_wc_core::proof_corner_count_bounded_256",
    "lib::tcb_parsers::cic_ev_wc_core::proof_corner_count_rejects_9",
    "lib::tcb_parsers::cic_ev_wc_core::proof_corner_pick_bounded_interval",
    "lib::tcb_parsers::cic_ev_wc_core::proof_corner_pick_returns_endpoint",
    "lib::tcb_parsers::cic_ev_wc_core::proof_decl_loop_acc_monotone",
    "lib::tcb_parsers::cic_ev_wc_core::proof_decl_loop_ax_mask_monotone",
    "lib::tcb_parsers::cic_ev_wc_core::proof_decl_loop_ax_mask_preserves_bound",
    "lib::tcb_parsers::cic_ev_wc_core::proof_dual_json_partition_exhaustive",
    "lib::tcb_parsers::cic_ev_wc_core::proof_ea_init_capacity_bounded",
    "lib::tcb_parsers::cic_ev_wc_core::proof_ea_init_capacity_positive",
    "lib::tcb_parsers::cic_ev_wc_core::proof_elf_magic_requires_4_bytes",
    "lib::tcb_parsers::cic_ev_wc_core::proof_ev_policy_wf_stack_bounded",
    "lib::tcb_parsers::cic_ev_wc_core::proof_fat_precheck_requires_profile",
    "lib::tcb_parsers::cic_ev_wc_core::proof_fat_precheck_requires_slice",
    "lib::tcb_parsers::cic_ev_wc_core::proof_fat_precheck_requires_tisa",
    "lib::tcb_parsers::cic_ev_wc_core::proof_ind_member_rejects_duplicate_insert",
    "lib::tcb_parsers::cic_ev_wc_core::proof_ind_member_rejects_missing_decl",
    "lib::tcb_parsers::cic_ev_wc_core::proof_isa_subset_transitivity",
    "lib::tcb_parsers::cic_ev_wc_core::proof_isa_union_subset",
    "lib::tcb_parsers::cic_ev_wc_core::proof_keyless_bundle_rejects_replay_unpinned",
    "lib::tcb_parsers::cic_ev_wc_core::proof_mentions_mode_0_invariants",
    "lib::tcb_parsers::cic_ev_wc_core::proof_mentions_mode_1_invariants",
    "lib::tcb_parsers::cic_ev_wc_core::proof_mentions_mode_2_invariants",
    "lib::tcb_parsers::cic_ev_wc_core::proof_monotone_repackage_rejects_forged_bit",
    "lib::tcb_parsers::cic_ev_wc_core::proof_monotone_repackage_requires_subset",
    "lib::tcb_parsers::cic_ev_wc_core::proof_npkg_auth_code_range",
    "lib::tcb_parsers::cic_ev_wc_core::proof_npkg_auth_codes_distinct",
    "lib::tcb_parsers::cic_ev_wc_core::proof_npkg_auth_lms_rejects_live_replay",
    "lib::tcb_parsers::cic_ev_wc_core::proof_optb_ast_depth_512_ok",
    "lib::tcb_parsers::cic_ev_wc_core::proof_optb_ast_depth_513_rejected",
    "lib::tcb_parsers::cic_ev_wc_core::proof_optb_discovery_accepts_strict_growth",
    "lib::tcb_parsers::cic_ev_wc_core::proof_optb_discovery_rejects_no_growth",
    "lib::tcb_parsers::cic_ev_wc_core::proof_optb_store_world_types_distinct",
    "lib::tcb_parsers::cic_ev_wc_core::proof_prop_flags_8_all_false_is_zero",
    "lib::tcb_parsers::cic_ev_wc_core::proof_prop_flags_8_all_true_is_255",
    "lib::tcb_parsers::cic_ev_wc_core::proof_rec_prop_only_mismatch_rejected",
    "lib::tcb_parsers::cic_ev_wc_core::proof_repackage_mask_bounded_14_bits",
    "lib::tcb_parsers::cic_ev_wc_core::proof_repackage_mask_prefix_bounded",
    "lib::tcb_parsers::cic_ev_wc_core::proof_repackage_mask_zero_on_empty",
    "lib::tcb_parsers::cic_ev_wc_core::proof_reverse_index_involution",
    "lib::tcb_parsers::cic_ev_wc_core::proof_spec_agreement_false_implies_no_match",
    "lib::tcb_parsers::cic_ev_wc_core::proof_stack_budget_addition_sound",
    "lib::tcb_parsers::cic_ev_wc_core::proof_topo_done_iff_state_two",
    "lib::tcb_parsers::cic_ev_wc_core::proof_topo_in_progress_is_cycle",
    "lib::tcb_parsers::cic_ev_wc_core::proof_u128_to_u64_exact_roundtrip",
    "lib::tcb_parsers::cic_ev_wc_core::proof_u128_to_u64_rejects_none",
    "lib::tcb_parsers::cic_ev_wc_core::proof_u128_to_u64_rejects_overflow",
    "lib::tcb_parsers::cic_ev_wc_core::proof_unfold_noop_never_notifies",
    "lib::tcb_parsers::cic_ev_wc_core::proof_unfold_notify_requires_unfold",
    "lib::tcb_parsers::cic_ev_wc_core::proof_unverified_sym_bytes_conservation",
    "lib::tcb_parsers::cic_ev_wc_core::proof_unverified_sym_bytes_le_total",
    "lib::tcb_parsers::cic_ev_wc_core::proof_unverified_sym_bytes_zero_when_all_uncovered",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_ast_binary_op_reduces_height",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_ast_empty_rejected",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_ast_leaf_op_increases_height",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_ast_oversize_rejected",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_auth_verdict_kinds_distinct",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_filtered_syms_rejects_zero",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_nostd_verdict_rejects_replayed_gt_exported",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_nostd_verdict_rejects_spec_without_stmt",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_pin_skip_requires_empty_witness",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_pin_skip_requires_policy_ok",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_policy_layout_missing_def_skips",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_policy_layout_missing_mc_skips",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_policy_layout_zero_skips",
    "lib::tcb_parsers::cic_ev_wc_core::proof_v3_sig_nonempty_rejects_zero",
    "lib::tcb_parsers::cic_ev_wc_core::proof_wc_verdict_wf_spec_implies_stmt",
    "lib::tcb_parsers::cic_ev_wc_core::proof_wc_verdict_wf_sym_counts_ordered",
    "lib::tcb_parsers::cic_ev_wc_core::proof_wc_verdict_wf_text_bounds",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_wf_implies_ax_mask_bounded",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_wf_implies_depth_le_max",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_wf_implies_steps_le_max",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_decl_partition_bound",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_decl_partition_rejects_excess",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_expr_nodes_bound",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_rejects_depth_overflow",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_rejects_forbidden_axiom_bit",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_rejects_step_overflow",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_rejects_zero_max_depth",
    "lib::tcb_parsers::cic_ev_wc_core::proof_whnf_witness_rejects_zero_max_steps",
    "lib::tcb_parsers::cic_ev_wc_core::wc_dual_json_str",
    "lib::tcb_parsers::cic_ev_wc_core::wc_npkg_auth_and_verdict",
    "lib::tcb_parsers::cic_ev_wc_core::wc_npkg_auth_code",
    "lib::tcb_parsers::cic_ev_wc_core::wc_optb_pre_check",
    "lib::tcb_parsers::cic_ev_wc_core::wc_sym_receipt_fields",
    "lib::tcb_parsers::cic_ev_wc_core::wc_v3_lay",
    "lib::tcb_parsers::cic_ev_wc_core::wc_v3_nostd_v",
    "lib::tcb_parsers::cic_ev_wc_core::wc_v3_policy_entry_plan",
    "lib::tcb_parsers::cic_ev_wc_core::wc_v3_sym_binding",
    "lib::tcb_parsers::cic_ev_wc_core::wc_v3_verdict",
    "lib::tcb_parsers::pcc_elf_cli_core::PccCliCoreError::error_code",
    "lib::tcb_parsers::pcc_elf_cli_core::PccElfCoreCliError::error_code",
    "lib::tcb_parsers::pcc_elf_cli_core::PccLmsEnvelopeKind::as_str",
    "lib::tcb_parsers::pcc_elf_cli_core::PccLmsEnvelopeKind::tag",
    "lib::tcb_parsers::pcc_elf_cli_core::SandboxOutputCoreError::error_code",
    "lib::tcb_parsers::pcc_elf_cli_core::ToolchainCliCoreError::error_code",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness::arg_count",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness::bool_flags_checked",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness::flag_pairs_checked",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness::lms_kind_tag",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness::subcommand_tag",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedPccCliPolicyWitness::supplied_pin_mask",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness::byte_len",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness::con_ron_decls",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness::crossing_verified",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness::export_blake3",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness::leanchecker_paranoid_passed",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness::nanoda_decls",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedSandboxOutputWitness::nanoda_stack_bytes",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness::actual_blake3_hex",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness::actual_sha256_hex",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness::anchored_required",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness::matches_release_pin",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness::pin_enforced",
    "lib::tcb_parsers::pcc_elf_cli_core::VerifiedToolchainPinWitness::tool_kind_index",
    "lib::tcb_parsers::pcc_elf_cli_core::audit_loaded_sections_and_find_dynsym",
    "lib::tcb_parsers::pcc_elf_cli_core::audit_phdrs_and_extract_loads",
    "lib::tcb_parsers::pcc_elf_cli_core::charge_elf_budget",
    "lib::tcb_parsers::pcc_elf_cli_core::check_symtab_shndx_insert",
    "lib::tcb_parsers::pcc_elf_cli_core::checked_add_u64_elf",
    "lib::tcb_parsers::pcc_elf_cli_core::checked_half_open_interval",
    "lib::tcb_parsers::pcc_elf_cli_core::checked_slice_bounds_u64",
    "lib::tcb_parsers::pcc_elf_cli_core::checked_sub_u64_elf",
    "lib::tcb_parsers::pcc_elf_cli_core::clamp_con_ron_backstop_timeout_ms",
    "lib::tcb_parsers::pcc_elf_cli_core::classify_pcc_cli_subcommand",
    "lib::tcb_parsers::pcc_elf_cli_core::classify_preflight_label_format",
    "lib::tcb_parsers::pcc_elf_cli_core::classify_tool_path_resolution_stage",
    "lib::tcb_parsers::pcc_elf_cli_core::cli_all_expected_pins_supplied",
    "lib::tcb_parsers::pcc_elf_cli_core::cli_flag_slice_contains",
    "lib::tcb_parsers::pcc_elf_cli_core::cli_has_flag_bytes",
    "lib::tcb_parsers::pcc_elf_cli_core::cli_legacy_bool_keys_tag",
    "lib::tcb_parsers::pcc_elf_cli_core::cli_str_slice_contains",
    "lib::tcb_parsers::pcc_elf_cli_core::collect_multi_cli_flag_value_indices",
    "lib::tcb_parsers::pcc_elf_cli_core::collect_writable_pt_load_intervals",
    "lib::tcb_parsers::pcc_elf_cli_core::compute_optb_preflight_digest",
    "lib::tcb_parsers::pcc_elf_cli_core::compute_utf8_line_and_col",
    "lib::tcb_parsers::pcc_elf_cli_core::elf_reloc_budget_max",
    "lib::tcb_parsers::pcc_elf_cli_core::elf_sym_budget_max",
    "lib::tcb_parsers::pcc_elf_cli_core::expected_protected_ns_count",
    "lib::tcb_parsers::pcc_elf_cli_core::find_elf64_symbol_in_symtab",
    "lib::tcb_parsers::pcc_elf_cli_core::find_single_cli_flag_value_idx",
    "lib::tcb_parsers::pcc_elf_cli_core::index_elf_strtab_utf8",
    "lib::tcb_parsers::pcc_elf_cli_core::index_elf_strtab_utf8_prefix",
    "lib::tcb_parsers::pcc_elf_cli_core::is_alloc_reloc_section",
    "lib::tcb_parsers::pcc_elf_cli_core::is_ascii_ws_byte",
    "lib::tcb_parsers::pcc_elf_cli_core::is_elf_symtab_section_type",
    "lib::tcb_parsers::pcc_elf_cli_core::is_eq_app_arity",
    "lib::tcb_parsers::pcc_elf_cli_core::is_loaded_elf_type",
    "lib::tcb_parsers::pcc_elf_cli_core::is_multicall_binary_name",
    "lib::tcb_parsers::pcc_elf_cli_core::is_sw_companion_eq_match",
    "lib::tcb_parsers::pcc_elf_cli_core::is_utf8_continuation_byte",
    "lib::tcb_parsers::pcc_elf_cli_core::is_writable_nonexec_pt_load",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_adjacent_half_open_disjoint",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_approval_lms_kind_forbids_receipt_pins",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_ascii_digit_is_hex",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_ascii_never_utf8_continuation",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_behavioral_spec_digest_mismatch_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_behavioral_spec_nonbase_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_budget_overflow_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_cli_witness_counts_bounded",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_con_ron_backstop_timeout_at_least_1s",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_consumer_behavioral_spec_thm_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_disconnected_companion_spec_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_duplicate_symtab_shndx_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_elf_slice_oob_offset_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_elf_slice_oob_sum_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_et_rel_not_loaded_elf",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_failed_paranoid_unsound",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_half_open_disjoint_symmetric",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_missing_pinned_sib_so_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_multiple_pt_dynamic_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_non_8mib_stack_unsound",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_overlapping_half_open_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_oversized_ndjson_line_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_polymorphic_optb_decl_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_raw_lms_kind_forbids_all_pins",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_receipt_lms_kind_forbids_approval_pins",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_sandbox_dir_attempt_ge_16_exhausted",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_stage_plan_tmpfs_bounded",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_strict_pin_bundle_requires_anchor_and_match",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_utf8_continuation_range",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_wx_pt_load_not_writable_nonexec",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_zero_con_ron_decls_unsound",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_zero_nanoda_decls_unsound",
    "lib::tcb_parsers::pcc_elf_cli_core::lemma_zero_pt_dynamic_rejected",
    "lib::tcb_parsers::pcc_elf_cli_core::map_optb_nostd_error_code",
    "lib::tcb_parsers::pcc_elf_cli_core::merge_sorted_intervals_prefix",
    "lib::tcb_parsers::pcc_elf_cli_core::next_ws_token_span",
    "lib::tcb_parsers::pcc_elf_cli_core::parse_cli_u64_dec_or_hex",
    "lib::tcb_parsers::pcc_elf_cli_core::parse_cli_u64_decimal",
    "lib::tcb_parsers::pcc_elf_cli_core::parse_cli_u64_hex_digits",
    "lib::tcb_parsers::pcc_elf_cli_core::parse_lms_envelope_kind_bytes",
    "lib::tcb_parsers::pcc_elf_cli_core::parse_nanoda_checked_count_bytes",
    "lib::tcb_parsers::pcc_elf_cli_core::parse_next_pin_table_entry",
    "lib::tcb_parsers::pcc_elf_cli_core::push_checked_interval",
    "lib::tcb_parsers::pcc_elf_cli_core::scan_dynamic_reloc_pair",
    "lib::tcb_parsers::pcc_elf_cli_core::section_meta_data_span",
    "lib::tcb_parsers::pcc_elf_cli_core::should_scan_section_for_ifunc",
    "lib::tcb_parsers::pcc_elf_cli_core::should_set_scrubbed_lean_path",
    "lib::tcb_parsers::pcc_elf_cli_core::should_use_explicit_tool_path",
    "lib::tcb_parsers::pcc_elf_cli_core::sort_intervals_by_lo_hi",
    "lib::tcb_parsers::pcc_elf_cli_core::strtab_lookup_span",
    "lib::tcb_parsers::pcc_elf_cli_core::strtab_require_span",
    "lib::tcb_parsers::pcc_elf_cli_core::tool_kind_index_checked",
    "lib::tcb_parsers::pcc_elf_cli_core::trim_ascii_ws_bounds",
    "lib::tcb_parsers::pcc_elf_cli_core::u64_to_le_bytes_nostd",
    "lib::tcb_parsers::pcc_elf_cli_core::use_pinned_sha256_shortcut",
    "lib::tcb_parsers::pcc_elf_cli_core::utf8_step_in_slice",
    "lib::tcb_parsers::pcc_elf_cli_core::validate_cli_flag_value_token",
    "lib::tcb_parsers::pcc_elf_cli_core::validate_shdr_data_span",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_behavioral_spec_decl_policy",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_binding_def_hex_match",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_boundary_audit_cli_args",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_check_claim_registry_cli_args",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_companion_and_shape",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_con_ron_backstop_output",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_dag_axiom_pin_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_dag_base_decl_pin_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_dag_nonbase_prelude_isolation_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_dag_protected_ns_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_dynamic_symtab_strtab_binding",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_elf_extracted_text_and_mint",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_elf_hdr_file_ranges",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_fn_name_nonempty_trimmed",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_independent_kernel_tools_pin_bundle",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_lean_toolchain_pin_bundle",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_lms_envelope_cli_args",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_loaded_dyn_and_parse_hashes_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_loaded_dynsym_lookup_and_span_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_loaded_exec_section_parity",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_loaded_metadata_and_relocs_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_loaded_symtab_match",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_loaded_symtabs_and_ifuncs_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_ndjson_line_bounds",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_ndjson_nonempty",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_optb_decl_monomorphic",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_optb_nonbase_bound",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_optb_spec_connected",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_option_b_triple_kernel_outputs",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_pcc_cli_flag_allowlist",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_preflight_source_and_digest",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_pt_dynamic_span_and_perms",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_rel_elf_full_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_rel_elf_symbol_core",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_sandbox_crossing_file_output",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_sandbox_dir_attempt_slot",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_sandbox_resource_limits_packed",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_sandbox_stage_exit_and_output",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_sandbox_stage_plan",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_sealed_export_stream_and_meta",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_section_reloc_entry",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_sib_so_candidate_policy",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_single_pt_dynamic_count",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_static_pvh_entry_cli_args",
    "lib::tcb_parsers::pcc_elf_cli_core::verify_toolchain_binary_pin",
    "lib::tcb_parsers::pcc_elf_cli_core::xpin_expand_token",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreCalleePod::bi",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreCalleePod::swc",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreCalleePod::swi",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreCanonicalResidualSet::to_residuals",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::finalize",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::new_domain",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::new_raw",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_bool",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_byte",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_cstr",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_digests",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_len_prefixed",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_len_prefixed_cstr",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_slices",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_str_lp_slice",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_str_lpc_slice",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_u16_le",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_u32_le",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_u64_le",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher::update_u64_slice",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreMerkleEdgeDesc::bi",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreMerkleEdgeDesc::sw",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreNssaLineSpan::empty",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreParseError::error_code",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreParseFrame::empty",
    "lib::tcb_parsers::ssa_ast_recipe_core::CoreVarSlot::empty",
    "lib::tcb_parsers::ssa_ast_recipe_core::ResidualAssumption::canonical_str",
    "lib::tcb_parsers::ssa_ast_recipe_core::ResidualAssumption::from_tag_checked",
    "lib::tcb_parsers::ssa_ast_recipe_core::ResidualAssumption::mandatory_for_host_jit",
    "lib::tcb_parsers::ssa_ast_recipe_core::ResidualAssumption::mandatory_for_verified_interp",
    "lib::tcb_parsers::ssa_ast_recipe_core::ResidualAssumption::tag",
    "lib::tcb_parsers::ssa_ast_recipe_core::SsaAstRecipeError::error_code",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedRecipePlanWitness::contract_match",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedRecipePlanWitness::layer_digests_valid",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedRecipePlanWitness::receipt_digest",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedRecipePlanWitness::wasm_t2_checked",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedRecipePlanWitness::wasm_t2_live",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness::arity",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness::body_digest",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness::edge_count",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness::entry_pre_digest",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness::num_slots",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness::ret_slot",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness::root_digest",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::arity",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::event_count",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::fn_name_hi",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::fn_name_lo",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::frame_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::header",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::last_line_idx",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::line_count",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::max_nesting_depth",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::num_slots",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::pre_count",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::ret_slot",
    "lib::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness::stmt_count",
    "lib::tcb_parsers::ssa_ast_recipe_core::WasmT2ExecutionMode::as_str",
    "lib::tcb_parsers::ssa_ast_recipe_core::WasmT2ExecutionMode::host_wasm_jit_outside_lean_tcb",
    "lib::tcb_parsers::ssa_ast_recipe_core::WasmT2ExecutionMode::tag",
    "lib::tcb_parsers::ssa_ast_recipe_core::blake3_slices_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::build_ssa_merkle_v2_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::build_ssa_merkle_v2_view_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::build_wasm_t2_statement_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::build_wasm_t2_stmt_from_spec",
    "lib::tcb_parsers::ssa_ast_recipe_core::check_wasm_t2_axioms_slice_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::collect_nssa_lines",
    "lib::tcb_parsers::ssa_ast_recipe_core::compute_wasm_t2_artifact_digest_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::compute_wasm_t2_receipt_digest_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::compute_wasm_t2_statement_digest_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_bytes_eq",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_bytes_starts_with",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_sat_add_usize",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_sat_mul_usize",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_subranges_eq",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_u16_to_le_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_u32_to_le_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_u64_to_le_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::core_usize_to_u32_le",
    "lib::tcb_parsers::ssa_ast_recipe_core::count_nssa_nonempty_lines",
    "lib::tcb_parsers::ssa_ast_recipe_core::decode_and_exec_wasm_t2_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::decode_and_exec_wasm_t2_view_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::decode_hex_bytes_into",
    "lib::tcb_parsers::ssa_ast_recipe_core::digest32_eq_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_digest32_hex_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_entry_pre_into_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_hex_bytes_into",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_merkle_v2_header_and_edges_into",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_stmt_binop",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_stmt_call_head",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_stmt_copy",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_stmt_for_head",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_stmt_mem",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_stmt_set_const",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_stmt_unary",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_u32_u32_u64",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_u32_u32_u64_u64",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_u32_u64_pair",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_u32_u64_u64",
    "lib::tcb_parsers::ssa_ast_recipe_core::encode_wasm_t2_lms_signing_msg_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::entry_pre_encoded_cap",
    "lib::tcb_parsers::ssa_ast_recipe_core::finalize_ssa_merkle_v2_node_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::finalize_ssa_program_digest_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::format_wasm_t2_sig_into_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::full_def_init_define",
    "lib::tcb_parsers::ssa_ast_recipe_core::full_def_init_empty",
    "lib::tcb_parsers::ssa_ast_recipe_core::full_def_init_from_arity",
    "lib::tcb_parsers::ssa_ast_recipe_core::full_def_init_intersect",
    "lib::tcb_parsers::ssa_ast_recipe_core::full_def_init_is_defined",
    "lib::tcb_parsers::ssa_ast_recipe_core::hash_ssa_portable_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::hash_ssa_portable_view_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::hash_ssa_v1_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::hash_ssa_v1_view_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::is_ascii_alnum_us_byte",
    "lib::tcb_parsers::ssa_ast_recipe_core::is_ascii_alnum_us_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::is_nonzero_digest32",
    "lib::tcb_parsers::ssa_ast_recipe_core::is_permitted_wasm_t2_axiom_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_baseline_omission_rejected",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_bit_and_characterization",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_bit_set_preserves_and_sets",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_digest32_eq_reflexive",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_digest32_eq_symmetric",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_digest32_eq_transitive",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_empty_bytes_not_export_ident",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_empty_bytes_not_hex64",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_full_def_init_words_capacity",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_full_subset_reflexive",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_full_subset_transitive",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_hex64_is_alnum_us",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_hex64_is_valid_export_ident",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_host_jit_missing_jit_rejected",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_host_jit_residuals_require_jit_bit",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_invalid_mode_tag_never_satisfies_reqs",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_lms_msg_len_exact",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_lower_hex_is_alnum_us",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_merkle_witness_bounds",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_mode_tags_cover_two",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_oversized_export_ident_rejected",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_parse_frames_capacity",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_parse_witness_bounds",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_recipe_contract_match_implies_valid",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_recipe_layer_witness_sound",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_residual_tags_cover_five",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_uppercase_hex_rejected",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_verified_interp_missing_interp_rejected",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_verified_interp_residuals_require_interp_bit",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_wasm_t2_live_requires_checked",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_zero_digest_is_not_nonzero",
    "lib::tcb_parsers::ssa_ast_recipe_core::lemma_zero_word_no_bits",
    "lib::tcb_parsers::ssa_ast_recipe_core::map_smr_err_to_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::map_wasm_interp_err_code",
    "lib::tcb_parsers::ssa_ast_recipe_core::map_wasm_interp_err_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::merkle_v2_scratch_caps",
    "lib::tcb_parsers::ssa_ast_recipe_core::merkle_v2_verify_hdr_cap",
    "lib::tcb_parsers::ssa_ast_recipe_core::normalize_and_verify_wasm_t2_residuals_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::normalize_residual_slice_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::nssa_parse_buf_lens",
    "lib::tcb_parsers::ssa_ast_recipe_core::parse_nssa_program_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::validate_recipe_blake3_hex64",
    "lib::tcb_parsers::ssa_ast_recipe_core::validate_wasm_t2_export_ident_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::validate_wasm_t2_module_and_guards_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_recipe_caller_compat_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_recipe_layer_identity_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_ssa_merkle_v2_from_edges_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_ssa_merkle_v2_witness_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_exec_preconditions_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_live_token_admission_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_live_token_direct_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_pubkey_custody_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_receipt_and_module_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_receipt_from_input",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_receipt_view_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_token_and_module_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_token_view_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_untrusted_direct_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::verify_wasm_t2_untrusted_receipt_core",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_default_ctrl_frame",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_default_ctrl_target",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_import_policy_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_import_policy_tag",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_mode_tag_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_mode_tier_code",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_residual_disclosure_flag",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_residual_tag_bytes",
    "lib::tcb_parsers::ssa_ast_recipe_core::wasm_t2_sig_cap",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::from_core",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::lmots_type",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::lms_type",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::pubkey_blake3",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::root",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::to_bytes",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::tree_height",
    "lib::tcb_parsers::store_lms_delta_core::LmsPkCore::tree_i",
    "lib::tcb_parsers::store_lms_delta_core::LmsSigCore::c",
    "lib::tcb_parsers::store_lms_delta_core::LmsSigCore::lmots_type",
    "lib::tcb_parsers::store_lms_delta_core::LmsSigCore::lms_type",
    "lib::tcb_parsers::store_lms_delta_core::LmsSigCore::path",
    "lib::tcb_parsers::store_lms_delta_core::LmsSigCore::q",
    "lib::tcb_parsers::store_lms_delta_core::LmsSigCore::tree_height",
    "lib::tcb_parsers::store_lms_delta_core::LmsSigCore::y",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::algorithm_label",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::from_core",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::from_lms_typecode",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::height",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::hss_approval_signature_kind",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::hss_l2_algorithm_label",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::hss_l2_signature_bytes",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::lms_typecode",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::max_leaves",
    "lib::tcb_parsers::store_lms_delta_core::LmsTreeHeight::signature_bytes",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::cap",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::finish",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::lens",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::mark",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_decl_head",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_expr",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_ind_prefix",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_ind_suffix",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_level",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_list_len",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_name",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_rec_mid",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_rec_rule",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_simple_tail",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_str",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_str_bytes",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::next_type_expr",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::open",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::pos",
    "lib::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder::read_idxs",
    "lib::tcb_parsers::store_lms_delta_core::NpkgExecArch::as_str",
    "lib::tcb_parsers::store_lms_delta_core::NpkgExecArch::id",
    "lib::tcb_parsers::store_lms_delta_core::NpkgExecArch::native",
    "lib::tcb_parsers::store_lms_delta_core::NpkgExecArch::of_id",
    "lib::tcb_parsers::store_lms_delta_core::NpkgExecArch::of_profile",
    "lib::tcb_parsers::store_lms_delta_core::NpkgExecArch::trap_fill_byte",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3EntryDigests::artifact_blake3",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3EntryDigests::nld1_blake3",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3EntryDigests::spec_id",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3HeaderMetaCore::from_hw",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3HeaderMetaCore::lms_inputs",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3HeaderMetaCore::proof_table_blake3",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3ProofEntryMeta::abi_id",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3ProofEntryMeta::artifact_blake3",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3ProofEntryMeta::contract_id",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3ProofEntryMeta::digests",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3ProofEntryMeta::nld1_blake3",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3ProofEntryMeta::spec_id",
    "lib::tcb_parsers::store_lms_delta_core::NpkgV3SymMetaInput::of",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryInput::of",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::body_len",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::body_offset",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::cap_mask",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::contract_id",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::core_record",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::from_verified_parts",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::slot_index",
    "lib::tcb_parsers::store_lms_delta_core::StoreCasEntryView::stack_bound_bytes",
    "lib::tcb_parsers::store_lms_delta_core::StoreDagErrorKind::code",
    "lib::tcb_parsers::store_lms_delta_core::StoreDagErrorKind::from_core",
    "lib::tcb_parsers::store_lms_delta_core::StoreDagErrorKind::from_single_container_err",
    "lib::tcb_parsers::store_lms_delta_core::StoreTableSlotDigestInput::of",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::all_decl_names_unique",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::base_closure_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::base_decl_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::decl_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::delta_decl_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::delta_payload_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::expr_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::header",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::level_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::name_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::section_ends",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::string_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness::wire_bytes_len",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::child_pubkey_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::height",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::is_dev_ci_key",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::level0_q",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::level1_q",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::levels",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::lmots_type",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::message_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::pubkey_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::sig0_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::sig1_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedLmsEnvelopeWitness::signature_blake3",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness::code_len",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness::dep_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness::entry_count",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness::isa_wire_id",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness::max_stack_bound_bytes",
    "lib::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness::proof_admitted",
    "lib::tcb_parsers::store_lms_delta_core::approval_signing_message_len_core",
    "lib::tcb_parsers::store_lms_delta_core::build_and_sort_npkg_v3_sym_spans_core",
    "lib::tcb_parsers::store_lms_delta_core::build_npkg_v3_proof_entry_core",
    "lib::tcb_parsers::store_lms_delta_core::build_store_cas_node_core",
    "lib::tcb_parsers::store_lms_delta_core::check_hotswap_deps_survive_core",
    "lib::tcb_parsers::store_lms_delta_core::compute_nld1_payload_blake3_core",
    "lib::tcb_parsers::store_lms_delta_core::compute_store_cas_code_blake3_core",
    "lib::tcb_parsers::store_lms_delta_core::compute_store_cas_node_artifact_blake3_core",
    "lib::tcb_parsers::store_lms_delta_core::compute_store_max_stack_bound",
    "lib::tcb_parsers::store_lms_delta_core::compute_store_table_blake3_core",
    "lib::tcb_parsers::store_lms_delta_core::contract_id_from_bytes32",
    "lib::tcb_parsers::store_lms_delta_core::contract_id_to_bytes32",
    "lib::tcb_parsers::store_lms_delta_core::copy_bytes32_at",
    "lib::tcb_parsers::store_lms_delta_core::copy_slice_into",
    "lib::tcb_parsers::store_lms_delta_core::ct_digest32_eq_core",
    "lib::tcb_parsers::store_lms_delta_core::decode_hex_into",
    "lib::tcb_parsers::store_lms_delta_core::decode_lms_height_typecode_core",
    "lib::tcb_parsers::store_lms_delta_core::decode_lms_sig_prefix_core",
    "lib::tcb_parsers::store_lms_delta_core::decode_ndep_table_into",
    "lib::tcb_parsers::store_lms_delta_core::decode_nld1_idx_slice_core",
    "lib::tcb_parsers::store_lms_delta_core::decode_nld1_name_chain_core",
    "lib::tcb_parsers::store_lms_delta_core::decode_nld1_simple_decl_tail_core",
    "lib::tcb_parsers::store_lms_delta_core::decode_npkg_v3_elf_kind_wire_core",
    "lib::tcb_parsers::store_lms_delta_core::encode_approval_signing_message_into",
    "lib::tcb_parsers::store_lms_delta_core::encode_hex_16",
    "lib::tcb_parsers::store_lms_delta_core::encode_hex_32",
    "lib::tcb_parsers::store_lms_delta_core::encode_hex_into",
    "lib::tcb_parsers::store_lms_delta_core::encode_hex_nibble",
    "lib::tcb_parsers::store_lms_delta_core::encode_hss_pubkey_wire_core",
    "lib::tcb_parsers::store_lms_delta_core::encode_hss_sig_core_into",
    "lib::tcb_parsers::store_lms_delta_core::encode_lms_pubkey_wire_core",
    "lib::tcb_parsers::store_lms_delta_core::encode_lms_sig_core_into",
    "lib::tcb_parsers::store_lms_delta_core::encode_lms_sig_into",
    "lib::tcb_parsers::store_lms_delta_core::encode_ndep_table_into",
    "lib::tcb_parsers::store_lms_delta_core::encode_npkg_lms_signing_message_v3_core",
    "lib::tcb_parsers::store_lms_delta_core::encode_receipt_signing_message_core",
    "lib::tcb_parsers::store_lms_delta_core::encode_spec_manifest_signing_message_core",
    "lib::tcb_parsers::store_lms_delta_core::finalize_binary_delta_decode_witness",
    "lib::tcb_parsers::store_lms_delta_core::format_hss_witness_hex_core",
    "lib::tcb_parsers::store_lms_delta_core::format_lms_witness_hex_core",
    "lib::tcb_parsers::store_lms_delta_core::has_elf64_magic_prefix_core",
    "lib::tcb_parsers::store_lms_delta_core::is_dev_ci_hss_pubkey_core",
    "lib::tcb_parsers::store_lms_delta_core::is_dev_ci_lms_pubkey_core",
    "lib::tcb_parsers::store_lms_delta_core::lemma_approval_msg_len_monotone",
    "lib::tcb_parsers::store_lms_delta_core::lemma_bytes32_eq_equivalence",
    "lib::tcb_parsers::store_lms_delta_core::lemma_hex_lower_nibble_always_valid",
    "lib::tcb_parsers::store_lms_delta_core::lemma_hex_lower_nibble_injective",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_domain_lengths_distinct",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_error_code_map_injective",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_h5_strictly_smaller_than_h10",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_hex_wire_lengths_even",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_hss_sig_partition_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_pubkey_and_hss_pubkey_sizes",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_sig_bytes_injective",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_sig_prefix_plus_path_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_signing_message_lengths_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_tree_height_exact_table",
    "lib::tcb_parsers::store_lms_delta_core::lemma_lms_typecode_injective",
    "lib::tcb_parsers::store_lms_delta_core::lemma_nld1_decl_tags_partition",
    "lib::tcb_parsers::store_lms_delta_core::lemma_nld1_domain_lengths_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_nld1_section_monotone_implies_end_ge_hdr",
    "lib::tcb_parsers::store_lms_delta_core::lemma_nld1_simple_decl_tags_valid",
    "lib::tcb_parsers::store_lms_delta_core::lemma_nld1_wire_and_recursion_limits",
    "lib::tcb_parsers::store_lms_delta_core::lemma_npkg_exec_arch_id_bijection",
    "lib::tcb_parsers::store_lms_delta_core::lemma_npkg_v3_arch_ids_distinct",
    "lib::tcb_parsers::store_lms_delta_core::lemma_npkg_v3_elf_magic_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_npkg_v3_lms_msg_partition_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_slice_bytes_eq_reflexive_symmetric",
    "lib::tcb_parsers::store_lms_delta_core::lemma_slice_bytes_eq_transitive",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_base_table_limits_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_cap_no_escalation_reflexive",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_cap_no_escalation_transitive",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_cap_no_escalation_zero",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_dag_error_code_secondary_unique",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_dag_from_core_total_and_injective",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_domain_bytes_nul_terminated",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_isa_wire_bounds",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_max_stack_empty",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_max_stack_singleton",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_ndep_constants_exact",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_ndep_len_monotone",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_proof_admitted_monotone_order",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_subtype_match_reflexive",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_subtype_match_replaces_old_with_new",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_trampoline_min_len_bounds",
    "lib::tcb_parsers::store_lms_delta_core::lemma_store_trampoline_min_len_monotone",
    "lib::tcb_parsers::store_lms_delta_core::map_pqc_lms_core_error_code",
    "lib::tcb_parsers::store_lms_delta_core::map_v3_core_err_helper",
    "lib::tcb_parsers::store_lms_delta_core::ndep_encoded_len_core",
    "lib::tcb_parsers::store_lms_delta_core::nfat_entry_err_kind_core",
    "lib::tcb_parsers::store_lms_delta_core::npkg_v3_is_code_non_empty_name_core",
    "lib::tcb_parsers::store_lms_delta_core::npkg_v3_keyless_pins_unauthenticated_core",
    "lib::tcb_parsers::store_lms_delta_core::npkg_v3_seal_permit_matches_staged_core",
    "lib::tcb_parsers::store_lms_delta_core::parse_hss_pk_core",
    "lib::tcb_parsers::store_lms_delta_core::parse_hss_sig_parts_core",
    "lib::tcb_parsers::store_lms_delta_core::parse_lms_pubkey_core_checked",
    "lib::tcb_parsers::store_lms_delta_core::parse_lms_sig_core",
    "lib::tcb_parsers::store_lms_delta_core::read_be32_checked_core",
    "lib::tcb_parsers::store_lms_delta_core::slices_eq_bytes",
    "lib::tcb_parsers::store_lms_delta_core::store_contract_id_eq_core",
    "lib::tcb_parsers::store_lms_delta_core::store_entries_contain_contract",
    "lib::tcb_parsers::store_lms_delta_core::validate_hss_sig_splits_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_and_build_npkg_v3_proof_entries_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_and_hash_base_profile_allowlist_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_binary_delta_envelope_and_payload_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_hss_l2_envelope_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_hss_l2_header_fields_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_hss_parsed_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_hss_parts_heights_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_hss_pubkey_len_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_hss_sig_len_matches_height_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_dev_key_firewall_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_envelope_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_hex_len_even_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_leaf_index_in_bounds_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_lmots_type_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_parsed_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_pubkey_len_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_lms_sig_len_matches_height_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_binder_info_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_decl_tag_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_expr_tag_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_hint_tag_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_level_tag_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_name_tag_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_quot_tag_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_recursion_depth_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_section_monotone_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_simple_decl_tag_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_nld1_wire_len_within_limit_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_arch_id_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_auth_hss_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_auth_hss_parsed_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_auth_keyless_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_auth_lms_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_auth_lms_parsed_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_code_bound_cardinality_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_isa_code_slice_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_nfat_bindings_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_nfat_slice_binding_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_policy_bundle_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_proof_entry_offset_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_proof_entry_slice_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_replay_post_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_replay_preconditions_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_single_container_magic_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_single_isa_binding_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_symbol_witness_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_symtab_and_proof_dir_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_npkg_v3_target_root_len_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_base_addr_aligned_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_base_region_register_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_base_region_swap_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_base_table_capacity_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_cap_no_escalation_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_cas_hotswap_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_cas_node_dag_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_cas_node_pins_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_cas_subtype_hotswap_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_dep_count_bounded_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_entry_count_bounded_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_entry_slot_index_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_generation_step_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_isa_wire_valid_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_ndep_constants_parity",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_proof_admission_monotone_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_single_container_magic_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_stack_non_widening_core",
    "lib::tcb_parsers::store_lms_delta_core::verify_store_trampoline_span_core",
    "lib::tcb_parsers::store_lms_delta_core::write_digest_nul_into",
    "lib::tcb_parsers::store_lms_delta_core::write_u32_be_into",
    "lib::tcb_parsers::store_lms_delta_core::write_u32_le_into",
    "lib::tcb_parsers::store_lms_delta_core::write_u64_le_into",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::clone",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::cmp_names_i8",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::display_str",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::get_by_export_id",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::in_protected_namespace",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::ingest",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::lookup_dotted",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::matches_dotted_str",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::new_root",
    "lib::tcb_parsers::dag_cic_env_core::CoreExportNameArena::wire_vec",
    "lib::tcb_parsers::dag_cic_env_core::CoreOpsU64Sink::sink_push_u64",
    "lib::tcb_parsers::dag_cic_env_core::CoreRecordingUnfoldObserver::dropped_events",
    "lib::tcb_parsers::dag_cic_env_core::CoreRecordingUnfoldObserver::events_inner",
    "lib::tcb_parsers::dag_cic_env_core::CoreRecordingUnfoldObserver::events_mut",
    "lib::tcb_parsers::dag_cic_env_core::CoreRecordingUnfoldObserver::from_empty",
    "lib::tcb_parsers::dag_cic_env_core::CoreRecordingUnfoldObserver::max_events",
    "lib::tcb_parsers::dag_cic_env_core::CoreRecordingUnfoldObserver::set_counts",
    "lib::tcb_parsers::dag_cic_env_core::CoreRecordingUnfoldObserver::total_unfolds",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::base_closure_nonzero",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::base_decl_count",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::checked_decls",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::checked_defs",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::checked_theorems",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::expr_nodes_allocated",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::is_base_checkpoint",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::max_expr_nodes",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::max_steps",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::permitted_axiom_mask",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::steps_used",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedCicEnvStateWitness::topo_sccs",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::counts",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::decl_count",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::expr_count",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::expr_hashes_verified",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::level_count",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::lines_ingested",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::max_bytes",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::name_count",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::raw_blake3",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::raw_len",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedDagBuilderWitness::top_level_decl_count",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::canonical_len",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::depth_reached",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::digest_blake3",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::eof_consumed",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::max_depth",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::present_section_mask",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::raw_len",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::schema_v1_matched",
    "lib::tcb_parsers::dag_cic_env_core::VerifiedEnvelopeCodecWitness::section_count",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_build_ctor_info",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_build_decl_head",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_build_ind_info",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_build_ind_scc_maps_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_build_rec_info",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_build_rec_rule_info",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_cache_get_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_cache_put_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_cache_slot_is_checked",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_cache_slot_is_inferred",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_cache_slot_is_whnf",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_cache_slot_valid",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_check_base_decl_step",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_check_ind_member",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_checkpoint_decls_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ctor_info_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_decl_head_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_decls_within",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_depth_within",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ea_alloc_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ea_alloc_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ea_new_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ea_node_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_find_in_scc",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_id_is_base",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ind_block_root_for",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ind_info_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_is_ind_family",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_is_pinned_nested",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_la_alloc_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_la_alloc_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_la_new_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_lcm_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_ldc_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_map_raw_level",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_memo_kind_idx",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_mentions_collect_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_mentions_flags",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_name_is_base",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_names_both_base",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_nodes_within",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_observer_has_room",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_plan_ea",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_propagate_base_sccs_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_propagate_base_sccs_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_propagate_masks",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_push_dd_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_push_dd_view_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_push_unique_u32",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_raw_expr_view_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_rec_head",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_rec_info_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_rec_prefix_len",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_rec_rule_at_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_rec_target_idx_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_rehash_table",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_run_base_decls_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_scc_deps_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_scc_deps_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_scc_edge_in_bounds",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_scc_is_multi",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_scc_rank",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_sort_scc_by_rank",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_steps_within",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_topo_dfs_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_topo_dfs_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_topo_is_done",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_topo_is_unvisited",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_topo_is_visiting",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_topo_multi_group_core",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_trunc_valid",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_unfold_hint_for_node",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_unfold_hint_lookup_ops",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_verify_base_checkpoint_witness",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_verify_kernel_run",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_verify_state_witness",
    "lib::tcb_parsers::dag_cic_env_core::cic_env_write_hc_slot",
    "lib::tcb_parsers::dag_cic_env_core::cic_ew_is_axiom_free",
    "lib::tcb_parsers::dag_cic_env_core::cic_ew_is_valid_base",
    "lib::tcb_parsers::dag_cic_env_core::cic_ew_within_budget",
    "lib::tcb_parsers::dag_cic_env_core::core_bytes_eq",
    "lib::tcb_parsers::dag_cic_env_core::core_u32_slices_eq",
    "lib::tcb_parsers::dag_cic_env_core::dag_all_deps_closed",
    "lib::tcb_parsers::dag_cic_env_core::dag_ast_visit_consts_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_audit_check_closed_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_audit_decl_table_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_audit_finalize_all",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_count",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_has_bit",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_has_choice",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_has_propext",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_has_quot",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_is_empty",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_is_subset",
    "lib::tcb_parsers::dag_cic_env_core::dag_ax_mask_is_valid",
    "lib::tcb_parsers::dag_cic_env_core::dag_be_initial_cap",
    "lib::tcb_parsers::dag_cic_env_core::dag_be_run_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_be_run_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_build_direct_decl_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_builder_to_table_witness",
    "lib::tcb_parsers::dag_cic_env_core::dag_bw_has_decls",
    "lib::tcb_parsers::dag_cic_env_core::dag_bw_raw_within_cap",
    "lib::tcb_parsers::dag_cic_env_core::dag_cdeps_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_check_decoded_artifact_bytes",
    "lib::tcb_parsers::dag_cic_env_core::dag_check_pinned_base_entry",
    "lib::tcb_parsers::dag_cic_env_core::dag_classify_pinned_axiom",
    "lib::tcb_parsers::dag_cic_env_core::dag_collect_deps_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_counts_wf",
    "lib::tcb_parsers::dag_cic_env_core::dag_decl_kind_has_all",
    "lib::tcb_parsers::dag_cic_env_core::dag_decl_kind_has_ctors",
    "lib::tcb_parsers::dag_cic_env_core::dag_decl_kind_has_rules",
    "lib::tcb_parsers::dag_cic_env_core::dag_decl_kind_has_value",
    "lib::tcb_parsers::dag_cic_env_core::dag_decl_kind_is_ind_family",
    "lib::tcb_parsers::dag_cic_env_core::dag_detail_as_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_detail_as_ctor",
    "lib::tcb_parsers::dag_cic_env_core::dag_detail_as_ind",
    "lib::tcb_parsers::dag_cic_env_core::dag_detail_as_rec",
    "lib::tcb_parsers::dag_cic_env_core::dag_detail_as_rec_full",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_detail_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_detail_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_detail_view_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_expr_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_expr_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_head_det_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_head_det_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_header_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_header_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_names_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_names_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_opt_expr_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_dh_opt_expr_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_expr_merkle_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_expr_merkle_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_hash_expr_direct_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_hash_expr_ingest_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_hash_expr_ref_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_ind_block_slot_kind",
    "lib::tcb_parsers::dag_cic_env_core::dag_ingest_direct_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_ingest_ndjson_line_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_level_matches_nat_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_lvl_arity",
    "lib::tcb_parsers::dag_cic_env_core::dag_lvl_is_compound",
    "lib::tcb_parsers::dag_cic_env_core::dag_lvl_match_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_lvl_match_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_lvl_merkle_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_lvl_merkle_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_lvl_tag",
    "lib::tcb_parsers::dag_cic_env_core::dag_needs_json_unescape",
    "lib::tcb_parsers::dag_cic_env_core::dag_parse_ndjson_direct_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_parse_ndjson_with_host",
    "lib::tcb_parsers::dag_cic_env_core::dag_parse_u64_array_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_pin_axioms_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_quoted_span_inner",
    "lib::tcb_parsers::dag_cic_env_core::dag_resolve_mono_env_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_resolve_mono_val",
    "lib::tcb_parsers::dag_cic_env_core::dag_resolve_span_arena_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_seg_cmp_slices",
    "lib::tcb_parsers::dag_cic_env_core::dag_seg_fmt_into",
    "lib::tcb_parsers::dag_cic_env_core::dag_seg_fmt_len",
    "lib::tcb_parsers::dag_cic_env_core::dag_seg_hash_into",
    "lib::tcb_parsers::dag_cic_env_core::dag_seg_is_num",
    "lib::tcb_parsers::dag_cic_env_core::dag_seg_tag_valid",
    "lib::tcb_parsers::dag_cic_env_core::dag_smdata_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_sort_names_by_env",
    "lib::tcb_parsers::dag_cic_env_core::dag_span_in_bounds",
    "lib::tcb_parsers::dag_cic_env_core::dag_strip_mdata_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_tdig_env_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_tdig_env_core_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_u64_dec_len",
    "lib::tcb_parsers::dag_cic_env_core::dag_unesc_span_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_val_ind_blk_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_val_ind_blk_direct_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_val_ind_blk_lookup_ops",
    "lib::tcb_parsers::dag_cic_env_core::dag_vast_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_vast_match_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_verify_builder_final",
    "lib::tcb_parsers::dag_cic_env_core::dag_verify_builder_for_audit",
    "lib::tcb_parsers::dag_cic_env_core::dag_visit_ast_consts_core",
    "lib::tcb_parsers::dag_cic_env_core::dag_write_u64_dec_into",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_byte_needs_escape",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_can_descend",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_classify_slot_kind",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_count_section_mask",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_err_class_code",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_err_from_code",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_err_is_depth",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_err_is_dup",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_err_is_overflow",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_err_is_syntax",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_finalize_from_strict_json",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_is_json_ws",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_mask_all_four",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_mask_has_alloc",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_mask_has_dep",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_mask_has_layout",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_mask_has_rewrite",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_mask_nonempty",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_max_depth_ok",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_pack_section_mask",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_parse_json_value_core",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_parse_strict_json_doc",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_parse_u32",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_parse_value",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_read_envelope_parts",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_read_slot_entry",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_has_payload",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_is_const",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_is_dead",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_is_folded",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_is_numeric",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_is_reg",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_is_stack",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_key_count",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_tag_code",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_slot_wire_frag",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_u64_fits_u32",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_u64_to_u32",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_validate_envelope_parts",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_verify_and_digest",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_verify_custody",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_verify_parse_witness",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_w_is_digested",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_w_is_schema_bound",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_write_envelope_parts",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_write_slot_entry",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_write_str_array",
    "lib::tcb_parsers::dag_cic_env_core::env_codec_write_u64_array",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ascii_printable_non_quote_backslash_no_escape",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_bounded_subset_max",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_or_associative",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_or_closed",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_or_commutative",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_or_idempotent",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_or_superset_left",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_or_superset_right",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_subset_reflexive",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_subset_transitive",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_zero_identity",
    "lib::tcb_parsers::dag_cic_env_core::lemma_ax_mask_zero_subset_all",
    "lib::tcb_parsers::dag_cic_env_core::lemma_cache_slot_exhaustive",
    "lib::tcb_parsers::dag_cic_env_core::lemma_cic_ew_wf_base_nonempty",
    "lib::tcb_parsers::dag_cic_env_core::lemma_cic_ew_wf_implies_budget_bounds",
    "lib::tcb_parsers::dag_cic_env_core::lemma_cic_ew_wf_thm_plus_def_bounded",
    "lib::tcb_parsers::dag_cic_env_core::lemma_dag_bw_wf_digest_nonzero",
    "lib::tcb_parsers::dag_cic_env_core::lemma_dag_bw_wf_implies_table_bounds",
    "lib::tcb_parsers::dag_cic_env_core::lemma_dag_bw_wf_top_le_decls",
    "lib::tcb_parsers::dag_cic_env_core::lemma_delta_id_base_disjoint_from_tag",
    "lib::tcb_parsers::dag_cic_env_core::lemma_delta_name_base_disjoint_from_tag",
    "lib::tcb_parsers::dag_cic_env_core::lemma_digest_eq_reflexive",
    "lib::tcb_parsers::dag_cic_env_core::lemma_env_cw_wf_depth_le_max",
    "lib::tcb_parsers::dag_cic_env_core::lemma_env_cw_wf_implies_depth_bounds",
    "lib::tcb_parsers::dag_cic_env_core::lemma_env_cw_wf_schema_nonempty",
    "lib::tcb_parsers::dag_cic_env_core::lemma_err_class_code_bounded",
    "lib::tcb_parsers::dag_cic_env_core::lemma_err_class_codes_distinct",
    "lib::tcb_parsers::dag_cic_env_core::lemma_expr_depth_next_bounded",
    "lib::tcb_parsers::dag_cic_env_core::lemma_json_ws_disjoint_from_quote_and_backslash",
    "lib::tcb_parsers::dag_cic_env_core::lemma_pack_sec_mask_4_bounded",
    "lib::tcb_parsers::dag_cic_env_core::lemma_pack_sec_mask_bounded",
    "lib::tcb_parsers::dag_cic_env_core::lemma_quoted_span_inner_strictly_shorter",
    "lib::tcb_parsers::dag_cic_env_core::lemma_scc_multi_implies_nonempty",
    "lib::tcb_parsers::dag_cic_env_core::lemma_sec_mask_all_four_count",
    "lib::tcb_parsers::dag_cic_env_core::lemma_sec_mask_nonzero_iff_count_pos",
    "lib::tcb_parsers::dag_cic_env_core::lemma_sec_mask_single_bit_count_one",
    "lib::tcb_parsers::dag_cic_env_core::lemma_sec_mask_zero_count",
    "lib::tcb_parsers::dag_cic_env_core::lemma_slot_tag_code_bounded",
    "lib::tcb_parsers::dag_cic_env_core::lemma_slot_tag_codes_distinct",
    "lib::tcb_parsers::dag_cic_env_core::lemma_topo_states_mutually_exclusive",
    "lib::tcb_parsers::dag_cic_env_core::lemma_u64_to_u32_roundtrip",
    "lib::tcb_parsers::pcc_claim_spec_core::ArtifactByteListLayout::is_chunked",
    "lib::tcb_parsers::pcc_claim_spec_core::BaseClosureHasher::feed_count",
    "lib::tcb_parsers::pcc_claim_spec_core::BaseClosureHasher::feed_cstr",
    "lib::tcb_parsers::pcc_claim_spec_core::BaseClosureHasher::feed_kv",
    "lib::tcb_parsers::pcc_claim_spec_core::BaseClosureHasher::finalize",
    "lib::tcb_parsers::pcc_claim_spec_core::BaseClosureHasher::new",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimIdHasher::feed_count",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimIdHasher::feed_dep",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimIdHasher::feed_header",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimIdHasher::feed_lstr",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimIdHasher::feed_opt_str",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimIdHasher::finalize",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimIdHasher::new",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimJoinScanState::finalize",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimJoinScanState::new",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimJoinScanState::step",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimKind::all",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimKind::as_u8",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimKind::tag",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimKind::to_core",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimProvenance::as_u8",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimProvenance::from_core",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimProvenance::tag",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimProvenance::to_core",
    "lib::tcb_parsers::pcc_claim_spec_core::ClaimSpecCoreError::error_code",
    "lib::tcb_parsers::pcc_claim_spec_core::CoreBaseOleanStageMode::from_hardlinked",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::artifact_blake3",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::canonical_ssa_blake3",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::claim_id",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::contract_id",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::dag_acyclic_verified",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::dep_count",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::is_joined_kernel",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::kind_tag",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::provenance_tag",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness::spec_id",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::abi_id",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::contract_id",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::hardening_mask",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::ids5",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::import_count",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::manifest_blake3",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::max_stack_bytes",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::max_unverified_rx_bytes",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::semantics_closure_blake3",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::signing_message",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::spec_id",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness::target_theorem_ast_blake3",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::artifact_len",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::base_def_count",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::callee_count",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::depth_tag",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::is_chunked",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::is_linked",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::is_spec_verified",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::max_stack_bytes",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::requires_caller_def",
    "lib::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness::uses_companion_prog_eq",
    "lib::tcb_parsers::pcc_claim_spec_core::accumulate_claim_kind_count",
    "lib::tcb_parsers::pcc_claim_spec_core::accumulate_claim_kind_count_saturating",
    "lib::tcb_parsers::pcc_claim_spec_core::base_closure_hasher_new",
    "lib::tcb_parsers::pcc_claim_spec_core::build_sandbox_bwrap_argv",
    "lib::tcb_parsers::pcc_claim_spec_core::bytes32_le",
    "lib::tcb_parsers::pcc_claim_spec_core::bytes32_lt",
    "lib::tcb_parsers::pcc_claim_spec_core::claim_id_hasher_new",
    "lib::tcb_parsers::pcc_claim_spec_core::claim_join_scan_new",
    "lib::tcb_parsers::pcc_claim_spec_core::claim_kind_section_header",
    "lib::tcb_parsers::pcc_claim_spec_core::claim_kind_tag_bytes",
    "lib::tcb_parsers::pcc_claim_spec_core::classify_behavioral_spec_decl_action",
    "lib::tcb_parsers::pcc_claim_spec_core::classify_bwrap_stage_outcome",
    "lib::tcb_parsers::pcc_claim_spec_core::classify_bwrap_stage_packed",
    "lib::tcb_parsers::pcc_claim_spec_core::classify_manifest_lms_error_code",
    "lib::tcb_parsers::pcc_claim_spec_core::compute_base_closure_blake3_slices",
    "lib::tcb_parsers::pcc_claim_spec_core::compute_claim_id_from_slices",
    "lib::tcb_parsers::pcc_claim_spec_core::compute_spec_profile_manifest_blake3_sorted",
    "lib::tcb_parsers::pcc_claim_spec_core::compute_spec_profile_manifest_blake3_sorted_len",
    "lib::tcb_parsers::pcc_claim_spec_core::con_ron_jobs_flag_str",
    "lib::tcb_parsers::pcc_claim_spec_core::copy_bytes_into",
    "lib::tcb_parsers::pcc_claim_spec_core::copy_into_slice",
    "lib::tcb_parsers::pcc_claim_spec_core::core_prog_binding_mode_from_flag",
    "lib::tcb_parsers::pcc_claim_spec_core::decode_axiom_pins_3",
    "lib::tcb_parsers::pcc_claim_spec_core::decode_six_manifest_hex32",
    "lib::tcb_parsers::pcc_claim_spec_core::emit_sw_linked_list_ops",
    "lib::tcb_parsers::pcc_claim_spec_core::emit_sw_unified_stmt_ops",
    "lib::tcb_parsers::pcc_claim_spec_core::expand_stmt_ops_core",
    "lib::tcb_parsers::pcc_claim_spec_core::filter_claim_ids4",
    "lib::tcb_parsers::pcc_claim_spec_core::filter_claim_record_match",
    "lib::tcb_parsers::pcc_claim_spec_core::filter_claim_record_packed",
    "lib::tcb_parsers::pcc_claim_spec_core::find_bytes32_idx_in_catalog",
    "lib::tcb_parsers::pcc_claim_spec_core::find_bytes32_in_catalog",
    "lib::tcb_parsers::pcc_claim_spec_core::format_behavioral_spec_def_name",
    "lib::tcb_parsers::pcc_claim_spec_core::format_callee_bundle_names",
    "lib::tcb_parsers::pcc_claim_spec_core::format_optb_module_filename_buf",
    "lib::tcb_parsers::pcc_claim_spec_core::format_prlimit_args_buf",
    "lib::tcb_parsers::pcc_claim_spec_core::format_sandbox_cli_bundle",
    "lib::tcb_parsers::pcc_claim_spec_core::format_sandbox_cli_bundle_v2",
    "lib::tcb_parsers::pcc_claim_spec_core::format_stage1_lean_args_buf",
    "lib::tcb_parsers::pcc_claim_spec_core::format_vault_claim_row_into",
    "lib::tcb_parsers::pcc_claim_spec_core::hardening_flags_to_bytes",
    "lib::tcb_parsers::pcc_claim_spec_core::has_non_ascii_ws",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_artifact_layout_chunked_distinct",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_b3_eq_reflexive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_b3_eq_symmetric",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_b3_eq_transitive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_behavioral_spec_name_len_exact",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_in_empty_false",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_in_singleton_iff",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_le_antisymmetric",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_le_reflexive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_le_total",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_le_transitive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_lt_asymmetric",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_lt_asymmetric_from",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_lt_implies_ne",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_lt_irreflexive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_lt_irreflexive_from",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_lt_transitive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_lt_transitive_from",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_trichotomy",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_bytes32_trichotomy_from",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_counts_each_le_total",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_counts_sum_nonneg",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_counts_zero_wf",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_declarative_dominates_left",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_declarative_dominates_right",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_domain_len_exact",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_filter_all_true_accepts",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_filter_artifact_checked_requires_match",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_filter_artifact_unchecked_ignores_art",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_filter_requires_contract_eq",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_filter_requires_kind_match",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_filter_requires_spec_eq",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_filter_requires_ssa_eq",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_error_precedence_assumption_third",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_error_precedence_meta_first",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_error_precedence_ok",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_error_precedence_thm_second",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_scan_init_wf",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_scan_no_meta_implies_no_fallback",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_scan_no_thm_implies_no_fallback",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_join_scan_replayed_implies_meta_and_thm",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_kind_u8_in_range",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_kind_u8_injective",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_prov_replayed_associative",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_prov_replayed_idempotent",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_prov_replayed_symmetric",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_prov_u8_in_range",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_prov_u8_injective",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_claim_provenance_never_escalates",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_con_ron_jobs_above_8_invalid",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_con_ron_jobs_all_valid_in_array_bounds",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_con_ron_jobs_min_max_valid",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_con_ron_jobs_zero_invalid",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_dev_ino_dev_mismatch_fails",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_dev_ino_ino_mismatch_fails",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_dev_ino_reflexive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_empty_seq_strictly_sorted",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_expected_def_base_count_bounds",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_expected_def_base_count_linked",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_expected_def_base_count_linked_spec",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_expected_def_base_count_plain",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_expected_def_base_count_spec",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_all_false_is_zero",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_bit0_pku_isolated",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_bit1_ct_isolated",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_bit2_no_indirect_isolated",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_bit3_slh_isolated",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_bit4_wx_isolated",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_mask_bounded",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_pack_unpack_roundtrip",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_strict_all_is_0x1f",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_strict_all_unpacks_all_true",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_unpack_pack_roundtrip",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_hardening_zero_unpacks_all_false",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_manifest_max_imports_positive",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_manifest_schema_and_domain_lens_exact",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_module_filename_buffer_fits_worst_case",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_prebuilt_absent_is_none",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_prebuilt_fallback_to_root",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_prebuilt_key_dir_beats_root",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_prebuilt_tags_distinct",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_preflight_tag0_no_slice",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_preflight_tag1_needs_slice",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_preflight_tag2_needs_slice",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_prlimit_buffer_fits_worst_case",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_sandbox_ro_modes_nonwritable",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_sandbox_ro_modes_zero_group_other",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_singleton_seq_strictly_sorted",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage1_args_buffer_fits_worst_case",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_compile_false_ok_rejected",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_compile_killed_rejected",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_compile_nonzero_rejected",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_compile_zero_ok_accepted",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_file_read_exact_cap_allowed",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_file_read_nonfile_denied",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_file_read_oversize_denied",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_file_read_symlink_denied",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_mode_distinct",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_mode_private_copy_when_not_all_hl",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_rw_modes_zero_group_other",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_source_cache_hit_distinct",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_v1_readonly_never_upgrades",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_v1_writable_upgrades",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_v2_never_upgrades",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stage_zero_copy_requires_all_hardlinked",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stmt_depth_tag_bijection",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stmt_depth_tags_distinct",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stream_quota_exact_cap_ok",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stream_quota_exceed_rejected",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stream_quota_monotonic",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_stream_quota_zero_chunk_preserves",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_strictly_sorted_implies_no_duplicates",
    "lib::tcb_parsers::pcc_claim_spec_core::lemma_strictly_sorted_implies_sorted",
    "lib::tcb_parsers::pcc_claim_spec_core::pack_hardening_mask",
    "lib::tcb_parsers::pcc_claim_spec_core::parse_claim_kind_tag",
    "lib::tcb_parsers::pcc_claim_spec_core::preflight_needs_source_slice",
    "lib::tcb_parsers::pcc_claim_spec_core::preflight_reject_prefix",
    "lib::tcb_parsers::pcc_claim_spec_core::push_flat_op",
    "lib::tcb_parsers::pcc_claim_spec_core::push_sbx_atom",
    "lib::tcb_parsers::pcc_claim_spec_core::push_stmt_op",
    "lib::tcb_parsers::pcc_claim_spec_core::resolve_prebuilt_candidate_tag",
    "lib::tcb_parsers::pcc_claim_spec_core::select_base_stage_mode_tag",
    "lib::tcb_parsers::pcc_claim_spec_core::should_upgrade_v1_manifest",
    "lib::tcb_parsers::pcc_claim_spec_core::sort_and_dedup_sw_imports",
    "lib::tcb_parsers::pcc_claim_spec_core::step_claim_join_ids4",
    "lib::tcb_parsers::pcc_claim_spec_core::step_claim_join_packed",
    "lib::tcb_parsers::pcc_claim_spec_core::unpack_hardening_mask",
    "lib::tcb_parsers::pcc_claim_spec_core::vault_claim_row_len",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_binding_hex_5",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_claim_dep_edge",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_claim_dfs_visit",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_claim_join_candidates_nonempty",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_claim_registration_packed",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_claim_registration_witness",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_con_ron_count_exact",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_con_ron_pin_match",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_linked_callee_plan_and_emit",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_nanoda_parsed_outcome",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_nanoda_subprocess_outcome",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_optb_export_summary_witness",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_optb_five_binding_hexes",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_sealed_unix_dev_ino",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_spec_manifest_full_core",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_spec_manifest_resolved_core",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_cold_build_from_slices",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_compile_subprocess",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_dir_entry_names",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_dir_flag",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_lstat_non_symlink",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_one_hash_match",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_read_bytes_bound",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stage_regular_file_bounds",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stmt_builder_obligation_witness",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stmt_builder_packed",
    "lib::tcb_parsers::pcc_claim_spec_core::verify_stream_chunk_quota",
    "lib::tcb_parsers::pcc_claim_spec_core::write_u64_dec_into",
    "lib::tcb_parsers::pilot_port_res_core::CoreBeBoxCornerEval::corner_ge",
    "lib::tcb_parsers::pilot_port_res_core::CoreBeTreeBox::be_leaf",
    "lib::tcb_parsers::pilot_port_res_core::CoreBeTreeBox::be_node",
    "lib::tcb_parsers::pilot_port_res_core::CoreBeTreeBox::be_poly_dom",
    "lib::tcb_parsers::pilot_port_res_core::CoreBeTreeBox::be_sum_at",
    "lib::tcb_parsers::pilot_port_res_core::CoreLinkedDfsState::init",
    "lib::tcb_parsers::pilot_port_res_core::CoreSimWxState::alloc_step",
    "lib::tcb_parsers::pilot_port_res_core::CoreSimWxState::allocated_bytes",
    "lib::tcb_parsers::pilot_port_res_core::CoreSimWxState::new_default",
    "lib::tcb_parsers::pilot_port_res_core::RustHashKernel::blake3_256",
    "lib::tcb_parsers::pilot_port_res_core::RustHashKernel::new",
    "lib::tcb_parsers::pilot_port_res_core::RustHashKernel::shake256_xof",
    "lib::tcb_parsers::pilot_port_res_core::SliceBoundExprView::bound_node",
    "lib::tcb_parsers::pilot_port_res_core::SliceBoundExprView::bound_sum_at",
    "lib::tcb_parsers::pilot_port_res_core::SliceBoundExprView::bound_var_declared",
    "lib::tcb_parsers::pilot_port_res_core::SliceBoundExprView::bound_var_index",
    "lib::tcb_parsers::pilot_port_res_core::SliceBoundExprView::bound_var_lookup",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::base_closure_blake3",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::base_decl_count",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::code_referenced",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::has_meaning_closure",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::max_decls",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::meaning_closure_blake3",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::overlay_decl_count",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::topo_scc_count",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness::topo_verified",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::allocated_total",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::barrier_kind",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::bound_depth_checked",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::byte_len",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::code_blake3",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::is_audited_os_seal",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::max_capacity",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::page_aligned_len",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::page_state",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::region_id_raw",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness::stack_budget_bytes",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::artifact_blake3",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::binding_blake3",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::epilogue_offset",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::extent_len",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::fragment_count",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::is_elf_static_pvh",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::is_statement_bound",
    "lib::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness::statement_blake3",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_accum_poly_u128",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_eval_leaf_u128",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_eval_u64",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_eval_u64_root",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_extract_affine_i128",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_order_from_tracker",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_parse_rpn_fold",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_to_poly_u128",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_unit_matches_rule",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_val_in_range",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_validate_and_depth",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_validate_root",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_write_json",
    "lib::tcb_parsers::pilot_port_res_core::core_bound_write_json_root",
    "lib::tcb_parsers::pilot_port_res_core::core_mono_eq",
    "lib::tcb_parsers::pilot_port_res_core::core_mono_eval_box",
    "lib::tcb_parsers::pilot_port_res_core::core_mono_is_const",
    "lib::tcb_parsers::pilot_port_res_core::core_mono_mul",
    "lib::tcb_parsers::pilot_port_res_core::core_mono_total_degree",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_add_term",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_add_var_term",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_coeff_of",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_const_term",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_dominates_on_box",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_empty",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_extract_affine_u128",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_find_mono",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_is_zero",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_merge",
    "lib::tcb_parsers::pilot_port_res_core::core_poly_mul",
    "lib::tcb_parsers::pilot_port_res_core::delta_admit_compact",
    "lib::tcb_parsers::pilot_port_res_core::delta_admit_with_overlay_witness",
    "lib::tcb_parsers::pilot_port_res_core::delta_alloc_local_name_step",
    "lib::tcb_parsers::pilot_port_res_core::delta_axiom_mask_valid",
    "lib::tcb_parsers::pilot_port_res_core::delta_check_exact_code_bytes_core",
    "lib::tcb_parsers::pilot_port_res_core::delta_kind_is_ind_family",
    "lib::tcb_parsers::pilot_port_res_core::delta_mc_step_action_core",
    "lib::tcb_parsers::pilot_port_res_core::delta_remap_level_core",
    "lib::tcb_parsers::pilot_port_res_core::delta_remap_name_slice",
    "lib::tcb_parsers::pilot_port_res_core::delta_run_target_axioms_core",
    "lib::tcb_parsers::pilot_port_res_core::delta_seal_mc_witness_core",
    "lib::tcb_parsers::pilot_port_res_core::delta_validate_witness_and_target_core",
    "lib::tcb_parsers::pilot_port_res_core::delta_verify_meaning_closure_core",
    "lib::tcb_parsers::pilot_port_res_core::delta_verify_overlay_build_witness",
    "lib::tcb_parsers::pilot_port_res_core::delta_verify_overlay_decl_step",
    "lib::tcb_parsers::pilot_port_res_core::delta_verify_topo_and_upgrade_witness",
    "lib::tcb_parsers::pilot_port_res_core::delta_verify_topo_edges_compact",
    "lib::tcb_parsers::pilot_port_res_core::delta_witness_ready_for_admission",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_align_up",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_barrier_is_hardware",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_can_read_sealed",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_can_seal",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_can_write",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_is_aligned_nonzero",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_linked_batch_site_step",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_linked_eval_u64",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_param_subsumes_one",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_remaining_capacity",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_alloc_rw_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_audited_os_seal_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_bound_comparison_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_linked_graph_policy_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_linked_nested_dom",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_linked_site_stack_and_leakage",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_linked_u64_no_ovf",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_param_subsumption_slice",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_proven_bound_policy_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_read_sealed_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_seal_rx_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_siblings_and_nested_stack",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_tlb_flush_witness_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_verify_write_code_core",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_witness_is_valid_rx_seal",
    "lib::tcb_parsers::pilot_port_res_core::exec_port_write_range_ok",
    "lib::tcb_parsers::pilot_port_res_core::la_bind_bundle_meta",
    "lib::tcb_parsers::pilot_port_res_core::la_finalize_graph_meta",
    "lib::tcb_parsers::pilot_port_res_core::la_finalize_spec_meta",
    "lib::tcb_parsers::pilot_port_res_core::la_mk_verified_edge",
    "lib::tcb_parsers::pilot_port_res_core::la_verify_callee_witness_core",
    "lib::tcb_parsers::pilot_port_res_core::la_verify_edge_step",
    "lib::tcb_parsers::pilot_port_res_core::la_verify_spec_policy",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_affine2_monotone",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_affine_monotone_in_x",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_bin_ops_distinct",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_compare_crossing_symmetry",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_compare_equal_implies_neither_strict",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_depth_monotonicity",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_fuel_positive_covers_depth",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_json_ops_cap_positive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_max_associative",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_max_commutative",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_max_ge_both",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_max_idempotent",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_mono_box_lo_le_hi",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_mul_monotone",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_rpn_bin_decreases_by_one",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_rpn_bin_underflow_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_rpn_const_pushes_one",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_rpn_sum_k_valid_height",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_rpn_sum_underflow_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_rpn_sum_zero_pushes_one",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_sum_monotone",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_unit_matches_rule_reflexive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_unit_mismatch_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_unit_out_of_range_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_val_above_max_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_val_below_min_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_val_in_range_at_max",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_val_in_range_at_min",
    "lib::tcb_parsers::pilot_port_res_core::lemma_bound_val_unbounded_above_accepts_large",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_above_seven_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_full_three_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_or_associative",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_or_closed",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_or_commutative",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_or_idempotent",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_or_monotone",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_zero_identity",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_axiom_mask_zero_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_base_count_mismatch_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_base_hash_mismatch_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_base_id_disjoint_from_tagged",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_base_overlay_disjointness_symmetric",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_code_binding_requires_topo_and_mc",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_dfs_fuel_decreases",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_dfs_fuel_positive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_exact_code_byte_mismatch_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_exact_code_len_mismatch_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_excludes_axiom",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_excludes_def",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_excludes_opaque",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_excludes_quot",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_excludes_thm",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_includes_ctor",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_includes_ind",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ind_family_includes_rec",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_local_name_id_distinct_from_base",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_non_code_bound_allows_no_mc",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ord_at_cap_rejects_push",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_ord_push_increments_by_one",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_overlay_empty_always_within_budget",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_remap_name_preserves_length",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_remap_param_oob_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_tag_bit_high_is_nonzero",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_tag_bit_idempotent",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_topo_no_three_cycle",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_topo_no_two_cycle",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_topo_strict_rank_asymmetric",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_topo_strict_rank_irreflexive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_topo_strict_rank_transitive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_witness_code_bound_implies_overlay",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_witness_missing_mc_not_code_bound",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_witness_over_budget_not_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_witness_unreferenced_code_not_code_bound",
    "lib::tcb_parsers::pilot_port_res_core::lemma_delta_witness_unverified_topo_not_code_bound",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_aarch64_barrier_is_hardware",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_4096_4097",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_4096_exact",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_4096_one",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_ge_input",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_idempotent",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_is_multiple",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_monotone",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_positive_stays_positive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_align_up_slack_bounded",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_alloc_zero_len_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_alloc_zero_page_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_audited_and_rw_mutually_exclusive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_audited_os_seal_rejects_simulated",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_barrier_kinds_pairwise_distinct",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_bound_depth_nonneg",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_capacity_conservation",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_next_id_overflow_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_os_clear_cache_is_hardware",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_over_capacity_rejects_rw_alloc",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_read_sealed_len_bounded",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_region_id_strictly_increasing",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_remaining_capacity_decreases_on_alloc",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_remaining_capacity_zero_when_full",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_rw_nx_forbids_read_sealed",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_rw_state_rejects_rx_seal",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_rx_clean_forbids_double_seal",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_rx_clean_forbids_write",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_rx_state_rejects_rw_alloc",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_seal_preserves_byte_len",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_simulated_barrier_not_hardware",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_stack_budget_bounded_implies_ok",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_stack_budget_exceeded_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_tlb_flush_requires_hash_match",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_underaligned_rejects_rx_seal",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_valid_rw_implies_positive_cap",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_valid_rx_implies_positive_aligned",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_write_at_end_nonzero_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_write_range_empty_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_write_range_full_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_write_range_oob_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_write_subrange_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_wx_states_disjoint",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_x86_barrier_is_hardware",
    "lib::tcb_parsers::pilot_port_res_core::lemma_exec_zero_len_rejects_rx_seal",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_batch_empty_max_stack_zero",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_caller_code_len_within_image",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_composed_stack_budget_monotone",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_composed_stack_ge_frame",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_dedup_different_offset_conflict",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_dedup_same_offset_idempotent",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_interval_adjacent_disjoint",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_interval_contained_overlap_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_interval_disjoint_no_common_point",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_interval_disjoint_symmetric",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_interval_self_nonempty_not_disjoint",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_extra_bit_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_mask_associative_or",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_mask_commutative_or",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_mask_idempotent_or",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_subset_all_ones_top",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_subset_antitone_in_eff",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_subset_reflexive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_subset_transitive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_subset_union",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_isa_subset_zero_bottom",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_nested_depth_strictly_increases",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_param_higher_max_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_param_lower_min_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_param_subsumes_preserves_point_membership",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_param_subsumes_reflexive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_param_subsumes_transitive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_param_unbounded_callee_accepts_bounded_caller",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_param_unbounded_caller_rejected_by_bounded_callee",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_return_addr_overhead_eight_bytes",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_sibling_nonempty_distinct_starts",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_stack_budget_witness_sound",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_stack_step_covers_callee",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_stack_step_monotone",
    "lib::tcb_parsers::pilot_port_res_core::lemma_linked_zero_callee_stack_preserves_frame",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_const_product_is_const",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_const_zero_vars",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_eq_reflexive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_eq_symmetric",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_eq_transitive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_eq_zero_vars_always_true",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_mul_associative",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_mul_commutative",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_mul_identity_left",
    "lib::tcb_parsers::pilot_port_res_core::lemma_mono_mul_identity_right",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_66_prefix_disjoint_from_rex",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_bytes_eq_reflexive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_bytes_eq_symmetric",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_bytes_eq_transitive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_checked_add_i64_neg_underflow_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_checked_add_i64_pos_in_range",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_checked_add_i64_pos_overflow_refuted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_checked_add_i64_roundtrip",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_checked_add_i64_zero",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_contains_u64_empty_false",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_decode_step_strict_progress",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_elf_slice_exact_length",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_empty_fn_name_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_ff_reg_excludes_indirect_jmp_call",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_fragment_contiguous_sum_reaches_extent",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_fragment_monotonicity_implies_strict_order",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_imm8_accum_disjoint_from_imm32_accum",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_alu_disjoint_from_imm_accum",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_fields_bounded",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_max_length_is_six",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod0_rip_rel_disp4",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod0_sib_disp32",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod0_sib_no_disp",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod1_no_sib",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod1_with_sib",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod2_no_sib",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod2_with_sib",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod3_no_sib_no_disp",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_mod_range",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_reg_range",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_modrm_rm_range",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_mov_imm_disjoint_from_simple",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_nonempty_fn_name_accepted",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_pvh_err_dynamic_forbidden",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_pvh_err_not_et_exec",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_pvh_mode_distinct_from_dyn",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_rel32_branch_advances_by_four",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_rel8_disjoint_from_rel32",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_rex_disjoint_from_branches",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_rex_disjoint_from_simple_ops",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_rex_w_implies_rex",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_shift_reg_excludes_2_3_6",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_stmt_witness_implies_image_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_two_byte_bswap_disjoint_from_jcc",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_two_byte_jcc_disjoint_from_modrm",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_u64_to_usize_exact",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_unbound_witness_cannot_be_statement_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_zero_extent_cannot_be_valid_image",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_zero_frags_cannot_be_valid_image",
    "lib::tcb_parsers::pilot_port_res_core::lemma_pilot_zero_stmt_digest_cannot_be_statement_valid",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_checked_add_u128_comm",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_checked_mul_u128_comm",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_checked_mul_u128_one",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_checked_mul_u128_zero",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_empty_len_zero",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_i128_above_max_rejected",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_i128_cast_preserves_value",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_max_terms_matches_nrc",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_max_vars_positive",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_synth_flat_buffer_fits",
    "lib::tcb_parsers::pilot_port_res_core::lemma_poly_union_bound_sufficient",
    "lib::tcb_parsers::pilot_port_res_core::linked_intervals_disjoint",
    "lib::tcb_parsers::pilot_port_res_core::linked_isa_subset_ok",
    "lib::tcb_parsers::pilot_port_res_core::pilot_bytes_eq",
    "lib::tcb_parsers::pilot_port_res_core::pilot_checked_add_i64",
    "lib::tcb_parsers::pilot_port_res_core::pilot_compute_image_binding_digest",
    "lib::tcb_parsers::pilot_port_res_core::pilot_compute_statement_digest",
    "lib::tcb_parsers::pilot_port_res_core::pilot_contains_u64",
    "lib::tcb_parsers::pilot_port_res_core::pilot_decode_branch",
    "lib::tcb_parsers::pilot_port_res_core::pilot_decode_modrm",
    "lib::tcb_parsers::pilot_port_res_core::pilot_decode_one_x86_64",
    "lib::tcb_parsers::pilot_port_res_core::pilot_extract_elf64_rx_slice",
    "lib::tcb_parsers::pilot_port_res_core::pilot_insn_modrm_extra",
    "lib::tcb_parsers::pilot_port_res_core::pilot_insn_ok",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_imm32_accum_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_imm8_accum_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_modrm_alu_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_mov_imm_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_rel32_branch_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_rel8_branch_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_rex_byte",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_rex_w_byte",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_simple_1byte_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_two_byte_bswap_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_two_byte_jcc",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_two_byte_modrm_op",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_valid_ff_reg",
    "lib::tcb_parsers::pilot_port_res_core::pilot_is_valid_shift_reg",
    "lib::tcb_parsers::pilot_port_res_core::pilot_map_pvh_elf_err",
    "lib::tcb_parsers::pilot_port_res_core::pilot_modrm_disp_len",
    "lib::tcb_parsers::pilot_port_res_core::pilot_modrm_mod",
    "lib::tcb_parsers::pilot_port_res_core::pilot_modrm_needs_sib",
    "lib::tcb_parsers::pilot_port_res_core::pilot_modrm_reg",
    "lib::tcb_parsers::pilot_port_res_core::pilot_modrm_rm",
    "lib::tcb_parsers::pilot_port_res_core::pilot_read_pt_load_at",
    "lib::tcb_parsers::pilot_port_res_core::pilot_u64_to_usize",
    "lib::tcb_parsers::pilot_port_res_core::pilot_validate_parsed_fn_name",
    "lib::tcb_parsers::pilot_port_res_core::pilot_verify_elf64_image_binding_core",
    "lib::tcb_parsers::pilot_port_res_core::pilot_verify_fragment_insns",
    "lib::tcb_parsers::pilot_port_res_core::pilot_verify_full_statement_core",
    "lib::tcb_parsers::pilot_port_res_core::pilot_verify_image_binding_core",
    "lib::tcb_parsers::pilot_port_res_core::pilot_verify_statement_binding_core",
    "lib::tcb_parsers::pilot_port_res_core::pilot_witness_ready_for_statement",
    "lib::tcb_parsers::pilot_port_res_core::ports_build_checked_export_meta",
    "lib::tcb_parsers::roles_ast_wc_core::AuditedSoSymbolCore::empty",
    "lib::tcb_parsers::roles_ast_wc_core::BoundaryPackageSigningInputs::encode_signing_message_into",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::begin_obj",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::end_obj",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_bool",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_hex32",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_opt_bool",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_opt_str",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_opt_u64",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_raw",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_str",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_str_array",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::field_u64",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::finish",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::key",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::new",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::push_bool",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::push_byte",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::push_hex_nib",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::push_raw",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::push_str",
    "lib::tcb_parsers::roles_ast_wc_core::CoreJsonWriter::push_u64",
    "lib::tcb_parsers::roles_ast_wc_core::CoreNpkgMetaCopy::from_verdict",
    "lib::tcb_parsers::roles_ast_wc_core::CoreOptbMetaCopy::from_verdict",
    "lib::tcb_parsers::roles_ast_wc_core::CoreParamContractKind::kind_tag",
    "lib::tcb_parsers::roles_ast_wc_core::CoreParamContractKind::split",
    "lib::tcb_parsers::roles_ast_wc_core::CorePermitKind::custom",
    "lib::tcb_parsers::roles_ast_wc_core::CorePermitKind::tag",
    "lib::tcb_parsers::roles_ast_wc_core::CorePermitProductionSpec::split",
    "lib::tcb_parsers::roles_ast_wc_core::CorePermitProductionSpec::tag",
    "lib::tcb_parsers::roles_ast_wc_core::CoreStoreWorldEntryPre::default",
    "lib::tcb_parsers::roles_ast_wc_core::CoreStoreWorldMerkleEdge::callee_idx",
    "lib::tcb_parsers::roles_ast_wc_core::CoreStoreWorldMerkleEdge::edge_tag",
    "lib::tcb_parsers::roles_ast_wc_core::CoreStoreWorldMerkleEdge::from_desc_hashes",
    "lib::tcb_parsers::roles_ast_wc_core::CoreStoreWorldMerkleEdge::from_parts",
    "lib::tcb_parsers::roles_ast_wc_core::CoreStoreWorldMerkleEdge::parts",
    "lib::tcb_parsers::roles_ast_wc_core::CoreStoreWorldMerkleEdge::to_desc",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::finalize",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::new_contract_domain",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::new_domain",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::new_effects_domain",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_bool",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_cstr",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_i64_le",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_len_cstr",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_mwi",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_param_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_param_scalar_or_buf",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_permit_consumption_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_permit_kind_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_permit_production_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_protected_region_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_u32_list",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_u32_usize",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_u64_le",
    "lib::tcb_parsers::roles_ast_wc_core::RoleCanonicalHasher::push_u8",
    "lib::tcb_parsers::roles_ast_wc_core::RolesAstWcCoreError::error_code",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::arity",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::consumes_permit",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::effect_permit_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::owned_region_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::param_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::produces_tag",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::required_authority_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedOsRolesWitness::version",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::arity",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::call_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::call_depth",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::callee_edge_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::frame_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::num_slots",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::ret_slot",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::static_stack_bound_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedSsaAstStructureWitness::stmt_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::all_pins_supplied",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::axioms_permitted",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::exported_symbol_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::kind_tag",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::lms_authenticated",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::lms_leaf_index_q",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::nanoda_stack_size_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::obligations_count",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::static_only_no_dlopen",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::trailing_padding_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::VerifiedWitnessApprovalCore::wx_clean",
    "lib::tcb_parsers::roles_ast_wc_core::audit_so_exec_symbols_core",
    "lib::tcb_parsers::roles_ast_wc_core::bytes_eq_core",
    "lib::tcb_parsers::roles_ast_wc_core::classify_approval_env_key",
    "lib::tcb_parsers::roles_ast_wc_core::classify_merkle_edge_desc_tag",
    "lib::tcb_parsers::roles_ast_wc_core::cli_value_token_ok",
    "lib::tcb_parsers::roles_ast_wc_core::compute_callee_call_stack_slot_core",
    "lib::tcb_parsers::roles_ast_wc_core::compute_program_depth_core",
    "lib::tcb_parsers::roles_ast_wc_core::compute_static_stack_bound_core",
    "lib::tcb_parsers::roles_ast_wc_core::decode_req_hex32_span",
    "lib::tcb_parsers::roles_ast_wc_core::decode_ver_opt_hex32_span",
    "lib::tcb_parsers::roles_ast_wc_core::derive_sw_import_id_with_witness",
    "lib::tcb_parsers::roles_ast_wc_core::eval_ast_stack_bound_core",
    "lib::tcb_parsers::roles_ast_wc_core::finalize_wrapper_recheck_input_core",
    "lib::tcb_parsers::roles_ast_wc_core::format_manifest_witness_json_into",
    "lib::tcb_parsers::roles_ast_wc_core::format_npkg_witness_json_into",
    "lib::tcb_parsers::roles_ast_wc_core::format_optb_witness_json_into",
    "lib::tcb_parsers::roles_ast_wc_core::format_receipt_witness_json_into",
    "lib::tcb_parsers::roles_ast_wc_core::format_self_disclosure_json_into",
    "lib::tcb_parsers::roles_ast_wc_core::hash_owned_effects_core",
    "lib::tcb_parsers::roles_ast_wc_core::hash_portable_contract_core",
    "lib::tcb_parsers::roles_ast_wc_core::map_smr_role_err",
    "lib::tcb_parsers::roles_ast_wc_core::match_wc_manifest_cli_flag",
    "lib::tcb_parsers::roles_ast_wc_core::match_wc_receipt_cli_flag",
    "lib::tcb_parsers::roles_ast_wc_core::optb_mat_next_depth_core",
    "lib::tcb_parsers::roles_ast_wc_core::param_role_to_core_spec",
    "lib::tcb_parsers::roles_ast_wc_core::parse_and_encode_approval_envelope_core",
    "lib::tcb_parsers::roles_ast_wc_core::parse_wc_manifest_cli_args_core",
    "lib::tcb_parsers::roles_ast_wc_core::parse_wc_receipt_cli_args_core",
    "lib::tcb_parsers::roles_ast_wc_core::prepare_wc_receipt_pins_core",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_arity_fits_u8",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_arity_five_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_arity_zero_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_call_depth_fits_u8",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_callee_stack_slot_adds_8",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_callee_stack_slot_monotone",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_callee_stack_slot_saturates",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_calls_gt_stmts_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_constants_match_core",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_frame_above_max_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_frame_fits_u32",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_frame_max_aligned",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_frame_unaligned_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_frame_zero_aligned",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_max_callee_stack_zero_leaf",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_max_of_two_associative",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_max_of_two_commutative",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_max_of_two_ge_both",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_max_zero_identity",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_program_depth_leaf_is_one",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_program_depth_monotone",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_program_depth_saturates_at_max",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_program_depth_strictly_greater",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_ret_slot_eq_num_slots_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_sat_add_commutative",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_sat_add_ge_left",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_sat_add_ge_right",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_sat_add_zero_identity",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_slot_index_fits_u16",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_slot_index_fits_u32",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_slot_index_lt_max_slots",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_slots_above_max_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_slots_three_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_stack_bound_preserves_order",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_static_stack_ge_frame_plus_8",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_static_stack_monotone_callee",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_static_stack_monotone_frame",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_static_stack_sum_no_overflow",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_static_stack_zero_callee_eq_frame_plus_8",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_stmt_budget_exceeded_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_stmt_budget_fits_u32",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_wf_arity_range",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_wf_calls_le_stmts",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_wf_depth_ge_one",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_wf_frame_aligned_16",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_wf_ret_slot_in_bounds",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_wf_slots_range",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_wf_stack_ge_frame",
    "lib::tcb_parsers::roles_ast_wc_core::proof_ast_witness_arity_partition",
    "lib::tcb_parsers::roles_ast_wc_core::proof_boundary_inputs_head_tail_digest_count",
    "lib::tcb_parsers::roles_ast_wc_core::proof_boundary_inputs_v1_msg_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::proof_boundary_inputs_v2_max_msg_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::proof_boundary_inputs_v2_min_msg_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::proof_call_kind_exhaustive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_call_ret_addr_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_cli_empty_token_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_cli_manifest_parsed_indices_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_cli_non_dash_value_allowed",
    "lib::tcb_parsers::roles_ast_wc_core::proof_cli_single_dash_not_double_dash",
    "lib::tcb_parsers::roles_ast_wc_core::proof_cli_value_idx_strictly_gt_flag_idx",
    "lib::tcb_parsers::roles_ast_wc_core::proof_cli_whitespace_only_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_buf_param_size_9",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_cstr_terminates_with_nul",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_digest_width_32",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_domain_nul_separator",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_empty_list_is_4_bytes",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_hex_width_64",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_i64_le_width_8",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_import_id_none_size_1",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_import_id_some_size_33",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_io_pair_size_12",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_len_cstr_adds_five_overhead",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_mwi_fixed_size_28",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_op_const_none_size_1",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_op_const_some_size_13",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_scalar_param_size_1",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_u32_le_width_4",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_u32_list_byte_len",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_hasher_u64_le_width_8",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_param_affine_permit_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_param_protected_region_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_param_readable_buf_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_param_scalar_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_param_tag_six_invalid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_param_tag_zero_invalid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_param_writable_buf_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_permit_kind_cap_grant_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_permit_kind_credit_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_permit_kind_custom_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_permit_kind_draw_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_core_permit_kind_sealed_tag",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_bad_type_fails_parse",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_lms_sig_index_is_thirteen",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_negative_stack_bound_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_schema_index_is_zero",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_sig_kind_index_is_one",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_span_empty_quotes_valid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_span_inside_quotes",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_stack_bound_index_is_ten",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_unknown_key_fails_parse",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_v1_requires_all_14_fields",
    "lib::tcb_parsers::roles_ast_wc_core::proof_env_v2_requires_9_mandatory_fields",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_elf_header_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_elf_type_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_elf_wx_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_invalid_b3_hex_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_invalid_role_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_loader_image_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_package_parse_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_so_digest_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_so_text_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_unadmitted_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_err_code_unverified_text_is_canonical",
    "lib::tcb_parsers::roles_ast_wc_core::proof_frame_align_16_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_depth_bounded_by_strict_max",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_false_literal_len_5",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_lbrace_rbrace_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_lbracket_rbracket_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_null_literal_len_4",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_quote_colon_comma_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_skip_value_progresses",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_ws_cr_recognized",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_ws_lf_recognized",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_ws_space_recognized",
    "lib::tcb_parsers::roles_ast_wc_core::proof_json_ws_tab_recognized",
    "lib::tcb_parsers::roles_ast_wc_core::proof_manifest_approval_witness_is_kind_3",
    "lib::tcb_parsers::roles_ast_wc_core::proof_manifest_cli_flag_count_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_max_arity_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_callee_idx_preserved",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_digest_ct_eq_reflexive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_digest_ct_eq_symmetric",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_digest_mismatch_fails_closed",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_edge_count_sum",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_edge_desc_builtin_maps_to_one",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_edge_desc_swc_maps_to_three",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_edge_desc_swi_maps_to_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_edge_raw_tag_zero_for_builtin",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_edge_tags_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_hdr_zero_frame_valid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_merkle_split_monotone",
    "lib::tcb_parsers::roles_ast_wc_core::proof_nanoda_8mb_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_npkg_approval_binding_accepts_only_npkg_kind",
    "lib::tcb_parsers::roles_ast_wc_core::proof_npkg_approval_binding_requires_npkg_kind",
    "lib::tcb_parsers::roles_ast_wc_core::proof_npkg_approval_digest_mismatch_fails",
    "lib::tcb_parsers::roles_ast_wc_core::proof_npkg_approval_leaf_q_preserved",
    "lib::tcb_parsers::roles_ast_wc_core::proof_npkg_approval_witness_is_kind_1",
    "lib::tcb_parsers::roles_ast_wc_core::proof_optb_approval_witness_is_kind_4",
    "lib::tcb_parsers::roles_ast_wc_core::proof_optb_depth_512_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_optb_depth_cap_is_512",
    "lib::tcb_parsers::roles_ast_wc_core::proof_optb_depth_step_bounded",
    "lib::tcb_parsers::roles_ast_wc_core::proof_param_kind_tags_all_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_permit_kind_tag_range_valid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_permit_kind_tag_six_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_permit_kind_tag_zero_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_permit_kind_tags_all_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_permit_prod_tags_all_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_receipt_approval_witness_is_kind_2",
    "lib::tcb_parsers::roles_ast_wc_core::proof_receipt_cli_flag_count_five",
    "lib::tcb_parsers::roles_ast_wc_core::proof_receipt_cli_optional_flags_count_four",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_affine_permit_not_writable",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_arity_five_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_arity_zero_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_bool_encoding_binary",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_bool_encoding_injective",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_buffer_zero_len_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_contract_domain_nonempty",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_custom_permit_requires_label",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_domains_distinct_lengths",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_effects_domain_nonempty",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_effects_wf_authorities_nonneg",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_effects_wf_permits_nonneg",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_effects_wf_regions_nonneg",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_opt_tag_injective",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_prod_none_skips_fields",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_prod_ret_mb_tag_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_prod_ret_val_tag_one",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_prod_tag_three_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_readable_buf_not_writable",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_scalar_not_writable",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_u32_limit_accepts_u32_max",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_u32_limit_accepts_zero",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_u32_limit_rejects_above_max",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_version_v1_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_version_v3_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_role_writable_buf_is_writable",
    "lib::tcb_parsers::roles_ast_wc_core::proof_roles_error_variants_nonempty_codes",
    "lib::tcb_parsers::roles_ast_wc_core::proof_roles_wf_arity_nonzero",
    "lib::tcb_parsers::roles_ast_wc_core::proof_roles_wf_produces_tag_bounded",
    "lib::tcb_parsers::roles_ast_wc_core::proof_roles_wf_version_v2",
    "lib::tcb_parsers::roles_ast_wc_core::proof_roles_witness_arity_partition",
    "lib::tcb_parsers::roles_ast_wc_core::proof_roles_witness_produces_tag_partition",
    "lib::tcb_parsers::roles_ast_wc_core::proof_signing_msg_cap_416",
    "lib::tcb_parsers::roles_ast_wc_core::proof_signing_msg_len_le_cap",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_dlopen_forbidden_fails",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_dynsym_idx_starts_at_one",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_empty_pubkey_b3_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_exec_end_checked_add",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_exec_end_overflow_fails_closed",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_max_syms_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_nchain_one_yields_zero_syms",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_nchain_zero_yields_zero_syms",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_single_exec_pt_load_required",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_sym_cap_exceeded_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_sym_count_bounded_by_cap",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_sym_name_span_valid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_sym_rel_span_valid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_trailing_pad_64_exceeds_cap",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_trailing_pad_bounded_63",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_wx_clean_conjunction",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_wx_dirty_left_fails",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_wx_dirty_right_fails",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_zero_digest_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_so_zero_unverified_gap_required",
    "lib::tcb_parsers::roles_ast_wc_core::proof_strict_json_max_depth_positive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_arg_slots_always_in_bounds",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_call_count_le_budget",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_call_depth_max_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_contract_arity_eq_program_arity",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_contract_arity_mismatch_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_contract_entry_pre_mismatch_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_frame_step_16_preserves_alignment",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_import_bundle_requires_two_v2_witnesses",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_mwi_arg_idx_in_arity",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_mwi_bounds_inverted_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_mwi_bounds_ordered",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_mwi_offset_plus_8_no_overflow",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_nesting_max_eq_call_depth_max",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_param_count_eq_arity_bounded",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_permit_arg_idx_in_arity",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_permit_kind_mismatch_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_readable_buf_len_positive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_region_len_positive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_region_writable_implies_not_readonly",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_ret_slot_zero_always_valid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_slots_max_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_slots_min_ge_max_arity",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_source_max_is_power_of_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_static_stack_bound_lt_1mib_plus_1",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_stmt_count_zero_implies_call_count_zero",
    "lib::tcb_parsers::roles_ast_wc_core::proof_sw_writable_buf_len_positive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_utf8_step_positive_terminates",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_core_all_invariants_hold",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_field_count_14",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_keys_distinct_0_1",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_keys_distinct_11_12_13",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_keys_distinct_2_3_4",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_keys_distinct_5_6_7",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_keys_distinct_8_9_10",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_loop_progress",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_optional_indices_in_bounds",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_required_indices_in_bounds",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_v1_rejects_missing_opt",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_v1_v2_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_env_v2_allows_missing_opt",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_kind_five_invalid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_kind_zero_invalid",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_kinds_all_distinct",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_npkg_requires_wx_and_lms",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_trailing_pad_le_exec_len",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_wf_axioms_permitted",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_wf_kind_bounded",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_wf_nanoda_8mb",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_wf_no_dlopen",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_wf_obligations_positive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_wf_wx_clean",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_witness_unique_kind_partition",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_approval_wrong_kind_rejected_for_npkg",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_ast_max_frame_gt_ret_addr",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_ast_max_slots_gt_min_slots",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_ast_static_stack_max_lt_frame_max",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_ast_stmt_budget_eq_1mib",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_bytes_eq_diff_len_false",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_bytes_eq_reflexive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_bytes_eq_symmetric",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_bytes_eq_transitive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_double_dash_value_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_duplicate_slot_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_manifest_flags_bounded",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_manifest_requires_even_arg_count",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_missing_value_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_receipt_flags_bounded",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_receipt_requires_at_least_two_args",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_cli_step_by_two_terminates",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_lms_sig_kind_len_22",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_manifest_approval_preserves_leaf_q",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_manifest_cli_both_slots_required",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_manifest_obligations_strictly_gt_imports",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_manifest_overflow_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_manifest_zero_imports_has_one_obligation",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_merkle_edge_tag_exhaustive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_merkle_hdr_arity_bounds",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_merkle_hdr_ret_slot_lt_slots",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_merkle_hdr_slots_bounds",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_merkle_node_witness_wf",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_npkg_binding_ids_counts",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_approval_preserves_leaf_q",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_gate_flags_count",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_gate_pins_count",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_mat_depth_512_ok",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_mat_depth_513_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_mat_depth_max_int_fails",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_mat_depth_monotone",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_mat_depth_zero_never_fails",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_mat_depth_zero_ok",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_precheck_ids_count",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_subject_len_24",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_optb_verdict_wf_preserved",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_256mb_stack_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_cli_optional_slots_may_be_none",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_cli_receipt_slot_required",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_closure_mismatch_when_base_false",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_closure_mismatch_when_src_false",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_direct_no_manifest_ok",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_forbidden_axiom_blocks_admit",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_lms_required_blocks_unauth",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_wrong_nanoda_stack_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_receipt_zero_stack_rejected",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_roles_contract_witness_wf",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_roles_effects_loop_terminates",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_roles_list_loop_terminates",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_roles_param_spec_range",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_roles_permit_tag_exhaustive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_roles_prod_tag_exhaustive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_roles_v2_constant_eq_two",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_self_disclosure_requires_4_forbidden_deps",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_self_disclosure_requires_7_allowed_deps",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_self_disclosure_requires_8mb_nanoda",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_self_disclosure_requires_forbid_unsafe",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_self_disclosure_requires_zero_compiler_deps",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_audit_cur_le_ex_len",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_audit_nonzero_trailing_implies_cur_lt_len",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_audit_range_len_nonneg",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_audit_summary_sym_count_fits_u64",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_audit_zero_trailing_implies_cur_eq_len",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_duplicate_name_check_scans_all_prior",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_empty_ranges_sorted",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_empty_sym_has_zero_len",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_insertion_sort_inner_terminates",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_insertion_sort_outer_terminates",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_lex_order_reflexive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_lex_order_total",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_lex_order_transitive",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_max_syms_4096",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_singleton_range_sorted",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_text_match_cur_yields_trailing",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_text_match_full_requires_nonzero_trailing",
    "lib::tcb_parsers::roles_ast_wc_core::proof_wc_so_zero32_is_all_zero",
    "lib::tcb_parsers::roles_ast_wc_core::resolve_single_wx_clean_pf_x_mapped",
    "lib::tcb_parsers::roles_ast_wc_core::skip_validated_json_value",
    "lib::tcb_parsers::roles_ast_wc_core::sort_usize_ranges_inplace",
    "lib::tcb_parsers::roles_ast_wc_core::validate_permit_kind_bytes_core",
    "lib::tcb_parsers::roles_ast_wc_core::validate_protected_region_bytes_core",
    "lib::tcb_parsers::roles_ast_wc_core::validate_utf8_slice_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_merkle_node_with_witness_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_npkg_approval_binding_with_witness_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_npkg_single_elf_full_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_npkg_single_elf_precheck_and_header_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_os_roles_contract_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_os_roles_contract_from_raw_params_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_os_roles_contract_req_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_os_roles_effects_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_ssa_ast_structure_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_ssa_merkle_inputs_structure_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_manifest_and_format_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_manifest_approval_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_npkg_approval_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_npkg_approval_from_env_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_optb_approval_and_format_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_optb_approval_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_optb_precheck_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_receipt_and_format_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_receipt_approval_core",
    "lib::tcb_parsers::roles_ast_wc_core::verify_wc_self_disclosure_bundle_core",
    "lib::tcb_parsers::roles_ast_wc_core::write_manifest_binding_fields_core",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1CutoverWitness::new_code_len",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1CutoverWitness::new_generation",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1CutoverWitness::role_id",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1DispatchWitness::in_len",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1DispatchWitness::out_len",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1DispatchWitness::role_id",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1KernelWitness::code_len",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1KernelWitness::genesis_witness_count",
    "lib::tcb_parsers::stage1_boot_core::VerifiedStage1KernelWitness::role_id",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_cutover_generation_non_monotonic_or_overflow_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_cutover_invalid_code_len_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_cutover_invalid_or_mismatched_role_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_cutover_new_not_rx_sealed_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_cutover_old_not_revoked_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_dispatch_frame_valid_implies_all_invariants",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_dispatch_input_too_large_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_dispatch_invalid_output_bounds_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_dispatch_invalid_role_id_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_dispatch_io_mutated_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_dispatch_unsealed_rx_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_hotswap_cutover_valid_implies_all_invariants",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_kernel_admission_valid_implies_all_invariants",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_kernel_invalid_code_len_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_kernel_invalid_role_id_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_kernel_missing_genesis_witness_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_kernel_non_strict_policy_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_kernel_unadmitted_auth_rejected",
    "lib::tcb_parsers::stage1_boot_core::lemma_stage1_kernel_zero_code_digest_rejected",
    "lib::tcb_parsers::stage1_boot_core::verify_stage1_dispatch_frame_policy",
    "lib::tcb_parsers::stage1_boot_core::verify_stage1_hotswap_cutover_policy",
    "lib::tcb_parsers::stage1_boot_core::verify_stage1_kernel_admission_policy",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::custody",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::disclosure_mask",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::disclosures",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::header",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::host_jit_outside_lean_tcb",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::lms_verified",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::module_len",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::non_dev_ci_pubkey",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::required_mask",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2AdmitWitness::tier",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2CustodyWitness::lms_verified",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2CustodyWitness::module_digest_nonzero",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2CustodyWitness::non_dev_ci_pubkey",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2CustodyWitness::pubkey_nonzero",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2CustodyWitness::spec_digest_nonzero",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2DisclosureWitness::disclosure_mask",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2DisclosureWitness::host_jit_outside_lean_tcb",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2DisclosureWitness::required_mask",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2DisclosureWitness::tier",
    "lib::tcb_parsers::wasm_t2_admit_core::VerifiedWasmT2HeaderWitness::module_len",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_host_jit_cannot_omit_browser_wasm_jit",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_host_jit_valid_disclosures_imply_all_three_bits",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_residual_mask_hierarchy",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_admission_rejects_any_failed_gate",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_custody_valid_implies_all_five_invariants",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_custody_zero_digest_rejected",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_dev_ci_pubkey_rejected",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_disclosures_invalid_rejected",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_header_invalid_rejected",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_header_valid_implies_exact_prefix",
    "lib::tcb_parsers::wasm_t2_admit_core::lemma_wasm_t2_unverified_lms_rejected",
    "lib::tcb_parsers::wasm_t2_admit_core::verify_wasm_t2_admission",
    "lib::tcb_parsers::wasm_t2_admit_core::verify_wasm_t2_custody",
    "lib::tcb_parsers::wasm_t2_admit_core::verify_wasm_t2_disclosures",
    "lib::tcb_parsers::wasm_t2_admit_core::verify_wasm_t2_header",
    "lib::text_early_cutoff::Blake3HasherNoStd::default",
    "lib::text_early_cutoff::Blake3HasherNoStd::new",
    "lib::text_early_cutoff::Blake3HasherNoStd::update",
    "lib::text_early_cutoff::Blake3HasherNoStd::finalize",
    "lib::text_early_cutoff::TextManifestDigestV1::compute",
    "lib::text_early_cutoff::TextManifestDigestV1::from_text_and_manifest_digest",
    "lib::text_early_cutoff::TextManifestDigestV1::from_digests",
    "lib::text_early_cutoff::TextManifestDigestV1::verify_integrity",
    "lib::text_early_cutoff::blake3_hash_nostd",
    "lib::text_early_cutoff::compute_text_manifest_digest",
    "lib::text_early_cutoff::text_manifest_digest_from_text_and_manifest_digest",
    "lib::text_early_cutoff::text_manifest_digest_from_digests",
    "lib::text_early_cutoff::verify_text_manifest_digest_integrity",
    "lib::text_early_cutoff::evaluate_floating_npkg_cutoff",
    "lib::text_early_cutoff::evaluate_floating_npkg_cutoff_from_bytes",
    "lib::hss_state_core::validate_hss_leaf_cursor",
    "lib::hss_state_core::advance_hss_leaf_cursor",
    "lib::hss_state_core::verify_journal_matches_cursor",
    "lib::hss_state_core::verify_child_cache_matches_l0",
    "lib::hss_state_core::lemma_hss_cursor_bijection",
    "lib::hss_state_core::lemma_hss_lex_strict_order",
    "lib::hss_state_core::lemma_hss_sequence_strictly_increasing",
    "lib::egress_core::normalize_posix_path_segments",
    "lib::egress_core::classify_sensitive_normalized_path",
    "lib::egress_core::is_sensitive_normalized_path",
    "lib::egress_core::has_url_authority_at_sign",
    "lib::egress_core::invisible_utf8_confusable_len_at",
    "lib::egress_core::strip_invisible_utf8_confusables",
    "lib::egress_core::lemma_normalized_has_no_dot_segments",
    "lib::egress_core::lemma_url_authority_at_sign_catches_userinfo",
    "lib::egress_core::lemma_strip_invisible_utf8_skips_soft_hyphen",
    "lib::dossier_gate_core::check_mutation_kill_gate",
    "lib::dossier_gate_core::check_upper_bound_grade_subsumption",
    "lib::dossier_gate_core::check_float_mode_subsumption",
    "lib::dossier_gate_core::check_sparse_grade_subsumption",
    "lib::dossier_gate_core::lemma_sparse_grade_subsumption_reflexive",
    "lib::dossier_gate_core::lemma_sparse_grade_subsumption_transitive",
    "lib::canonical_encode_core::encode_lp_frame",
    "lib::canonical_encode_core::decode_lp_frame",
    "lib::canonical_encode_core::encode_lp_pair",
    "lib::canonical_encode_core::lemma_lp_frame_roundtrip_with_suffix",
    "lib::canonical_encode_core::lemma_lp_frame_roundtrip",
    "lib::canonical_encode_core::lemma_lp_frame_injective",
    "lib::canonical_encode_core::lemma_lp_pair_injective",
    "lib::boot_attest_core::attestation_satisfies_release_gate",
    "lib::boot_attest_core::lemma_in_guest_diagnostic_never_satisfies_release_gate",
    "lib::boot_attest_core::lemma_release_gate_requires_pt_audit",
    "lib::ceremony_journal_core::decide_ceremony_forward_burn",
    "lib::ceremony_journal_core::decide_hss_forward_burn",
    "lib::ceremony_journal_core::lemma_ceremony_crash_recovery_never_reuses_leaf",
    "lib::ceremony_journal_core::lemma_hss_crash_recovery_never_reuses_leaf",
    "lib::execd_slot_core::advance_slot_generation",
    "lib::execd_slot_core::digest32_eq_ct",
    "lib::execd_slot_core::lemma_generation_sequence_strictly_increasing",
    "lib::execd_slot_core::lemma_in_flight_acquire_release_conserves_budget",
    "lib::execd_slot_core::normalize_in_flight_reservation",
    "lib::execd_slot_core::plan_in_flight_acquire",
    "lib::execd_slot_core::plan_in_flight_release",
    "lib::execd_slot_core::validate_slot_recovery_integrity",
    "lib::execd_slot_core::verify_slot_generation_monotone",
    "lib::firewall_http_core::classify_security_header_name",
    "lib::firewall_http_core::extract_bearer_token_start",
    "lib::firewall_http_core::has_disallowed_http_ctrl_bytes",
    "lib::firewall_http_core::is_allowed_loopback_origin_bytes",
    "lib::firewall_http_core::is_valid_http_header_name_bytes",
    "lib::firewall_http_core::is_valid_loopback_host_bytes",
    "lib::firewall_http_core::lemma_non_loopback_host_rejected",
    "lib::firewall_http_core::new_security_header_seen",
    "lib::firewall_http_core::parse_and_record_http_header",
    "lib::firewall_http_core::parse_http11_request_line",
    "lib::firewall_http_core::parse_strict_content_length_bytes",
    "lib::firewall_http_core::verify_execd_library_admit_binding",
    "lib::gossip_peer_core::decide_learned_peer_upsert",
    "lib::gossip_peer_core::decide_peer_eviction",
    "lib::gossip_peer_core::decide_seed_peer_register",
    "lib::gossip_peer_core::evaluate_existing_peer_quota",
    "lib::gossip_peer_core::evaluate_new_peer_quota",
    "lib::gossip_peer_core::lemma_gossip_cannot_overwrite_or_evict_seed",
    "lib::gossip_peer_core::lemma_peer_stream_acquire_release_conserves",
    "lib::gossip_peer_core::plan_peer_stream_acquire",
    "lib::gossip_peer_core::plan_peer_stream_release",
    "lib::gossip_peer_core::validate_peer_quota_config",
    "lib::lean_kernel_level_core::check_delta_decl_no_shadowing_and_budget",
    "lib::lean_kernel_level_core::check_depth_bound",
    "lib::lean_kernel_level_core::check_pi_sort_predicativity_sound",
    "lib::lean_kernel_level_core::check_sort_no_girard_self_typing",
    "lib::lean_kernel_level_core::check_sort_typing_level_bound",
    "lib::lean_kernel_level_core::classify_imax_rule",
    "lib::lean_kernel_level_core::classify_max_rule",
    "lib::lean_kernel_level_core::consume_fuel",
    "lib::lean_kernel_level_core::is_definitely_nonzero",
    "lib::lean_kernel_level_core::is_strict_prop_sort",
    "lib::lean_kernel_level_core::lemma_imax_laws",
    "lib::lean_kernel_level_core::lemma_param_not_strict_prop",
    "lib::lean_kernel_level_core::lemma_refutation_girard_self_typing_and_pi_prop_collapse",
    "lib::lean_kernel_level_core::lemma_strict_rank_implies_acyclic",
    "lib::lean_kernel_level_core::level_eq",
    "lib::lean_kernel_level_core::level_leq",
    "lib::lean_kernel_level_core::level_node_imax",
    "lib::lean_kernel_level_core::level_node_max",
    "lib::lean_kernel_level_core::level_node_param",
    "lib::lean_kernel_level_core::level_node_succ",
    "lib::lean_kernel_level_core::level_node_zero",
    "lib::lean_kernel_level_core::norm_level",
    "lib::lean_kernel_level_core::to_offset_checked",
    "lib::lean_kernel_level_core::validate_delta_dag_acyclic_with_ranks",
    "lib::lean_kernel_level_core::validate_delta_non_shadowing",
    "lib::lean_kernel_level_core::validate_level_dag_wf",
    "lib::nssa_merkle_core::blake3_domain_hash_nostd",
    "lib::nssa_merkle_core::checked_usize_to_u32",
    "lib::nssa_merkle_core::check_enter_nesting_depth",
    "lib::nssa_merkle_core::check_stmt_after_ret",
    "lib::nssa_merkle_core::check_whole_input_exhausted",
    "lib::nssa_merkle_core::decode_merkle_v2_header",
    "lib::nssa_merkle_core::def_init_after_for_loop",
    "lib::nssa_merkle_core::def_init_check_read",
    "lib::nssa_merkle_core::def_init_define_slot",
    "lib::nssa_merkle_core::def_init_empty",
    "lib::nssa_merkle_core::def_init_from_arity",
    "lib::nssa_merkle_core::def_init_merge_if_else",
    "lib::nssa_merkle_core::encode_merkle_edge_builtin",
    "lib::nssa_merkle_core::encode_merkle_edge_sw",
    "lib::nssa_merkle_core::encode_merkle_v2_header",
    "lib::nssa_merkle_core::exit_nesting_depth",
    "lib::nssa_merkle_core::lemma_def_init_if_else_monotone",
    "lib::nssa_merkle_core::lemma_merkle_v2_header_framing_injective",
    "lib::nssa_merkle_core::lemma_merkle_v2_tags_pairwise_distinct",
    "lib::nssa_merkle_core::verify_merkle_v2_header_prefix_and_body",
    "lib::pqc_lms_core::ct_eq_32",
    "lib::pqc_lms_core::ct_root_eq",
    "lib::pqc_lms_core::is_dev_ci_digest_ct",
    "lib::pqc_lms_core::keccak_f1600",
    "lib::pqc_lms_core::keccak_sponge_checked",
    "lib::pqc_lms_core::lemma_ct_root_eq_reflexive_symmetric",
    "lib::pqc_lms_core::lemma_hss_l2_wire_partition_exact",
    "lib::pqc_lms_core::lemma_lmots_checksum_max_bound",
    "lib::pqc_lms_core::lemma_lms_wire_sizes_and_domains_exact",
    "lib::pqc_lms_core::lmots_chain_step",
    "lib::pqc_lms_core::lmots_checksum_u16_bounded",
    "lib::pqc_lms_core::lmots_derive_kc",
    "lib::pqc_lms_core::lmots_q_with_cksm",
    "lib::pqc_lms_core::lms_compute_root_from_wire",
    "lib::pqc_lms_core::lms_internal_hash",
    "lib::pqc_lms_core::lms_leaf_hash",
    "lib::pqc_lms_core::lms_max_leaves",
    "lib::pqc_lms_core::lms_signature_wire_bytes",
    "lib::pqc_lms_core::lms_tree_height_levels",
    "lib::pqc_lms_core::parse_hss_l2_pubkey_wire",
    "lib::pqc_lms_core::parse_lms_pubkey_wire",
    "lib::pqc_lms_core::read_u32_be",
    "lib::pqc_lms_core::sha3_384",
    "lib::pqc_lms_core::sha3_512",
    "lib::pqc_lms_core::shake256",
    "lib::pqc_lms_core::shake256_32",
    "lib::pqc_lms_core::tree_height_from_typecode",
    "lib::pqc_lms_core::validate_hss_l2_signature_wire",
    "lib::pqc_lms_core::validate_lms_signature_wire",
    "lib::pqc_lms_core::verify_hss_l2_signature_wire",
    "lib::pqc_lms_core::verify_lms_signature_wire",
    "lib::receipt_admit_core::classify_receipt_evidence",
    "lib::receipt_admit_core::lemma_authenticated_unreplayed_never_promotes",
    "lib::receipt_admit_core::lemma_declarative_claim_never_upgrades_provenance",
    "lib::receipt_admit_core::lemma_non_live_or_diagnostic_evidence_never_admitted",
    "lib::receipt_admit_core::lemma_proven_bound_forged_or_substituted_rejected",
    "lib::receipt_admit_core::lemma_spec_verified_requires_full_joined_identity",
    "lib::receipt_admit_core::lemma_statement_checked_unadmitted_never_promotes",
    "lib::receipt_admit_core::receipt_state_is_admitted",
    "lib::receipt_admit_core::receipt_state_is_spec_verified",
    "lib::receipt_admit_core::transition_receipt_state_without_replay",
    "lib::receipt_admit_core::validate_claim_registry_join_pair",
    "lib::receipt_admit_core::validate_proven_bound_non_forgery",
    "lib::receipt_admit_core::validate_spec_verified_join",
    "lib::blake3_core::Blake3CoreHasher::default",
    "lib::blake3_core::Blake3CoreHasher::finalize",
    "lib::blake3_core::Blake3CoreHasher::new",
    "lib::blake3_core::Blake3CoreHasher::update",
    "lib::blake3_core::Blake3CoreHasher::update_byte",
    "lib::blake3_core::Blake3CoreHasher::update_len_prefixed",
    "lib::blake3_core::Blake3CoreHasher::update_u64_le",
    "lib::blake3_core::blake3_compress",
    "lib::blake3_core::blake3_compress_bytes",
    "lib::blake3_core::blake3_digest_eq",
    "lib::blake3_core::blake3_g",
    "lib::blake3_core::blake3_hash_256",
    "lib::blake3_core::blake3_hash_domain_framed",
    "lib::blake3_core::blake3_hash_domain_nul_payload",
    "lib::blake3_core::blake3_hash_domain_pair",
    "lib::blake3_core::blake3_parent_cv",
    "lib::blake3_core::blake3_parent_root_bytes",
    "lib::blake3_core::blake3_permute",
    "lib::blake3_core::blake3_round",
    "lib::blake3_core::blake3_words_from_le_bytes",
    "lib::lean_kernel_arena_core::can_skip_abstract_fvar",
    "lib::lean_kernel_arena_core::can_skip_instantiate",
    "lib::lean_kernel_arena_core::check_arena_alloc_capacity",
    "lib::lean_kernel_arena_core::check_bvar_within_depth",
    "lib::lean_kernel_arena_core::check_checkpoint_and_expr_bounds",
    "lib::lean_kernel_arena_core::check_checkpoint_base_le_total",
    "lib::lean_kernel_arena_core::checked_next_binder_offset",
    "lib::lean_kernel_arena_core::classify_instantiate_rev_bvar",
    "lib::lean_kernel_arena_core::compute_expr_meta",
    "lib::lean_kernel_arena_core::expr_shape_key_eq",
    "lib::lean_kernel_arena_core::is_expr_closed_for_memo",
    "lib::lean_kernel_arena_core::lemma_abstract_shift_instantiate1_roundtrip",
    "lib::lean_kernel_arena_core::lemma_closed_memo_non_aliasing",
    "lib::lean_kernel_arena_core::lemma_hashcons_append_preserves_injectivity",
    "lib::lean_kernel_arena_core::lemma_hashcons_id_eq_iff_structural_eq",
    "lib::lean_kernel_arena_core::lemma_instantiate_reduces_bvar_bound",
    "lib::lean_kernel_arena_core::lemma_open_addr_intern_injective",
    "lib::lean_kernel_arena_core::lemma_skip_instantiate_preserves_all_bvars",
    "lib::lean_kernel_arena_core::lookup_hashcons_slot",
    "lib::lean_kernel_arena_core::memo_key_matches_query",
    "lib::lean_kernel_arena_core::open_addr_advance_slot",
    "lib::lean_kernel_arena_core::open_addr_initial_slot",
    "lib::lean_kernel_arena_core::open_addr_probe_slot",
    "lib::lean_kernel_arena_core::open_addr_should_grow",
    "lib::lean_kernel_arena_core::resolve_layered_expr_slot",
    "lib::lean_kernel_arena_core::shift_bvar_up_for_abstract",
    "lib::lean_kernel_ind_core::bytes32_eq",
    "lib::lean_kernel_ind_core::check_app_typing",
    "lib::lean_kernel_ind_core::check_const_universe_arity",
    "lib::lean_kernel_ind_core::check_ind_is_rec_and_siblings_exact",
    "lib::lean_kernel_ind_core::check_inductive_recursor_major_bounds",
    "lib::lean_kernel_ind_core::check_let_typing",
    "lib::lean_kernel_ind_core::check_nat_literal_typing",
    "lib::lean_kernel_ind_core::check_pi_typing",
    "lib::lean_kernel_ind_core::check_proj_header_typing",
    "lib::lean_kernel_ind_core::check_proj_prop_field_guard",
    "lib::lean_kernel_ind_core::check_prop_large_elim_sound",
    "lib::lean_kernel_ind_core::check_quot_decl_header_and_arity",
    "lib::lean_kernel_ind_core::check_rec_k_flag_exact",
    "lib::lean_kernel_ind_core::check_strictly_positive_step",
    "lib::lean_kernel_ind_core::check_string_literal_typing",
    "lib::lean_kernel_ind_core::check_theorem_typing",
    "lib::lean_kernel_ind_core::classify_permitted_axiom_name",
    "lib::lean_kernel_ind_core::is_canonical_decimal_nat_bytes",
    "lib::lean_kernel_ind_core::lemma_negative_arrow_occurrence_rejected",
    "lib::lean_kernel_ind_core::lemma_refutation_ind_is_rec_forgeries",
    "lib::lean_kernel_ind_core::lemma_refutation_prop_large_elim_bool_and_data_fields",
    "lib::lean_kernel_ind_core::lemma_refutation_rec_k_flag_forgeries",
    "lib::lean_kernel_ind_core::lemma_unpinned_or_delta_nested_always_rejected",
    "lib::lean_kernel_ind_core::validate_ctor_telescope_and_metadata",
    "lib::lean_kernel_ind_core::validate_ind_all_mutual_scc",
    "lib::lean_kernel_ind_core::validate_rec_telescope_and_elim",
    "lib::lean_kernel_ind_core::verify_nested_inductive_admission",
    "lib::lean_kernel_ind_core::verify_permitted_axiom_admission",
    "lib::lean_kernel_ind_core::verify_pinned_nat_digest",
    "lib::lean_kernel_ind_core::verify_pinned_nat_op_digest",
    "lib::lean_kernel_ind_core::verify_pinned_nested_decl_digests",
    "lib::lean_kernel_ind_core::verify_pinned_string_digest",
    "lib::lean_kernel_whnf_core::check_def_eq_fuel_and_structural_match",
    "lib::lean_kernel_whnf_core::check_whnf_step_budget_and_depth",
    "lib::lean_kernel_whnf_core::checked_pow_u128",
    "lib::lean_kernel_whnf_core::choose_delta_unfold_side",
    "lib::lean_kernel_whnf_core::compute_beta_batch_count",
    "lib::lean_kernel_whnf_core::compute_rec_reduction_layout",
    "lib::lean_kernel_whnf_core::eval_pinned_nat_builtin",
    "lib::lean_kernel_whnf_core::guard_delta_unfold",
    "lib::lean_kernel_whnf_core::guard_k_like_reduction",
    "lib::lean_kernel_whnf_core::guard_nat_lit_expand",
    "lib::lean_kernel_whnf_core::guard_proj_reduction",
    "lib::lean_kernel_whnf_core::guard_proof_irrelevance",
    "lib::lean_kernel_whnf_core::guard_quot_reduction",
    "lib::lean_kernel_whnf_core::guard_struct_eta_def_eq",
    "lib::lean_kernel_whnf_core::guard_struct_eta_expand",
    "lib::lean_kernel_whnf_core::guard_zeta_fvar_step",
    "lib::lean_kernel_whnf_core::lemma_nat_pow_add",
    "lib::lean_kernel_whnf_core::lemma_nat_pow_square",
    "lib::lean_kernel_whnf_core::step_def_eq_budget",
    "lib::lean_kernel_whnf_core::validate_iota_ctor_args",
    "lib::lean_kernel_whnf_core::verify_def_eq_trace_fuel_bounded",
    "lib::optb_stmt_core::check_optb_dag_visit_step",
    "lib::optb_stmt_core::classify_permitted_axiom",
    "lib::optb_stmt_core::compute_optb_base_decl_frame_digest",
    "lib::optb_stmt_core::core_residual_assumption_bit",
    "lib::optb_stmt_core::lemma_optb_topological_rank_implies_no_directed_cycle",
    "lib::optb_stmt_core::parse_core_residual_assumption",
    "lib::optb_stmt_core::validate_artifact_byte_binding",
    "lib::optb_stmt_core::validate_consumer_statement_binding",
    "lib::optb_stmt_core::validate_dag_axiom_subset",
    "lib::optb_stmt_core::validate_optb_dag_acyclic",
    "lib::optb_stmt_core::validate_option_b_theorem_shape",
    "lib::optb_stmt_core::validate_permitted_axiom_and_pin",
    "lib::optb_stmt_core::validate_pinned_base_decl_digest",
    "lib::optb_stmt_core::validate_protected_namespace_membership",
    "lib::optb_stmt_core::validate_residual_assumption_mask",
    "lib::optb_stmt_core::verify_optb_base_decl_frame_digest",
    "lib::meta_audit_core::canonical_pin_bytes_eq",
    "lib::meta_audit_core::cfg_ast_bypasses_verus",
    "lib::meta_audit_core::cfg_predicate_bypasses_verus",
    "lib::meta_audit_core::lemma_lean_pure_code_catches_forbidden",
    "lib::meta_audit_core::lemma_lean_scan_witness_valid",
    "lib::meta_audit_core::lemma_rust_pure_code_catches_forbidden",
    "lib::meta_audit_core::parse_cfg_predicate",
    "lib::meta_audit_core::scan_lean_forbidden_tokens",
    "lib::meta_audit_core::scan_rust_forbidden_tokens",
    "lib::vc_cert_checker_core::local_vc_receipt_permits_spec_verified",
    "lib::vc_cert_checker_core::verify_bitmask_interval_cert",
    "lib::vc_cert_checker_core::verify_bv_congruence_cert",
    "lib::vc_cert_checker_core::verify_cc_cert",
    "lib::vc_cert_checker_core::verify_farkas_lia_cert",
    "lib::vc_cert_checker_core::verify_lia_farkas_cert",
    "lib::vc_cert_checker_core::verify_loop_inv_induct_cert",
    "lib::vc_cert_checker_core::verify_slice_disjoint_frame_cert",
    "lib::vc_cert_checker_core::verify_vc_proof_cert",
    "lib::boot_attest_core::boot_attest_authoritative",
    "lib::boot_attest_core::boot_attest_authority_error_code",
    "lib::boot_attest_core::classify_pvh_boot_attestation",
    "lib::boot_attest_core::lemma_boot_attest_authoritative_requires_external_or_tee",
    "lib::boot_attest_core::lemma_classify_preserves_release_gate",
    "lib::boot_attest_core::lemma_self_measured_never_authoritative",
    "lib::boot_attest_core::require_authoritative_boot_attest",
    "lib::daemon_shell_trace_core::init_execd_slot_trace",
    "lib::daemon_shell_trace_core::init_firewall_trace",
    "lib::daemon_shell_trace_core::init_iroh_blob_trace",
    "lib::daemon_shell_trace_core::init_pack_emit_trace",
    "lib::daemon_shell_trace_core::init_signer_trace",
    "lib::daemon_shell_trace_core::lemma_all_five_daemons_initial_invariants",
    "lib::daemon_shell_trace_core::lemma_execd_crash_at_any_step_safe",
    "lib::daemon_shell_trace_core::lemma_signer_crash_never_reuses_ots_leaf",
    "lib::daemon_shell_trace_core::step_execd_slot_trace",
    "lib::daemon_shell_trace_core::step_firewall_trace",
    "lib::daemon_shell_trace_core::step_iroh_blob_trace",
    "lib::daemon_shell_trace_core::step_pack_emit_trace",
    "lib::daemon_shell_trace_core::step_signer_trace",
    "lib::daemon_shell_trace_core::verify_execd_slot_trace",
    "lib::daemon_shell_trace_core::verify_firewall_trace",
    "lib::daemon_shell_trace_core::verify_iroh_blob_trace",
    "lib::daemon_shell_trace_core::verify_pack_emit_trace",
    "lib::daemon_shell_trace_core::verify_signer_trace",
    "lib::elf64_loader::riscv64::lemma_riscv64_align_is_four",
    "lib::elf64_loader::riscv64::parse_elf64_header_for_isa",
    "lib::elf64_loader::riscv64::parse_elf64_header_riscv64",
    "lib::elf64_loader::riscv64::target_isa_code_align",
    "lib::elf64_loader::riscv64::target_isa_elf_machine",
    "lib::elf64_loader::riscv64::validate_isa_code_slice",
    "lib::elf64_loader::riscv64::validate_isa_entry_point",
    "lib::lean_kernel_ind_core::driver::check_decl_driver",
    "lib::lean_kernel_ind_core::driver::check_decl_fuel_driver",
    "lib::lean_kernel_ind_core::driver::check_def_eq_fuel_driver",
    "lib::lean_kernel_ind_core::driver::check_driver_depth_and_step",
    "lib::lean_kernel_ind_core::driver::check_env_fuel_driver",
    "lib::lean_kernel_ind_core::driver::check_theorem_fuel_driver",
    "lib::lean_kernel_ind_core::driver::decide_memo_insert",
    "lib::lean_kernel_ind_core::driver::decide_memo_lookup",
    "lib::lean_kernel_ind_core::driver::env_lookup_exec",
    "lib::lean_kernel_ind_core::driver::infer_type_closed_fuel_driver",
    "lib::lean_kernel_ind_core::driver::infer_type_driver_step",
    "lib::lean_kernel_ind_core::driver::is_def_eq_driver_step",
    "lib::lean_kernel_ind_core::driver::lemma_axiom_mask_bit_equiv",
    "lib::lean_kernel_ind_core::driver::lemma_cic_def_eq_in_mono",
    "lib::lean_kernel_ind_core::driver::lemma_cic_has_type_env_weakening",
    "lib::lean_kernel_ind_core::driver::lemma_cic_has_type_in_fuel_mono",
    "lib::lean_kernel_ind_core::driver::lemma_def_eq_at_iff",
    "lib::lean_kernel_ind_core::driver::lemma_delta_no_shadow_disjoint_lookup",
    "lib::lean_kernel_ind_core::driver::lemma_delta_overlay_preserves_wf",
    "lib::lean_kernel_ind_core::driver::lemma_driver_budget_fuel_mono",
    "lib::lean_kernel_ind_core::driver::lemma_env_lookup_append_of_not_in_prefix",
    "lib::lean_kernel_ind_core::driver::lemma_env_wf_implies_axioms_and_unique",
    "lib::lean_kernel_ind_core::driver::lemma_expr_closed_above_mono",
    "lib::lean_kernel_ind_core::driver::lemma_level_is_strict_prop_iff",
    "lib::lean_kernel_ind_core::driver::lemma_memo_insert_preserves_sound",
    "lib::lean_kernel_ind_core::driver::lemma_refutation_delta_shadowing_rejected",
    "lib::lean_kernel_ind_core::driver::lemma_refutation_oom_fuel_never_cached_as_false",
    "lib::lean_kernel_ind_core::driver::lemma_refutation_param_sort_not_prop",
    "lib::lean_kernel_ind_core::driver::validate_driver_limits",
    "lib::lean_kernel_ind_core::driver::verify_decl_summary_wf",
    "lib::lean_kernel_ind_core::driver::verify_export_delta_driver",
    "lib::lean_kernel_ind_core::driver::whnf_driver_step",
    "lib::lean_kernel_whnf_core::lemma_def_eq_trace_fuel_mono",
    "lib::npkg_header_core::v3::lemma_v3_bijection_every_symbol_covered_and_disjoint",
    "lib::npkg_header_core::v3::parse_npkg_v3_proof_table_header",
    "lib::npkg_header_core::v3::validate_npkg_v3_proof_bijection",
    "lib::npkg_header_core::v3::validate_npkg_v3_proof_table_zero_gaps",
    "lib::npkg_header_core::v3::validate_npkg_v3_section_layout",
    "lib::npkg_header_core::v3::validate_riscv64_npkg_slice_entry",
    "lib::npkg_header_core::v3::verify_npkg_v3_custody_and_binding_counts",
    "lib::nssa_merkle_core::canon_cmp_canonical_tag",
    "lib::nssa_merkle_core::canonicalize_refine_conjuncts",
    "lib::nssa_merkle_core::compute_refine_type_id_nostd",
    "lib::nssa_merkle_core::evaluate_refine_contract_early_cutoff",
    "lib::nssa_merkle_core::fold_refine_type_ids_into_contract_id_nostd",
    "lib::nssa_merkle_core::lemma_canonical_pair_commutes",
    "lib::nssa_merkle_core::lemma_normalize_clause_orientation_and_symmetry",
    "lib::nssa_merkle_core::normalize_refine_clause",
    "lib::nssa_merkle_core::refine_prim_canonical_tag",
    "lib::tcb_parsers::base_olean_stage_core::audit_stage_file_metadata",
    "lib::tcb_parsers::base_olean_stage_core::compute_base_olean_stage_cache_key_nostd",
    "lib::tcb_parsers::base_olean_stage_core::lemma_valid_sandbox_lean_path_forbids_raw",
    "lib::tcb_parsers::base_olean_stage_core::lemma_valid_staged_lean_path_forbids_raw",
    "lib::tcb_parsers::base_olean_stage_core::validate_base_olean_manifest_integrity",
    "lib::tcb_parsers::base_olean_stage_core::validate_enumerated_stage_entries",
    "lib::tcb_parsers::base_olean_stage_core::validate_sandbox_lean_path_order",
    "lib::tcb_parsers::base_olean_stage_core::validate_staged_lean_path_order",
    "lib::tcb_parsers::export_dag_parse_core::check_axiom_name_and_type_pin_sound",
    "lib::tcb_parsers::export_dag_parse_core::check_export_dag_axiom_whitelist_complete",
    "lib::tcb_parsers::export_dag_parse_core::check_export_dag_decl_kind_and_binding",
    "lib::tcb_parsers::export_dag_parse_core::check_export_dag_level_param_count_and_unique",
    "lib::tcb_parsers::export_dag_parse_core::check_export_dag_node_acyclic_ref",
    "lib::tcb_parsers::export_dag_parse_core::check_export_id_insert",
    "lib::tcb_parsers::export_dag_parse_core::check_export_json_depth",
    "lib::tcb_parsers::export_dag_parse_core::check_ndjson_record_eof",
    "lib::tcb_parsers::export_dag_parse_core::check_parent_ref_strictly_prior",
    "lib::tcb_parsers::export_dag_parse_core::decode_hex32_nostd",
    "lib::tcb_parsers::export_dag_parse_core::is_canonical_nat_val_bytes",
    "lib::tcb_parsers::export_dag_parse_core::lemma_export_seg_str_disjoint_from_seg_num",
    "lib::tcb_parsers::export_dag_parse_core::lemma_nat_val_rejects_empty_and_leading_zero",
    "lib::tcb_parsers::export_dag_parse_core::lemma_refutation_forged_permitted_axiom_type",
    "lib::tcb_parsers::export_dag_parse_core::validate_export_id_table_order",
    "lib::tcb_parsers::export_dag_parse_core::validate_export_str_segment",
    "lib::tcb_parsers::export_dag_parse_core::validate_nat_val_bytes",
    "lib::tcb_parsers::export_dag_parse_core::validate_ndjson_line_len",
    "lib::tcb_parsers::export_dag_parse_core::validate_ndjson_record_envelope",
    "lib::tcb_parsers::nssa_parser_core::check_nssa_block_param_bounds",
    "lib::tcb_parsers::nssa_parser_core::check_nssa_ident_and_nesting_depth",
    "lib::tcb_parsers::nssa_parser_core::classify_nssa_line",
    "lib::tcb_parsers::nssa_parser_core::find_call_parens_and_hash",
    "lib::tcb_parsers::nssa_parser_core::is_ascii_ws",
    "lib::tcb_parsers::nssa_parser_core::lemma_ident_disjoint_from_var_name",
    "lib::tcb_parsers::nssa_parser_core::parse_nssa_u64_imm",
    "lib::tcb_parsers::nssa_parser_core::strip_comment_end",
    "lib::tcb_parsers::nssa_parser_core::trim_ascii_bounds",
    "lib::tcb_parsers::nssa_parser_core::validate_nssa_ident",
    "lib::tcb_parsers::nssa_parser_core::validate_nssa_source_envelope",
    "lib::tcb_parsers::nssa_parser_core::validate_nssa_source_structure",
    "lib::tcb_parsers::nssa_parser_core::validate_nssa_var_name",
    "lib::tcb_parsers::nssa_parser_core::validate_utf8_bytes",
    "lib::tcb_parsers::release_checker_core::check_no_olean_cache_configured",
    "lib::tcb_parsers::release_checker_core::classify_con_ron_exit_code",
    "lib::tcb_parsers::release_checker_core::exact_bytes_eq",
    "lib::tcb_parsers::release_checker_core::is_permitted_axiom_bytes",
    "lib::tcb_parsers::release_checker_core::lemma_forbidden_axioms_never_permitted",
    "lib::tcb_parsers::release_checker_core::validate_option_b_cutover_admission",
    "lib::tcb_parsers::release_checker_core::validate_pinned_toolchain_custody",
    "lib::tcb_parsers::release_checker_core::validate_triple_kernel_quorum",
    "lib::tcb_parsers::release_checker_core::validate_verified_stack_bound_mint",
    "lib::tcb_parsers::seccomp_cbpf_core::build_sandbox_denylist_seccomp_cbpf",
    "lib::tcb_parsers::seccomp_cbpf_core::build_sandbox_denylist_seccomp_cbpf_bytes",
    "lib::tcb_parsers::seccomp_cbpf_core::build_strict_allowlist_seccomp_cbpf",
    "lib::tcb_parsers::seccomp_cbpf_core::build_strict_allowlist_seccomp_cbpf_bytes",
    "lib::tcb_parsers::seccomp_cbpf_core::encode_sock_filter",
    "lib::tcb_parsers::seccomp_cbpf_core::eval_cbpf_program",
    "lib::tcb_parsers::seccomp_cbpf_core::lemma_strict_allowlist_exact_semantics",
    "lib::tcb_parsers::seccomp_cbpf_core::lemma_strict_allowlist_kills_dangerous_syscalls",
    "lib::tcb_parsers::seccomp_cbpf_core::lemma_strict_allowlist_prog_valid",
    "lib::tcb_parsers::seccomp_cbpf_core::validate_cbpf_program_bounds",
    "lib::tcb_parsers::strict_json_core::check_json_depth",
    "lib::tcb_parsers::strict_json_core::check_json_eof",
    "lib::tcb_parsers::strict_json_core::check_no_duplicate_key_spans",
    "lib::tcb_parsers::strict_json_core::decode_hex_nibble",
    "lib::tcb_parsers::strict_json_core::is_json_ws",
    "lib::tcb_parsers::strict_json_core::json_spans_equal",
    "lib::tcb_parsers::strict_json_core::lemma_json_ws_disjoint_from_delimiters",
    "lib::tcb_parsers::strict_json_core::lemma_leading_zero_rejected",
    "lib::tcb_parsers::strict_json_core::parse_hex4_at",
    "lib::tcb_parsers::strict_json_core::parse_strict_u64_decimal",
    "lib::tcb_parsers::strict_json_core::scan_json_int_token",
    "lib::tcb_parsers::strict_json_core::scan_json_string_end",
    "lib::tcb_parsers::strict_json_core::skip_json_ws",
    "lib::tcb_parsers::strict_json_core::validate_json_escape_at",
    "lib::tcb_parsers::strict_json_core::validate_strict_json_document",
    "lib::tcb_parsers::strict_json_core::validate_utf8_char_at",
    "lib::tcb_parsers::wasm_interp_core::check_guarded_i32_wrap_i64_ops",
    "lib::tcb_parsers::wasm_interp_core::check_import_allowed_core",
    "lib::tcb_parsers::wasm_interp_core::checked_linear_mem_ea",
    "lib::tcb_parsers::wasm_interp_core::decode_sleb128_i32_core",
    "lib::tcb_parsers::wasm_interp_core::decode_sleb128_i64_core",
    "lib::tcb_parsers::wasm_interp_core::decode_uleb128_u32_core",
    "lib::tcb_parsers::wasm_interp_core::decode_wasm_body_ops",
    "lib::tcb_parsers::wasm_interp_core::exec_wasm_ops_bounded",
    "lib::tcb_parsers::wasm_interp_core::find_exported_func_core",
    "lib::tcb_parsers::wasm_interp_core::init_func_locals_from_body",
    "lib::tcb_parsers::wasm_interp_core::lemma_deny_all_rejects_every_import",
    "lib::tcb_parsers::wasm_interp_core::lemma_import_allowlist_forbids_all_host_funcs",
    "lib::tcb_parsers::wasm_interp_core::lemma_mem_in_bounds_exact_no_wrap",
    "lib::tcb_parsers::wasm_interp_core::lemma_mem_limits_4gib_ceiling",
    "lib::tcb_parsers::wasm_interp_core::lookup_code_body_span_core",
    "lib::tcb_parsers::wasm_interp_core::skip_code_body_locals_prefix",
    "lib::tcb_parsers::wasm_interp_core::validate_wasm_module_core",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_load_u16",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_load_u32",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_load_u64",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_load_u8",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_store_u16",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_store_u32",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_store_u64",
    "lib::tcb_parsers::wasm_interp_core::wasm_mem_store_u8",
    "lib::unit_proofs_elf::m01::witness_elf64_header_and_le_readers_edge_cases",
    "lib::unit_proofs_elf::m02::witness_elf64_pt_load_geometry_pvh_containment_and_hashes",
    "lib::unit_proofs_elf::m03::witness_interval_math_merge_canonical_containment_and_monotonic_gate",
    "lib::unit_proofs_elf::m04::witness_extent_math_loop_extents_stack_arena_and_three_region_geometry",
    "lib::unit_proofs_elf::m05::witness_wx_hotswap_core_state_machine_disjointness_and_fail_closed_controls",
    "lib::unit_proofs_elf::m06::witness_dag_scc_core_ind_block_quot_str_seg_and_struct_proj",
    "lib::unit_proofs_elf::m07::witness_bound_dominance_core_affine_unbounded_overflow_and_siblings",
    "lib::unit_proofs_elf::m08::witness_elf64_static_pvh_shdr_dynamic_carrier_admission_and_store_dep_checks",
    "lib::unit_proofs_elf::m09::witness_pqc_lms_core_fips202_kats_lms_hss_roundtrip_and_negative_controls",
    "lib::unit_proofs_elf::m10::witness_nssa_merkle_core_nesting_def_init_and_injective_header_framing",
    "lib::unit_proofs_elf::m11::witness_receipt_admit_core_non_promotion_spec_join_claim_join_and_bound_non_forgery",
    "lib::unit_proofs_elf::m12::witness_lean_kernel_level_core_algebra_prop_guard_fuel_and_delta_non_shadowing",
    "lib::unit_proofs_elf::m13::witness_lean_kernel_arena_core_hashcons_debruijn_memo_and_capacity",
    "lib::unit_proofs_elf::m14::witness_lean_kernel_arena_core_open_addressing_injectivity_and_probe_cap",
    "lib::unit_proofs_elf::m15::witness_lean_kernel_whnf_core_reduction_guards_and_def_eq_soundness",
    "lib::unit_proofs_elf::m16::witness_lean_kernel_ind_core_typing_positivity_nested_literals_and_axioms",
    "lib::unit_proofs_elf::m17::witness_blake3_core_matches_lean_kats_official_vectors_and_domain_framing",
    "lib::unit_proofs_elf::m18::witness_optb_stmt_core_binding_linked_companion_refusal_dag_acyclicity_and_axioms",
    "lib::unit_proofs_elf::m19::witness_meta_audit_core_lean_rust_cfg_evasion_and_dogfood_controls",
    "lib::unit_proofs_elf::m19_lean::witness_meta_audit_lean_part",
    "lib::unit_proofs_elf::m20::witness_vc_cert_checker_core_soundness_and_forged_cert_negative_controls",
    "lib::unit_proofs_elf::m21::witness_tcb_parsers_strict_json_and_export_dag_cores",
    "lib::unit_proofs_elf::m22::witness_tcb_parsers_nssa_and_refine_type_id_early_cutoff",
    "lib::unit_proofs_elf::m23::witness_tcb_parsers_staging_seccomp_cbpf_and_release_checker_cores",
    "lib::unit_proofs_elf::m24::witness_pass3_p0_cic_app_const_foralle_reject_forgeries_fail_closed",
    "lib::unit_proofs_elf::m25::witness_pass3_p1_verify_export_delta_driver_enforces_summary_bijection",
    "lib::unit_proofs_elf::m26::witness_high2_forged_rec_decl_rejected_unless_rules_verified_and_parent_ind_present",
    "lib::unit_proofs_elf::m27::witness_aarch64_rejects_unaligned_body_len_and_code_len",
    "lib::unit_proofs_elf::m28::witness_enforces_64_mib_max_file_bytes_and_gt_256_contract_id_uniqueness",
    "lib::unit_proofs_elf::m29::witness_blake3_nostd_matches_official_test_vectors",
    "lib::unit_proofs_elf::m30::witness_proof_only_refactor_hits_early_cutoff_and_reuses_signed_npkg",
    "lib::unit_proofs_elf::m31::witness_single_byte_text_or_manifest_mutation_forces_lms_ceremony",
    "lib::unit_proofs_elf::m32::witness_fail_closed_on_tampered_or_zero_digests_and_empty_inputs",
    "lib::unit_proofs_elf::m33::witness_defense_in_depth_internal_invalid_slot_rejected",
    "lib::unit_proofs_elf::m34::witness_wx_mark_tlb_flushed_checked_enforces_witness_len_and_hash_parity",
    "lib::unit_proofs_elf::m35::witness_pass3_p0_meta_audit_catches_cfg_attr_allow_standalone_axiom_and_raw_idents",
    "lib::unit_proofs_elf::m36::witness_pass3_p1_nssa_rejects_deep_else_if_chain_and_nested_trailing_tokens",
    "lib::unit_proofs_elf::m37::witness_pass3_p1_strict_json_rejects_257_keys_and_escaped_duplicate_keys",
    "lib::unit_proofs_elf::m38::witness_pass3_p1_wasm_rejects_stack_stealing_br_wrong_block_type_and_mixed_select",
    "lib::unit_proofs_elf::m39::witness_pass3_p1_wasm_module_rejects_bad_utf8_dup_exports_and_undeclared_mem_ops",
    "lib::unit_proofs_pcc::witness_admission_core_full_witness_leakage_coherence",
    "lib::unit_proofs_pcc::witness_admission_core_policy_leakage_and_checked_bounds",
    "lib::unit_proofs_pcc::witness_boot_attest_authority_refuses_in_guest_self_measurement_fail_closed",
    "lib::unit_proofs_pcc::witness_boot_attest_core_rejects_in_guest_diagnostic_for_release_gate",
    "lib::unit_proofs_pcc::witness_cafs_geometry_validation_overlap_rejection_and_crash_safe_append",
    "lib::unit_proofs_pcc::witness_canonical_encode_core_roundtrip_and_pair_injectivity",
    "lib::unit_proofs_pcc::witness_cap_arena_attenuation_and_disjoint_wx_arenas",
    "lib::unit_proofs_pcc::witness_cap_arena_generational_handles_delegation_and_scheme_registry",
    "lib::unit_proofs_pcc::witness_cap_arena_unknown_flags_wx_revoke_and_scheme_consistency",
    "lib::unit_proofs_pcc::witness_ceremony_journal_core_forward_burn_and_anti_reuse_rejection",
    "lib::unit_proofs_pcc::witness_daemon_shell_trace_core_all_five_daemons_crash_safe_and_negatives",
    "lib::unit_proofs_pcc::witness_dossier_gate_core_mutation_kill_and_sparse_grade_subsumption",
    "lib::unit_proofs_pcc::witness_egress_core_path_normalization_sensitive_paths_and_url_authority",
    "lib::unit_proofs_pcc::witness_elf64_loader_rejects_header_phoff_overlap_and_zero_len_query",
    "lib::unit_proofs_pcc::witness_execd_slot_core_recovery_integrity_monotone_generation_and_budget_conservation",
    "lib::unit_proofs_pcc::witness_firewall_http_core_rejects_duplicate_headers_rebinding_and_enforces_bearer_and_admit",
    "lib::unit_proofs_pcc::witness_gossip_peer_core_seed_immutability_and_stream_byte_quota_conservation",
    "lib::unit_proofs_pcc::witness_hss_state_core_monotonic_anti_reuse_journal_and_child_cache",
    "lib::unit_proofs_pcc::witness_linear_ring_positional_ownership_and_invalid_state_fail_closed",
    "lib::unit_proofs_pcc::witness_linear_ring_wraparound_produce_consume_and_ownership_conservation",
    "lib::unit_proofs_pcc::witness_linked_window_core_placement_stack_and_step_sum",
    "lib::unit_proofs_pcc::witness_mesh_proto_header_roundtrip_validation_and_delegation",
    "lib::unit_proofs_pcc::witness_nld1_nfat_core_framing_geometry_and_negative_controls",
    "lib::unit_proofs_pcc::witness_nld1_rejects_excessive_base_decl_count",
    "lib::unit_proofs_pcc::witness_npkg_header_core_file_geometry_and_v2_slices",
    "lib::unit_proofs_pcc::witness_sip_loader_admission_wx_disjointness_and_conflicts",
    "lib::unit_proofs_pcc::witness_sip_loader_hotswap_subsumption_and_split_brain_rejection",
    "lib::unit_proofs_pcc::witness_store_link_core_cas_dag_trampolines_base_table_and_hotswap_subsumption",
    "lib::unit_proofs_pcc::witness_store_link_core_page_rounding_wraparound_and_runtime_fail_closed",
    "lib::unit_proofs_pcc::witness_wx_hotswap_core_forged_slot_geometry_rejected_on_seal_flush_and_exec",
    "lib::unit_proofs_pvh::witness_audit_remediation_recursive_pt_user_bit_malformed_xen_slack_and_ro_pt",
    "lib::unit_proofs_pvh::witness_negative_cross_pml4_alias_note_malformed_bss_rx_and_rela_section_rejected",
    "lib::unit_proofs_pvh::witness_negative_entry_mismatch_and_dynamic_elf_rejected",
    "lib::unit_proofs_pvh::witness_negative_guard_page_mapped_4k_and_2m_rejected",
    "lib::unit_proofs_pvh::witness_negative_missing_and_duplicate_xen_note_rejected",
    "lib::unit_proofs_pvh::witness_negative_reserved_bits_1gib_non_file_backed_and_upper_nx_rejected",
    "lib::unit_proofs_pvh::witness_negative_static_pvh_boot_layout_descriptors_rejected",
    "lib::unit_proofs_pvh::witness_negative_writable_aliases_4k_and_2m_and_wx_leaf_rejected",
    "lib::unit_proofs_pvh::witness_positive_effective_permissions_upper_ro_restricts_leaf_rw",
    "lib::unit_proofs_pvh::witness_positive_non_xen_padded_note_before_xen_note_passes",
    "lib::unit_proofs_pvh::witness_positive_r5_fixture_passes_with_exact_facts",
    "lib::unit_proofs_pvh::witness_positive_static_pvh_r5_boot_layout_matches_legacy_audit",
    "lib::unit_proofs_pvh::witness_positive_static_pvh_shifted_composed_layout_with_8_intervals_and_tamper_controls",
    "lib::unit_proofs_pvh::witness_r5_composed_boot_layout_is_valid_and_audits_exact_pvh_elf",
];

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn verify_pinned_closure() -> Result<(), String> {
    if env::var_os("VERUS_BIN").is_some() {
        return Err(
            "ERROR [E_VERUS_UNPINNED_OVERRIDE_FORBIDDEN]: VERUS_BIN env override is forbidden in \
             release mode; pass --allow-unpinned-verus for unpinned diagnostics only"
                .to_string(),
        );
    }
    if env::var_os("VERUS_Z3_PATH").is_some() {
        return Err(
            "ERROR [E_VERUS_UNPINNED_OVERRIDE_FORBIDDEN]: VERUS_Z3_PATH env override is forbidden \
             in release mode; pass --allow-unpinned-verus for unpinned diagnostics only"
                .to_string(),
        );
    }

    for &(artifact, expected_sha) in PINNED_CLOSURE_SHA256 {
        let p = Path::new(artifact);
        if fs::File::open(p).is_err() {
            return Err(format!(
                "ERROR [E_VERUS_CLOSURE_MISSING]: missing pinned closure artifact: {artifact}"
            ));
        }
        let resolved = fs::canonicalize(p).map_err(|e| {
            format!("ERROR [E_VERUS_CLOSURE_UNANCHORED]: failed to resolve '{artifact}': {e}")
        })?;
        let resolved_str = resolved.to_string_lossy();
        if !resolved_str.starts_with("/nix/store/") || !resolved.is_file() {
            return Err(format!(
                "ERROR [E_VERUS_CLOSURE_UNANCHORED]: closure artifact '{artifact}' resolved outside /nix/store/ ('{resolved_str}')"
            ));
        }
        let actual_sha = util::sha256_file_hex(&resolved)?;
        if actual_sha != expected_sha {
            return Err(format!(
                "ERROR [E_VERUS_CLOSURE_SHA256_MISMATCH]: {artifact}: expected {expected_sha}, got {actual_sha}"
            ));
        }
    }

    let exec_bins = [
        PathBuf::from(PINNED_VERUS_BIN),
        Path::new(PINNED_VERUS_LIBEXEC).join("verus"),
        Path::new(PINNED_VERUS_LIBEXEC).join("rust_verify"),
        Path::new(PINNED_VERUS_LIBEXEC).join("z3"),
    ];
    if !exec_bins.iter().all(|b| is_executable_file(b)) {
        return Err(
            "ERROR [E_VERUS_CLOSURE_NOT_EXECUTABLE]: pinned Verus closure binaries are not executable"
                .to_string(),
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Static Anti-Cheat Token Scanner (zero grep/Python)
// ---------------------------------------------------------------------------

const FORBIDDEN_WORDS: &[&str] = &[
    "assume",
    "admit",
    "external_body",
    "assume_specification",
    "external_fn_specification",
    "external_type_specification",
    "external",
    "unsafe",
    "macro_rules",
    "include",
];

fn match_literal(chars: &[char], pos: usize, lit: &str) -> Option<usize> {
    let mut i = pos;
    for expected in lit.chars() {
        if i >= chars.len() || chars[i] != expected {
            return None;
        }
        i += 1;
    }
    Some(i)
}

fn match_word(chars: &[char], pos: usize, word: &str) -> Option<usize> {
    if pos > 0 && is_ident_cont(chars[pos - 1]) {
        return None;
    }
    let end = match_literal(chars, pos, word)?;
    if end < chars.len() && is_ident_cont(chars[end]) {
        return None;
    }
    Some(end)
}

fn skip_ws(chars: &[char], mut pos: usize) -> usize {
    while pos < chars.len() && chars[pos].is_whitespace() {
        pos += 1;
    }
    pos
}

fn line_has_forbidden_token(line: &str) -> Option<String> {
    let chars: Vec<char> = line.chars().collect();
    let n = chars.len();
    let mut i = 0usize;
    while i < n {
        // 1. Standalone forbidden identifier words
        if is_ident_start(chars[i]) && (i == 0 || !is_ident_cont(chars[i - 1])) {
            let mut end = i + 1;
            while end < n && is_ident_cont(chars[end]) {
                end += 1;
            }
            let word: String = chars[i..end].iter().collect();
            if FORBIDDEN_WORDS.contains(&word.as_str()) {
                return Some(word);
            }
            // `verifier::axiom\b`
            if word == "verifier" && match_literal(&chars, end, "::").is_some() {
                if match_word(&chars, end + 2, "axiom").is_some() {
                    return Some("verifier::axiom".to_string());
                }
            }
            // `\baxiom\s+(?:(?:proof|broadcast)\s+)?fn\b`
            if word == "axiom" {
                let p1 = skip_ws(&chars, end);
                if p1 > end {
                    if match_word(&chars, p1, "fn").is_some() {
                        return Some("axiom fn".to_string());
                    }
                    if let Some(after_mod) = match_word(&chars, p1, "proof")
                        .or_else(|| match_word(&chars, p1, "broadcast"))
                    {
                        let p2 = skip_ws(&chars, after_mod);
                        if p2 > after_mod && match_word(&chars, p2, "fn").is_some() {
                            return Some("axiom proof/broadcast fn".to_string());
                        }
                    }
                }
            }
            i = end;
            continue;
        }
        // 2. `#!?\[\s*(allow|expect)\b`
        if chars[i] == '#' {
            let mut p = i + 1;
            if p < n && chars[p] == '!' {
                p += 1;
            }
            if p < n && chars[p] == '[' {
                let p2 = skip_ws(&chars, p + 1);
                if match_word(&chars, p2, "allow").is_some() {
                    return Some("#[allow]".to_string());
                }
                if match_word(&chars, p2, "expect").is_some() {
                    return Some("#[expect]".to_string());
                }
            }
        }
        i += 1;
    }
    None
}

fn check_forbidden_tokens(rs_files: &[PathBuf]) -> Result<(), String> {
    for path in rs_files {
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let stripped = verus_pins::strip_comments_and_strings(&raw);
        for (idx, line) in stripped.lines().enumerate() {
            if let Some(tok) = line_has_forbidden_token(line) {
                return Err(format!(
                    "{}:{}:{}\nERROR [E_VERUS_FORBIDDEN_TOKEN]: forbidden Verus bypass / axiom / unsafe / macro_rules / include / #[allow] / #[expect] token `{tok}` found in {}",
                    path.display(),
                    idx + 1,
                    line,
                    path.display()
                ));
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Module-List Parity & Recursive Boolean `#[cfg(...)]` Audit
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum CfgExpr {
    Ghost,
    Test,
    Atom(String),
    Not(Box<CfgExpr>),
    All(Vec<CfgExpr>),
    Any(Vec<CfgExpr>),
}

fn tokenize_cfg(expr: &str) -> Option<Vec<String>> {
    let chars: Vec<char> = expr.chars().collect();
    let n = chars.len();
    let mut tokens = Vec::new();
    let mut pos = 0usize;
    while pos < n {
        if chars[pos].is_whitespace() {
            pos += 1;
            continue;
        }
        match chars[pos] {
            '(' | ')' | ',' | '=' => {
                tokens.push(chars[pos].to_string());
                pos += 1;
            }
            '"' => {
                let start = pos;
                pos += 1;
                while pos < n && chars[pos] != '"' {
                    pos += 1;
                }
                if pos >= n {
                    return None;
                }
                pos += 1;
                tokens.push(chars[start..pos].iter().collect());
            }
            c if is_ident_start(c) => {
                let start = pos;
                pos += 1;
                while pos < n && (is_ident_cont(chars[pos]) || chars[pos] == ':') {
                    pos += 1;
                }
                tokens.push(chars[start..pos].iter().collect());
            }
            _ => return None,
        }
    }
    Some(tokens)
}

fn parse_cfg_expr(tokens: &[String], mut idx: usize) -> Option<(CfgExpr, usize)> {
    if idx >= tokens.len() {
        return None;
    }
    let name = tokens[idx].as_str();
    if matches!(name, "(" | ")" | "," | "=") {
        return None;
    }
    idx += 1;
    if idx < tokens.len() && tokens[idx] == "(" {
        idx += 1;
        let mut args = Vec::new();
        while idx < tokens.len() && tokens[idx] != ")" {
            let (sub, next_idx) = parse_cfg_expr(tokens, idx)?;
            args.push(sub);
            idx = next_idx;
            if idx < tokens.len() && tokens[idx] == "," {
                idx += 1;
            }
        }
        if idx >= tokens.len() || tokens[idx] != ")" {
            return None;
        }
        idx += 1;
        return match name {
            "not" => {
                if args.len() != 1 {
                    None
                } else {
                    Some((CfgExpr::Not(Box::new(args.remove(0))), idx))
                }
            }
            "all" => Some((CfgExpr::All(args), idx)),
            "any" => Some((CfgExpr::Any(args), idx)),
            _ => Some((CfgExpr::Atom(format!("{name}(...)")), idx)),
        };
    }
    if idx + 1 < tokens.len() && tokens[idx] == "=" {
        let val = &tokens[idx + 1];
        idx += 2;
        return Some((CfgExpr::Atom(format!("{name}={val}")), idx));
    }
    match name {
        "verus_keep_ghost" => Some((CfgExpr::Ghost, idx)),
        "test" => Some((CfgExpr::Test, idx)),
        _ => Some((CfgExpr::Atom(name.to_string()), idx)),
    }
}

fn collect_cfg_atoms(node: &CfgExpr, atoms: &mut BTreeSet<String>) {
    match node {
        CfgExpr::Atom(name) => {
            atoms.insert(name.clone());
        }
        CfgExpr::Not(inner) => collect_cfg_atoms(inner, atoms),
        CfgExpr::All(children) | CfgExpr::Any(children) => {
            for ch in children {
                collect_cfg_atoms(ch, atoms);
            }
        }
        CfgExpr::Ghost | CfgExpr::Test => {}
    }
}

fn eval_cfg(node: &CfgExpr, ghost: bool, is_test: bool, env_map: &BTreeMap<&str, bool>) -> bool {
    match node {
        CfgExpr::Ghost => ghost,
        CfgExpr::Test => is_test,
        CfgExpr::Atom(name) => *env_map.get(name.as_str()).unwrap_or(&false),
        CfgExpr::Not(inner) => !eval_cfg(inner, ghost, is_test, env_map),
        CfgExpr::All(children) => children
            .iter()
            .all(|ch| eval_cfg(ch, ghost, is_test, env_map)),
        CfgExpr::Any(children) => children
            .iter()
            .any(|ch| eval_cfg(ch, ghost, is_test, env_map)),
    }
}

pub fn cfg_predicate_bypasses_verus(pred_str: &str) -> bool {
    if !pred_str.contains("verus_keep_ghost") {
        return false;
    }
    let Some(tokens) = tokenize_cfg(pred_str) else {
        return true; // fail closed
    };
    if tokens.is_empty() {
        return true;
    }
    let Some((node, end_idx)) = parse_cfg_expr(&tokens, 0) else {
        return true; // fail closed on unparseable cfg mentioning verus_keep_ghost
    };
    if end_idx != tokens.len() {
        return true;
    }
    let mut atoms = BTreeSet::new();
    collect_cfg_atoms(&node, &mut atoms);
    if atoms.len() > 12 {
        return true;
    }
    let atom_list: Vec<String> = atoms.into_iter().collect();
    let combinations = 1usize << atom_list.len();
    for mask in 0..combinations {
        let mut env_map = BTreeMap::new();
        for (bit, name) in atom_list.iter().enumerate() {
            env_map.insert(name.as_str(), ((mask >> bit) & 1) != 0);
        }
        if eval_cfg(&node, false, false, &env_map) && !eval_cfg(&node, true, false, &env_map) {
            return true;
        }
    }
    false
}

fn blank_span_preserving_newlines(chars: &mut [char], start: usize, end: usize) {
    let hi = end.min(chars.len());
    for c in &mut chars[start..hi] {
        if *c != '\n' {
            *c = ' ';
        }
    }
}

/// Blank `#[cfg(not(verus_keep_ghost))] pub use noble_pcc_elf_core::{...};` in `chars`.
fn blank_allowed_reexport(chars: &mut [char]) {
    let n = chars.len();
    let mut i = 0usize;
    while i < n {
        if let Some(p) = match_literal(chars, i, "#[cfg(") {
            let p = skip_ws(chars, p);
            if let Some(p) = match_word(chars, p, "not") {
                let p = skip_ws(chars, p);
                if p < n && chars[p] == '(' {
                    let p = skip_ws(chars, p + 1);
                    if let Some(p) = match_word(chars, p, "verus_keep_ghost") {
                        let p = skip_ws(chars, p);
                        if p < n && chars[p] == ')' {
                            let p = skip_ws(chars, p + 1);
                            if p < n && chars[p] == ')' {
                                let p = skip_ws(chars, p + 1);
                                if p < n && chars[p] == ']' {
                                    let p = skip_ws(chars, p + 1);
                                    if let Some(p) = match_word(chars, p, "pub") {
                                        let p = skip_ws(chars, p);
                                        if let Some(p) = match_word(chars, p, "use") {
                                            let p = skip_ws(chars, p);
                                            if let Some(p) =
                                                match_literal(chars, p, "noble_pcc_elf_core::{")
                                            {
                                                let mut q = p;
                                                while q < n && chars[q] != '}' {
                                                    q += 1;
                                                }
                                                if q < n && chars[q] == '}' {
                                                    let s = skip_ws(chars, q + 1);
                                                    if s < n && chars[s] == ';' {
                                                        blank_span_preserving_newlines(
                                                            chars,
                                                            i,
                                                            s + 1,
                                                        );
                                                        i = s + 1;
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
}

/// Match `#[cfg(verus_keep_ghost)] #[path = "..."] pub mod <name>;` starting at `i`.
/// Returns `Some((path_str, mod_name, end_exclusive))`.
fn match_verus_path_mod(chars: &[char], i: usize) -> Option<(String, String, usize)> {
    let n = chars.len();
    let p = match_literal(chars, i, "#[cfg(")?;
    let p = skip_ws(chars, p);
    let p = match_word(chars, p, "verus_keep_ghost")?;
    let p = skip_ws(chars, p);
    if p >= n || chars[p] != ')' {
        return None;
    }
    let p = skip_ws(chars, p + 1);
    if p >= n || chars[p] != ']' {
        return None;
    }
    let p = skip_ws(chars, p + 1);
    let p = match_literal(chars, p, "#[")?;
    let p = skip_ws(chars, p);
    let p = match_word(chars, p, "path")?;
    let p = skip_ws(chars, p);
    if p >= n || chars[p] != '=' {
        return None;
    }
    let p = skip_ws(chars, p + 1);
    if p >= n || chars[p] != '"' {
        return None;
    }
    let path_start = p + 1;
    let mut path_end = path_start;
    while path_end < n && chars[path_end] != '"' {
        path_end += 1;
    }
    if path_end >= n {
        return None;
    }
    let p = skip_ws(chars, path_end + 1);
    if p >= n || chars[p] != ']' {
        return None;
    }
    let p = skip_ws(chars, p + 1);
    let p = match_word(chars, p, "pub")?;
    let p_mod = skip_ws(chars, p);
    if p_mod == p {
        return None;
    }
    let p = match_word(chars, p_mod, "mod")?;
    let name_start = skip_ws(chars, p);
    if name_start == p {
        return None;
    }
    let mut name_end = name_start;
    while name_end < n && is_ident_cont(chars[name_end]) {
        name_end += 1;
    }
    if name_end == name_start {
        return None;
    }
    let semi = skip_ws(chars, name_end);
    if semi >= n || chars[semi] != ';' {
        return None;
    }
    let path_str: String = chars[path_start..path_end].iter().collect();
    let mod_name: String = chars[name_start..name_end].iter().collect();
    Some((path_str, mod_name, semi + 1))
}

/// Blank exact `#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/<m>.rs"] pub mod <m>;`
/// (or `../../noble-pcc-elf-core/src/<m>/mod.rs` for directory modules) items.
fn blank_allowed_path_mods(chars: &mut [char]) {
    let n = chars.len();
    let mut i = 0usize;
    while i < n {
        if let Some((path_str, mod_name, end)) = match_verus_path_mod(chars, i) {
            let expected_file = format!("../../noble-pcc-elf-core/src/{mod_name}.rs");
            let expected_dir = format!("../../noble-pcc-elf-core/src/{mod_name}/mod.rs");
            if path_str == expected_file || path_str == expected_dir {
                blank_span_preserving_newlines(chars, i, end);
                i = end;
                continue;
            }
        }
        i += 1;
    }
}

/// Blank exact unconditional `#[path = "<expected_path>"] pub mod <expected_mod>;` declarations
/// inside `crates/noble-pcc-elf-core/src/` (used solely so Verus `#[path]` mirroring in
/// `noble-pcc-core/src/lib.rs` resolves the exact same submodule files as `rustc`).
fn blank_allowed_unconditional_child_path_mod(
    chars: &mut [char],
    expected_path: &str,
    expected_mod: &str,
) {
    let n = chars.len();
    let mut i = 0usize;
    while i < n {
        if let Some(p) = match_literal(chars, i, "#[") {
            let p = skip_ws(chars, p);
            if let Some(p) = match_word(chars, p, "path") {
                let p = skip_ws(chars, p);
                if p < n && chars[p] == '=' {
                    let p = skip_ws(chars, p + 1);
                    if p < n && chars[p] == '"' {
                        let path_start = p + 1;
                        let mut path_end = path_start;
                        while path_end < n && chars[path_end] != '"' {
                            path_end += 1;
                        }
                        if path_end < n {
                            let p = skip_ws(chars, path_end + 1);
                            if p < n && chars[p] == ']' {
                                let p = skip_ws(chars, p + 1);
                                if let Some(p) = match_word(chars, p, "pub") {
                                    let p_mod = skip_ws(chars, p);
                                    if p_mod > p {
                                        if let Some(p) = match_word(chars, p_mod, "mod") {
                                            let name_start = skip_ws(chars, p);
                                            if name_start > p {
                                                let mut name_end = name_start;
                                                while name_end < n && is_ident_cont(chars[name_end])
                                                {
                                                    name_end += 1;
                                                }
                                                let semi = skip_ws(chars, name_end);
                                                if name_end > name_start
                                                    && semi < n
                                                    && chars[semi] == ';'
                                                {
                                                    let path_str: String = chars
                                                        [path_start..path_end]
                                                        .iter()
                                                        .collect();
                                                    let mod_name: String = chars
                                                        [name_start..name_end]
                                                        .iter()
                                                        .collect();
                                                    if path_str == expected_path
                                                        && mod_name == expected_mod
                                                    {
                                                        blank_span_preserving_newlines(
                                                            chars,
                                                            i,
                                                            semi + 1,
                                                        );
                                                        i = semi + 1;
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
}

/// Find `#!?\[\s*path\s*=` or `\bcfg_attr\s*\([^)]*,\s*path\s*=` in `chars`.
fn find_forbidden_path_redirect(chars: &[char]) -> Option<usize> {
    let n = chars.len();
    let mut i = 0usize;
    while i < n {
        if chars[i] == '#' {
            let mut p = i + 1;
            if p < n && chars[p] == '!' {
                p += 1;
            }
            if p < n && chars[p] == '[' {
                let p = skip_ws(chars, p + 1);
                if let Some(after_path) = match_word(chars, p, "path") {
                    let eq = skip_ws(chars, after_path);
                    if eq < n && chars[eq] == '=' {
                        return Some(i);
                    }
                }
            }
        }
        if let Some(after_ca) = match_word(chars, i, "cfg_attr") {
            let open = skip_ws(chars, after_ca);
            if open < n && chars[open] == '(' {
                let mut q = open + 1;
                while q < n && chars[q] != ')' {
                    if chars[q] == ',' {
                        let p = skip_ws(chars, q + 1);
                        if let Some(after_path) = match_word(chars, p, "path") {
                            let eq = skip_ws(chars, after_path);
                            if eq < n && chars[eq] == '=' {
                                return Some(i);
                            }
                        }
                    }
                    q += 1;
                }
            }
        }
        i += 1;
    }
    None
}

enum CfgOpenKind {
    Cfg,
    CfgAttr { is_inner: bool },
    CfgMacro,
}

fn split_cfg_attr_top_level_commas(inner: &str) -> Result<Vec<String>, String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut depth = 0isize;
    for ch in inner.chars() {
        match ch {
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' => {
                depth -= 1;
                if depth < 0 {
                    return Err("unbalanced closing delimiter in `cfg_attr(...)`".to_string());
                }
                cur.push(ch);
            }
            ',' if depth == 0 => {
                parts.push(cur);
                cur = String::new();
            }
            _ => cur.push(ch),
        }
    }
    if depth != 0 {
        return Err("unbalanced opening delimiter in `cfg_attr(...)`".to_string());
    }
    if !cur.trim().is_empty() {
        parts.push(cur);
    }
    Ok(parts)
}

fn is_allowed_cfg_attr_payload_str(payload: &str, is_crate_root_inner: bool) -> bool {
    let trimmed = payload.trim();
    if trimmed == "verus_verify" {
        return true;
    }
    if let Some(rest) = trimmed.strip_prefix("verus_spec") {
        let rest_t = rest.trim();
        if rest_t.starts_with('(') && rest_t.ends_with(')') {
            let chars: Vec<char> = rest_t.chars().collect();
            if let Ok(close_idx) = find_matching_delim(&chars, 0, '(', ')') {
                return close_idx + 1 == chars.len();
            }
        }
        return false;
    }
    if is_crate_root_inner {
        if let Some(rest) = trimmed.strip_prefix("feature") {
            let rest_t = rest.trim();
            if let Some(inner) = rest_t.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
                return inner.trim() == "proc_macro_hygiene";
            }
        }
    }
    false
}

/// Strictly enforce the `#[cfg_attr(...)]` allowlist in verified TCB crates:
/// ONLY `verus_verify` and `verus_spec(...)` under exact `verus_keep_ghost`, plus
/// `#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]` on crate roots.
/// Rejects `cfg`, `cfg_attr`, `path`, `allow`, `expect`, and any other payload or predicate.
pub fn audit_cfg_attr_inner(inner: &str, is_crate_root_inner: bool) -> Result<(), String> {
    let parts = split_cfg_attr_top_level_commas(inner)?;
    if parts.len() < 2 {
        return Err("malformed `cfg_attr(...)` missing predicate or payload".to_string());
    }
    let pred = parts[0].trim();
    if pred != "verus_keep_ghost" {
        return Err(format!(
            "forbidden `cfg_attr` predicate `{pred}`: only exact `verus_keep_ghost` is allowlisted"
        ));
    }
    for payload in &parts[1..] {
        if !is_allowed_cfg_attr_payload_str(payload, is_crate_root_inner) {
            return Err(format!(
                "forbidden `cfg_attr` payload `{}`: only `verus_verify` and `verus_spec(...)` (plus `#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]` on crate roots) are allowlisted",
                payload.trim()
            ));
        }
    }
    Ok(())
}

/// Find all `#!?\[\s*(cfg_attr|cfg)\s*\(` and `\bcfg\s*!\s*\(` occurrences.
/// Returns `(start_pos, open_paren_pos, kind)`.
fn find_cfg_openings(chars: &[char]) -> Vec<(usize, usize, CfgOpenKind)> {
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < n {
        if chars[i] == '#' {
            let mut p = skip_ws(chars, i + 1);
            let mut is_inner = false;
            if p < n && chars[p] == '!' {
                is_inner = true;
                p = skip_ws(chars, p + 1);
            }
            if p < n && chars[p] == '[' {
                let p = skip_ws(chars, p + 1);
                if let Some(after) = match_word(chars, p, "cfg_attr") {
                    let open = skip_ws(chars, after);
                    if open < n && chars[open] == '(' {
                        out.push((i, open, CfgOpenKind::CfgAttr { is_inner }));
                        i = open + 1;
                        continue;
                    }
                } else if let Some(after) = match_word(chars, p, "cfg") {
                    let open = skip_ws(chars, after);
                    if open < n && chars[open] == '(' {
                        out.push((i, open, CfgOpenKind::Cfg));
                        i = open + 1;
                        continue;
                    }
                }
            }
        }
        if let Some(after) = match_word(chars, i, "cfg") {
            let bang = skip_ws(chars, after);
            if bang < n && chars[bang] == '!' {
                let open = skip_ws(chars, bang + 1);
                if open < n && chars[open] == '(' {
                    out.push((i, open, CfgOpenKind::CfgMacro));
                    i = open + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

pub fn audit_cfg_rules_in_stripped_source(
    stripped: &[char],
    is_crate_root: bool,
    display_path: &str,
) -> Result<(), String> {
    for (start, open_paren, kind) in find_cfg_openings(stripped) {
        let close_paren = find_matching_delim(stripped, open_paren, '(', ')')
            .unwrap_or_else(|_| stripped.len().saturating_sub(1));
        let inner: String = stripped[open_paren + 1..close_paren].iter().collect();
        match kind {
            CfgOpenKind::CfgAttr { is_inner } => {
                if let Err(reason) = audit_cfg_attr_inner(&inner, is_inner && is_crate_root) {
                    let line_no = stripped[..start].iter().filter(|&&c| c == '\n').count() + 1;
                    return Err(format!(
                        "ERROR [E_VERUS_CFG_BYPASS_FORBIDDEN]: {reason} at {display_path}:{line_no}"
                    ));
                }
            }
            CfgOpenKind::Cfg | CfgOpenKind::CfgMacro => {
                if cfg_predicate_bypasses_verus(&inner) {
                    let line_no = stripped[..start].iter().filter(|&&c| c == '\n').count() + 1;
                    return Err(format!(
                        "ERROR [E_VERUS_CFG_BYPASS_FORBIDDEN]: forbidden Verus-bypassing cfg predicate `{}` outside test module or noble_pcc_elf_core re-export at {display_path}:{line_no}",
                        inner.trim()
                    ));
                }
            }
        }
    }
    Ok(())
}

fn check_module_parity_and_cfg_audit(
    repo_root: &Path,
    allow_unpinned: bool,
    rs_files: &[PathBuf],
) -> Result<(), String> {
    let core_lib = normalize_path(
        &repo_root
            .join("crates")
            .join("noble-pcc-core")
            .join("src")
            .join("lib.rs"),
    );
    let elf_core_lib = normalize_path(
        &repo_root
            .join("crates")
            .join("noble-pcc-elf-core")
            .join("src")
            .join("lib.rs"),
    );

    // 1. Module-list parity check
    if !allow_unpinned && !elf_core_lib.is_file() {
        return Err(format!(
            "ERROR [E_VERUS_MODULE_PARITY]: missing {}",
            elf_core_lib.display()
        ));
    }
    if elf_core_lib.is_file() {
        let elf_raw = fs::read_to_string(&elf_core_lib)
            .map_err(|e| format!("failed to read {}: {e}", elf_core_lib.display()))?;
        let elf_src = verus_pins::strip_comments(&elf_raw);
        let mut elf_mods = BTreeSet::new();
        for line in elf_src.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix("pub") {
                let r = rest.trim_start();
                if r.len() < rest.len() {
                    if let Some(rest2) = r.strip_prefix("mod") {
                        let r2 = rest2.trim_start();
                        if r2.len() < rest2.len() {
                            if let Some(name_part) = r2.strip_suffix(';') {
                                let name = name_part.trim();
                                if !name.is_empty() && name.chars().all(is_ident_cont) {
                                    elf_mods.insert(name.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }
        if elf_mods.is_empty() {
            return Err(format!(
                "ERROR [E_VERUS_MODULE_PARITY]: no pub mod declarations found in {}",
                elf_core_lib.display()
            ));
        }

        let core_raw = fs::read_to_string(&core_lib)
            .map_err(|e| format!("failed to read {}: {e}", core_lib.display()))?;
        let core_src = verus_pins::strip_comments(&core_raw);
        let core_chars: Vec<char> = core_src.chars().collect();
        let mut wired: BTreeMap<String, String> = BTreeMap::new();
        let mut i = 0usize;
        while i < core_chars.len() {
            if let Some((path_m, mod_name, end)) = match_verus_path_mod(&core_chars, i) {
                wired.insert(mod_name, path_m);
                i = end;
                continue;
            }
            i += 1;
        }
        let elf_src_dir = repo_root
            .join("crates")
            .join("noble-pcc-elf-core")
            .join("src");
        let missing_mods: Vec<String> = elf_mods
            .into_iter()
            .filter(|m| {
                let expected_file = format!("../../noble-pcc-elf-core/src/{m}.rs");
                let expected_dir = format!("../../noble-pcc-elf-core/src/{m}/mod.rs");
                let actual = wired.get(m).map(String::as_str);
                let ok_file = actual == Some(expected_file.as_str())
                    && elf_src_dir.join(format!("{m}.rs")).is_file();
                let ok_dir = actual == Some(expected_dir.as_str())
                    && elf_src_dir.join(m).join("mod.rs").is_file();
                !(ok_file || ok_dir)
            })
            .collect();
        if !missing_mods.is_empty() {
            return Err(format!(
                "ERROR [E_VERUS_MODULE_PARITY]: noble-pcc-elf-core modules missing Verus wiring in noble-pcc-core/src/lib.rs: {missing_mods:?}"
            ));
        }
    }

    // 2. Recursive boolean `#[cfg(...)]` / `#[cfg_attr(...)]` / `cfg!(...)` audit and `#[path = "..."]` ban
    let allowed_elf_child_paths = [
        (
            normalize_path(&repo_root.join("crates/noble-pcc-elf-core/src/elf64_loader.rs")),
            "elf64_loader/riscv64.rs",
            "riscv64",
        ),
        (
            normalize_path(&repo_root.join("crates/noble-pcc-elf-core/src/npkg_header_core.rs")),
            "npkg_header_core/v3.rs",
            "v3",
        ),
        (
            normalize_path(
                &repo_root.join("crates/noble-pcc-elf-core/src/lean_kernel_ind_core.rs"),
            ),
            "lean_kernel_driver_core.rs",
            "driver",
        ),
    ];
    for path in rs_files {
        let norm_path = normalize_path(path);
        let raw = fs::read_to_string(&norm_path)
            .map_err(|e| format!("failed to read {}: {e}", norm_path.display()))?;
        let (src_no_test_s, stripped_s) = verus_pins::strip_test_modules(&raw, None)?;
        let mut src_no_test: Vec<char> = src_no_test_s.chars().collect();
        let mut stripped: Vec<char> = stripped_s.chars().collect();

        if norm_path == core_lib {
            blank_allowed_reexport(&mut stripped);
            blank_allowed_path_mods(&mut src_no_test);
            blank_allowed_path_mods(&mut stripped);
        }
        for (allowed_file, expected_path, expected_mod) in &allowed_elf_child_paths {
            if norm_path == *allowed_file {
                blank_allowed_unconditional_child_path_mod(
                    &mut src_no_test,
                    expected_path,
                    expected_mod,
                );
            }
        }

        if let Some(pos) = find_forbidden_path_redirect(&src_no_test) {
            let line_no = src_no_test[..pos].iter().filter(|&&c| c == '\n').count() + 1;
            return Err(format!(
                "ERROR [E_VERUS_PATH_REDIRECT_FORBIDDEN]: forbidden `#[path = ...]` module redirection at {}:{line_no}",
                norm_path.display()
            ));
        }

        let is_crate_root = norm_path == core_lib || norm_path == elf_core_lib;
        let display_path = norm_path.display().to_string();
        audit_cfg_rules_in_stripped_source(&stripped, is_crate_root, &display_path)?;
    }
    Ok(())
}

/// Assert 100% of top-level production `pub fn`s across all verified modules are listed in `required_funcs`.
fn check_pub_fn_completeness(repo_root: &Path, required_funcs: &[String]) -> Result<(), String> {
    let modules = verus_pins::discover_modules(repo_root)?;
    let required_set: BTreeSet<&str> = required_funcs.iter().map(String::as_str).collect();
    let mut missing = Vec::new();

    for (module, path) in &modules {
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let (_, stripped) = verus_pins::strip_test_modules(&raw, None)?;
        for line in stripped.lines() {
            // Match `^pub(?:\([^)]*\))?\s+(?:const\s+)?fn\s+(\w+)\b` (zero leading whitespace)
            if let Some(name) = match_top_level_pub_fn(line) {
                let key = format!("lib::{module}::{name}");
                if !required_set.contains(key.as_str()) {
                    missing.push(key);
                }
            }
        }
    }
    if !missing.is_empty() {
        return Err(format!(
            "ERROR [E_VERUS_PUB_FN_OMITTED]: production pub fn(s) missing from REQUIRED_FUNCS: {missing:?}"
        ));
    }
    Ok(())
}

fn match_top_level_pub_fn(line: &str) -> Option<String> {
    let chars: Vec<char> = line.chars().collect();
    let n = chars.len();
    let mut after_pub = match_word(&chars, 0, "pub")?;
    if after_pub < n && chars[after_pub] == '(' {
        after_pub += 1;
        while after_pub < n && chars[after_pub] != ')' {
            after_pub += 1;
        }
        if after_pub >= n {
            return None;
        }
        after_pub += 1;
    }
    let mut pos = skip_ws(&chars, after_pub);
    if pos == after_pub {
        return None;
    }
    if let Some(after_const) = match_word(&chars, pos, "const") {
        let next = skip_ws(&chars, after_const);
        if next > after_const {
            pos = next;
        }
    }
    let after_fn = match_word(&chars, pos, "fn")?;
    let name_start = skip_ws(&chars, after_fn);
    if name_start == after_fn {
        return None;
    }
    let mut name_end = name_start;
    while name_end < n && is_ident_cont(chars[name_end]) {
        name_end += 1;
    }
    if name_end == name_start {
        return None;
    }
    Some(chars[name_start..name_end].iter().collect())
}

fn run_verus_ast_audit(repo_root: &Path, pins_path: &Path) -> Result<(), String> {
    let repo_str = repo_root.to_string_lossy().to_string();
    let pins_str = pins_path.to_string_lossy().to_string();
    let manifest_str = repo_root.join("Cargo.toml").to_string_lossy().to_string();

    let output = if let Some(bin) = env::var_os("NOBLE_CI_GATES_BIN") {
        let p = PathBuf::from(&bin);
        if is_executable_file(&p) {
            Command::new(&p)
                .args([
                    "verus-ast-audit",
                    "--repo-root",
                    &repo_str,
                    "--pins",
                    &pins_str,
                    "--strict-pin-tokens",
                ])
                .output()
                .map_err(|e| format!("failed to spawn {}: {e}", p.display()))?
        } else {
            return Err(format!(
                "ERROR [E_VERUS_AST_AUDIT_MISSING]: NOBLE_CI_GATES_BIN is not executable: {}",
                p.display()
            ));
        }
    } else if util::find_in_path("cargo").is_some() {
        Command::new("cargo")
            .args([
                "run",
                "--quiet",
                "--offline",
                "--manifest-path",
                &manifest_str,
                "-p",
                "noble-ci-gates",
                "--",
                "verus-ast-audit",
                "--repo-root",
                &repo_str,
                "--pins",
                &pins_str,
                "--strict-pin-tokens",
            ])
            .output()
            .map_err(|e| format!("failed to spawn cargo for noble-ci-gates: {e}"))?
    } else {
        let rel_bin = repo_root.join("target/release/noble-ci-gates");
        let dbg_bin = repo_root.join("target/debug/noble-ci-gates");
        let chosen = if is_executable_file(&rel_bin) {
            rel_bin
        } else if is_executable_file(&dbg_bin) {
            dbg_bin
        } else {
            return Err(
                "ERROR [E_VERUS_AST_AUDIT_MISSING]: neither NOBLE_CI_GATES_BIN nor cargo nor target/*/noble-ci-gates is available"
                    .to_string(),
            );
        };
        Command::new(&chosen)
            .args([
                "verus-ast-audit",
                "--repo-root",
                &repo_str,
                "--pins",
                &pins_str,
                "--strict-pin-tokens",
            ])
            .output()
            .map_err(|e| format!("failed to spawn {}: {e}", chosen.display()))?
    };

    let stdout_str = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr_str = String::from_utf8_lossy(&output.stderr).to_string();
    if !output.status.success() {
        return Err(format!(
            "{stdout_str}{stderr_str}\nERROR [E_VERUS_AST_AUDIT_FAILED]: noble-ci-gates verus-ast-audit (strict mode) exited {}",
            output
                .status
                .code()
                .map_or_else(|| "signal".to_string(), |c| c.to_string())
        ));
    }

    let audit_val: Value = serde_json::from_str(&stdout_str).map_err(|e| {
        format!(
            "ERROR [E_VERUS_AST_AUDIT_FAILED]: failed to parse verus-ast-audit JSON: {e}\n{stdout_str}"
        )
    })?;
    let status = audit_val
        .get("status")
        .and_then(Value::as_str)
        .unwrap_or("<missing>");
    let truncated_len = audit_val
        .get("legacy_python_truncated_pins")
        .and_then(Value::as_array)
        .map_or(usize::MAX, Vec::len);
    if status != "pass" || truncated_len != 0 {
        return Err(format!(
            "{stdout_str}\nERROR [E_VERUS_AST_AUDIT_FAILED]: verus-ast-audit status={status}, legacy_python_truncated_pins={truncated_len}"
        ));
    }
    Ok(())
}

struct VerifyVerusOptions {
    repo_root: PathBuf,
    allow_unpinned: bool,
    verus_bin_override: Option<PathBuf>,
    required_funcs: Vec<String>,
    min_verified: u64,
    run_ast_audit: bool,
}

fn execute_verify_verus(opts: &VerifyVerusOptions) -> Result<String, String> {
    let core_src_dir = opts
        .repo_root
        .join("crates")
        .join("noble-pcc-core")
        .join("src");
    let core_lib_rs = core_src_dir.join("lib.rs");
    let elf_core_src_dir = opts
        .repo_root
        .join("crates")
        .join("noble-pcc-elf-core")
        .join("src");

    if !core_lib_rs.is_file() {
        return Err(format!(
            "ERROR: missing noble-pcc-core crate root: {}",
            core_lib_rs.display()
        ));
    }

    let active_verus_bin: PathBuf = if !opts.allow_unpinned {
        verify_pinned_closure()?;
        PathBuf::from(PINNED_VERUS_BIN)
    } else {
        let bin = match &opts.verus_bin_override {
            Some(p) => p.clone(),
            None => env::var("VERUS_BIN")
                .map(PathBuf::from)
                .unwrap_or_else(|_| PathBuf::from(PINNED_VERUS_BIN)),
        };
        eprintln!(
            "[UNPINNED-DIAGNOSTIC] Running with --allow-unpinned-verus ({}) — NOT RELEASE ELIGIBLE",
            bin.display()
        );
        if !is_executable_file(&bin) {
            return Err(format!(
                "ERROR: unpinned Verus binary not executable: {}",
                bin.display()
            ));
        }
        bin
    };

    // Collect all *.rs files under crates/noble-pcc-core/src and crates/noble-pcc-elf-core/src
    let mut all_files = Vec::new();
    util::walk_files(&core_src_dir, &mut all_files)?;
    if elf_core_src_dir.is_dir() {
        util::walk_files(&elf_core_src_dir, &mut all_files)?;
    }
    let rs_files: Vec<PathBuf> = all_files
        .into_iter()
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rs"))
        .collect();
    if rs_files.is_empty() {
        return Err(format!(
            "ERROR: no Rust source files found in {}",
            core_src_dir.display()
        ));
    }

    // Static hygiene audits
    check_forbidden_tokens(&rs_files)?;
    check_module_parity_and_cfg_audit(&opts.repo_root, opts.allow_unpinned, &rs_files)?;

    // Run Verus into a private temp directory
    let out_guard = util::TempDirGuard::new("noble-verus-out")?;
    let out_dir = out_guard.path();

    let mut cmd = Command::new(&active_verus_bin);
    if !opts.allow_unpinned {
        // Scrubbed environment: strips ambient PATH, LD_PRELOAD, LD_LIBRARY_PATH, RUSTFLAGS, VERUS_*.
        cmd.env_clear()
            .env(
                "PATH",
                format!("{PINNED_VERUS_LIBEXEC}:{PINNED_RUST_SYSROOT}/bin"),
            )
            .env("LD_LIBRARY_PATH", format!("{PINNED_RUST_SYSROOT}/lib"))
            .env("VERUS_Z3_PATH", format!("{PINNED_VERUS_LIBEXEC}/z3"))
            .env("HOME", out_dir)
            .env("TMPDIR", out_dir);
    }
    let verus_output = cmd
        .args([
            "--no-cheating",
            "--output-json",
            "--time-expanded",
            "--crate-type=lib",
            "--out-dir",
        ])
        .arg(out_dir)
        .arg(&core_lib_rs)
        .output()
        .map_err(|e| {
            format!(
                "failed to spawn Verus `{}`: {e}",
                active_verus_bin.display()
            )
        })?;

    let verus_stdout = String::from_utf8_lossy(&verus_output.stdout).to_string();
    let verus_stderr = String::from_utf8_lossy(&verus_output.stderr).to_string();
    if !verus_output.status.success() {
        if !verus_stdout.is_empty() {
            eprintln!("{verus_stdout}");
        }
        if !verus_stderr.is_empty() {
            eprintln!("{verus_stderr}");
        }
        return Err(format!(
            "ERROR: Verus verification exited with status {}",
            verus_output
                .status
                .code()
                .map_or_else(|| "signal".to_string(), |c| c.to_string())
        ));
    }

    let report: Value = serde_json::from_str(&verus_stdout)
        .map_err(|e| format!("ERROR: failed to parse Verus JSON output: {e}\n{verus_stdout}"))?;
    let vr = report
        .get("verification-results")
        .ok_or_else(|| "ERROR: Verus JSON missing `verification-results`".to_string())?;
    let entire_crate = vr.get("is-verifying-entire-crate").and_then(Value::as_bool);
    let success = vr.get("success").and_then(Value::as_bool);
    let encountered_err = vr.get("encountered-error").and_then(Value::as_bool);
    let encountered_vir_err = vr.get("encountered-vir-error").and_then(Value::as_bool);
    let error_count = vr.get("errors").and_then(Value::as_u64);
    let verified_count = vr.get("verified").and_then(Value::as_u64);

    println!(
        "Verus JSON summary: entire_crate={} success={} verified={} errors={} encountered_error={} encountered_vir_error={}",
        entire_crate.map_or_else(|| "null".to_string(), |b| b.to_string()),
        success.map_or_else(|| "null".to_string(), |b| b.to_string()),
        verified_count.map_or_else(|| "null".to_string(), |n| n.to_string()),
        error_count.map_or_else(|| "null".to_string(), |n| n.to_string()),
        encountered_err.map_or_else(|| "null".to_string(), |b| b.to_string()),
        encountered_vir_err.map_or_else(|| "null".to_string(), |b| b.to_string()),
    );

    if entire_crate != Some(true) {
        return Err(format!(
            "ERROR: Verus did not verify entire crate (is-verifying-entire-crate={entire_crate:?})"
        ));
    }
    if success != Some(true) || encountered_err != Some(false) || encountered_vir_err != Some(false)
    {
        return Err(format!(
            "ERROR: Verus verification did not cleanly succeed (success={success:?}, encountered_error={encountered_err:?}, encountered_vir_error={encountered_vir_err:?})"
        ));
    }
    if error_count != Some(0) {
        return Err(format!(
            "ERROR: Verus reported {error_count:?} errors (must be 0)"
        ));
    }
    let verified = verified_count.unwrap_or(0);
    if verified < opts.min_verified {
        return Err(format!(
            "ERROR: Verus verified {verified} items (expected >= {})",
            opts.min_verified
        ));
    }

    // 100% production pub fn completeness check
    check_pub_fn_completeness(&opts.repo_root, &opts.required_funcs)?;

    // Check every named production obligation in `func-details`
    let func_details = report
        .get("func-details")
        .and_then(Value::as_object)
        .ok_or_else(|| "ERROR: Verus JSON missing `func-details` object".to_string())?;
    for fn_name in &opts.required_funcs {
        match func_details.get(fn_name) {
            None => {
                return Err(format!(
                    "ERROR: required Verus obligation '{fn_name}' check failed (missing)"
                ));
            }
            Some(detail) => {
                let failed_notes = detail
                    .get("failed_proof_notes")
                    .and_then(Value::as_array)
                    .map_or(0, Vec::len);
                if failed_notes != 0 {
                    return Err(format!(
                        "ERROR: required Verus obligation '{fn_name}' check failed (failed_notes)"
                    ));
                }
            }
        }
    }

    // Independent reviewed-property pins (direct in-process Rust call, ZERO Python!)
    let pins_path = opts.repo_root.join(DEFAULT_PINS_REL_PATH);
    let pin_match = if opts.required_funcs.len() == REQUIRED_FUNCS.len()
        && opts
            .required_funcs
            .iter()
            .zip(REQUIRED_FUNCS.iter())
            .all(|(a, b)| a == b)
    {
        verus_pins::verify_pins_match(&opts.repo_root)?
    } else {
        verus_pins::verify_pins_match_with(&opts.repo_root, &pins_path, &opts.required_funcs)?
    };

    // Strict `syn` + `proc_macro2` AST-based Verus hygiene, module-parity, and pin gate
    if opts.run_ast_audit {
        run_verus_ast_audit(&opts.repo_root, &pins_path)?;
    }

    // Multi-crate Verus verification: ALSO run the exact same pinned `verus --no-cheating`
    // closure + static anti-cheat scan on `crates/noble-verified-cores/src/lib.rs`.
    let verified_cores_count =
        verify_noble_verified_cores_crate(&opts.repo_root, &active_verus_bin, opts.allow_unpinned)?;

    let vc_suffix = match verified_cores_count {
        Some(n) => format!(" + noble-verified-cores ({n} verified, 0 errors)"),
        None => String::new(),
    };

    let banner = if opts.allow_unpinned {
        format!(
            "PASS [UNPINNED-DIAGNOSTIC]: Verus verified {verified} items (0 errors){vc_suffix}, all {} named obligations, {} reviewed-property pins + {} spec_fns + {} consts, and strict verus-ast-audit (0 truncated pins) (UNPINNED — NOT RELEASE ELIGIBLE).",
            opts.required_funcs.len(),
            opts.required_funcs.len(),
            pin_match.reviewed_spec_fns,
            pin_match.reviewed_consts,
        )
    } else {
        format!(
            "PASS [PINNED-CLOSURE]: Verus verified {verified} items (0 errors){vc_suffix}, {} pinned closure artifacts, all {} named production obligations, {} independent reviewed-property pins + {} spec_fns + {} consts, and strict verus-ast-audit (0 truncated pins).",
            PINNED_CLOSURE_SHA256.len(),
            opts.required_funcs.len(),
            opts.required_funcs.len(),
            pin_match.reviewed_spec_fns,
            pin_match.reviewed_consts,
        )
    };
    println!("{banner}");
    Ok(banner)
}

/// Run the exact same pinned `verus --no-cheating` closure + static anti-cheat scan +
/// AST hygiene check on `crates/noble-verified-cores/src/lib.rs`.
fn verify_noble_verified_cores_crate(
    repo_root: &Path,
    active_verus_bin: &Path,
    allow_unpinned: bool,
) -> Result<Option<u64>, String> {
    let vc_src_dir = repo_root
        .join("crates")
        .join("noble-verified-cores")
        .join("src");
    let vc_lib_rs = normalize_path(&vc_src_dir.join("lib.rs"));
    if !vc_lib_rs.is_file() {
        if allow_unpinned {
            return Ok(None);
        }
        return Err(format!(
            "ERROR: missing noble-verified-cores crate root: {}",
            vc_lib_rs.display()
        ));
    }

    let mut all_files = Vec::new();
    util::walk_files(&vc_src_dir, &mut all_files)?;
    let mut rs_files: Vec<PathBuf> = all_files
        .into_iter()
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rs"))
        .collect();
    rs_files.sort();
    if rs_files.is_empty() {
        return Err(format!(
            "ERROR: no Rust source files found in {}",
            vc_src_dir.display()
        ));
    }

    // 1. Static forbidden token scan (exact same anti-cheat rules as noble-pcc-core)
    check_forbidden_tokens(&rs_files)?;

    // 2. Recursive #[cfg(...)] / #[path] audit + syn/proc_macro2 AST hygiene audit
    for path in &rs_files {
        let norm_path = normalize_path(path);
        let raw = fs::read_to_string(&norm_path)
            .map_err(|e| format!("failed to read {}: {e}", norm_path.display()))?;
        let (src_no_test_s, stripped_s) = verus_pins::strip_test_modules(&raw, None)?;
        let src_no_test: Vec<char> = src_no_test_s.chars().collect();
        let stripped: Vec<char> = stripped_s.chars().collect();

        if let Some(pos) = find_forbidden_path_redirect(&src_no_test) {
            let line_no = src_no_test[..pos].iter().filter(|&&c| c == '\n').count() + 1;
            return Err(format!(
                "ERROR [E_VERUS_PATH_REDIRECT_FORBIDDEN]: forbidden `#[path = ...]` module redirection at {}:{line_no}",
                norm_path.display()
            ));
        }

        let is_crate_root = norm_path == vc_lib_rs;
        let display_path = norm_path.display().to_string();
        audit_cfg_rules_in_stripped_source(&stripped, is_crate_root, &display_path)?;

        let rel = norm_path
            .strip_prefix(repo_root)
            .unwrap_or(&norm_path)
            .to_string_lossy()
            .replace('\\', "/");
        let hygiene =
            noble_ci_gates::verus_ast_gate::audit_single_source_hygiene(&rel, &raw, is_crate_root)?;
        if !hygiene.forbidden_token_findings.is_empty() || !hygiene.cfg_bypass_findings.is_empty() {
            return Err(format!(
                "ERROR [E_VERUS_AST_AUDIT_FAILED]: noble-verified-cores hygiene violation in {rel}: tokens={:?}, cfg={:?}",
                hygiene.forbidden_token_findings, hygiene.cfg_bypass_findings
            ));
        }
    }

    // 3. Run pinned Verus with `--no-cheating --output-json` in scrubbed environment
    let out_guard = util::TempDirGuard::new("noble-verus-cores-out")?;
    let out_dir = out_guard.path();

    let mut cmd = Command::new(active_verus_bin);
    if !allow_unpinned {
        cmd.env_clear()
            .env(
                "PATH",
                format!("{PINNED_VERUS_LIBEXEC}:{PINNED_RUST_SYSROOT}/bin"),
            )
            .env("LD_LIBRARY_PATH", format!("{PINNED_RUST_SYSROOT}/lib"))
            .env("VERUS_Z3_PATH", format!("{PINNED_VERUS_LIBEXEC}/z3"))
            .env("HOME", out_dir)
            .env("TMPDIR", out_dir);
    }
    let verus_output = cmd
        .args([
            "--no-cheating",
            "--output-json",
            "--time-expanded",
            "--crate-type=lib",
            "--out-dir",
        ])
        .arg(out_dir)
        .arg(&vc_lib_rs)
        .output()
        .map_err(|e| {
            format!(
                "failed to spawn Verus `{}` for noble-verified-cores: {e}",
                active_verus_bin.display()
            )
        })?;

    let verus_stdout = String::from_utf8_lossy(&verus_output.stdout).to_string();
    let verus_stderr = String::from_utf8_lossy(&verus_output.stderr).to_string();
    if !verus_output.status.success() {
        if !verus_stdout.is_empty() {
            eprintln!("{verus_stdout}");
        }
        if !verus_stderr.is_empty() {
            eprintln!("{verus_stderr}");
        }
        return Err(format!(
            "ERROR: Verus verification of noble-verified-cores exited with status {}",
            verus_output
                .status
                .code()
                .map_or_else(|| "signal".to_string(), |c| c.to_string())
        ));
    }

    let report: Value = serde_json::from_str(&verus_stdout).map_err(|e| {
        format!(
            "ERROR: failed to parse noble-verified-cores Verus JSON output: {e}\n{verus_stdout}"
        )
    })?;
    let vr = report.get("verification-results").ok_or_else(|| {
        "ERROR: noble-verified-cores Verus JSON missing `verification-results`".to_string()
    })?;
    let entire_crate = vr.get("is-verifying-entire-crate").and_then(Value::as_bool);
    let success = vr.get("success").and_then(Value::as_bool);
    let encountered_err = vr.get("encountered-error").and_then(Value::as_bool);
    let encountered_vir_err = vr.get("encountered-vir-error").and_then(Value::as_bool);
    let error_count = vr.get("errors").and_then(Value::as_u64);
    let verified_count = vr.get("verified").and_then(Value::as_u64);

    println!(
        "Verus noble-verified-cores JSON summary: entire_crate={} success={} verified={} errors={} encountered_error={} encountered_vir_error={}",
        entire_crate.map_or_else(|| "null".to_string(), |b| b.to_string()),
        success.map_or_else(|| "null".to_string(), |b| b.to_string()),
        verified_count.map_or_else(|| "null".to_string(), |n| n.to_string()),
        error_count.map_or_else(|| "null".to_string(), |n| n.to_string()),
        encountered_err.map_or_else(|| "null".to_string(), |b| b.to_string()),
        encountered_vir_err.map_or_else(|| "null".to_string(), |b| b.to_string()),
    );

    if entire_crate != Some(true) {
        return Err(format!(
            "ERROR: Verus did not verify entire noble-verified-cores crate (is-verifying-entire-crate={entire_crate:?})"
        ));
    }
    if success != Some(true) || encountered_err != Some(false) || encountered_vir_err != Some(false)
    {
        return Err(format!(
            "ERROR: Verus verification of noble-verified-cores did not cleanly succeed (success={success:?}, encountered_error={encountered_err:?}, encountered_vir_error={encountered_vir_err:?})"
        ));
    }
    if error_count != Some(0) {
        return Err(format!(
            "ERROR: Verus noble-verified-cores reported {error_count:?} errors (must be 0)"
        ));
    }
    let verified = verified_count.unwrap_or(0);
    if verified < MIN_VERIFIED_CORES_COUNT {
        return Err(format!(
            "ERROR: Verus noble-verified-cores verified {verified} items (expected >= {MIN_VERIFIED_CORES_COUNT})"
        ));
    }

    // 4. Confirm zero failed proof notes across all func-details in noble-verified-cores
    let func_details = report
        .get("func-details")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            "ERROR: noble-verified-cores Verus JSON missing `func-details`".to_string()
        })?;
    for (fn_name, detail) in func_details {
        let failed_notes = detail
            .get("failed_proof_notes")
            .and_then(Value::as_array)
            .map_or(0, Vec::len);
        if failed_notes != 0 {
            return Err(format!(
                "ERROR: noble-verified-cores Verus obligation '{fn_name}' reported {failed_notes} failed proof note(s)"
            ));
        }
    }

    Ok(Some(verified))
}

#[cfg(test)]
pub(crate) struct VerifyVerusTestConfig {
    pub repo_root: PathBuf,
    pub verus_bin: PathBuf,
    pub required_funcs: Vec<String>,
    pub min_verified: u64,
    pub run_ast_audit: bool,
}

#[cfg(test)]
pub(crate) fn run_verify_verus_for_test(cfg: VerifyVerusTestConfig) -> Result<String, String> {
    execute_verify_verus(&VerifyVerusOptions {
        repo_root: cfg.repo_root,
        allow_unpinned: true,
        verus_bin_override: Some(cfg.verus_bin),
        required_funcs: cfg.required_funcs,
        min_verified: cfg.min_verified,
        run_ast_audit: cfg.run_ast_audit,
    })
}

fn usage() -> &'static str {
    "\
Usage: cargo xtask verify-verus [--allow-unpinned-verus] [--repo-root <dir>] [-h|--help]

Runs the pinned Verus verification closure on crates/noble-pcc-core and crates/noble-pcc-elf-core:
  1. Verifies all 13 immutable /nix/store/ Verus + Rust 1.95.0 closure SHA-256 digests
     (fails closed on VERUS_BIN / VERUS_Z3_PATH env overrides unless --allow-unpinned-verus).
  2. Runs static Verus anti-cheat token scan, module-list parity check, #[path] redirect ban,
     and recursive boolean #[cfg(...)] Verus-bypass audit.
  3. Runs Verus with --no-cheating --output-json in a scrubbed environment and verifies
     entire_crate=true, success=true, errors=0, verified>=2242, and all 690 named obligations.
  4. Calls verus_pins::verify_pins_match in-process against scripts/verus-reviewed-properties.json.
  5. Runs `noble-ci-gates verus-ast-audit --strict-pin-tokens` (fail closed).
"
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut allow_unpinned = false;
    let mut repo_root_arg: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(());
            }
            "--allow-unpinned-verus" => {
                allow_unpinned = true;
                i += 1;
            }
            "--repo-root" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--repo-root requires a path argument".to_string())?;
                repo_root_arg = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                return Err(format!(
                    "ERROR: unknown argument '{other}' (supported: --allow-unpinned-verus, --repo-root <dir>, --help)"
                ));
            }
        }
    }

    let repo_root = match repo_root_arg {
        Some(p) => p,
        None => util::repo_root()?,
    };
    let required_funcs: Vec<String> = REQUIRED_FUNCS.iter().map(|s| (*s).to_string()).collect();
    execute_verify_verus(&VerifyVerusOptions {
        repo_root,
        allow_unpinned,
        verus_bin_override: None,
        required_funcs,
        min_verified: MIN_VERIFIED_COUNT,
        run_ast_audit: true,
    })?;
    Ok(())
}
