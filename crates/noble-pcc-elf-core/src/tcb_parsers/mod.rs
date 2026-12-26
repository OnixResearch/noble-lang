//! Verus-verified `#![no_std]` Zero-Dependency TCB Parser, Staging, Seccomp cBPF,
//! and Triple-Kernel Release Admission Cores (`noble-pcc-elf-core::tcb_parsers`).

pub mod base_olean_stage_core;
pub mod binary_delta_table_core;
pub mod cap_trampoline_core;
pub mod cic_ev_wc_core;
pub mod cic_kernel_exec_core;
pub mod cic_typecheck_core;
pub mod elf_so_audit_core;
pub mod elf_view_core;
pub mod evidence_admit_core;
pub mod export_dag_parse_core;
pub mod lean_kernel_policy_core;
pub mod linked_admission_core;
pub mod npkg_res_cli_core;
pub mod npkg_v3_parse_core;
pub mod nssa_parser_core;
pub mod optb_dag_env_core;
pub mod option_b_custody_core;
pub mod option_b_dag_core;
pub mod pcc_elf_cli_core;
pub mod pcc_receipt_ledger_core;
pub mod reflective_promotion_core;
pub mod release_checker_core;
pub mod sandbox_preflight_core;
pub mod seccomp_cbpf_core;
pub mod ssa_ast_recipe_core;
pub mod ssa_merkle_roles_core;
pub mod stage1_boot_core;
pub mod stmt_stage_core;
pub mod store_lms_delta_core;
pub mod strict_json_core;
pub mod toolchain_loader_core;
pub mod wasm_interp_core;
pub mod wasm_t2_admit_core;
pub mod witness_backstop_core;
pub mod witness_verify_core;
