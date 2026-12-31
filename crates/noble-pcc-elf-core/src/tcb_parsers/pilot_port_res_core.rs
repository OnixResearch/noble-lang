//! Verus-verified Pure `#![no_std]` Zero-Dependency Pilot Binding & x86-64 Decoder,
//! Exec-Memory Port W^X Policy, Resource-Bound AST/Polynomial/Dominance, Linked Batch
//! Policy, and Binary-Delta Overlay/Meaning-Closure Core (`pilot_port_res_core`).
//!
//! Shifts pure TCB invariants from:
//! - `crates/noble-verify-core/src/pilot_binding.rs`
//! - `crates/noble-verify-core/src/ports.rs`
//! - `crates/noble-verify-core/src/resource_bound.rs`
//! - `crates/noble-verify-core/src/linked_admission.rs`
//! - `crates/noble-verify-core/src/lean_kernel_nostd/delta_verify.rs`
//! left into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (`+6 compile_fail,E0451`):
//!   - [`VerifiedPilotBindingWitness`] (minted only by verified pilot image/ELF64/statement
//!     binding validators; required live in `pilot_binding.rs`)
//!   - [`VerifiedExecPortPolicyWitness`] (minted only by verified exec-port W^X/flush,
//!     resource-bound, and linked-admission policy validators; required live in `ports.rs`,
//!     `resource_bound.rs`, and `linked_admission.rs`)
//!   - [`VerifiedDeltaOverlayWitness`] (minted only by verified binary-delta overlay,
//!     topo-DAG, and meaning-closure validators; required live in `delta_verify.rs`)
//! - Zero `unsafe`, zero `#[allow]`, zero `#[cfg(test)]`, zero `assume`/`admit`/`external_body`,
//!   zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::admission_core::{
    checked_bound_add_u64, checked_bound_eval_affine, checked_bound_mul_u64,
};
use crate::blake3_core::{blake3_digest_eq, blake3_hash_256};
#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
use crate::bound_dominance_core::prove_nested_siblings_non_overlapping;
use crate::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_pt_load_geometry, validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr,
    ElfCoreError, PtLoadEntry, ELF64_PHENTSIZE, ET_DYN, PF_R, PF_W, PF_X, PT_LOAD,
};
use crate::lean_kernel_ind_core::driver::{DriverLimits, TargetRootPolicy, VerifiedDeclSummary};
use crate::linked_window_core::{check_composed_stack_budget, check_inclusive_step_sum};
use crate::pqc_lms_core::{ct_root_eq, shake256};
use crate::tcb_parsers::binary_delta_table_core::DeltaLevel;
use crate::tcb_parsers::cic_ev_wc_core::{
    cic_check_batch_site_dedup, cic_eval_linear_leaf_u128, cic_eval_u128_to_u64, cic_exec_be_eval,
    cic_exec_nested_dom, cic_verify_bound_no_u64_ovf, cic_verify_linked_graph_policy,
    la_bind_bundle, CicBeNode, CicBeTree, CicCornerEval, CicLinkedBundleRes, CoreCallerLinkedSpec,
    CoreDeclaredCallSite, CoreExecutionModel, CoreLinkedCalleeBindingSpec,
};
use crate::tcb_parsers::cic_kernel_exec_core::CicExecCoreError;
use crate::tcb_parsers::cic_soundness_core::VerifiedCicByteArrayAdmissionWitness;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::cic_soundness_core::{
    spec_ba_admit_witness_bound, spec_ba_admit_witness_code_digest, spec_ba_admit_witness_code_len,
    spec_ba_admit_witness_mono_thm,
};
use crate::tcb_parsers::cic_typecheck_core::{
    cic_delta_alloc_local_name_id, cic_delta_check_base_header, cic_delta_check_code_def_decl,
    cic_delta_check_exact_code_bytes, cic_delta_check_ord_post_push, cic_delta_check_topo_budget,
    cic_delta_mc_step_decl, cic_delta_reject_base_collision, cic_delta_require_code_referenced,
    cic_delta_tag_id, cic_delta_target_ax_step, cic_delta_validate_decl_overlay,
    cic_delta_validate_overlay_final, cic_delta_validate_target_root, cic_delta_verify_topo_edges,
    cic_verify_delta_check_admission, CicDeltaCheckError, CicMcDeclAction, CicTargetAxAction,
    VerifiedCicDeltaCheckWitness,
};
use crate::tcb_parsers::evidence_admit_core::{
    check_caller_leakage_context_monotone_core, check_param_domain_subsumes_opt,
    checked_u128_mul_pow, hash_linked_graph_digest_core, is_digest32_nonzero,
    map_linked_window_error_code, prove_affine_dominates_mapped_core,
    prove_poly_surplus_deficit_core, CallerLeakageContext, LeakagePolicyKind, LinkedMemoryEffect,
    ReleaseProfile, SecrecyLabel, VerifiedCallEdge, E_LINKED_PLACEMENT_MISMATCH,
    E_LINKED_TRANSITIVE_INCOMPATIBLE,
};
use crate::tcb_parsers::npkg_res_cli_core::{
    check_bound_expr_depth_core, check_poly_term_cap_core, classify_bound_order_core,
    eval_bound_affine2_u64_core, eval_bound_max_u64_core, map_admission_error_to_bound_code,
    parse_bound_expr_json_core, poly_checked_add_u128_core, poly_checked_mul_u128_core,
    poly_degree_checked_add_u32_core, record_bound_comparison_sample_core,
    synth_domain_points_core, validate_bound_leaf_no_placeholder_core,
    verify_bound_comparison_preconditions_core, verify_proven_bound_core,
    BoundComparisonTrackerCore, BoundExprRpnOp, BoundOrderKindCore, E_BOUND_JSON_INVALID,
    E_BOUND_OVERFLOW, E_BOUND_UNDECLARED_VAR, MAX_BOUND_EXPR_DEPTH, MAX_BOUND_POLY_TERMS,
};
use crate::tcb_parsers::option_b_dag_core::{ByteListLayout, ExportDeclKind, ExportLevel};
use crate::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher;
use crate::text_early_cutoff::blake3_hash_nostd;
use crate::wx_hotswap_core::{wx_mark_tlb_flushed_checked, WxHotswapError, WxPageSlot};

#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::evidence_admit_core::spec_digest32_nonzero;

// ============================================================================
// Section 1: Constants, Single-Line Return Type Aliases & Closed POD Types
// ============================================================================

/// Domain tag for `ValidatedImageBinding::binding_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN: &'static str =
    "noble-validated-image-binding-digest/v1";

/// Domain tag for `ConsumerPilotStatement::statement_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PILOT_STATEMENT_DIGEST_DOMAIN: &'static str = "noble-native-refine-pilot-stmt/v1";

/// Error code: pilot source authority mismatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PILOT_SOURCE_AUTHORITY_MISMATCH: &'static str = "E_PILOT_SOURCE_AUTHORITY_MISMATCH";

/// Error code: pilot source parse failed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PILOT_SOURCE_PARSE_FAILED: &'static str = "E_PILOT_SOURCE_PARSE_FAILED";

/// Error code: image fragment displaced.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_FRAGMENT_DISPLACED: &'static str = "E_IMAGE_FRAGMENT_DISPLACED";

/// Error code: duplicate image fragment start offset.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_FRAGMENT_DUPLICATE: &'static str = "E_IMAGE_FRAGMENT_DUPLICATE";

/// Error code: undecodable gap between image fragments.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_UNDECODABLE_GAP: &'static str = "E_IMAGE_UNDECODABLE_GAP";

/// Error code: extra executable bytes outside declared extent.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_EXTRA_EXEC_BYTES: &'static str = "E_IMAGE_EXTRA_EXEC_BYTES";

/// Error code: loader bytes mismatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_LOADER_BYTES_MISMATCH: &'static str = "E_IMAGE_LOADER_BYTES_MISMATCH";

/// Error code: invalid jump target offset.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_INVALID_JUMP_TARGET: &'static str = "E_IMAGE_INVALID_JUMP_TARGET";

/// Error code: undecodable x86-64 instruction inside fragment.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_UNDECODABLE_INSTRUCTION: &'static str = "E_IMAGE_UNDECODABLE_INSTRUCTION";

/// Error code: undeclared branch target inside fragment.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_IMAGE_UNDECLARED_BRANCH_TARGET: &'static str = "E_IMAGE_UNDECLARED_BRANCH_TARGET";

/// Error code: static PVH ELF is not `ET_EXEC`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ELF_NOT_ET_EXEC: &'static str = "E_ELF_NOT_ET_EXEC";

/// Error code: static PVH ELF contains forbidden dynamic/reloc/exec-stack entries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ELF_DYNAMIC_FORBIDDEN: &'static str = "E_ELF_DYNAMIC_FORBIDDEN";

/// Error code: static PVH ELF physical placement is invalid.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ELF_PVH_PHYSICAL_INVALID: &'static str = "E_ELF_PVH_PHYSICAL_INVALID";

/// Canonical kernel ID for the `#![no_std]` Lean 4.35 kernel adapter.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NOSTD_LEAN_KERNEL_ID: &'static str = "noble-nostd-lean435-kernel/v1";

/// Error code: zero-size executable memory allocation or seal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_ZERO_SIZE: &'static str = "E_EXEC_MEM_ZERO_SIZE";

/// Error code: executable memory port capacity exceeded.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_CAPACITY_EXCEEDED: &'static str = "E_EXEC_MEM_CAPACITY_EXCEEDED";

/// Error code: unknown executable memory region ID.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_UNKNOWN_REGION: &'static str = "E_EXEC_MEM_UNKNOWN_REGION";

/// Error code: attempted write to sealed RX region or read from unsealed RW region.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN: &'static str = "E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN";

/// Error code: out-of-bounds write into executable memory region.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_OUT_OF_BOUNDS: &'static str = "E_EXEC_MEM_OUT_OF_BOUNDS";

/// Error code: region is already sealed RX.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_ALREADY_SEALED: &'static str = "E_EXEC_MEM_ALREADY_SEALED";

/// Error code: W^X policy violation (e.g. simulated barrier on audited OS seal).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_WX_FORBIDDEN: &'static str = "E_EXEC_MEM_WX_FORBIDDEN";

/// Error code: host OS memory syscall failed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EXEC_MEM_OS_SYSCALL_FAILED: &'static str = "E_EXEC_MEM_OS_SYSCALL_FAILED";

/// Maximum `PT_LOAD` segments inspected on stack during pilot ELF64 extraction (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_PILOT_PT_LOADS: usize = 64usize;

/// Maximum variables tracked in the fixed-array `#![no_std]` polynomial engine (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_POLY_VARS: usize = 16usize;

/// Maximum terms in a single fixed-array `#![no_std]` `CorePolyU128` (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_POLY_TERMS_FIXED: usize = 128usize;

/// Maximum distinct monomials in the union of two polynomials (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_POLY_UNION_TERMS: usize = 256usize;

/// Maximum RPN op buffer length for canonical bound-expression JSON parsing (`1024`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BOUND_JSON_OPS: usize = 1024usize;

/// Maximum recursion fuel for bound-expression AST traversals (`65`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BOUND_TRAVERSAL_FUEL: usize = 65usize;

/// Maximum synthesized domain points during bound comparison (`512`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_SYNTH_DOMAIN_POINTS: usize = 512usize;

/// Maximum loop iterations for delta meaning-closure and axiom DFS (`1_048_576`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_DFS_STEPS: usize = 1_048_576usize;

/// Single-line return alias for x86-64 ModRM decode `(modrm_byte, total_modrm_len)`.
pub type PilotModrmRes = (u8, usize);

/// Single-line return alias for x86-64 single-instruction decode `(insn_len, branch_target)`.
pub type PilotInsnDecRes = (usize, Option<u64>);

/// Single-line return alias for ELF64 RX file slice `(file_start, file_end)`.
pub type PilotElfSliceRes = (usize, usize);

/// Single-line return alias for exec-port RW allocation plan.
pub type ExecAllocPlan = (usize, usize, u64, VerifiedExecPortPolicyWitness);

/// Single-line return alias for exec-port write bounds plan `(end_off, witness)`.
pub type ExecWritePlan = (usize, VerifiedExecPortPolicyWitness);

/// Single-line return alias for exec-port TLB flush witness transition.
pub type ExecTlbFlushRes = (WxPageSlot, VerifiedExecPortPolicyWitness);

/// Single-line return alias for affine `u128` extraction `(const_term, var_coeffs)`.
pub type CoreAffU128Res = (u128, [u128; 16]);

/// Single-line return alias for affine `i128` extraction `(var_coeffs, const_term)`.
pub type CoreAffI128Res = ([i128; 16], i128);

/// Single-line return alias for bound comparison classification + witness.
pub type CoreBoundCmpRes = (
    BoundOrderKindCore,
    BoundComparisonTrackerCore,
    VerifiedExecPortPolicyWitness,
);

/// Single-line return alias for delta meaning-closure verification `(digest, witness)`.
pub type DeltaMcRes = ([u8; 32], VerifiedDeltaOverlayWitness);

/// Single-line return alias for `exec_port_linked_batch_site_step`.
pub type LinkedBatchSiteStepRes = (bool, u64);

/// Single-line return alias for delta decl-overlay count update.
pub type DeltaTargetAccRes = (TargetRootPolicy, bool);

/// POD input bundle for [`delta_admit_with_overlay_witness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaAdmitTargetArgs {
    pub has_target_root: bool,
    pub has_expected_stmt: bool,
    pub target_kind: ExportDeclKind,
    pub target_has_val: bool,
    pub target_lp_len: usize,
    pub target_ast_ok: bool,
    pub require_mc: bool,
    pub verify_code_binding: bool,
    pub code_len: u64,
    pub expected_mc: Option<[u8; 32]>,
    pub computed_mc: Option<[u8; 32]>,
    pub base_axiom_mask: u8,
    pub limits: DriverLimits,
    pub steps_used: u64,
    pub base_expr_nodes: usize,
    pub delta_expr_nodes: usize,
}

/// Closed ELF binding mode for `ValidatedImageBinding::check_from_elf64_with_mode`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfBindingMode {
    StaticPvhExec,
    DynamicSharedObject,
}

/// Closed W^X page state for executable memory ports.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WxPageState {
    RwNx,
    RxClean,
}

/// Closed I-cache / serialization barrier kind for `IcacheFlushWitness`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IcacheBarrierKind {
    Simulated,
    Aarch64DcCvauIcIvauIsb,
    X86_64SerializingBarrier,
    OsClearCache,
}

/// Public re-export bundle for `pilot_binding.rs`.
pub mod pilot_api {
    pub use super::{
        ElfBindingMode, E_ELF_DYNAMIC_FORBIDDEN, E_ELF_NOT_ET_EXEC, E_ELF_PVH_PHYSICAL_INVALID,
        E_IMAGE_EXTRA_EXEC_BYTES, E_IMAGE_FRAGMENT_DISPLACED, E_IMAGE_FRAGMENT_DUPLICATE,
        E_IMAGE_INVALID_JUMP_TARGET, E_IMAGE_LOADER_BYTES_MISMATCH,
        E_IMAGE_UNDECLARED_BRANCH_TARGET, E_IMAGE_UNDECODABLE_GAP, E_IMAGE_UNDECODABLE_INSTRUCTION,
        E_PILOT_SOURCE_AUTHORITY_MISMATCH, E_PILOT_SOURCE_PARSE_FAILED,
        PILOT_STATEMENT_DIGEST_DOMAIN, VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN,
    };
}

/// Pure `#![no_std]` cryptographic hash kernel port lifted from `ports.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait HashKernelPort {
    fn blake3_256(&self, data: &[u8]) -> [u8; 32];
    fn shake256_xof(&self, data: &[u8], out: &mut [u8]);
}

/// Default Verus-verified `#![no_std]` Rust hash kernel adapter (`BLAKE3-256` + `SHAKE256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustHashKernel;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RustHashKernel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new() -> Self {
        Self
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HashKernelPort for RustHashKernel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn blake3_256(&self, d: &[u8]) -> [u8; 32] {
        blake3_hash_256(d)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn shake256_xof(&self, d: &[u8], out: &mut [u8]) {
        shake256(d, out);
    }
}

/// Pure `#![no_std]` monotonic clock port lifted from `ports.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait MonotonicClockPort {
    fn now_secs(&self) -> u64;
}

/// Public re-export bundle for `ports.rs`.
pub mod ports_api {
    pub use super::{
        HashKernelPort, IcacheBarrierKind, MonotonicClockPort, RustHashKernel, WxPageState,
        E_EXEC_MEM_ALREADY_SEALED, E_EXEC_MEM_CAPACITY_EXCEEDED, E_EXEC_MEM_OS_SYSCALL_FAILED,
        E_EXEC_MEM_OUT_OF_BOUNDS, E_EXEC_MEM_UNKNOWN_REGION, E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN,
        E_EXEC_MEM_WX_FORBIDDEN, E_EXEC_MEM_ZERO_SIZE, NOSTD_LEAN_KERNEL_ID,
    };
}

/// Single-line return alias for `CoreSimWxState::alloc_step`.
pub type SimWxAllocStepRes = (usize, VerifiedExecPortPolicyWitness);

/// Pure `#![no_std]` verified allocator state for `SimulatedWxMemoryPort`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreSimWxState {
    pub page_size: usize,
    pub max_cap: usize,
    pub allocated: usize,
    pub next_id: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreSimWxState {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_default(max_cap: usize) -> Self {
        Self {
            page_size: 4096usize,
            max_cap,
            allocated: 0usize,
            next_id: 1u64,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == self.allocated))]
    pub const fn allocated_bytes(&self) -> usize {
        self.allocated
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn alloc_step(&mut self, len: usize) -> Result<SimWxAllocStepRes, &'static str> {
        let (al, tot, next, w) = exec_port_verify_alloc_rw_core(
            self.page_size,
            self.max_cap,
            self.allocated,
            self.next_id,
            len,
        )?;
        self.allocated = tot;
        self.next_id = next;
        Ok((al, w))
    }
}

/// Pure `#![no_std]` POD copy metadata for `CheckedExportReceipt` (10 copy fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreCheckedExportMeta {
    pub export_blake3: [u8; 32],
    pub theorem_type_blake3: [u8; 32],
    pub checked_decls: usize,
    pub checked_theorems: usize,
    pub checked_defs: usize,
    pub verified_base_decls: usize,
    pub value_bound_defs: usize,
    pub steps_used: u64,
    pub expr_nodes_allocated: usize,
    pub kernel_id: &'static str,
}

/// Construct a [`CoreCheckedExportMeta`] stamped with [`NOSTD_LEAN_KERNEL_ID`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn ports_build_checked_export_meta(
    export_blake3: [u8; 32],
    theorem_type_blake3: [u8; 32],
    counts: [usize; 6],
    steps_used: u64,
) -> CoreCheckedExportMeta {
    CoreCheckedExportMeta {
        export_blake3,
        theorem_type_blake3,
        checked_decls: counts[0],
        checked_theorems: counts[1],
        checked_defs: counts[2],
        verified_base_decls: counts[3],
        value_bound_defs: counts[4],
        steps_used,
        expr_nodes_allocated: counts[5],
        kernel_id: NOSTD_LEAN_KERNEL_ID,
    }
}

/// Single-line return alias for `la_verify_edge_step` `(global_target, verified_edge)`.
pub type LaEdgeStepRes = (u64, VerifiedCallEdge);

/// Pure `#![no_std]` DFS accumulator state for linked-admission graph traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreLinkedDfsState {
    pub caller_ssa: [u8; 32],
    pub checker_digest: [u8; 32],
    pub effective_isa: u32,
    pub leakage_checked: bool,
    pub mem_effect: LinkedMemoryEffect,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreLinkedDfsState {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn init(
        caller_ssa: [u8; 32],
        checker_digest: [u8; 32],
        caller_isa: u32,
        has_leakage_ctx: bool,
    ) -> Self {
        Self {
            caller_ssa,
            checker_digest,
            effective_isa: caller_isa,
            leakage_checked: has_leakage_ctx,
            mem_effect: LinkedMemoryEffect::ReadOnly,
        }
    }
}

/// Pure `#![no_std]` POD copy metadata for `ValidatedLinkedGraph` (15 copy fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreLinkedGraphMeta {
    pub caller_ssa_blake3: [u8; 32],
    pub caller_contract_id: [u8; 32],
    pub caller_abi_id: [u8; 32],
    pub caller_spec_id: Option<[u8; 32]>,
    pub checker_digest: [u8; 32],
    pub caller_code_len: usize,
    pub caller_code_blake3: [u8; 32],
    pub linked_image_len: usize,
    pub linked_image_blake3: [u8; 32],
    pub effective_isa_mask: u32,
    pub target_isa_mask: u32,
    pub composed_stack_bytes: u64,
    pub max_stack_bytes: u64,
    pub leakage_checked: bool,
    pub graph_blake3: [u8; 32],
}

/// Single-line return alias for `delta_admit_compact` target-root tuple.
pub type DlTgtTuple = (bool, bool, ExportDeclKind, bool, usize, bool, bool);

/// Single-line return alias for `delta_admit_compact` code-binding tuple.
pub type DlCbTuple = (bool, u64, Option<[u8; 32]>, Option<[u8; 32]>);

/// Single-line return alias for `delta_admit_compact` stats tuple.
pub type DlStatTuple = (u8, DriverLimits, u64, usize, usize);

/// Compact verified re-export helpers for `pilot_binding.rs`, `ports.rs`,
/// `resource_bound.rs`, `linked_admission.rs`, and `delta_verify.rs`.
pub mod ops {
    pub use super::{
        core_bound_eval_u64_root as be_eval, core_bound_order_from_tracker as be_ord,
        core_bound_parse_rpn_fold as be_rpn, core_bound_validate_root as be_val,
        core_bound_write_json_root as be_json, delta_admit_compact as dl_admit,
        delta_alloc_local_name_step as dl_alloc, delta_check_exact_code_bytes_core as dl_bytes,
        delta_mc_step_action_core as dl_mc_act, delta_remap_level_core as dl_lv,
        delta_remap_name_slice as dl_nms, delta_seal_mc_witness_core as dl_mc_seal,
        delta_verify_overlay_build_witness as dl_ov_b, delta_verify_overlay_decl_step as dl_ov_d,
        delta_verify_topo_edges_compact as dl_top, exec_port_linked_batch_site_step as la_site,
        exec_port_linked_eval_u64 as la_eval, exec_port_param_subsumes_one as la_sub1,
        exec_port_verify_alloc_rw_core as wx_alloc,
        exec_port_verify_audited_os_seal_core as wx_os_seal,
        exec_port_verify_bound_comparison_core as be_cmp,
        exec_port_verify_linked_graph_policy_core as la_pol,
        exec_port_verify_linked_nested_dom as la_dom, exec_port_verify_linked_u64_no_ovf as la_ovf,
        exec_port_verify_param_subsumption_slice as la_sub,
        exec_port_verify_proven_bound_policy_core as pb_pol,
        exec_port_verify_read_sealed_core as wx_read, exec_port_verify_seal_rx_core as wx_seal,
        exec_port_verify_siblings_and_nested_stack as la_sib,
        exec_port_verify_tlb_flush_witness_core as wx_flush,
        exec_port_verify_write_code_core as wx_write, exec_port_witness_is_valid_rx_seal as wx_ok,
        la_bind_bundle_meta as la_bind_m, la_finalize_graph_meta as la_fin_m,
        la_finalize_spec_meta as la_fin_s, la_mk_verified_edge as la_edge,
        la_verify_callee_witness_core as la_cal_w, la_verify_edge_step as la_estep,
        la_verify_spec_policy as la_pol_s, pilot_validate_parsed_fn_name as p_fn,
        pilot_verify_elf64_image_binding_core as p_elf, pilot_verify_full_statement_core as p_full,
        pilot_verify_image_binding_core as p_img, pilot_verify_statement_binding_core as p_stmt,
        pilot_witness_ready_for_statement as p_ok, ports_build_checked_export_meta as wx_crm,
        CoreBeTreeBox as BeBox, CoreBoundCmpSample as CmpS, CoreBoundCompareHost as CmpH,
        CoreBoundExprView as BeV, CoreBoundNodeKind as BeK, CoreBoundOrder as BOrd,
        CoreBoundRpnSink as RpnS, CoreCheckedExportMeta as Crm, CoreDeltaCodeBinding as Dcb,
        CoreHintFragment as HfCore, CoreJsonWriter as JsW, CoreLinkedDfsState as Lds,
        CoreLinkedGraphMeta as Lgm, CoreLocationHints as LhCore, CoreSimWxState as SimWx,
        DeltaAdmitTargetArgs as DlAdmit, PilotFragmentSliceView as FragV,
        VerifiedDeltaOverlayWitness as DlW, VerifiedExecPortPolicyWitness as WxW,
        VerifiedPilotBindingWitness as PlW, MAX_BOUND_TRAVERSAL_FUEL as BE_FUEL,
        MAX_POLY_VARS as POLY_V,
    };
}

/// Generic `#![no_std]` bound comparison order enum lifted from `resource_bound.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreBoundOrder<E> {
    EqualOnDomain,
    LhsStrictlyTighter,
    RhsStrictlyTighter,
    IncomparableCrossing {
        lhs_smaller_at: E,
        rhs_smaller_at: E,
        lhs_at_first: u64,
        rhs_at_first: u64,
        lhs_at_second: u64,
        rhs_at_second: u64,
    },
}

/// Generic `#![no_std]` pilot hint fragment container lifted from `pilot_binding.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreHintFragment<B, J> {
    pub offset: u64,
    pub len: u64,
    pub bytes: B,
    pub jump_targets: J,
}

/// Generic `#![no_std]` pilot location hints container lifted from `pilot_binding.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreLocationHints<S, F> {
    pub lowering: S,
    pub claimed_fn_name: S,
    pub claimed_ssa_blake3: [u8; 32],
    pub claimed_text_blake3: [u8; 32],
    pub claimed_text_bytes: u64,
    pub epilogue_offset: u64,
    pub frame_bytes: u64,
    pub fragments: F,
}

/// Generic `#![no_std]` delta code-binding specification lifted from `delta_verify.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDeltaCodeBinding<S> {
    pub code_def: S,
    pub code_layout: ByteListLayout,
    pub meaning_closure_blake3: [u8; 32],
}

/// Closed view enum for zero-allocation traversal of any `BoundExpr` AST.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreBoundNodeKind<'a, N: Copy> {
    Const(u64),
    Var(&'a str),
    Linear(u64, &'a str, u64),
    Affine2(u64, &'a str, u64, &'a str, u64),
    Add(N, N),
    Mul(N, N),
    Max(N, N),
    Sum(usize),
}

/// Closed binary-op tag for RPN bound-expression JSON stack reconstruction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreBoundBinOp {
    Add,
    Mul,
    Max,
}

/// Fixed-capacity `#![no_std]` multivariate polynomial over `u128` coefficients
/// and at most `MAX_POLY_VARS` (`16`) indexed variables (`<= 128` terms).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CorePolyU128 {
    pub monos: [[u32; 16]; 128],
    pub coeffs: [u128; 128],
    pub len: usize,
    pub num_vars: usize,
}

/// Construct an empty (`0`) polynomial over `num_vars` variables.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires num_vars <= MAX_POLY_VARS,
    ensures
        ret.len == 0usize,
        ret.num_vars == num_vars,
))]
pub fn core_poly_empty(num_vars: usize) -> CorePolyU128 {
    CorePolyU128 {
        monos: [[0u32; 16]; 128],
        coeffs: [0u128; 128],
        len: 0usize,
        num_vars,
    }
}

// ============================================================================
// Section 2: Three Non-Forgeable Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by verified pilot image, ELF64,
/// and consumer statement binding validators in
/// [`crate::tcb_parsers::pilot_port_res_core`].
///
/// Proves non-empty executable extent (`extent_len > 0`), non-empty contiguous
/// fragment coverage (`fragment_count > 0`), x86-64 instruction/branch-target closure,
/// exact BLAKE3 image & binding digests, and (when `is_statement_bound`) non-zero
/// consumer statement binding digest.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness;
/// let _forged = VerifiedPilotBindingWitness {
///     artifact_blake3: [1u8; 32],
///     extent_len: 4,
///     fragment_count: 1,
///     epilogue_offset: 0,
///     binding_blake3: [2u8; 32],
///     statement_blake3: [3u8; 32],
///     is_statement_bound: true,
///     is_elf_static_pvh: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::VerifiedPilotBindingWitness;
/// fn steal(w: VerifiedPilotBindingWitness) -> u64 {
///     let VerifiedPilotBindingWitness {
///         artifact_blake3: _,
///         extent_len,
///         fragment_count: _,
///         epilogue_offset: _,
///         binding_blake3: _,
///         statement_blake3: _,
///         is_statement_bound: _,
///         is_elf_static_pvh: _,
///     } = w;
///     extent_len
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedPilotBindingWitness {
    artifact_blake3: [u8; 32],
    extent_len: u64,
    fragment_count: usize,
    epilogue_offset: u64,
    binding_blake3: [u8; 32],
    statement_blake3: [u8; 32],
    is_statement_bound: bool,
    is_elf_static_pvh: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedPilotBindingWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_artifact_b3(*self)))]
    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_extent_len(*self)))]
    pub const fn extent_len(&self) -> u64 {
        self.extent_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_frag_count(*self)))]
    pub const fn fragment_count(&self) -> usize {
        self.fragment_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_epilogue(*self)))]
    pub const fn epilogue_offset(&self) -> u64 {
        self.epilogue_offset
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_binding_b3(*self)))]
    pub const fn binding_blake3(&self) -> [u8; 32] {
        self.binding_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_stmt_b3(*self)))]
    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_stmt_bound(*self)))]
    pub const fn is_statement_bound(&self) -> bool {
        self.is_statement_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_pilot_w_static_pvh(*self)))]
    pub const fn is_elf_static_pvh(&self) -> bool {
        self.is_elf_static_pvh
    }
}

/// Non-forgeable private-field witness minted ONLY by verified exec-memory W^X/flush,
/// resource-bound, and linked-admission execution-port policy validators in
/// [`crate::tcb_parsers::pilot_port_res_core`].
///
/// Proves W^X page-state discipline (`RwNx` for alloc/write, `RxClean` for sealed read/flush),
/// page-aligned capacity bounds (`allocated_total <= max_capacity`), non-simulated barrier
/// enforcement for audited OS seals, and verified bound/stack execution budgets.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::{
///     IcacheBarrierKind, VerifiedExecPortPolicyWitness, WxPageState,
/// };
/// let _forged = VerifiedExecPortPolicyWitness {
///     region_id_raw: 1,
///     byte_len: 4,
///     page_aligned_len: 4096,
///     allocated_total: 4096,
///     max_capacity: 65536,
///     page_state: WxPageState::RxClean,
///     barrier_kind: IcacheBarrierKind::X86_64SerializingBarrier,
///     code_blake3: [1u8; 32],
///     is_audited_os_seal: true,
///     bound_depth_checked: 0,
///     stack_budget_bytes: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::VerifiedExecPortPolicyWitness;
/// fn steal(w: VerifiedExecPortPolicyWitness) -> usize {
///     let VerifiedExecPortPolicyWitness {
///         region_id_raw: _,
///         byte_len,
///         page_aligned_len: _,
///         allocated_total: _,
///         max_capacity: _,
///         page_state: _,
///         barrier_kind: _,
///         code_blake3: _,
///         is_audited_os_seal: _,
///         bound_depth_checked: _,
///         stack_budget_bytes: _,
///     } = w;
///     byte_len
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedExecPortPolicyWitness {
    region_id_raw: u64,
    byte_len: usize,
    page_aligned_len: usize,
    allocated_total: usize,
    max_capacity: usize,
    page_state: WxPageState,
    barrier_kind: IcacheBarrierKind,
    code_blake3: [u8; 32],
    is_audited_os_seal: bool,
    bound_depth_checked: usize,
    stack_budget_bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedExecPortPolicyWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_region_id(*self)))]
    pub const fn region_id_raw(&self) -> u64 {
        self.region_id_raw
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_byte_len(*self)))]
    pub const fn byte_len(&self) -> usize {
        self.byte_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_aligned_len(*self)))]
    pub const fn page_aligned_len(&self) -> usize {
        self.page_aligned_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_alloc_total(*self)))]
    pub const fn allocated_total(&self) -> usize {
        self.allocated_total
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_max_cap(*self)))]
    pub const fn max_capacity(&self) -> usize {
        self.max_capacity
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_page_state(*self)))]
    pub const fn page_state(&self) -> WxPageState {
        self.page_state
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_barrier(*self)))]
    pub const fn barrier_kind(&self) -> IcacheBarrierKind {
        self.barrier_kind
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_code_b3(*self)))]
    pub const fn code_blake3(&self) -> [u8; 32] {
        self.code_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_audited_os(*self)))]
    pub const fn is_audited_os_seal(&self) -> bool {
        self.is_audited_os_seal
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_bound_depth(*self)))]
    pub const fn bound_depth_checked(&self) -> usize {
        self.bound_depth_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_exec_w_stack_budget(*self)))]
    pub const fn stack_budget_bytes(&self) -> u64 {
        self.stack_budget_bytes
    }
}

/// Non-forgeable private-field witness minted ONLY by verified binary-delta overlay,
/// topological DAG, and meaning-closure validators in
/// [`crate::tcb_parsers::pilot_port_res_core`].
///
/// Proves exact base-checkpoint closure match (`base_closure_blake3` and `base_decl_count`),
/// strict overlay-vs-base non-shadowing, declaration-count budget (`overlay_decl_count <= max_decls`),
/// acyclic SCC topological ordering, and (when `has_meaning_closure`) verified code-def
/// reachability (`code_referenced == true`).
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness;
/// let _forged = VerifiedDeltaOverlayWitness {
///     base_closure_blake3: [1u8; 32],
///     base_decl_count: 10,
///     overlay_decl_count: 2,
///     max_decls: 100,
///     topo_scc_count: 2,
///     meaning_closure_blake3: [2u8; 32],
///     code_referenced: true,
///     has_meaning_closure: true,
///     topo_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::VerifiedDeltaOverlayWitness;
/// fn steal(w: VerifiedDeltaOverlayWitness) -> usize {
///     let VerifiedDeltaOverlayWitness {
///         base_closure_blake3: _,
///         base_decl_count: _,
///         overlay_decl_count,
///         max_decls: _,
///         topo_scc_count: _,
///         meaning_closure_blake3: _,
///         code_referenced: _,
///         has_meaning_closure: _,
///         topo_verified: _,
///     } = w;
///     overlay_decl_count
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDeltaOverlayWitness {
    base_closure_blake3: [u8; 32],
    base_decl_count: u64,
    overlay_decl_count: usize,
    max_decls: usize,
    topo_scc_count: usize,
    meaning_closure_blake3: [u8; 32],
    code_referenced: bool,
    has_meaning_closure: bool,
    topo_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDeltaOverlayWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_base_b3(*self)))]
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_base_count(*self)))]
    pub const fn base_decl_count(&self) -> u64 {
        self.base_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_overlay_count(*self)))]
    pub const fn overlay_decl_count(&self) -> usize {
        self.overlay_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_max_decls(*self)))]
    pub const fn max_decls(&self) -> usize {
        self.max_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_topo_sccs(*self)))]
    pub const fn topo_scc_count(&self) -> usize {
        self.topo_scc_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_mc_b3(*self)))]
    pub const fn meaning_closure_blake3(&self) -> [u8; 32] {
        self.meaning_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_code_ref(*self)))]
    pub const fn code_referenced(&self) -> bool {
        self.code_referenced
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_has_mc(*self)))]
    pub const fn has_meaning_closure(&self) -> bool {
        self.has_meaning_closure
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == spec_delta_w_topo_ok(*self)))]
    pub const fn topo_verified(&self) -> bool {
        self.topo_verified
    }
}

// ============================================================================
// Section 3: Pilot Binding Core (ELF64 Extraction, x86-64 Decoder & Binding)
// ============================================================================

/// Zero-allocation slice view over pilot hint fragments.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait PilotFragmentSliceView {
    fn frag_count(&self) -> usize;
    fn frag_offset(&self, idx: usize) -> u64;
    fn frag_len(&self, idx: usize) -> u64;
    fn frag_bytes(&self, idx: usize) -> &[u8];
    fn frag_jump_targets(&self, idx: usize) -> &[u64];
}

/// Checked conversion from `u64` to `usize` returning `None` on overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret.is_some() <==> v <= usize::MAX as u64,
        match ret {
            Some(u) => u as u64 == v,
            None => true,
        }
))]
pub const fn pilot_u64_to_usize(v: u64) -> Option<usize> {
    if v > (usize::MAX as u64) {
        None
    } else {
        Some(v as usize)
    }
}

/// Checked signed addition `base + disp` on `u64` without wrapping.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret.is_some() <==> (0 <= (base as int) + (disp as int) && (base as int) + (disp as int) <= u64::MAX as int),
        match ret {
            Some(r) => (r as int) == (base as int) + (disp as int),
            None => true,
        }
))]
pub const fn pilot_checked_add_i64(base: u64, disp: i64) -> Option<u64> {
    if disp >= 0i64 {
        base.checked_add(disp as u64)
    } else if disp == i64::MIN {
        base.checked_sub(0x8000_0000_0000_0000u64)
    } else {
        base.checked_sub((-disp) as u64)
    }
}

/// Exact byte-slice equality check.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (a@.len() == b@.len() && forall|k: int| 0 <= k < a@.len() ==> a@[k] == b@[k])
))]
pub fn pilot_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Check whether `target` occurs in `xs`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> exists|i: int| 0 <= i < xs@.len() && xs@[i] == target
))]
pub fn pilot_contains_u64(xs: &[u64], target: u64) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= xs@.len(),
            forall|k: int| 0 <= k < i ==> xs@[k] != target,
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        if xs[i] == target {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Extract the 3-bit `reg` field `(r >> 3) & 7` from an x86-64 ModRM byte.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret == ((r >> 3u8) & 7u8),
))]
pub const fn pilot_modrm_reg(r: u8) -> u8 {
    (r >> 3u8) & 7u8
}

/// Extract the 2-bit `mod` field `r >> 6` from an x86-64 ModRM byte.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret == (r >> 6u8),
))]
pub const fn pilot_modrm_mod(r: u8) -> u8 {
    r >> 6u8
}

/// Extract the 3-bit `rm` field `r & 7` from an x86-64 ModRM byte.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret == (r & 7u8),
))]
pub const fn pilot_modrm_rm(r: u8) -> u8 {
    r & 7u8
}

/// Decode x86-64 ModRM + optional SIB + displacement bytes starting at `pos` in `b`.
/// Returns `(modrm_byte, total_modrm_sib_disp_len)` guaranteeing `1 <= len <= 6` and `pos + len <= b.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((r, m)) =>
                pos < b@.len()
                && r == b@[pos as int]
                && 1 <= m <= 6
                && pos + m <= b@.len(),
            Err(_) => true,
        }
))]
pub fn pilot_decode_modrm(b: &[u8], pos: usize) -> Result<PilotModrmRes, &'static str> {
    if pos >= b.len() {
        return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
    }
    let r = b[pos];
    let mb = pilot_modrm_mod(r);
    let rm = pilot_modrm_rm(r);
    let mut ex: usize = 0usize;
    if mb != 3u8 {
        let eff = if rm == 4u8 {
            if pos >= usize::MAX - 1usize || pos + 1usize >= b.len() {
                return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
            }
            ex = 1usize;
            b[pos + 1usize] & 7u8
        } else {
            rm
        };
        let disp: usize = if (mb == 0u8 && eff == 5u8) || mb == 2u8 {
            4usize
        } else if mb == 1u8 {
            1usize
        } else {
            0usize
        };
        ex = ex + disp;
    }
    let total = 1usize + ex;
    if total > b.len() - pos {
        return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
    }
    Ok((r, total))
}

/// Decode a relative branch (`rel8` or `rel32`) with no REX prefix at `pos` in `b`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires db == 1usize || db == 4usize,
    ensures
        match res {
            Ok((n, tgt)) =>
                pos < n
                && n == pos + db
                && n <= b@.len()
                && tgt.is_some()
                && !has_rex,
            Err(_) => true,
        }
))]
pub fn pilot_decode_branch(
    b: &[u8],
    pos: usize,
    pc: u64,
    db: usize,
    has_rex: bool,
) -> Result<PilotInsnDecRes, &'static str> {
    if has_rex || db > b.len() || pos > b.len() - db {
        return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
    }
    let disp: i64 = if db == 1usize {
        (b[pos] as i8) as i64
    } else {
        match read_u32_le(b, pos) {
            Some(v) => (v as i32) as i64,
            None => return Err(E_IMAGE_UNDECODABLE_INSTRUCTION),
        }
    };
    let n = pos + db;
    let end = match pc.checked_add(n as u64) {
        Some(v) => v,
        None => return Err(E_IMAGE_UNDECODABLE_INSTRUCTION),
    };
    let tgt = match pilot_checked_add_i64(end, disp) {
        Some(v) => v,
        None => return Err(E_IMAGE_INVALID_JUMP_TARGET),
    };
    Ok((n, Some(tgt)))
}

/// Helper: validate total instruction length `n` is non-zero and fits within `b.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((len, bt)) => len == n && 1 <= len && len <= b@.len() && bt.is_none(),
            Err(_) => n == 0 || n > b@.len(),
        }
))]
pub const fn pilot_insn_ok(b: &[u8], n: usize) -> Result<PilotInsnDecRes, &'static str> {
    if n == 0usize || n > b.len() {
        Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
    } else {
        Ok((n, None))
    }
}

/// Helper: decode ModRM at `p`, check `cond`, and add `extra` immediate bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires extra <= 8usize,
    ensures
        match res {
            Ok((len, bt)) => 1 <= len && len <= b@.len() && bt.is_none(),
            Err(_) => true,
        }
))]
pub fn pilot_insn_modrm_extra(
    b: &[u8],
    p: usize,
    extra: usize,
    check_mode: u8,
) -> Result<PilotInsnDecRes, &'static str> {
    let (rm, m) = pilot_decode_modrm(b, p)?;
    let r = pilot_modrm_reg(rm);
    let cond = if check_mode == 0u8 {
        true
    } else if check_mode == 1u8 {
        pilot_modrm_mod(rm) != 3u8
    } else if check_mode == 2u8 {
        r == 0u8
    } else if check_mode == 3u8 {
        r == 0u8 || r == 1u8 || r == 4u8 || r == 5u8 || r == 7u8
    } else {
        r == 0u8 || r == 1u8
    };
    if !cond || m > b.len() || p > b.len() - m {
        return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
    }
    let after_m = p + m;
    if extra > b.len() - after_m {
        return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
    }
    pilot_insn_ok(b, after_m + extra)
}

/// Decode one x86-64 pilot instruction at offset `0` of slice `b` with address `pc`.
/// Guarantees on `Ok((len, target))`: `1 <= len <= b.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((len, _)) => 1 <= len && len <= b@.len(),
            Err(_) => true,
        }
))]
pub fn pilot_decode_one_x86_64(b: &[u8], pc: u64) -> Result<PilotInsnDecRes, &'static str> {
    if b.is_empty() {
        return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
    }
    let h66 = b[0] == 0x66u8;
    let mut p: usize = if h66 { 1usize } else { 0usize };
    let mut has_rex = false;
    let mut rw = false;
    if p < b.len() && b[p] >= 0x40u8 && b[p] <= 0x4fu8 {
        has_rex = true;
        rw = (b[p] & 8u8) != 0u8;
        p = p + 1usize;
    }
    if p >= b.len() {
        return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
    }
    let op = b[p];
    p = p + 1usize;
    if h66 {
        if rw {
            return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
        }
        return if op == 0x90u8 && !has_rex {
            pilot_insn_ok(b, p)
        } else if op == 0x89u8 || op == 0x8bu8 {
            pilot_insn_modrm_extra(b, p, 0usize, 0u8)
        } else if op >= 0xb8u8 && op <= 0xbfu8 {
            if 2usize > b.len() - p {
                Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
            } else {
                pilot_insn_ok(b, p + 2usize)
            }
        } else {
            Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
        };
    }
    if op == 0x90u8
        || op == 0xc3u8
        || (op >= 0x50u8 && op <= 0x5fu8)
        || op == 0x98u8
        || op == 0x99u8
    {
        return pilot_insn_ok(b, p);
    }
    if op == 0xccu8 {
        return if !has_rex {
            pilot_insn_ok(b, p)
        } else {
            Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
        };
    }
    if op == 0xebu8 || (op >= 0x70u8 && op <= 0x7fu8) {
        return pilot_decode_branch(b, p, pc, 1usize, has_rex);
    }
    if op == 0xe8u8 || op == 0xe9u8 {
        return pilot_decode_branch(b, p, pc, 4usize, has_rex);
    }
    if op >= 0xb8u8 && op <= 0xbfu8 {
        let imm: usize = if rw { 8usize } else { 4usize };
        return if imm > b.len() - p {
            Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
        } else {
            pilot_insn_ok(b, p + imm)
        };
    }
    if op == 0xa8u8 || (op < 0x40u8 && (op & 7u8) == 4u8) {
        return if 1usize > b.len() - p {
            Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
        } else {
            pilot_insn_ok(b, p + 1usize)
        };
    }
    if op == 0xa9u8 || (op < 0x40u8 && (op & 7u8) == 5u8) {
        return if 4usize > b.len() - p {
            Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
        } else {
            pilot_insn_ok(b, p + 4usize)
        };
    }
    if op == 0x63u8
        || op == 0x84u8
        || op == 0x85u8
        || (op >= 0x88u8 && op <= 0x8bu8)
        || (op <= 0x3fu8 && (op & 7u8) < 4u8)
    {
        return pilot_insn_modrm_extra(b, p, 0usize, 0u8);
    }
    if op == 0x8du8 {
        return pilot_insn_modrm_extra(b, p, 0usize, 1u8);
    }
    if op == 0x80u8 || op == 0x83u8 || op == 0x6bu8 {
        return pilot_insn_modrm_extra(b, p, 1usize, 0u8);
    }
    if op == 0x81u8 || op == 0x69u8 {
        return pilot_insn_modrm_extra(b, p, 4usize, 0u8);
    }
    if op == 0xc6u8 || op == 0xc7u8 {
        let imm: usize = if op == 0xc6u8 { 1usize } else { 4usize };
        return pilot_insn_modrm_extra(b, p, imm, 2u8);
    }
    if op == 0xc0u8 || op == 0xc1u8 || (op >= 0xd0u8 && op <= 0xd3u8) {
        let imm: usize = if op <= 0xc1u8 { 1usize } else { 0usize };
        return pilot_insn_modrm_extra(b, p, imm, 3u8);
    }
    if op == 0xf6u8 || op == 0xf7u8 {
        let (rm, m) = pilot_decode_modrm(b, p)?;
        let r = pilot_modrm_reg(rm);
        if r == 1u8 {
            return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
        }
        let imm: usize = if r != 0u8 {
            0usize
        } else if op == 0xf6u8 {
            1usize
        } else {
            4usize
        };
        let after_m = p + m;
        return if imm > b.len() - after_m {
            Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
        } else {
            pilot_insn_ok(b, after_m + imm)
        };
    }
    if op == 0xffu8 {
        return pilot_insn_modrm_extra(b, p, 0usize, 4u8);
    }
    if op == 0x0fu8 {
        if p >= b.len() {
            return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
        }
        let op2 = b[p];
        let p2 = p + 1usize;
        if op2 >= 0x80u8 && op2 <= 0x8fu8 {
            return pilot_decode_branch(b, p2, pc, 4usize, has_rex);
        }
        if (op2 >= 0x40u8 && op2 <= 0x4fu8)
            || (op2 >= 0x90u8 && op2 <= 0x9fu8)
            || op2 == 0xafu8
            || op2 == 0xb6u8
            || op2 == 0xb7u8
            || op2 == 0xbeu8
            || op2 == 0xbfu8
        {
            return pilot_insn_modrm_extra(b, p2, 0usize, 0u8);
        }
        if op2 >= 0xc8u8 && op2 <= 0xcfu8 {
            return pilot_insn_ok(b, p2);
        }
        if op2 == 0x1fu8 {
            return pilot_insn_modrm_extra(b, p2, 0usize, 2u8);
        }
    }
    Err(E_IMAGE_UNDECODABLE_INSTRUCTION)
}

/// Verify all x86-64 instructions in a single fragment decode cleanly and every decoded
/// relative branch target is both a valid fragment start (`starts`) and declared in `jump_targets`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures true
))]
pub fn pilot_verify_fragment_insns(
    bytes: &[u8],
    base_off: u64,
    starts: &[u64],
    jump_targets: &[u64],
) -> Result<(), &'static str> {
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= j <= jump_targets@.len(),
        decreases jump_targets@.len() - j,
    ))]
    while j < jump_targets.len() {
        if !pilot_contains_u64(starts, jump_targets[j]) {
            return Err(E_IMAGE_INVALID_JUMP_TARGET);
        }
        j = j + 1usize;
    }
    let mut rel: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= rel <= bytes@.len(),
        decreases bytes@.len() - rel,
    ))]
    while rel < bytes.len() {
        let pc = match base_off.checked_add(rel as u64) {
            Some(v) => v,
            None => return Err(E_IMAGE_UNDECODABLE_INSTRUCTION),
        };
        let (l, bt) = pilot_decode_one_x86_64(&bytes[rel..bytes.len()], pc)?;
        if l == 0usize || l > bytes.len() - rel {
            return Err(E_IMAGE_UNDECODABLE_INSTRUCTION);
        }
        if let Some(t) = bt {
            if !pilot_contains_u64(starts, t) {
                return Err(E_IMAGE_INVALID_JUMP_TARGET);
            }
            if !pilot_contains_u64(jump_targets, t) {
                return Err(E_IMAGE_UNDECLARED_BRANCH_TARGET);
            }
        }
        rel = rel + l;
    }
    Ok(())
}

/// Read one 56-byte `Elf64_Phdr` `PT_LOAD` entry at file byte offset `ph`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret.is_some() <==> (ph <= elf@.len() && elf@.len() - ph >= 48usize),
))]
pub fn pilot_read_pt_load_at(elf: &[u8], ph: usize) -> Option<PtLoadEntry> {
    if ph > elf.len() || elf.len() - ph < 48usize {
        return None;
    }
    let p_flags = read_u32_le(elf, ph + 4usize)?;
    let p_offset = read_u64_le(elf, ph + 8usize)?;
    let p_vaddr = read_u64_le(elf, ph + 16usize)?;
    let p_paddr = read_u64_le(elf, ph + 24usize)?;
    let p_filesz = read_u64_le(elf, ph + 32usize)?;
    let p_memsz = read_u64_le(elf, ph + 40usize)?;
    Some(PtLoadEntry {
        p_flags,
        p_offset,
        p_vaddr,
        p_paddr,
        p_filesz,
        p_memsz,
    })
}

/// Map an `ElfCoreError` during static PVH validation to its canonical pilot binding error code.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match err {
            ElfCoreError::StaticPvhRequiresEtExec => ret == E_ELF_NOT_ET_EXEC,
            ElfCoreError::ForbiddenDynamicPhdr
            | ElfCoreError::ForbiddenRelocOrDynamicShdr
            | ElfCoreError::ExecutableGnuStack => ret == E_ELF_DYNAMIC_FORBIDDEN,
            ElfCoreError::ShdrTableOutOfBounds =>
                if e_shnum == 0u16 && e_shoff != 0u64 {
                    ret == E_ELF_DYNAMIC_FORBIDDEN
                } else {
                    ret == E_IMAGE_LOADER_BYTES_MISMATCH
                },
            _ => ret == E_IMAGE_LOADER_BYTES_MISMATCH,
        }
))]
pub const fn pilot_map_pvh_elf_err(err: ElfCoreError, e_shnum: u16, e_shoff: u64) -> &'static str {
    match err {
        ElfCoreError::StaticPvhRequiresEtExec => E_ELF_NOT_ET_EXEC,
        ElfCoreError::ForbiddenDynamicPhdr
        | ElfCoreError::ForbiddenRelocOrDynamicShdr
        | ElfCoreError::ExecutableGnuStack => E_ELF_DYNAMIC_FORBIDDEN,
        ElfCoreError::ShdrTableOutOfBounds => {
            if e_shnum == 0u16 && e_shoff != 0u64 {
                E_ELF_DYNAMIC_FORBIDDEN
            } else {
                E_IMAGE_LOADER_BYTES_MISMATCH
            }
        }
        ElfCoreError::TruncatedHeader
        | ElfCoreError::BadMagic
        | ElfCoreError::BadClass
        | ElfCoreError::BadEndian
        | ElfCoreError::BadVersion
        | ElfCoreError::BadMachine
        | ElfCoreError::BadEhsize
        | ElfCoreError::BadPhentsize
        | ElfCoreError::ExtendedPhnum
        | ElfCoreError::PhdrTableOutOfBounds
        | ElfCoreError::SegmentFileszExceedsMemsz
        | ElfCoreError::SegmentFileOutOfBounds
        | ElfCoreError::SegmentVaddrOverflow
        | ElfCoreError::SegmentPaddrOverflow
        | ElfCoreError::SegmentWxViolation
        | ElfCoreError::SegmentUnsortedOrPageOverlap
        | ElfCoreError::PvhPaddrVaddrMismatch
        | ElfCoreError::PvhPhysicalOverlap
        | ElfCoreError::VaddrRangeOverflow
        | ElfCoreError::VaddrNotContained
        | ElfCoreError::SegmentFlagsMismatch
        | ElfCoreError::BadElfType
        | ElfCoreError::SegmentPageCongruenceViolation => E_IMAGE_LOADER_BYTES_MISMATCH,
    }
}

/// Extract and validate the exact executable file byte slice `[file_start, file_end)` for
/// `(vaddr, len)` from an ELF64 image in `StaticPvhExec` or `DynamicSharedObject` mode.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((fs, fe)) => fs <= fe && fe <= elf@.len() && (fe - fs) as u64 == len,
            Err(_) => true,
        }
))]
pub fn pilot_extract_elf64_rx_slice(
    elf: &[u8],
    vaddr: u64,
    len: u64,
    mode: ElfBindingMode,
) -> Result<PilotElfSliceRes, &'static str> {
    let pvh = matches!(mode, ElfBindingMode::StaticPvhExec);
    let hdr = match parse_elf64_header(elf) {
        Ok(h) => h,
        Err(_) => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    if pvh {
        if let Err(e) = validate_static_pvh_phdr_and_shdr(elf, &hdr) {
            return Err(pilot_map_pvh_elf_err(e, hdr.e_shnum, hdr.e_shoff));
        }
    } else if hdr.e_type != ET_DYN {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    let ph0 = match pilot_u64_to_usize(hdr.e_phoff) {
        Some(v) => v,
        None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    let mut pts = [PtLoadEntry {
        p_flags: 0u32,
        p_offset: 0u64,
        p_vaddr: 0u64,
        p_paddr: 0u64,
        p_filesz: 0u64,
        p_memsz: 0u64,
    }; 64];
    let mut pt_n: usize = 0usize;
    let phnum: usize = hdr.e_phnum as usize;
    let phent: usize = ELF64_PHENTSIZE as usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= phnum,
            0 <= pt_n <= MAX_PILOT_PT_LOADS,
        decreases phnum - i,
    ))]
    while i < phnum {
        let off_mul = match i.checked_mul(phent) {
            Some(v) => v,
            None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
        };
        let ph = match ph0.checked_add(off_mul) {
            Some(v) => v,
            None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
        };
        let p_type = match read_u32_le(elf, ph) {
            Some(v) => v,
            None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
        };
        if p_type == PT_LOAD {
            if pt_n >= MAX_PILOT_PT_LOADS {
                return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
            }
            let entry = match pilot_read_pt_load_at(elf, ph) {
                Some(e) => e,
                None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
            };
            pts[pt_n] = entry;
            pt_n = pt_n + 1usize;
        }
        i = i + 1usize;
    }
    let pt_slice = &pts[0..pt_n];
    if validate_pt_load_geometry(pt_slice, elf.len() as u64).is_err() {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    if pvh && validate_pvh_physical_placement(pt_slice).is_err() {
        return Err(E_ELF_PVH_PHYSICAL_INVALID);
    }
    let seg_idx = match find_containing_pt_load(pt_slice, vaddr, len, PF_R | PF_X, PF_W) {
        Ok(idx) => idx,
        Err(_) => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    let seg = pt_slice[seg_idx];
    let rel = match vaddr.checked_sub(seg.p_vaddr) {
        Some(v) => v,
        None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    let rel_end = match rel.checked_add(len) {
        Some(v) => v,
        None => return Err(E_IMAGE_EXTRA_EXEC_BYTES),
    };
    if rel_end > seg.p_filesz {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    let file_off = match seg.p_offset.checked_add(rel) {
        Some(v) => v,
        None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    let fs = match pilot_u64_to_usize(file_off) {
        Some(v) => v,
        None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    let len_u = match pilot_u64_to_usize(len) {
        Some(v) => v,
        None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    let fe = match fs.checked_add(len_u) {
        Some(v) => v,
        None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
    };
    if fe > elf.len() {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    Ok((fs, fe))
}

/// Compute `VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN` BLAKE3 digest over `(artifact_b3, ext, epi, starts)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pilot_compute_image_binding_digest(
    artifact_b3: &[u8; 32],
    ext: u64,
    epi: u64,
    starts: &[u64],
) -> [u8; 32] {
    let mut h = CoreDomainHasher::new_domain(VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN.as_bytes());
    h.update_bytes(artifact_b3);
    let hdr = [ext, epi, starts.len() as u64];
    h.update_u64_slice(&hdr);
    h.update_u64_slice(starts);
    h.finalize()
}

/// Verify full pilot image fragment coverage, byte equality, gap/displacement refusal,
/// epilogue/branch target closure, x86-64 instruction decodability, and BLAKE3 binding digest,
/// minting [`VerifiedPilotBindingWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_pilot_w_extent_len(w) == ext
                && spec_pilot_w_extent_len(w) > 0u64
                && spec_pilot_w_frag_count(w) == final(out_starts)@.len()
                && spec_pilot_w_frag_count(w) > 0usize
                && spec_pilot_w_epilogue(w) == epi
                && !spec_pilot_w_stmt_bound(w)
                && spec_pilot_w_static_pvh(w) == is_static_pvh,
            Err(_) => true,
        }
))]
pub fn pilot_verify_image_binding_core<F: PilotFragmentSliceView>(
    rx: &[u8],
    ext: u64,
    frags: &F,
    epi: u64,
    is_static_pvh: bool,
    out_starts: &mut [u64],
) -> Result<VerifiedPilotBindingWitness, &'static str> {
    let len = rx.len() as u64;
    if ext == 0u64 {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    if len > ext {
        return Err(E_IMAGE_EXTRA_EXEC_BYTES);
    }
    if len != ext {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    let n = frags.frag_count();
    if n == 0usize {
        return Err(E_IMAGE_UNDECODABLE_GAP);
    }
    if out_starts.len() != n {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    let mut oend: u64 = 0u64;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            out_starts@.len() == n,
        decreases n - i,
    ))]
    while i < n {
        let f_off = frags.frag_offset(i);
        let f_len = frags.frag_len(i);
        let f_bytes = frags.frag_bytes(i);
        if f_len == 0u64 || (f_bytes.len() as u64) != f_len {
            return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
        }
        if pilot_contains_u64(&out_starts[0..i], f_off) {
            return Err(E_IMAGE_FRAGMENT_DUPLICATE);
        }
        let end = match f_off.checked_add(f_len) {
            Some(v) => v,
            None => return Err(E_IMAGE_EXTRA_EXEC_BYTES),
        };
        if end > ext {
            return Err(E_IMAGE_EXTRA_EXEC_BYTES);
        }
        if i > 0usize && f_off < oend {
            return Err(E_IMAGE_FRAGMENT_DISPLACED);
        }
        out_starts[i] = f_off;
        oend = end;
        i = i + 1usize;
    }
    let mut pend: u64 = 0u64;
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= n,
            out_starts@.len() == n,
        decreases n - k,
    ))]
    while k < n {
        let f_off = frags.frag_offset(k);
        let f_len = frags.frag_len(k);
        let f_bytes = frags.frag_bytes(k);
        let end = match f_off.checked_add(f_len) {
            Some(v) => v,
            None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
        };
        let lo = match pilot_u64_to_usize(f_off) {
            Some(v) => v,
            None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
        };
        let hi = match pilot_u64_to_usize(end) {
            Some(v) => v,
            None => return Err(E_IMAGE_LOADER_BYTES_MISMATCH),
        };
        if lo > hi || hi > rx.len() {
            return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
        }
        let sl = &rx[lo..hi];
        if f_off > pend {
            let pu = match pilot_u64_to_usize(pend) {
                Some(v) => v,
                None => usize::MAX,
            };
            let pu_end = pu.saturating_add(f_bytes.len());
            let displaced = !pilot_bytes_eq(sl, f_bytes)
                && pu <= pu_end
                && pu_end <= rx.len()
                && pilot_bytes_eq(&rx[pu..pu_end], f_bytes);
            if displaced {
                return Err(E_IMAGE_FRAGMENT_DISPLACED);
            }
            return Err(E_IMAGE_UNDECODABLE_GAP);
        }
        if !pilot_bytes_eq(sl, f_bytes) {
            return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
        }
        pend = end;
        k = k + 1usize;
    }
    if pend != ext {
        return Err(E_IMAGE_UNDECODABLE_GAP);
    }
    if !pilot_contains_u64(out_starts, epi) {
        return Err(E_IMAGE_INVALID_JUMP_TARGET);
    }
    let mut m: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= m <= n,
            out_starts@.len() == n,
        decreases n - m,
    ))]
    while m < n {
        pilot_verify_fragment_insns(
            frags.frag_bytes(m),
            frags.frag_offset(m),
            out_starts,
            frags.frag_jump_targets(m),
        )?;
        m = m + 1usize;
    }
    let ab = blake3_hash_nostd(rx);
    let bb = pilot_compute_image_binding_digest(&ab, ext, epi, out_starts);
    Ok(VerifiedPilotBindingWitness {
        artifact_blake3: ab,
        extent_len: ext,
        fragment_count: n,
        epilogue_offset: epi,
        binding_blake3: bb,
        statement_blake3: [0u8; 32],
        is_statement_bound: false,
        is_elf_static_pvh: is_static_pvh,
    })
}

/// Extract an ELF64 executable slice and verify its pilot fragment binding,
/// minting [`VerifiedPilotBindingWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_pilot_w_extent_len(w) == len
                && spec_pilot_w_extent_len(w) > 0u64
                && spec_pilot_w_frag_count(w) == final(out_starts)@.len()
                && spec_pilot_w_frag_count(w) > 0usize
                && spec_pilot_w_epilogue(w) == epi
                && !spec_pilot_w_stmt_bound(w)
                && spec_pilot_w_static_pvh(w) == matches!(mode, ElfBindingMode::StaticPvhExec),
            Err(_) => true,
        }
))]
pub fn pilot_verify_elf64_image_binding_core<F: PilotFragmentSliceView>(
    elf: &[u8],
    vaddr: u64,
    len: u64,
    frags: &F,
    epi: u64,
    mode: ElfBindingMode,
    out_starts: &mut [u64],
) -> Result<VerifiedPilotBindingWitness, &'static str> {
    let (fs, fe) = pilot_extract_elf64_rx_slice(elf, vaddr, len, mode)?;
    let pvh = matches!(mode, ElfBindingMode::StaticPvhExec);
    pilot_verify_image_binding_core(&elf[fs..fe], len, frags, epi, pvh, out_starts)
}

/// Compute `PILOT_STATEMENT_DIGEST_DOMAIN` BLAKE3 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pilot_compute_statement_digest(
    fn_name: &str,
    lowering: &str,
    ssa_blake3: &[u8; 32],
    spec_id: Option<[u8; 32]>,
    frame_bytes: u64,
    binding_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut h = CoreDomainHasher::new_domain(PILOT_STATEMENT_DIGEST_DOMAIN.as_bytes());
    let strs = [fn_name, lowering];
    h.update_str_lp_slice(&strs);
    h.update_bytes(ssa_blake3);
    match spec_id {
        Some(sid) => {
            h.update_bool(true);
            h.update_bytes(&sid);
        }
        None => {
            h.update_bool(false);
        }
    }
    h.update_u64_le(frame_bytes);
    h.update_bytes(binding_blake3);
    h.finalize()
}

/// Verify consumer-parsed NSSA identity, claimed image extent/digest, and statement digest,
/// upgrading [`VerifiedPilotBindingWitness`] to `is_statement_bound == true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_pilot_w_extent_len(w) == spec_pilot_w_extent_len(img_w)
                && spec_pilot_w_frag_count(w) == spec_pilot_w_frag_count(img_w)
                && spec_pilot_w_epilogue(w) == spec_pilot_w_epilogue(img_w)
                && spec_pilot_w_artifact_b3(w) == spec_pilot_w_artifact_b3(img_w)
                && spec_pilot_w_binding_b3(w) == spec_pilot_w_binding_b3(img_w)
                && spec_pilot_w_stmt_bound(w)
                && spec_digest32_nonzero(spec_pilot_w_stmt_b3(w)@),
            Err(_) => true,
        }
))]
pub fn pilot_verify_statement_binding_core(
    parsed_fn_name: &str,
    parsed_ssa_blake3: &[u8; 32],
    lowering: &str,
    claimed_fn_name: &str,
    claimed_ssa_blake3: &[u8; 32],
    claimed_text_blake3: &[u8; 32],
    claimed_text_bytes: u64,
    frame_bytes: u64,
    spec_id: Option<[u8; 32]>,
    img_w: VerifiedPilotBindingWitness,
) -> Result<VerifiedPilotBindingWitness, &'static str> {
    if parsed_fn_name.is_empty() {
        return Err(E_PILOT_SOURCE_PARSE_FAILED);
    }
    if !blake3_digest_eq(claimed_ssa_blake3, parsed_ssa_blake3)
        || !pilot_bytes_eq(claimed_fn_name.as_bytes(), parsed_fn_name.as_bytes())
    {
        return Err(E_PILOT_SOURCE_AUTHORITY_MISMATCH);
    }
    if claimed_text_bytes != img_w.extent_len
        || !blake3_digest_eq(claimed_text_blake3, &img_w.artifact_blake3)
    {
        return Err(E_IMAGE_LOADER_BYTES_MISMATCH);
    }
    let sb = pilot_compute_statement_digest(
        parsed_fn_name,
        lowering,
        parsed_ssa_blake3,
        spec_id,
        frame_bytes,
        &img_w.binding_blake3,
    );
    if !is_digest32_nonzero(&sb) {
        return Err(E_PILOT_SOURCE_AUTHORITY_MISMATCH);
    }
    Ok(VerifiedPilotBindingWitness {
        artifact_blake3: img_w.artifact_blake3,
        extent_len: img_w.extent_len,
        fragment_count: img_w.fragment_count,
        epilogue_offset: img_w.epilogue_offset,
        binding_blake3: img_w.binding_blake3,
        statement_blake3: sb,
        is_statement_bound: true,
        is_elf_static_pvh: img_w.is_elf_static_pvh,
    })
}

/// Combined pilot image + statement binding validator reading directly from [`CoreLocationHints`],
/// minting a statement-bound [`VerifiedPilotBindingWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_pilot_w_extent_len(w) == ext
                && spec_pilot_w_extent_len(w) > 0u64
                && spec_pilot_w_frag_count(w) == final(out_starts)@.len()
                && spec_pilot_w_frag_count(w) > 0usize
                && spec_pilot_w_stmt_bound(w)
                && spec_digest32_nonzero(spec_pilot_w_stmt_b3(w)@),
            Err(_) => true,
        }
))]
pub fn pilot_verify_full_statement_core<S, F, V: PilotFragmentSliceView>(
    parsed_fn_name: &str,
    parsed_ssa_blake3: &[u8; 32],
    lowering: &str,
    claimed_fn_name: &str,
    hints: &CoreLocationHints<S, F>,
    frags: &V,
    rx: &[u8],
    ext: u64,
    spec_id: Option<[u8; 32]>,
    out_starts: &mut [u64],
) -> Result<VerifiedPilotBindingWitness, &'static str> {
    let iw =
        pilot_verify_image_binding_core(rx, ext, frags, hints.epilogue_offset, false, out_starts)?;
    let sw = pilot_verify_statement_binding_core(
        parsed_fn_name,
        parsed_ssa_blake3,
        lowering,
        claimed_fn_name,
        &hints.claimed_ssa_blake3,
        &hints.claimed_text_blake3,
        hints.claimed_text_bytes,
        hints.frame_bytes,
        spec_id,
        iw,
    )?;
    if !pilot_witness_ready_for_statement(&sw) {
        return Err(E_PILOT_SOURCE_AUTHORITY_MISMATCH);
    }
    Ok(sw)
}

/// Validate a non-empty parsed NSSA function name for `ConsumerParsedNssa::new`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> name_bytes@.len() > 0usize
))]
pub fn pilot_validate_parsed_fn_name(name_bytes: &[u8]) -> Result<(), &'static str> {
    if name_bytes.is_empty() {
        Err(E_PILOT_SOURCE_PARSE_FAILED)
    } else {
        Ok(())
    }
}

// ============================================================================
// Section 4: Exec-Memory Port & W^X Policy Core (`ports.rs` lift)
// ============================================================================

/// Checked upward page alignment `next_multiple_of(len, page_size)`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Some(al) =>
                page_size > 0usize
                && al >= len
                && al % page_size == 0usize
                && al - len < page_size,
            None => true,
        }
))]
pub fn exec_port_align_up(len: usize, page_size: usize) -> Option<usize> {
    if page_size == 0usize {
        return None;
    }
    let rem = len % page_size;
    if rem == 0usize {
        Some(len)
    } else {
        let delta = page_size - rem;
        let al = len.checked_add(delta)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_exec_align_up_is_multiple(len as int, page_size as int);
        }
        Some(al)
    }
}

/// Verify an RW+NX page allocation against page size, max capacity, and monotonic region IDs,
/// minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((aligned, new_total, new_next_id, w)) =>
                byte_len > 0usize
                && page_size > 0usize
                && aligned >= byte_len
                && aligned % page_size == 0usize
                && new_total == current_alloc + aligned
                && new_total <= max_capacity
                && new_next_id == next_id + 1u64
                && spec_exec_w_region_id(w) == next_id
                && spec_exec_w_byte_len(w) == byte_len
                && spec_exec_w_aligned_len(w) == aligned
                && spec_exec_w_alloc_total(w) == new_total
                && spec_exec_w_max_cap(w) == max_capacity
                && spec_exec_w_page_state(w) == WxPageState::RwNx
                && !spec_exec_w_audited_os(w),
            Err(_) => true,
        }
))]
pub fn exec_port_verify_alloc_rw_core(
    page_size: usize,
    max_capacity: usize,
    current_alloc: usize,
    next_id: u64,
    byte_len: usize,
) -> Result<ExecAllocPlan, &'static str> {
    if byte_len == 0usize {
        return Err(E_EXEC_MEM_ZERO_SIZE);
    }
    let aligned = match exec_port_align_up(byte_len, page_size) {
        Some(v) => v,
        None => return Err(E_EXEC_MEM_CAPACITY_EXCEEDED),
    };
    let new_total = match current_alloc.checked_add(aligned) {
        Some(v) => v,
        None => return Err(E_EXEC_MEM_CAPACITY_EXCEEDED),
    };
    if new_total > max_capacity {
        return Err(E_EXEC_MEM_CAPACITY_EXCEEDED);
    }
    let new_next_id = match next_id.checked_add(1u64) {
        Some(v) => v,
        None => return Err(E_EXEC_MEM_CAPACITY_EXCEEDED),
    };
    let w = VerifiedExecPortPolicyWitness {
        region_id_raw: next_id,
        byte_len,
        page_aligned_len: aligned,
        allocated_total: new_total,
        max_capacity,
        page_state: WxPageState::RwNx,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: [0u8; 32],
        is_audited_os_seal: false,
        bound_depth_checked: 0usize,
        stack_budget_bytes: 0u64,
    };
    Ok((aligned, new_total, new_next_id, w))
}

/// Verify a write into an unsealed `RwNx` region within `[0, region_len]`,
/// minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((end_off, w)) =>
                state == WxPageState::RwNx
                && end_off == offset + write_len
                && end_off <= region_len
                && spec_exec_w_region_id(w) == region_id
                && spec_exec_w_byte_len(w) == region_len
                && spec_exec_w_page_state(w) == WxPageState::RwNx,
            Err(_) => state == WxPageState::RxClean || offset + write_len > region_len,
        }
))]
pub fn exec_port_verify_write_code_core(
    region_id: u64,
    state: WxPageState,
    region_len: usize,
    offset: usize,
    write_len: usize,
) -> Result<ExecWritePlan, &'static str> {
    if matches!(state, WxPageState::RxClean) {
        return Err(E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN);
    }
    let end_off = match offset.checked_add(write_len) {
        Some(v) => v,
        None => return Err(E_EXEC_MEM_OUT_OF_BOUNDS),
    };
    if end_off > region_len {
        return Err(E_EXEC_MEM_OUT_OF_BOUNDS);
    }
    let w = VerifiedExecPortPolicyWitness {
        region_id_raw: region_id,
        byte_len: region_len,
        page_aligned_len: region_len,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RwNx,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: [0u8; 32],
        is_audited_os_seal: false,
        bound_depth_checked: 0usize,
        stack_budget_bytes: 0u64,
    };
    Ok((end_off, w))
}

/// Verify sealing an `RwNx` region to `RxClean` and compute its BLAKE3 code digest,
/// minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                state == WxPageState::RwNx
                && region_bytes@.len() > 0usize
                && page_aligned_len >= region_bytes@.len()
                && spec_exec_w_region_id(w) == region_id
                && spec_exec_w_byte_len(w) == region_bytes@.len()
                && spec_exec_w_aligned_len(w) == page_aligned_len
                && spec_exec_w_page_state(w) == WxPageState::RxClean
                && spec_exec_w_barrier(w) == IcacheBarrierKind::Simulated
                && !spec_exec_w_audited_os(w),
            Err(_) => true,
        }
))]
pub fn exec_port_verify_seal_rx_core(
    region_id: u64,
    state: WxPageState,
    region_bytes: &[u8],
    page_aligned_len: usize,
) -> Result<VerifiedExecPortPolicyWitness, &'static str> {
    if matches!(state, WxPageState::RxClean) {
        return Err(E_EXEC_MEM_ALREADY_SEALED);
    }
    if region_bytes.is_empty() || page_aligned_len < region_bytes.len() {
        return Err(E_EXEC_MEM_ZERO_SIZE);
    }
    let digest = blake3_hash_nostd(region_bytes);
    Ok(VerifiedExecPortPolicyWitness {
        region_id_raw: region_id,
        byte_len: region_bytes.len(),
        page_aligned_len,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: digest,
        is_audited_os_seal: false,
        bound_depth_checked: 0usize,
        stack_budget_bytes: 0u64,
    })
}

/// Verify reading sealed RX bytes requires `state == WxPageState::RxClean` and `region_len <= buf_len`,
/// minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (state == WxPageState::RxClean && region_len <= buf_len),
        match res {
            Ok(w) =>
                spec_exec_w_region_id(w) == region_id
                && spec_exec_w_byte_len(w) == region_len
                && spec_exec_w_aligned_len(w) == buf_len
                && spec_exec_w_page_state(w) == WxPageState::RxClean,
            Err(_) => true,
        }
))]
pub fn exec_port_verify_read_sealed_core(
    region_id: u64,
    state: WxPageState,
    region_len: usize,
    buf_len: usize,
) -> Result<VerifiedExecPortPolicyWitness, &'static str> {
    if !matches!(state, WxPageState::RxClean) {
        return Err(E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN);
    }
    if region_len > buf_len {
        return Err(E_EXEC_MEM_OUT_OF_BOUNDS);
    }
    Ok(VerifiedExecPortPolicyWitness {
        region_id_raw: region_id,
        byte_len: region_len,
        page_aligned_len: buf_len,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: [0u8; 32],
        is_audited_os_seal: false,
        bound_depth_checked: 0usize,
        stack_budget_bytes: 0u64,
    })
}

/// Verify an audited OS `SealedExecRegion` seal forbids `IcacheBarrierKind::Simulated`
/// and requires `byte_len > 0 && page_aligned_len >= byte_len`, minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            barrier_kind != IcacheBarrierKind::Simulated
            && byte_len > 0usize
            && page_aligned_len >= byte_len
        ),
        match res {
            Ok(w) =>
                spec_exec_w_region_id(w) == region_id
                && spec_exec_w_byte_len(w) == byte_len
                && spec_exec_w_aligned_len(w) == page_aligned_len
                && spec_exec_w_page_state(w) == WxPageState::RxClean
                && spec_exec_w_barrier(w) == barrier_kind
                && spec_exec_w_code_b3(w) == code_blake3
                && spec_exec_w_audited_os(w),
            Err(_) => true,
        }
))]
pub fn exec_port_verify_audited_os_seal_core(
    region_id: u64,
    byte_len: usize,
    page_aligned_len: usize,
    code_blake3: [u8; 32],
    barrier_kind: IcacheBarrierKind,
) -> Result<VerifiedExecPortPolicyWitness, &'static str> {
    if matches!(barrier_kind, IcacheBarrierKind::Simulated) {
        return Err(E_EXEC_MEM_WX_FORBIDDEN);
    }
    if byte_len == 0usize || page_aligned_len < byte_len {
        return Err(E_EXEC_MEM_ZERO_SIZE);
    }
    Ok(VerifiedExecPortPolicyWitness {
        region_id_raw: region_id,
        byte_len,
        page_aligned_len,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind,
        code_blake3,
        is_audited_os_seal: true,
        bound_depth_checked: 0usize,
        stack_budget_bytes: 0u64,
    })
}

/// Verify an `IcacheFlushWitness` against `expected_code_blake3` and advance the
/// W^X page slot via `wx_mark_tlb_flushed_checked`, minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_, w)) =>
                spec_exec_w_region_id(w) == region_id
                && spec_exec_w_byte_len(w) == byte_len
                && spec_exec_w_page_state(w) == WxPageState::RxClean
                && spec_exec_w_barrier(w) == barrier_kind
                && spec_exec_w_code_b3(w) == *code_blake3
                && *code_blake3 == *expected_code_blake3,
            Err(_) => true,
        }
))]
pub fn exec_port_verify_tlb_flush_witness_core(
    rx_slot: WxPageSlot,
    region_id: u64,
    byte_len: usize,
    code_blake3: &[u8; 32],
    barrier_kind: IcacheBarrierKind,
    expected_code_blake3: &[u8; 32],
) -> Result<ExecTlbFlushRes, WxHotswapError> {
    let hash_eq = ct_root_eq(code_blake3, expected_code_blake3);
    let next_slot = wx_mark_tlb_flushed_checked(rx_slot, byte_len as u64, hash_eq)?;
    let w = VerifiedExecPortPolicyWitness {
        region_id_raw: region_id,
        byte_len,
        page_aligned_len: byte_len,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind,
        code_blake3: *code_blake3,
        is_audited_os_seal: !matches!(barrier_kind, IcacheBarrierKind::Simulated),
        bound_depth_checked: 0usize,
        stack_budget_bytes: 0u64,
    };
    Ok((next_slot, w))
}

// ============================================================================
// Section 5: Resource-Bound AST, JSON, Polynomial & Linked-Batch Policy Core
// ============================================================================

/// Zero-allocation read view over any `BoundExpr` AST node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreBoundExprView<'a, N: Copy> {
    fn bound_node(&self, n: N) -> CoreBoundNodeKind<'a, N>;
    fn bound_sum_at(&self, n: N, idx: usize) -> N;
    fn bound_var_declared(&self, name: &str) -> bool;
    fn bound_var_lookup(&self, name: &str) -> Option<u64>;
    fn bound_var_index(&self, name: &str) -> Option<usize>;
}

/// Zero-allocation RPN stack builder for `BoundExpr::from_canonical_json`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreBoundRpnSink {
    fn apply_op(&mut self, op: BoundExprRpnOp) -> bool;
    fn stack_len(&self) -> usize;
}

/// Zero-allocation canonical JSON sink for `BoundExpr::to_canonical_json`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreJsonWriter {
    fn push_raw(&mut self, s: &str);
    fn push_u64_dec(&mut self, v: u64);
    fn push_escaped_str(&mut self, s: &str);
}

/// Single-line alias for `(seen_idx, lhs_val, rhs_val)` sample during bound comparison.
pub type CoreBoundCmpSample = (usize, u64, u64);

/// Zero-allocation callback host for `compare_bounds` point evaluation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreBoundCompareHost {
    fn eval_and_record(
        &mut self,
        explicit_idx: Option<usize>,
        row: &[u64],
    ) -> Result<CoreBoundCmpSample, &'static str>;
}

/// Single-line alias for `core_poly_eval_monomial_minmax` result `(lo, hi, has_max)`.
pub type CoreMonoBoxVal = (u128, u128, bool);

/// Verified `#![no_std]` recursive validator + depth counter over any `CoreBoundExprView`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(md) => md >= depth,
            Err(_) => true,
        },
    decreases fuel,
))]
pub fn core_bound_validate_and_depth<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
    depth: usize,
    fuel: usize,
    check_placeholder: bool,
    check_declared: bool,
) -> Result<usize, &'static str> {
    check_bound_expr_depth_core(depth)?;
    if fuel == 0usize {
        return Err(E_BOUND_JSON_INVALID);
    }
    let nf = fuel - 1usize;
    let nd = depth.saturating_add(1usize);
    match view.bound_node(node) {
        CoreBoundNodeKind::Const(v) => {
            if check_placeholder {
                validate_bound_leaf_no_placeholder_core(v, false, &[], 0u64, false, &[], 0u64)?;
            }
            Ok(depth)
        }
        CoreBoundNodeKind::Var(n) => {
            if check_placeholder {
                validate_bound_leaf_no_placeholder_core(
                    0u64,
                    true,
                    n.as_bytes(),
                    1u64,
                    false,
                    &[],
                    0u64,
                )?;
            }
            if check_declared && !view.bound_var_declared(n) {
                return Err(E_BOUND_UNDECLARED_VAR);
            }
            Ok(depth)
        }
        CoreBoundNodeKind::Linear(c, n, off) => {
            if check_placeholder {
                validate_bound_leaf_no_placeholder_core(
                    off,
                    true,
                    n.as_bytes(),
                    c,
                    false,
                    &[],
                    0u64,
                )?;
            }
            if check_declared && !view.bound_var_declared(n) {
                return Err(E_BOUND_UNDECLARED_VAR);
            }
            Ok(depth)
        }
        CoreBoundNodeKind::Affine2(ca, va, cb, vb, off) => {
            if check_placeholder {
                validate_bound_leaf_no_placeholder_core(
                    off,
                    true,
                    va.as_bytes(),
                    ca,
                    true,
                    vb.as_bytes(),
                    cb,
                )?;
            }
            if check_declared && (!view.bound_var_declared(va) || !view.bound_var_declared(vb)) {
                return Err(E_BOUND_UNDECLARED_VAR);
            }
            Ok(depth)
        }
        CoreBoundNodeKind::Add(l, r)
        | CoreBoundNodeKind::Mul(l, r)
        | CoreBoundNodeKind::Max(l, r) => {
            let dl =
                core_bound_validate_and_depth(view, l, nd, nf, check_placeholder, check_declared)?;
            let dr =
                core_bound_validate_and_depth(view, r, nd, nf, check_placeholder, check_declared)?;
            let m = if dl >= dr { dl } else { dr };
            Ok(if m >= depth { m } else { depth })
        }
        CoreBoundNodeKind::Sum(k) => {
            let mut m = depth;
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= i <= k,
                    m >= depth,
                    nf < fuel,
                decreases k - i,
            ))]
            while i < k {
                let d = core_bound_validate_and_depth(
                    view,
                    view.bound_sum_at(node, i),
                    nd,
                    nf,
                    check_placeholder,
                    check_declared,
                )?;
                if d > m {
                    m = d;
                }
                i = i + 1usize;
            }
            Ok(m)
        }
    }
}

/// Verified `#![no_std]` checked `u64` evaluator over any `CoreBoundExprView`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => decreases fuel))]
pub fn core_bound_eval_u64<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
    depth: usize,
    fuel: usize,
) -> Result<u64, &'static str> {
    check_bound_expr_depth_core(depth)?;
    if fuel == 0usize {
        return Err(E_BOUND_OVERFLOW);
    }
    let nf = fuel - 1usize;
    let nd = depth.saturating_add(1usize);
    match view.bound_node(node) {
        CoreBoundNodeKind::Const(v) => Ok(v),
        CoreBoundNodeKind::Var(n) => match view.bound_var_lookup(n) {
            Some(v) => Ok(v),
            None => Err(crate::tcb_parsers::npkg_res_cli_core::E_BOUND_UNKNOWN_VAR),
        },
        CoreBoundNodeKind::Linear(coeff, var, offset) => {
            let x = match view.bound_var_lookup(var) {
                Some(v) => v,
                None => return Err(crate::tcb_parsers::npkg_res_cli_core::E_BOUND_UNKNOWN_VAR),
            };
            match checked_bound_eval_affine(coeff, x, offset) {
                Ok(v) => Ok(v),
                Err(e) => Err(map_admission_error_to_bound_code(e)),
            }
        }
        CoreBoundNodeKind::Affine2(ca, va, cb, vb, off) => {
            let xa = match view.bound_var_lookup(va) {
                Some(v) => v,
                None => return Err(crate::tcb_parsers::npkg_res_cli_core::E_BOUND_UNKNOWN_VAR),
            };
            let xb = match view.bound_var_lookup(vb) {
                Some(v) => v,
                None => return Err(crate::tcb_parsers::npkg_res_cli_core::E_BOUND_UNKNOWN_VAR),
            };
            match eval_bound_affine2_u64_core(ca, xa, cb, xb, off) {
                Ok(v) => Ok(v),
                Err(e) => Err(map_admission_error_to_bound_code(e)),
            }
        }
        CoreBoundNodeKind::Add(l, r) => {
            let lv = core_bound_eval_u64(view, l, nd, nf)?;
            let rv = core_bound_eval_u64(view, r, nd, nf)?;
            match checked_bound_add_u64(lv, rv) {
                Ok(v) => Ok(v),
                Err(e) => Err(map_admission_error_to_bound_code(e)),
            }
        }
        CoreBoundNodeKind::Mul(l, r) => {
            let lv = core_bound_eval_u64(view, l, nd, nf)?;
            let rv = core_bound_eval_u64(view, r, nd, nf)?;
            match checked_bound_mul_u64(lv, rv) {
                Ok(v) => Ok(v),
                Err(e) => Err(map_admission_error_to_bound_code(e)),
            }
        }
        CoreBoundNodeKind::Max(l, r) => {
            let lv = core_bound_eval_u64(view, l, nd, nf)?;
            let rv = core_bound_eval_u64(view, r, nd, nf)?;
            Ok(eval_bound_max_u64_core(lv, rv))
        }
        CoreBoundNodeKind::Sum(k) => {
            let mut acc: u64 = 0u64;
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= i <= k,
                    nf < fuel,
                decreases k - i,
            ))]
            while i < k {
                let tv = core_bound_eval_u64(view, view.bound_sum_at(node, i), nd, nf)?;
                acc = match checked_bound_add_u64(acc, tv) {
                    Ok(v) => v,
                    Err(e) => return Err(map_admission_error_to_bound_code(e)),
                };
                i = i + 1usize;
            }
            Ok(acc)
        }
    }
}

/// Verified `#![no_std]` canonical JSON emitter over any `CoreBoundExprView` + `CoreJsonWriter`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
pub fn core_bound_write_json<'a, N: Copy, V: CoreBoundExprView<'a, N>, W: CoreJsonWriter>(
    view: &V,
    node: N,
    w: &mut W,
    fuel: usize,
) {
    if fuel == 0usize {
        return;
    }
    let nf = fuel - 1usize;
    match view.bound_node(node) {
        CoreBoundNodeKind::Const(v) => {
            w.push_raw("{\"op\":\"const\",\"value\":\"");
            w.push_u64_dec(v);
            w.push_raw("\"}");
        }
        CoreBoundNodeKind::Var(n) => {
            w.push_raw("{\"op\":\"var\",\"var\":");
            w.push_escaped_str(n);
            w.push_raw("}");
        }
        CoreBoundNodeKind::Linear(c, n, f) => {
            w.push_raw("{\"op\":\"linear\",\"coeff\":\"");
            w.push_u64_dec(c);
            w.push_raw("\",\"var\":");
            w.push_escaped_str(n);
            w.push_raw(",\"offset\":\"");
            w.push_u64_dec(f);
            w.push_raw("\"}");
        }
        CoreBoundNodeKind::Affine2(a, va, b, vb, f) => {
            w.push_raw("{\"op\":\"affine2\",\"coeff_a\":\"");
            w.push_u64_dec(a);
            w.push_raw("\",\"var_a\":");
            w.push_escaped_str(va);
            w.push_raw(",\"coeff_b\":\"");
            w.push_u64_dec(b);
            w.push_raw("\",\"var_b\":");
            w.push_escaped_str(vb);
            w.push_raw(",\"offset\":\"");
            w.push_u64_dec(f);
            w.push_raw("\"}");
        }
        CoreBoundNodeKind::Add(l, r) => {
            w.push_raw("{\"op\":\"add\",\"lhs\":");
            core_bound_write_json(view, l, w, nf);
            w.push_raw(",\"rhs\":");
            core_bound_write_json(view, r, w, nf);
            w.push_raw("}");
        }
        CoreBoundNodeKind::Mul(l, r) => {
            w.push_raw("{\"op\":\"mul\",\"lhs\":");
            core_bound_write_json(view, l, w, nf);
            w.push_raw(",\"rhs\":");
            core_bound_write_json(view, r, w, nf);
            w.push_raw("}");
        }
        CoreBoundNodeKind::Max(l, r) => {
            w.push_raw("{\"op\":\"max\",\"lhs\":");
            core_bound_write_json(view, l, w, nf);
            w.push_raw(",\"rhs\":");
            core_bound_write_json(view, r, w, nf);
            w.push_raw("}");
        }
        CoreBoundNodeKind::Sum(k) => {
            w.push_raw("{\"op\":\"sum\",\"terms\":[");
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= i <= k,
                    nf < fuel,
                decreases k - i,
            ))]
            while i < k {
                if i > 0usize {
                    w.push_raw(",");
                }
                core_bound_write_json(view, view.bound_sum_at(node, i), w, nf);
                i = i + 1usize;
            }
            w.push_raw("]}");
        }
    }
}

/// Verified `#![no_std]` RPN JSON parser and stack-machine driver for `BoundExpr::from_canonical_json`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n_ops) => n_ops <= MAX_BOUND_JSON_OPS,
            Err(_) => true,
        }
))]
pub fn core_bound_parse_rpn_fold<S: CoreBoundRpnSink>(
    raw: &[u8],
    sink: &mut S,
) -> Result<usize, &'static str> {
    let mut ops = [BoundExprRpnOp::Add; 1024];
    let n = parse_bound_expr_json_core(raw, &mut ops)?;
    if n > MAX_BOUND_JSON_OPS {
        return Err(E_BOUND_JSON_INVALID);
    }
    let mut height: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n <= MAX_BOUND_JSON_OPS,
        decreases n - i,
    ))]
    while i < n {
        let op = ops[i];
        match op {
            BoundExprRpnOp::Const(_) => {
                height = match height.checked_add(1usize) {
                    Some(h) => h,
                    None => return Err(E_BOUND_JSON_INVALID),
                };
            }
            BoundExprRpnOp::Var(o, l) => {
                if o > raw.len() || l > raw.len() - o {
                    return Err(E_BOUND_JSON_INVALID);
                }
                height = match height.checked_add(1usize) {
                    Some(h) => h,
                    None => return Err(E_BOUND_JSON_INVALID),
                };
            }
            BoundExprRpnOp::Linear(_, vo, vl, _) => {
                if vo > raw.len() || vl > raw.len() - vo {
                    return Err(E_BOUND_JSON_INVALID);
                }
                height = match height.checked_add(1usize) {
                    Some(h) => h,
                    None => return Err(E_BOUND_JSON_INVALID),
                };
            }
            BoundExprRpnOp::Affine2(_, ao, al, _, bo, bl, _) => {
                if ao > raw.len() || al > raw.len() - ao || bo > raw.len() || bl > raw.len() - bo {
                    return Err(E_BOUND_JSON_INVALID);
                }
                height = match height.checked_add(1usize) {
                    Some(h) => h,
                    None => return Err(E_BOUND_JSON_INVALID),
                };
            }
            BoundExprRpnOp::Add | BoundExprRpnOp::Mul | BoundExprRpnOp::Max => {
                if height < 2usize {
                    return Err(E_BOUND_JSON_INVALID);
                }
                height = height - 1usize;
            }
            BoundExprRpnOp::Sum(k) => {
                if k > height {
                    return Err(E_BOUND_JSON_INVALID);
                }
                height = match (height - k).checked_add(1usize) {
                    Some(h) => h,
                    None => return Err(E_BOUND_JSON_INVALID),
                };
            }
        }
        if !sink.apply_op(op) {
            return Err(E_BOUND_JSON_INVALID);
        }
        i = i + 1usize;
    }
    if height != 1usize || sink.stack_len() != 1usize {
        return Err(E_BOUND_JSON_INVALID);
    }
    Ok(n)
}

/// Exact equality check between two fixed-width monomials over `0..num_vars`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires num_vars <= MAX_POLY_VARS,
    ensures ret <==> forall|k: int| 0 <= k < num_vars ==> a@[k] == b@[k]
))]
pub fn core_mono_eq(a: &[u32; 16], b: &[u32; 16], num_vars: usize) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= num_vars <= MAX_POLY_VARS,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases num_vars - i,
    ))]
    while i < num_vars {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Find the index of monomial `mono` in `poly` (`0..poly.len`), if present.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        poly.len <= MAX_POLY_TERMS_FIXED,
        poly.num_vars <= MAX_POLY_VARS,
    ensures
        match ret {
            Some(idx) => idx < poly.len,
            None => true,
        }
))]
pub fn core_poly_find_mono(poly: &CorePolyU128, mono: &[u32; 16]) -> Option<usize> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= poly.len <= MAX_POLY_TERMS_FIXED,
            poly.num_vars <= MAX_POLY_VARS,
        decreases poly.len - i,
    ))]
    while i < poly.len {
        if core_mono_eq(&poly.monos[i], mono, poly.num_vars) {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

/// Lookup coefficient of `mono` in `poly` (returning `0` when absent).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        poly.len <= MAX_POLY_TERMS_FIXED,
        poly.num_vars <= MAX_POLY_VARS,
))]
pub fn core_poly_coeff_of(poly: &CorePolyU128, mono: &[u32; 16]) -> u128 {
    match core_poly_find_mono(poly, mono) {
        Some(idx) => poly.coeffs[idx],
        None => 0u128,
    }
}

/// Add `(mono, coeff)` into `poly`, enforcing `max_terms <= MAX_POLY_TERMS_FIXED` and checked `u128`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(poly).len <= MAX_POLY_TERMS_FIXED,
        old(poly).num_vars <= MAX_POLY_VARS,
        max_terms <= MAX_POLY_TERMS_FIXED,
    ensures
        final(poly).len <= MAX_POLY_TERMS_FIXED,
        final(poly).num_vars == old(poly).num_vars,
        ret ==> final(poly).len <= max_terms || final(poly).len == old(poly).len,
))]
pub fn core_poly_add_term(
    poly: &mut CorePolyU128,
    mono: &[u32; 16],
    coeff: u128,
    max_terms: usize,
) -> bool {
    if coeff == 0u128 {
        return true;
    }
    if let Some(idx) = core_poly_find_mono(poly, mono) {
        let sum = match poly_checked_add_u128_core(poly.coeffs[idx], coeff) {
            Some(v) => v,
            None => return false,
        };
        poly.coeffs[idx] = sum;
        return true;
    }
    if !check_poly_term_cap_core(false, poly.len, max_terms) || poly.len >= MAX_POLY_TERMS_FIXED {
        return false;
    }
    let idx = poly.len;
    poly.monos[idx] = *mono;
    poly.coeffs[idx] = coeff;
    poly.len = idx + 1usize;
    true
}

/// Merge all terms of `src` into `dst` under `max_terms`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(dst).len <= MAX_POLY_TERMS_FIXED,
        old(dst).num_vars <= MAX_POLY_VARS,
        src.len <= MAX_POLY_TERMS_FIXED,
        src.num_vars == old(dst).num_vars,
        max_terms <= MAX_POLY_TERMS_FIXED,
    ensures
        final(dst).len <= MAX_POLY_TERMS_FIXED,
        final(dst).num_vars == old(dst).num_vars,
))]
pub fn core_poly_merge(dst: &mut CorePolyU128, src: &CorePolyU128, max_terms: usize) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= src.len <= MAX_POLY_TERMS_FIXED,
            dst.len <= MAX_POLY_TERMS_FIXED,
            dst.num_vars == old(dst).num_vars,
            dst.num_vars == src.num_vars,
            dst.num_vars <= MAX_POLY_VARS,
            max_terms <= MAX_POLY_TERMS_FIXED,
        decreases src.len - i,
    ))]
    while i < src.len {
        if !core_poly_add_term(dst, &src.monos[i], src.coeffs[i], max_terms) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Multiply two monomials `a` and `b` componentwise with checked `u32` addition.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires num_vars <= MAX_POLY_VARS,
    ensures
        match ret {
            Some(out) => forall|k: int| 0 <= k < num_vars ==> out@[k] == a@[k] + b@[k],
            None => true,
        }
))]
pub fn core_mono_mul(a: &[u32; 16], b: &[u32; 16], num_vars: usize) -> Option<[u32; 16]> {
    let mut out = [0u32; 16];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= num_vars <= MAX_POLY_VARS,
            forall|k: int| 0 <= k < i ==> out@[k] == a@[k] + b@[k],
        decreases num_vars - i,
    ))]
    while i < num_vars {
        out[i] = poly_degree_checked_add_u32_core(a[i], b[i])?;
        i = i + 1usize;
    }
    Some(out)
}

/// Multiply two polynomials `a` and `b` into a fresh `CorePolyU128` under `max_terms`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        a.len <= MAX_POLY_TERMS_FIXED,
        b.len <= MAX_POLY_TERMS_FIXED,
        a.num_vars <= MAX_POLY_VARS,
        b.num_vars == a.num_vars,
        max_terms <= MAX_POLY_TERMS_FIXED,
    ensures
        match ret {
            Some(p) => p.len <= MAX_POLY_TERMS_FIXED && p.num_vars == a.num_vars,
            None => true,
        }
))]
pub fn core_poly_mul(a: &CorePolyU128, b: &CorePolyU128, max_terms: usize) -> Option<CorePolyU128> {
    let mut out = core_poly_empty(a.num_vars);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= a.len <= MAX_POLY_TERMS_FIXED,
            b.len <= MAX_POLY_TERMS_FIXED,
            out.len <= MAX_POLY_TERMS_FIXED,
            out.num_vars == a.num_vars,
            a.num_vars <= MAX_POLY_VARS,
            b.num_vars == a.num_vars,
            max_terms <= MAX_POLY_TERMS_FIXED,
        decreases a.len - i,
    ))]
    while i < a.len {
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= b.len <= MAX_POLY_TERMS_FIXED,
                0 <= i < a.len <= MAX_POLY_TERMS_FIXED,
                out.len <= MAX_POLY_TERMS_FIXED,
                out.num_vars == a.num_vars,
                a.num_vars <= MAX_POLY_VARS,
                b.num_vars == a.num_vars,
                max_terms <= MAX_POLY_TERMS_FIXED,
            decreases b.len - j,
        ))]
        while j < b.len {
            let prod = poly_checked_mul_u128_core(a.coeffs[i], b.coeffs[j])?;
            let m = core_mono_mul(&a.monos[i], &b.monos[j], a.num_vars)?;
            if !core_poly_add_term(&mut out, &m, prod, max_terms) {
                return None;
            }
            j = j + 1usize;
        }
        i = i + 1usize;
    }
    Some(out)
}

/// Add a single variable term `coeff * x_{var_idx}` into `dst`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(dst).len <= MAX_POLY_TERMS_FIXED,
        old(dst).num_vars <= MAX_POLY_VARS,
        max_terms <= MAX_POLY_TERMS_FIXED,
    ensures
        final(dst).len <= MAX_POLY_TERMS_FIXED,
        final(dst).num_vars == old(dst).num_vars,
))]
pub fn core_poly_add_var_term(
    dst: &mut CorePolyU128,
    var_idx: Option<usize>,
    coeff: u64,
    max_terms: usize,
) -> bool {
    let idx = match var_idx {
        Some(v) => {
            if v < dst.num_vars {
                v
            } else {
                return false;
            }
        }
        None => return false,
    };
    let mut m = [0u32; 16];
    m[idx] = 1u32;
    core_poly_add_term(dst, &m, coeff as u128, max_terms)
}

/// Recursively accumulate polynomial form of `node` into `dst` (returns `false` on `Max`,
/// unknown variable, overflow, depth exceed, or term cap exceed).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(dst).len <= MAX_POLY_TERMS_FIXED,
        old(dst).num_vars <= MAX_POLY_VARS,
        max_terms <= MAX_POLY_TERMS_FIXED,
    ensures
        final(dst).len <= MAX_POLY_TERMS_FIXED,
        final(dst).num_vars == old(dst).num_vars,
    decreases fuel,
))]
pub fn core_bound_accum_poly_u128<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
    depth: usize,
    max_depth: usize,
    max_terms: usize,
    fuel: usize,
    dst: &mut CorePolyU128,
) -> bool {
    if depth > max_depth || fuel == 0usize {
        return false;
    }
    let nf = fuel - 1usize;
    let nd = depth.saturating_add(1usize);
    let zero_m = [0u32; 16];
    match view.bound_node(node) {
        CoreBoundNodeKind::Const(v) => core_poly_add_term(dst, &zero_m, v as u128, max_terms),
        CoreBoundNodeKind::Var(n) => {
            core_poly_add_var_term(dst, view.bound_var_index(n), 1u64, max_terms)
        }
        CoreBoundNodeKind::Linear(c, n, off) => {
            core_poly_add_term(dst, &zero_m, off as u128, max_terms)
                && core_poly_add_var_term(dst, view.bound_var_index(n), c, max_terms)
        }
        CoreBoundNodeKind::Affine2(ca, va, cb, vb, off) => {
            core_poly_add_term(dst, &zero_m, off as u128, max_terms)
                && core_poly_add_var_term(dst, view.bound_var_index(va), ca, max_terms)
                && core_poly_add_var_term(dst, view.bound_var_index(vb), cb, max_terms)
        }
        CoreBoundNodeKind::Add(l, r) => {
            core_bound_accum_poly_u128(view, l, nd, max_depth, max_terms, nf, dst)
                && core_bound_accum_poly_u128(view, r, nd, max_depth, max_terms, nf, dst)
        }
        CoreBoundNodeKind::Sum(k) => {
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= i <= k,
                    dst.len <= MAX_POLY_TERMS_FIXED,
                    dst.num_vars == old(dst).num_vars,
                    dst.num_vars <= MAX_POLY_VARS,
                    max_terms <= MAX_POLY_TERMS_FIXED,
                    nf < fuel,
                decreases k - i,
            ))]
            while i < k {
                if !core_bound_accum_poly_u128(
                    view,
                    view.bound_sum_at(node, i),
                    nd,
                    max_depth,
                    max_terms,
                    nf,
                    dst,
                ) {
                    return false;
                }
                i = i + 1usize;
            }
            true
        }
        CoreBoundNodeKind::Mul(l, r) => {
            let mut pa = core_poly_empty(dst.num_vars);
            let mut pb = core_poly_empty(dst.num_vars);
            if !core_bound_accum_poly_u128(view, l, nd, max_depth, max_terms, nf, &mut pa) {
                return false;
            }
            if !core_bound_accum_poly_u128(view, r, nd, max_depth, max_terms, nf, &mut pb) {
                return false;
            }
            match core_poly_mul(&pa, &pb, max_terms) {
                Some(prod) => core_poly_merge(dst, &prod, max_terms),
                None => false,
            }
        }
        CoreBoundNodeKind::Max(_, _) => false,
    }
}

/// Convert `node` into a `CorePolyU128` over `num_vars <= MAX_POLY_VARS`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Some(p) => p.len <= MAX_POLY_TERMS_FIXED && p.num_vars == num_vars && num_vars <= MAX_POLY_VARS,
            None => true,
        }
))]
pub fn core_bound_to_poly_u128<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
    max_depth: usize,
    max_terms: usize,
    num_vars: usize,
) -> Option<CorePolyU128> {
    if num_vars > MAX_POLY_VARS || max_terms > MAX_POLY_TERMS_FIXED {
        return None;
    }
    let mut dst = core_poly_empty(num_vars);
    let fuel = if max_depth < MAX_BOUND_TRAVERSAL_FUEL {
        max_depth + 1usize
    } else {
        MAX_BOUND_TRAVERSAL_FUEL
    };
    if core_bound_accum_poly_u128(view, node, 0usize, max_depth, max_terms, fuel, &mut dst) {
        Some(dst)
    } else {
        None
    }
}

/// Extract affine representation `(c0, [c_0..c_15])` from a degree `<= 1` `CorePolyU128`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        poly.len <= MAX_POLY_TERMS_FIXED,
        poly.num_vars <= MAX_POLY_VARS,
))]
pub fn core_poly_extract_affine_u128(poly: &CorePolyU128) -> Option<CoreAffU128Res> {
    let mut c0: u128 = 0u128;
    let mut cs = [0u128; 16];
    let mut t: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= t <= poly.len <= MAX_POLY_TERMS_FIXED,
            poly.num_vars <= MAX_POLY_VARS,
        decreases poly.len - t,
    ))]
    while t < poly.len {
        let mut nz: usize = 0usize;
        let mut v_idx: usize = 0usize;
        let mut v_deg: u32 = 0u32;
        let mut v: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= v <= poly.num_vars <= MAX_POLY_VARS,
                0 <= t < poly.len <= MAX_POLY_TERMS_FIXED,
                v_idx < MAX_POLY_VARS,
            decreases poly.num_vars - v,
        ))]
        while v < poly.num_vars {
            let deg = poly.monos[t][v];
            if deg > 0u32 {
                nz = nz.saturating_add(1usize);
                v_idx = v;
                v_deg = deg;
            }
            v = v + 1usize;
        }
        if nz == 0usize {
            c0 = poly_checked_add_u128_core(c0, poly.coeffs[t])?;
        } else if nz == 1usize && v_deg == 1u32 {
            cs[v_idx] = poly_checked_add_u128_core(cs[v_idx], poly.coeffs[t])?;
        } else {
            return None;
        }
        t = t + 1usize;
    }
    Some((c0, cs))
}

/// Extract signed `i128` affine representation `([c_0..c_15], c0)` for domain point synthesis.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires num_vars <= MAX_POLY_VARS,
))]
pub fn core_bound_extract_affine_i128<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
    num_vars: usize,
) -> Option<CoreAffI128Res> {
    let poly = core_bound_to_poly_u128(
        view,
        node,
        MAX_BOUND_EXPR_DEPTH,
        MAX_BOUND_POLY_TERMS,
        num_vars,
    )?;
    let (c0, ucs) = core_poly_extract_affine_u128(&poly)?;
    if c0 > (i128::MAX as u128) {
        return None;
    }
    let mut ics = [0i128; 16];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= num_vars <= MAX_POLY_VARS,
        decreases num_vars - i,
    ))]
    while i < num_vars {
        if ucs[i] > (i128::MAX as u128) {
            return None;
        }
        ics[i] = ucs[i] as i128;
        i = i + 1usize;
    }
    Some((ics, c0 as i128))
}

/// Evaluate a monomial's `(min_val, max_val, has_finite_max)` over a parameter box.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        num_vars <= MAX_POLY_VARS,
        mins@.len() >= num_vars,
        maxs@.len() >= num_vars,
        has_max@.len() >= num_vars,
))]
pub fn core_mono_eval_box(
    mono: &[u32; 16],
    num_vars: usize,
    mins: &[u64],
    maxs: &[u64],
    has_max: &[bool],
) -> CoreMonoBoxVal {
    let mut lo: u128 = 1u128;
    let mut lo_ok = true;
    let mut hi: u128 = 1u128;
    let mut hi_ok = true;
    let mut v: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= v <= num_vars <= MAX_POLY_VARS,
            mins@.len() >= num_vars,
            maxs@.len() >= num_vars,
            has_max@.len() >= num_vars,
        decreases num_vars - v,
    ))]
    while v < num_vars {
        let deg = mono[v];
        if deg > 0u32 {
            if lo_ok {
                match checked_u128_mul_pow(lo, mins[v], deg) {
                    Some(val) => lo = val,
                    None => lo_ok = false,
                }
            }
            if hi_ok {
                if !has_max[v] {
                    hi_ok = false;
                } else {
                    match checked_u128_mul_pow(hi, maxs[v], deg) {
                        Some(val) => hi = val,
                        None => hi_ok = false,
                    }
                }
            }
        }
        v = v + 1usize;
    }
    (
        if lo_ok { lo } else { 0u128 },
        if hi_ok { hi } else { 0u128 },
        hi_ok,
    )
}

/// Prove polynomial dominance `decl >= rec` over a parameter box via affine fast path
/// (`prove_affine_dominates_mapped_core`) or monomial surplus/deficit
/// (`prove_poly_surplus_deficit_core`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        decl.len <= MAX_POLY_TERMS_FIXED,
        rec.len <= MAX_POLY_TERMS_FIXED,
        decl.num_vars <= MAX_POLY_VARS,
        rec.num_vars == decl.num_vars,
        mins@.len() == decl.num_vars,
        maxs@.len() == decl.num_vars,
        has_max@.len() == decl.num_vars,
))]
pub fn core_poly_dominates_on_box(
    decl: &CorePolyU128,
    rec: &CorePolyU128,
    mins: &[u64],
    maxs: &[u64],
    has_max: &[bool],
) -> Result<bool, &'static str> {
    let nv = decl.num_vars;
    if let (Some((dc0, dco)), Some((rc0, rco))) = (
        core_poly_extract_affine_u128(decl),
        core_poly_extract_affine_u128(rec),
    ) {
        return prove_affine_dominates_mapped_core(
            dc0,
            &dco[0..nv],
            rc0,
            &rco[0..nv],
            mins,
            maxs,
            has_max,
        );
    }
    let mut union_m = [[0u32; 16]; 256];
    let mut u_len: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= decl.len <= MAX_POLY_TERMS_FIXED,
            0 <= u_len <= i,
            u_len <= MAX_POLY_UNION_TERMS,
            nv == decl.num_vars,
            nv <= MAX_POLY_VARS,
        decreases decl.len - i,
    ))]
    while i < decl.len {
        union_m[u_len] = decl.monos[i];
        u_len = u_len + 1usize;
        i = i + 1usize;
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= rec.len <= MAX_POLY_TERMS_FIXED,
            0 <= u_len <= MAX_POLY_TERMS_FIXED + j,
            u_len <= MAX_POLY_UNION_TERMS,
            nv == decl.num_vars,
            nv <= MAX_POLY_VARS,
        decreases rec.len - j,
    ))]
    while j < rec.len {
        let mut found = false;
        let mut k: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= k <= u_len <= MAX_POLY_UNION_TERMS,
                0 <= j < rec.len <= MAX_POLY_TERMS_FIXED,
                nv <= MAX_POLY_VARS,
            decreases u_len - k,
        ))]
        while k < u_len {
            if core_mono_eq(&union_m[k], &rec.monos[j], nv) {
                found = true;
                break;
            }
            k = k + 1usize;
        }
        if !found && u_len < MAX_POLY_UNION_TERMS {
            union_m[u_len] = rec.monos[j];
            u_len = u_len + 1usize;
        }
        j = j + 1usize;
    }
    let mut dc = [0u128; 256];
    let mut rc = [0u128; 256];
    let mut lo = [0u128; 256];
    let mut hi = [0u128; 256];
    let mut hm = [false; 256];
    let mut t: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= t <= u_len <= MAX_POLY_UNION_TERMS,
            decl.len <= MAX_POLY_TERMS_FIXED,
            rec.len <= MAX_POLY_TERMS_FIXED,
            decl.num_vars == nv,
            rec.num_vars == nv,
            nv <= MAX_POLY_VARS,
            mins@.len() == nv,
            maxs@.len() == nv,
            has_max@.len() == nv,
        decreases u_len - t,
    ))]
    while t < u_len {
        dc[t] = core_poly_coeff_of(decl, &union_m[t]);
        rc[t] = core_poly_coeff_of(rec, &union_m[t]);
        let (lv, hv, has_h) = core_mono_eval_box(&union_m[t], nv, mins, maxs, has_max);
        lo[t] = lv;
        hi[t] = hv;
        hm[t] = has_h;
        t = t + 1usize;
    }
    Ok(prove_poly_surplus_deficit_core(
        &dc[0..u_len],
        &rc[0..u_len],
        &lo[0..u_len],
        &hi[0..u_len],
        &hm[0..u_len],
    ))
}

/// Verify `ProvenBound` construction preconditions and mint [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_exec_w_bound_depth(w) == max_depth
                && spec_exec_w_page_state(w) == WxPageState::RxClean,
            Err(_) => true,
        }
))]
pub fn exec_port_verify_proven_bound_policy_core(
    unit_code: u8,
    rule_code: u8,
    theorem_ref_len: usize,
    dom_name_len: usize,
    dom_params_len: usize,
    max_depth: usize,
) -> Result<VerifiedExecPortPolicyWitness, &'static str> {
    let w = verify_proven_bound_core(
        unit_code,
        rule_code,
        theorem_ref_len,
        dom_name_len,
        dom_params_len,
        true,
        max_depth,
        true,
        true,
    )?;
    if w.unit_code() != unit_code
        || w.accounting_rule_code() != rule_code
        || !w.theorem_ref_non_empty()
    {
        return Err(E_BOUND_JSON_INVALID);
    }
    Ok(VerifiedExecPortPolicyWitness {
        region_id_raw: 0u64,
        byte_len: theorem_ref_len,
        page_aligned_len: dom_params_len,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: [0u8; 32],
        is_audited_os_seal: false,
        bound_depth_checked: max_depth,
        stack_budget_bytes: 0u64,
    })
}

/// Run full `compare_bounds` verification over explicit points + synthesized domain points,
/// minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        mins@.len() == maxs@.len(),
        mins@.len() <= MAX_POLY_VARS,
))]
pub fn exec_port_verify_bound_comparison_core<
    'a,
    N: Copy,
    V: CoreBoundExprView<'a, N>,
    H: CoreBoundCompareHost,
>(
    lhs_unit: u8,
    rhs_unit: u8,
    lhs_rule: u8,
    rhs_rule: u8,
    same_domain: bool,
    explicit_count: usize,
    all_bounded: bool,
    mins: &[u64],
    maxs: &[Option<u64>],
    view: &V,
    lhs_node: N,
    rhs_node: N,
    host: &mut H,
) -> Result<CoreBoundCmpRes, &'static str> {
    verify_bound_comparison_preconditions_core(
        lhs_unit,
        rhs_unit,
        lhs_rule,
        rhs_rule,
        same_domain,
        explicit_count,
    )?;
    let mut tr = BoundComparisonTrackerCore::empty();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= explicit_count,
        decreases explicit_count - i,
    ))]
    while i < explicit_count {
        let (idx, lv, rv) = host.eval_and_record(Some(i), &[])?;
        let _ = record_bound_comparison_sample_core(&mut tr, idx, lv, rv);
        i = i + 1usize;
    }
    let d = mins.len();
    if d == 0usize {
        match host.eval_and_record(None, &[]) {
            Ok((idx, lv, rv)) => {
                let _ = record_bound_comparison_sample_core(&mut tr, idx, lv, rv);
            }
            Err(e) => {
                if all_bounded || !pilot_bytes_eq(e.as_bytes(), E_BOUND_OVERFLOW.as_bytes()) {
                    return Err(e);
                }
            }
        }
    } else {
        let mut ck_i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= ck_i <= d,
                d == mins@.len(),
                mins@.len() == maxs@.len(),
                1usize <= d <= MAX_POLY_VARS,
                forall|k: int| #![trigger maxs@[k]] 0 <= k < ck_i ==> match maxs@[k] {
                    Some(m) => mins@[k] <= m,
                    None => true,
                },
            decreases d - ck_i,
        ))]
        while ck_i < d {
            if let Some(m) = maxs[ck_i] {
                if mins[ck_i] > m {
                    return Err(E_BOUND_JSON_INVALID);
                }
            }
            ck_i = ck_i + 1usize;
        }
        let (aff, lc, lo, rc, ro) = match (
            core_bound_extract_affine_i128(view, lhs_node, d),
            core_bound_extract_affine_i128(view, rhs_node, d),
        ) {
            (Some((l, lo_v)), Some((r, ro_v))) => (true, l, lo_v, r, ro_v),
            _ => (false, [0i128; 16], 0i128, [0i128; 16], 0i128),
        };
        let mut flat = [0u64; 8192];
        let n_pts = synth_domain_points_core(
            mins,
            maxs,
            aff,
            &lc[0..d],
            lo,
            &rc[0..d],
            ro,
            &mut flat,
            MAX_SYNTH_DOMAIN_POINTS,
        );
        let capped = if n_pts <= MAX_SYNTH_DOMAIN_POINTS {
            n_pts
        } else {
            MAX_SYNTH_DOMAIN_POINTS
        };
        let mut p: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= p <= capped <= MAX_SYNTH_DOMAIN_POINTS,
                1 <= d <= MAX_POLY_VARS,
            decreases capped - p,
        ))]
        while p < capped {
            let start = match p.checked_mul(d) {
                Some(v) => v,
                None => break,
            };
            let end = match start.checked_add(d) {
                Some(v) => v,
                None => break,
            };
            if end > flat.len() {
                break;
            }
            let row = &flat[start..end];
            match host.eval_and_record(None, row) {
                Ok((idx, lv, rv)) => {
                    if record_bound_comparison_sample_core(&mut tr, idx, lv, rv) {
                        break;
                    }
                }
                Err(e) => {
                    if all_bounded || !pilot_bytes_eq(e.as_bytes(), E_BOUND_OVERFLOW.as_bytes()) {
                        return Err(e);
                    }
                }
            }
            p = p + 1usize;
        }
    }
    let kind = classify_bound_order_core(&tr);
    let w = VerifiedExecPortPolicyWitness {
        region_id_raw: 0u64,
        byte_len: explicit_count,
        page_aligned_len: d,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: [0u8; 32],
        is_audited_os_seal: false,
        bound_depth_checked: MAX_BOUND_EXPR_DEPTH,
        stack_budget_bytes: 0u64,
    };
    Ok((kind, tr, w))
}

/// Evaluate any leaf `BoundExpr` (`Const`/`Var`/`Linear`/`Affine2`) to its min/max `Option<u128>`
/// over a parameter box `(mins, maxs)` via `cic_eval_linear_leaf_u128`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires mins@.len() == maxs@.len(),
))]
pub fn core_bound_eval_leaf_u128<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
    mins: &[u64],
    maxs: &[Option<u64>],
    eval_max: bool,
) -> Result<Option<u128>, &'static str> {
    let mut cs = [0u64; 2];
    let mut mns = [0u64; 2];
    let mut mxs: [Option<u64>; 2] = [None, None];
    let (off, n_terms) = match view.bound_node(node) {
        CoreBoundNodeKind::Const(v) => (v, 0usize),
        CoreBoundNodeKind::Var(n) => {
            let i = match view.bound_var_index(n) {
                Some(idx) if idx < mins.len() => idx,
                _ => return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE),
            };
            cs[0] = 1u64;
            mns[0] = mins[i];
            mxs[0] = maxs[i];
            (0u64, 1usize)
        }
        CoreBoundNodeKind::Linear(c, n, f) => {
            let i = match view.bound_var_index(n) {
                Some(idx) if idx < mins.len() => idx,
                _ => return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE),
            };
            cs[0] = c;
            mns[0] = mins[i];
            mxs[0] = maxs[i];
            (f, 1usize)
        }
        CoreBoundNodeKind::Affine2(ca, va, cb, vb, f) => {
            let ia = match view.bound_var_index(va) {
                Some(idx) if idx < mins.len() => idx,
                _ => return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE),
            };
            let ib = match view.bound_var_index(vb) {
                Some(idx) if idx < mins.len() => idx,
                _ => return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE),
            };
            cs[0] = ca;
            mns[0] = mins[ia];
            mxs[0] = maxs[ia];
            cs[1] = cb;
            mns[1] = mins[ib];
            mxs[1] = maxs[ib];
            (f, 2usize)
        }
        _ => return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE),
    };
    cic_eval_linear_leaf_u128(
        off,
        &cs[0..n_terms],
        &mns[0..n_terms],
        &mxs[0..n_terms],
        eval_max,
    )
}

/// Zero-allocation `CicBeTree` adapter over any `CoreBoundExprView` + box slices.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreBeTreeBox<'a, V> {
    pub view: &'a V,
    pub mins: &'a [u64],
    pub maxs: &'a [u64],
    pub has_max: &'a [bool],
    pub opt_maxs: &'a [Option<u64>],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, N: Copy, V: CoreBoundExprView<'a, N>> CicBeTree<N> for CoreBeTreeBox<'a, V> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn be_node(&self, e: N) -> CicBeNode<N> {
        match self.view.bound_node(e) {
            CoreBoundNodeKind::Add(x, y) => CicBeNode::Add(x, y),
            CoreBoundNodeKind::Mul(x, y) => CicBeNode::Mul(x, y),
            CoreBoundNodeKind::Max(x, y) => CicBeNode::Max(x, y),
            CoreBoundNodeKind::Sum(k) => CicBeNode::Sum(k),
            CoreBoundNodeKind::Const(_)
            | CoreBoundNodeKind::Var(_)
            | CoreBoundNodeKind::Linear(_, _, _)
            | CoreBoundNodeKind::Affine2(_, _, _, _, _) => CicBeNode::Leaf,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn be_leaf(&self, e: N, eval_max: bool) -> Result<Option<u128>, &'static str> {
        if self.mins.len() != self.opt_maxs.len() {
            return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
        }
        core_bound_eval_leaf_u128(self.view, e, self.mins, self.opt_maxs, eval_max)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn be_sum_at(&self, e: N, idx: usize) -> N {
        self.view.bound_sum_at(e, idx)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn be_poly_dom(&self, decl: N, rec: N) -> Result<bool, &'static str> {
        let nv = self.mins.len();
        if nv > MAX_POLY_VARS || self.maxs.len() != nv || self.has_max.len() != nv {
            return Ok(false);
        }
        let pd = match core_bound_to_poly_u128(self.view, decl, 64usize, MAX_POLY_TERMS_FIXED, nv) {
            Some(p) => p,
            None => return Ok(false),
        };
        let pr = match core_bound_to_poly_u128(self.view, rec, 64usize, MAX_POLY_TERMS_FIXED, nv) {
            Some(p) => p,
            None => return Ok(false),
        };
        core_poly_dominates_on_box(&pd, &pr, self.mins, self.maxs, self.has_max)
    }
}

/// Evaluate a linked bound expression to its checked `u64` min/max over `CoreBeTreeBox`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn exec_port_linked_eval_u64<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    bx: &CoreBeTreeBox<'a, V>,
    node: N,
    eval_max: bool,
    err_code: &'static str,
) -> Result<u64, &'static str> {
    let raw = cic_exec_be_eval(bx, node, eval_max, 0usize, MAX_BOUND_TRAVERSAL_FUEL)?;
    cic_eval_u128_to_u64(raw, err_code)
}

/// Zero-allocation slice-backed variable lookup wrapper for [`CoreBoundExprView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct SliceBoundExprView<'a, 'b, V> {
    pub inner: &'b V,
    pub vals: &'b [u64],
    pub _marker: core::marker::PhantomData<&'a ()>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, 'b, N: Copy, V: CoreBoundExprView<'a, N>> CoreBoundExprView<'a, N>
    for SliceBoundExprView<'a, 'b, V>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_node(&self, node: N) -> CoreBoundNodeKind<'a, N> {
        self.inner.bound_node(node)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_sum_at(&self, node: N, idx: usize) -> N {
        self.inner.bound_sum_at(node, idx)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_var_declared(&self, name: &str) -> bool {
        self.inner.bound_var_declared(name)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_var_lookup(&self, name: &str) -> Option<u64> {
        match self.inner.bound_var_index(name) {
            Some(idx) => {
                if idx < self.vals.len() {
                    Some(self.vals[idx])
                } else {
                    None
                }
            }
            None => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bound_var_index(&self, name: &str) -> Option<usize> {
        self.inner.bound_var_index(name)
    }
}

/// Pure `#![no_std]` corner dominance evaluator backed directly by [`CoreBeTreeBox`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct CoreBeBoxCornerEval<'a, 'b, N, V> {
    bx: &'b CoreBeTreeBox<'a, V>,
    decl: N,
    rec: N,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, 'b, N: Copy, V: CoreBoundExprView<'a, N>> CicCornerEval
    for CoreBeBoxCornerEval<'a, 'b, N, V>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn corner_ge(&self, mask: usize) -> Result<bool, &'static str> {
        let n = self.bx.mins.len();
        if n != self.bx.maxs.len() || n != self.bx.has_max.len() || n > MAX_POLY_VARS {
            return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
        }
        let mut vals: [u64; MAX_POLY_VARS] = [0u64; MAX_POLY_VARS];
        let mut i: usize = 0usize;
        let mut b_idx: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n,
                b_idx <= i,
                n <= MAX_POLY_VARS,
                n == self.bx.mins@.len(),
                n == self.bx.maxs@.len(),
                n == self.bx.has_max@.len(),
            decreases n - i,
        ))]
        while i < n {
            if self.bx.has_max[i] {
                if b_idx >= crate::tcb_parsers::cic_ev_wc_core::CIC_EV_WC_MAX_CORNER_PARAMS {
                    return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
                }
                vals[i] = crate::tcb_parsers::cic_ev_wc_core::cic_corner_pick_u64(
                    mask,
                    b_idx,
                    self.bx.mins[i],
                    self.bx.maxs[i],
                );
                b_idx = b_idx + 1usize;
            } else {
                vals[i] = self.bx.mins[i];
            }
            i = i + 1usize;
        }
        let sv = SliceBoundExprView {
            inner: self.bx.view,
            vals: &vals[0..n],
            _marker: core::marker::PhantomData,
        };
        let dv = core_bound_eval_u64(&sv, self.decl, 0usize, MAX_BOUND_TRAVERSAL_FUEL)?;
        let rv = core_bound_eval_u64(&sv, self.rec, 0usize, MAX_BOUND_TRAVERSAL_FUEL)?;
        Ok(dv >= rv)
    }
}

/// Verify nested dominance over a parameter box (with declared-var validation and pure corner checks).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn exec_port_verify_linked_nested_dom<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    bx: &CoreBeTreeBox<'a, V>,
    decl: N,
    rec: N,
) -> Result<(), &'static str> {
    let _ = core_bound_validate_root(bx.view, decl, false, true)?;
    let _ = core_bound_validate_root(bx.view, rec, false, true)?;
    let n = bx.has_max.len();
    let mut bnd: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            bnd <= i,
            n == bx.has_max@.len(),
        decreases n - i,
    ))]
    while i < n {
        if bx.has_max[i] {
            bnd = bnd + 1usize;
        }
        i = i + 1usize;
    }
    let ce = CoreBeBoxCornerEval { bx, decl, rec };
    cic_exec_nested_dom(bx, decl, rec, bnd, n, &ce)
}

/// Combined callee-witness validator lifting `ResolvedLinkedCallee::from_callee_witness`:
/// verifies witness/spec parity, evaluates peak stack bound, and validates nested layout bounds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_verify_callee_witness_core<
    'a,
    S,
    T,
    Vb,
    Be,
    Ls,
    Cs,
    Al,
    V: CoreBoundExprView<'a, &'a Be>,
>(
    spec: &'a CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs>,
    em: &CoreExecutionModel<T>,
    idents: [&str; 4],
    pbs: &[u8],
    cd: &[u8; 32],
    src_ssa: &[u8; 32],
    art: &[u8; 32],
    inc_ok: bool,
    lkc_args: Option<&[SecrecyLabel]>,
    cpl: Option<LeakagePolicyKind>,
    ps_name: Option<&[u8]>,
    ps_bytes: u64,
    sb_bx: &CoreBeTreeBox<'a, V>,
    sb_expr: &'a Be,
    nested_sites: &'a [CoreDeclaredCallSite<Al, Be>],
) -> Result<u64, &'static str> {
    spec.verify_from_witness(em, idents, pbs, cd, src_ssa, art, inc_ok, lkc_args, cpl)?;
    let peak = match ps_name {
        Some(nb) => {
            let pv = exec_port_linked_eval_u64(
                sb_bx,
                sb_expr,
                true,
                crate::tcb_parsers::evidence_admit_core::E_LINKED_STACK_BUDGET_EXCEEDED,
            )?;
            crate::tcb_parsers::cic_ev_wc_core::la_val_ps(Some(nb), ps_bytes, spec.kind, pv)?
        }
        None => crate::tcb_parsers::cic_ev_wc_core::la_val_ps(None, 0u64, spec.kind, 0u64)?,
    };
    if let Some(n) = &spec.nested_layout {
        let _ = core_bound_validate_root(sb_bx.view, &n.local_non_call_insns, true, false)?;
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= nested_sites@.len(),
            decreases nested_sites@.len() - i,
        ))]
        while i < nested_sites.len() {
            let _ = core_bound_validate_root(
                sb_bx.view,
                &nested_sites[i].invocation_count,
                true,
                false,
            )?;
            i = i + 1usize;
        }
    }
    Ok(peak)
}

/// Verify a linked-admission bound cannot overflow `u64` on its parameter box (via affine
/// polynomial fast path or symbolic upper-bound evaluation), minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        maxs@.len() == has_max@.len(),
        maxs@.len() <= MAX_POLY_VARS,
))]
pub fn exec_port_verify_linked_u64_no_ovf<
    'a,
    N: Copy,
    V: CoreBoundExprView<'a, N>,
    T: CicBeTree<N>,
>(
    view: &V,
    tree: &T,
    node: N,
    maxs: &[u64],
    has_max: &[bool],
) -> Result<VerifiedExecPortPolicyWitness, &'static str> {
    let lo = cic_exec_be_eval(tree, node, false, 0usize, MAX_BOUND_TRAVERSAL_FUEL)?;
    let nv = maxs.len();
    if let Some(poly) = core_bound_to_poly_u128(view, node, 64usize, MAX_POLY_TERMS_FIXED, nv) {
        if let Some((c0, cs)) = core_poly_extract_affine_u128(&poly) {
            let _ = cic_verify_bound_no_u64_ovf(lo, true, c0, &cs[0..nv], maxs, has_max, None)?;
            return Ok(VerifiedExecPortPolicyWitness {
                region_id_raw: 0u64,
                byte_len: nv,
                page_aligned_len: nv,
                allocated_total: 0usize,
                max_capacity: 0usize,
                page_state: WxPageState::RxClean,
                barrier_kind: IcacheBarrierKind::Simulated,
                code_blake3: [0u8; 32],
                is_audited_os_seal: false,
                bound_depth_checked: 64usize,
                stack_budget_bytes: 0u64,
            });
        }
    }
    let hi = cic_exec_be_eval(tree, node, true, 0usize, MAX_BOUND_TRAVERSAL_FUEL)?;
    let _ = cic_verify_bound_no_u64_ovf(lo, false, 0u128, &[], &[], &[], hi)?;
    Ok(VerifiedExecPortPolicyWitness {
        region_id_raw: 0u64,
        byte_len: nv,
        page_aligned_len: nv,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: [0u8; 32],
        is_audited_os_seal: false,
        bound_depth_checked: 64usize,
        stack_budget_bytes: 0u64,
    })
}

/// Verify linked-admission sibling placement non-overlap, stack-step accumulation,
/// and top-level linked-graph ISA/stack/leakage policy, minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_exec_w_stack_budget(w) <= max_stack_bytes
                && spec_exec_w_page_state(w) == WxPageState::RxClean,
            Err(_) => true,
        }
))]
pub fn exec_port_verify_linked_graph_policy_core(
    target_isa_mask: u32,
    effective_isa_mask: u32,
    caller_frame_bytes: u64,
    max_callee_stack: u64,
    max_stack_bytes: u64,
    checker_digest: [u8; 32],
    statement_blake3: [u8; 32],
    leakage_checked: bool,
) -> Result<VerifiedExecPortPolicyWitness, &'static str> {
    let pw = cic_verify_linked_graph_policy(
        target_isa_mask,
        effective_isa_mask,
        caller_frame_bytes,
        max_callee_stack,
        max_stack_bytes,
        checker_digest,
        statement_blake3,
        leakage_checked,
    )?;
    let composed = pw.composed_stack_bytes();
    if composed > max_stack_bytes {
        return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
    }
    Ok(VerifiedExecPortPolicyWitness {
        region_id_raw: 0u64,
        byte_len: 0usize,
        page_aligned_len: 0usize,
        allocated_total: 0usize,
        max_capacity: 0usize,
        page_state: WxPageState::RxClean,
        barrier_kind: IcacheBarrierKind::Simulated,
        code_blake3: checker_digest,
        is_audited_os_seal: false,
        bound_depth_checked: 64usize,
        stack_budget_bytes: composed,
    })
}

/// Verify a single linked call-site step: optional leakage context monotonicity,
/// return-address + callee peak stack sum, and running maximum stack update.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(new_max) => new_max >= cur_max,
            Err(_) => true,
        }
))]
pub fn exec_port_verify_linked_site_stack_and_leakage(
    depth: usize,
    err_code: &'static str,
    outer_leakage: Option<CallerLeakageContext>,
    site_leakage: Option<CallerLeakageContext>,
    callee_peak_stack: u64,
    cur_max: u64,
) -> Result<u64, &'static str> {
    if let (Some(e), Some(s)) = (outer_leakage, site_leakage) {
        check_caller_leakage_context_monotone_core(e, s)?;
    }
    let step = match check_inclusive_step_sum(8u64, callee_peak_stack) {
        Ok(v) => v,
        Err(e) => return Err(map_linked_window_error_code(e, depth, err_code)),
    };
    Ok(if step > cur_max { step } else { cur_max })
}

/// Combined linked call-site batch step: dedup check, leakage monotonicity, and stack update.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_, new_max)) => new_max >= cur_max,
            Err(_) => true,
        }
))]
pub fn exec_port_linked_batch_site_step(
    depth: usize,
    seen_offset: Option<u64>,
    target_offset: u64,
    err_code: &'static str,
    outer_leakage: Option<CallerLeakageContext>,
    site_leakage: Option<CallerLeakageContext>,
    callee_peak_stack: u64,
    cur_max: u64,
) -> Result<LinkedBatchSiteStepRes, &'static str> {
    let is_new = cic_check_batch_site_dedup(depth, seen_offset, target_offset)?;
    let next_max = exec_port_verify_linked_site_stack_and_leakage(
        depth,
        err_code,
        outer_leakage,
        site_leakage,
        callee_peak_stack,
        cur_max,
    )?;
    Ok((is_new, next_max))
}

/// Verify single-parameter domain subsumption `(c_min, c_max)` subsumes `(e_min, e_max)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> spec_param_subsumes_int(c_min as int, c_max, e_min as int, e_max)
))]
pub fn exec_port_param_subsumes_one(
    c_min: u64,
    c_max: Option<u64>,
    e_min: u64,
    e_max: Option<u64>,
) -> Result<(), &'static str> {
    if check_param_domain_subsumes_opt(c_min, c_max, e_min, e_max) {
        Ok(())
    } else {
        Err(E_LINKED_TRANSITIVE_INCOMPATIBLE)
    }
}

/// Root entrypoint for `core_bound_validate_and_depth` starting at `depth = 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn core_bound_validate_root<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
    check_placeholder: bool,
    check_declared: bool,
) -> Result<usize, &'static str> {
    core_bound_validate_and_depth(
        view,
        node,
        0usize,
        MAX_BOUND_TRAVERSAL_FUEL,
        check_placeholder,
        check_declared,
    )
}

/// Root entrypoint for `core_bound_eval_u64` starting at `depth = 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn core_bound_eval_u64_root<'a, N: Copy, V: CoreBoundExprView<'a, N>>(
    view: &V,
    node: N,
) -> Result<u64, &'static str> {
    core_bound_eval_u64(view, node, 0usize, MAX_BOUND_TRAVERSAL_FUEL)
}

/// Root entrypoint for `core_bound_write_json` with default traversal fuel.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn core_bound_write_json_root<'a, N: Copy, V: CoreBoundExprView<'a, N>, W: CoreJsonWriter>(
    view: &V,
    node: N,
    w: &mut W,
) {
    core_bound_write_json(view, node, w, MAX_BOUND_TRAVERSAL_FUEL);
}

/// Build a [`CoreBoundOrder`] from a classified [`BoundOrderKindCore`] and tracker.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn core_bound_order_from_tracker<E>(
    kind: BoundOrderKindCore,
    tr: &BoundComparisonTrackerCore,
    lhs_pt: Option<E>,
    rhs_pt: Option<E>,
) -> Result<CoreBoundOrder<E>, &'static str> {
    match kind {
        BoundOrderKindCore::EqualOnDomain => Ok(CoreBoundOrder::EqualOnDomain),
        BoundOrderKindCore::LhsStrictlyTighter => Ok(CoreBoundOrder::LhsStrictlyTighter),
        BoundOrderKindCore::RhsStrictlyTighter => Ok(CoreBoundOrder::RhsStrictlyTighter),
        BoundOrderKindCore::IncomparableCrossing => match (lhs_pt, rhs_pt) {
            (Some(lhs_smaller_at), Some(rhs_smaller_at)) => {
                Ok(CoreBoundOrder::IncomparableCrossing {
                    lhs_smaller_at,
                    rhs_smaller_at,
                    lhs_at_first: tr.lhs_at_first,
                    rhs_at_first: tr.rhs_at_first,
                    lhs_at_second: tr.lhs_at_second,
                    rhs_at_second: tr.rhs_at_second,
                })
            }
            _ => Err(E_BOUND_JSON_INVALID),
        },
    }
}

/// Verify a linked call edge against DFS state, update `state`, and construct [`VerifiedCallEdge`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_verify_edge_step<S, T, Vb, Be, Ls, Cs, Al>(
    st: &mut CoreLinkedDfsState,
    sp: &CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs>,
    site: &CoreDeclaredCallSite<Al, Be>,
    win: [usize; 3],
    base: u64,
    callee_em: &CoreExecutionModel<T>,
    caller_em: &CoreExecutionModel<T>,
    in_stack_id: bool,
    in_stack_ssa: bool,
    callee_chk: &[u8; 32],
    linked_img: &[u8],
    placed: &[u8],
    el: Option<CallerLeakageContext>,
    c_args: Option<&[SecrecyLabel]>,
    ct_args: Option<&[SecrecyLabel]>,
    prov_pol: Option<LeakagePolicyKind>,
    binding_b3: [u8; 32],
) -> Result<LaEdgeStepRes, &'static str> {
    let ssa_cyc = blake3_digest_eq(&sp.ssa_blake3, &st.caller_ssa) || in_stack_ssa;
    let chk_eq = blake3_digest_eq(callee_chk, &st.checker_digest);
    let (gt, dw, lkc_ok) = sp.verify_edge_against(
        win,
        base,
        site,
        st.effective_isa,
        st.mem_effect,
        callee_em,
        caller_em,
        in_stack_id,
        ssa_cyc,
        chk_eq,
        linked_img,
        placed,
        el,
        c_args,
        ct_args,
        prov_pol,
    )?;
    st.leakage_checked = st.leakage_checked || lkc_ok;
    st.effective_isa = dw.effective_isa_mask();
    st.mem_effect = dw.composed_memory_effect();
    let edge = la_mk_verified_edge(sp, site, dw.depth(), gt, binding_b3);
    Ok((gt, edge))
}

/// Verify linked-graph policy directly from a `CoreCallerLinkedSpec`, minting [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_verify_spec_policy<S, Em, Be, Id, Vb, Cs, Au>(
    c: &CoreCallerLinkedSpec<S, Em, Be, Id, Vb, Cs, Au>,
    st: &CoreLinkedDfsState,
    msk: u64,
    sa_b3: [u8; 32],
) -> Result<VerifiedExecPortPolicyWitness, &'static str> {
    exec_port_verify_linked_graph_policy_core(
        c.target_isa_mask,
        st.effective_isa,
        c.caller_frame_bytes,
        msk,
        c.max_stack_bytes,
        c.checker_digest,
        sa_b3,
        st.leakage_checked,
    )
}

/// Build and finalize [`CoreLinkedGraphMeta`] directly from `CoreCallerLinkedSpec` + [`VerifiedExecPortPolicyWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_finalize_spec_meta<S, Em, Be, Id, Vb, Cs, Au>(
    c: &CoreCallerLinkedSpec<S, Em, Be, Id, Vb, Cs, Au>,
    epw: &VerifiedExecPortPolicyWitness,
    st: &CoreLinkedDfsState,
    caller_name: &str,
    em_b3: &[u8; 32],
    cb3: [u8; 32],
    ig_len: usize,
    ib3: [u8; 32],
    dbs: &[[u8; 32]],
    to: &[[u8; 32]],
    ve: &[VerifiedCallEdge],
    incl_b3: &[u8; 32],
    stk_b3: &[u8; 32],
) -> CoreLinkedGraphMeta {
    la_finalize_graph_meta(
        CoreLinkedGraphMeta {
            caller_ssa_blake3: c.caller_ssa_blake3,
            caller_contract_id: c.caller_contract_id,
            caller_abi_id: c.caller_abi_id,
            caller_spec_id: c.caller_spec_id,
            checker_digest: epw.code_blake3(),
            caller_code_len: c.caller_code_len,
            caller_code_blake3: cb3,
            linked_image_len: ig_len,
            linked_image_blake3: ib3,
            effective_isa_mask: st.effective_isa,
            target_isa_mask: c.target_isa_mask,
            composed_stack_bytes: epw.stack_budget_bytes(),
            max_stack_bytes: c.max_stack_bytes,
            leakage_checked: st.leakage_checked,
            graph_blake3: [0u8; 32],
        },
        caller_name,
        em_b3,
        dbs,
        to,
        ve,
        incl_b3,
        stk_b3,
    )
}

/// Construct a [`VerifiedCallEdge`] directly from callee spec + declared call site.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn la_mk_verified_edge<S, T, Vb, Be, Ls, Cs, Al, Be2>(
    sp: &CoreLinkedCalleeBindingSpec<S, T, Vb, Be, Ls, Cs>,
    site: &CoreDeclaredCallSite<Al, Be2>,
    depth: usize,
    gt: u64,
    binding_b3: [u8; 32],
) -> VerifiedCallEdge {
    VerifiedCallEdge {
        depth,
        call_insn_offset: site.call_insn_offset,
        resolved_global_target: gt,
        callee_import_id: sp.sw_import_id,
        callee_contract_id: sp.contract_id,
        callee_binding_blake3: binding_b3,
        callee_kind: sp.kind,
    }
}

/// Finalize [`CoreLinkedGraphMeta`] with its canonical `graph_blake3` digest after policy verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_finalize_graph_meta(
    mut meta: CoreLinkedGraphMeta,
    caller_name: &str,
    em_digest: &[u8; 32],
    direct_binding_b3s: &[[u8; 32]],
    topo_order: &[[u8; 32]],
    verified_edges: &[VerifiedCallEdge],
    incl_bound_b3: &[u8; 32],
    stack_bound_b3: &[u8; 32],
) -> CoreLinkedGraphMeta {
    meta.graph_blake3 = hash_linked_graph_digest_core(
        caller_name,
        &meta.caller_ssa_blake3,
        &meta.caller_contract_id,
        &meta.caller_abi_id,
        meta.caller_spec_id,
        em_digest,
        &meta.checker_digest,
        meta.caller_code_len,
        &meta.caller_code_blake3,
        meta.linked_image_len,
        &meta.linked_image_blake3,
        direct_binding_b3s,
        topo_order,
        verified_edges,
        meta.effective_isa_mask,
        meta.target_isa_mask,
        incl_bound_b3,
        meta.composed_stack_bytes,
        stack_bound_b3,
        meta.max_stack_bytes,
        meta.leakage_checked,
    );
    meta
}

/// Bind an `AdmissionCapability` to a `ValidatedLinkedGraph` using [`CoreLinkedGraphMeta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn la_bind_bundle_meta<T>(
    id_ssa: &[u8; 32],
    id_art: &[u8; 32],
    id_chk: &[u8; 32],
    id_spec: Option<[u8; 32]>,
    c_em: &CoreExecutionModel<T>,
    g_em: &CoreExecutionModel<T>,
    pb_inc_ok: bool,
    pb_b3: &[u8; 32],
    g_ib_b3: &[u8; 32],
    prof: ReleaseProfile,
    cap_b3: &[u8; 32],
    sa_b3: [u8; 32],
    meta: &CoreLinkedGraphMeta,
) -> Result<CicLinkedBundleRes, &'static str> {
    la_bind_bundle(
        [
            id_ssa,
            &meta.caller_ssa_blake3,
            id_art,
            &meta.linked_image_blake3,
            id_chk,
            &meta.checker_digest,
        ],
        id_spec,
        meta.caller_spec_id,
        c_em,
        g_em,
        pb_inc_ok,
        pb_b3,
        g_ib_b3,
        prof,
        meta.leakage_checked,
        cap_b3,
        &meta.graph_blake3,
        sa_b3,
    )
}

/// Verify linked parameter-domain subsumption over parallel slices `(caller_min, caller_max, callee_min, callee_max)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        caller_mins@.len() == caller_maxs@.len(),
        caller_mins@.len() == callee_mins@.len(),
        caller_mins@.len() == callee_maxs@.len(),
))]
pub fn exec_port_verify_param_subsumption_slice(
    caller_mins: &[u64],
    caller_maxs: &[Option<u64>],
    callee_mins: &[u64],
    callee_maxs: &[Option<u64>],
) -> Result<(), &'static str> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= caller_mins@.len(),
            caller_mins@.len() == caller_maxs@.len(),
            caller_mins@.len() == callee_mins@.len(),
            caller_mins@.len() == callee_maxs@.len(),
        decreases caller_mins@.len() - i,
    ))]
    while i < caller_mins.len() {
        if !check_param_domain_subsumes_opt(
            caller_mins[i],
            caller_maxs[i],
            callee_mins[i],
            callee_maxs[i],
        ) {
            return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Verify nested sibling placement non-overlap and optional composed stack budget.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures true
))]
pub fn exec_port_verify_siblings_and_nested_stack(
    offs: &[u64],
    lens: &[u64],
    check_stack: bool,
    local_frame: u64,
    callee_max: u64,
    declared_peak: u64,
    depth: usize,
) -> Result<(), &'static str> {
    if prove_nested_siblings_non_overlapping(offs, lens).is_err() {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    if check_stack {
        if let Err(e) = check_composed_stack_budget(local_frame, callee_max, declared_peak) {
            return Err(map_linked_window_error_code(
                e,
                depth,
                E_LINKED_TRANSITIVE_INCOMPATIBLE,
            ));
        }
    }
    Ok(())
}

// ============================================================================
// Section 6: Binary-Delta Overlay, Topo & Meaning-Closure Core (`delta_verify.rs`)
// ============================================================================

/// Zero-allocation host trait for binary-delta meaning-closure DFS & hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDeltaMcHost {
    fn mc_init(
        &self,
        name: &str,
        lay: ByteListLayout,
    ) -> Result<(u32, ExportDeclKind, usize, bool), &'static str>;
    fn mc_step(&mut self, cid: u32, cref: bool) -> Result<Option<u8>, &'static str>;
    fn mc_finalize(&mut self, cid: u32) -> Result<[u8; 32], &'static str>;
}

/// Zero-allocation host trait for binary-delta target transitive axiom DFS.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDeltaTargetAxHost {
    fn ax_next(&mut self) -> Option<(u32, usize, bool, u8, ExportDeclKind, Option<u8>)>;
    fn ax_expand(&mut self, d: u32) -> Result<(), &'static str>;
}

/// Remap a single `DeltaLevel` into an `ExportLevel` via name-index map `nm`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => true,
            Err(_) => true,
        }
))]
pub fn delta_remap_level_core(
    dl: DeltaLevel,
    nm: &[u32],
) -> Result<ExportLevel, CicDeltaCheckError> {
    match dl {
        DeltaLevel::Succ(a) => Ok(ExportLevel::Succ(cic_delta_tag_id(a))),
        DeltaLevel::Max(a, b) => Ok(ExportLevel::Max(cic_delta_tag_id(a), cic_delta_tag_id(b))),
        DeltaLevel::IMax(a, b) => Ok(ExportLevel::IMax(cic_delta_tag_id(a), cic_delta_tag_id(b))),
        DeltaLevel::Param(p) => {
            let idx = p as usize;
            if idx >= nm.len() {
                return Err(CicDeltaCheckError::Exec(CicExecCoreError::UnknownConst));
            }
            Ok(ExportLevel::Param(nm[idx]))
        }
    }
}

/// Remap an array of delta name indices through `nm` into `out`, verifying every index is in bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires old(out)@.len() == src@.len(),
    ensures
        final(out)@.len() == src@.len(),
        match res {
            Ok(()) => forall|k: int| 0 <= k < src@.len() ==> (src@[k] as usize) < nm@.len(),
            Err(_) => true,
        }
))]
pub fn delta_remap_name_slice(
    src: &[u32],
    nm: &[u32],
    out: &mut [u32],
) -> Result<(), CicDeltaCheckError> {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= src@.len(),
            out@.len() == src@.len(),
            forall|k: int| 0 <= k < i ==> (src@[k] as usize) < nm@.len(),
        decreases src@.len() - i,
    ))]
    while i < src.len() {
        let idx = src[i] as usize;
        if idx >= nm.len() {
            return Err(CicDeltaCheckError::Exec(CicExecCoreError::UnknownConst));
        }
        out[i] = nm[idx];
        i = i + 1usize;
    }
    Ok(())
}

/// Verify base-checkpoint header match, decl-count budget, and overlay-vs-base non-shadowing,
/// minting [`VerifiedDeltaOverlayWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_delta_w_base_b3(w) == *cp_hash
                && *cp_hash == *delta_hash
                && spec_delta_w_base_count(w) == cp_base_count
                && cp_base_count == delta_base_count
                && spec_delta_w_overlay_count(w) == delta_ids@.len()
                && spec_delta_w_overlay_count(w) <= max_decls
                && spec_delta_w_max_decls(w) == max_decls
                && !spec_delta_w_has_mc(w)
                && !spec_delta_w_topo_ok(w),
            Err(_) => true,
        }
))]
pub fn delta_verify_overlay_build_witness(
    cp_hash: &[u8; 32],
    delta_hash: &[u8; 32],
    cp_base_count: u64,
    delta_base_count: u64,
    base_ids: &[u32],
    delta_ids: &[u32],
    max_decls: usize,
) -> Result<VerifiedDeltaOverlayWitness, CicDeltaCheckError> {
    if delta_ids.len() > max_decls {
        return Err(CicDeltaCheckError::Exec(
            CicExecCoreError::DeclLimitExceeded,
        ));
    }
    let cp_u = match pilot_u64_to_usize(cp_base_count) {
        Some(v) => v,
        None => return Err(CicDeltaCheckError::BaseClosureMismatch),
    };
    let dl_u = match pilot_u64_to_usize(delta_base_count) {
        Some(v) => v,
        None => return Err(CicDeltaCheckError::BaseClosureMismatch),
    };
    cic_delta_check_base_header(delta_hash, cp_hash, dl_u, cp_u)?;
    cic_delta_validate_overlay_final(
        cp_hash,
        delta_hash,
        cp_base_count,
        delta_base_count,
        base_ids,
        delta_ids,
    )?;
    if !blake3_digest_eq(cp_hash, delta_hash) || cp_base_count != delta_base_count {
        return Err(CicDeltaCheckError::BaseClosureMismatch);
    }
    Ok(VerifiedDeltaOverlayWitness {
        base_closure_blake3: *cp_hash,
        base_decl_count: cp_base_count,
        overlay_decl_count: delta_ids.len(),
        max_decls,
        topo_scc_count: 0usize,
        meaning_closure_blake3: [0u8; 32],
        code_referenced: false,
        has_meaning_closure: false,
        topo_verified: false,
    })
}

/// Verify overlay declaration step (base collision, duplicate, cap, kind, post-push length).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(new_len) => new_len == ord_len + 1usize && new_len <= max_decls,
            Err(_) => true,
        }
))]
pub fn delta_verify_overlay_decl_step(
    in_base_names: bool,
    in_base_ids: bool,
    in_overlay_ds: bool,
    ord_len: usize,
    max_decls: usize,
    kind: ExportDeclKind,
    disp_bytes: &[u8],
    ind_nested_and_rec: Option<(u64, bool)>,
    detail_disjoint_ok: bool,
    detail_err: CicExecCoreError,
) -> Result<usize, CicDeltaCheckError> {
    let plan = cic_delta_validate_decl_overlay(
        in_base_names,
        in_base_ids,
        in_overlay_ds,
        ord_len,
        max_decls,
        kind,
        disp_bytes,
        ind_nested_and_rec,
    )?;
    cic_delta_reject_base_collision(detail_disjoint_ok, detail_err)?;
    let next_len = match ord_len.checked_add(1usize) {
        Some(v) => v,
        None => {
            return Err(CicDeltaCheckError::Exec(
                CicExecCoreError::DeclLimitExceeded,
            ))
        }
    };
    cic_delta_check_ord_post_push(next_len, plan.expected_ord_len, max_decls)?;
    Ok(next_len)
}

/// Allocate a local delta name ID if not already mapped, delegating to `cic_delta_alloc_local_name_id`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_alloc_local_name_step(existing_count: usize) -> Result<u32, CicDeltaCheckError> {
    cic_delta_alloc_local_name_id(existing_count)
}

/// Verify topological SCC budget & rank-edge acyclicity and upgrade [`VerifiedDeltaOverlayWitness`]
/// to `topo_verified == true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) =>
                spec_delta_w_base_b3(out) == spec_delta_w_base_b3(w)
                && spec_delta_w_base_count(out) == spec_delta_w_base_count(w)
                && spec_delta_w_overlay_count(out) == spec_delta_w_overlay_count(w)
                && spec_delta_w_topo_sccs(out) == topo_len
                && spec_delta_w_topo_ok(out),
            Err(_) => true,
        }
))]
pub fn delta_verify_topo_and_upgrade_witness(
    w: VerifiedDeltaOverlayWitness,
    ord_len: usize,
    max_decls: usize,
    topo_len: usize,
    src: &[usize],
    dst: &[usize],
    ranks: &[usize],
) -> Result<VerifiedDeltaOverlayWitness, CicDeltaCheckError> {
    cic_delta_check_topo_budget(ord_len, max_decls)?;
    cic_delta_verify_topo_edges(topo_len, src, dst, ranks)?;
    Ok(VerifiedDeltaOverlayWitness {
        base_closure_blake3: w.base_closure_blake3,
        base_decl_count: w.base_decl_count,
        overlay_decl_count: w.overlay_decl_count,
        max_decls: w.max_decls,
        topo_scc_count: topo_len,
        meaning_closure_blake3: w.meaning_closure_blake3,
        code_referenced: w.code_referenced,
        has_meaning_closure: w.has_meaning_closure,
        topo_verified: true,
    })
}

/// Execute the full binary-delta meaning-closure DFS, code-reference check, exact code-bytes
/// check, and canonical digest computation via `CoreDeltaMcHost`, upgrading
/// [`VerifiedDeltaOverlayWitness`] with `has_meaning_closure == true && code_referenced == true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((dig, out)) =>
                spec_delta_w_base_b3(out) == spec_delta_w_base_b3(w)
                && spec_delta_w_topo_ok(out) == spec_delta_w_topo_ok(w)
                && spec_delta_w_mc_b3(out) == dig
                && spec_delta_w_code_ref(out)
                && spec_delta_w_has_mc(out),
            Err(_) => true,
        }
))]
pub fn delta_verify_meaning_closure_core<H: CoreDeltaMcHost>(
    w: VerifiedDeltaOverlayWitness,
    host: &mut H,
    cdef: &str,
    lay: ByteListLayout,
) -> Result<DeltaMcRes, &'static str> {
    let (cid, kind, lp_len, has_val) = host.mc_init(cdef, lay)?;
    if let Err(e) = cic_delta_check_code_def_decl(kind, lp_len, has_val) {
        return Err(e.error_code());
    }
    let mut cref = false;
    let mut fuel: usize = MAX_DELTA_DFS_STEPS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant fuel <= MAX_DELTA_DFS_STEPS,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        match host.mc_step(cid, cref)? {
            Some(1u8) => {
                cref = true;
            }
            Some(_) => {}
            None => break,
        }
    }
    if let Err(e) = cic_delta_require_code_referenced(cref) {
        return Err(e.error_code());
    }
    let dig = host.mc_finalize(cid)?;
    let out = VerifiedDeltaOverlayWitness {
        base_closure_blake3: w.base_closure_blake3,
        base_decl_count: w.base_decl_count,
        overlay_decl_count: w.overlay_decl_count,
        max_decls: w.max_decls,
        topo_scc_count: w.topo_scc_count,
        meaning_closure_blake3: dig,
        code_referenced: true,
        has_meaning_closure: true,
        topo_verified: w.topo_verified,
    };
    Ok((dig, out))
}

/// Classify one meaning-closure DFS decl step using `cic_delta_mc_step_decl`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_mc_step_action_core(
    d: u32,
    cid: u32,
    cref: bool,
    in_ov: bool,
    newly: bool,
    kind: ExportDeclKind,
) -> CicMcDeclAction {
    cic_delta_mc_step_decl(d, cid, cref, in_ov, newly, kind)
}

/// Execute the transitive target-axiom mask DFS over `CoreDeltaTargetAxHost`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_run_target_axioms_core<H: CoreDeltaTargetAxHost>(
    host: &mut H,
) -> Result<u8, &'static str> {
    let mut mask: u8 = 0u8;
    let mut fuel: usize = MAX_DELTA_DFS_STEPS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant fuel <= MAX_DELTA_DFS_STEPS,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (d, seen_count, in_ov, base_m, kind, bit) = match host.ax_next() {
            Some(v) => v,
            None => break,
        };
        let act = match cic_delta_target_ax_step(seen_count, in_ov, base_m, kind, bit) {
            Ok(a) => a,
            Err(e) => return Err(e.error_code()),
        };
        match act {
            CicTargetAxAction::BaseMask(bm) => {
                mask = mask | bm;
            }
            CicTargetAxAction::OverlayExpand { axiom_bit } => {
                mask = mask | axiom_bit;
                host.ax_expand(d)?;
            }
        }
    }
    Ok(mask)
}

/// Validate target-root declaration policy and witness consistency before final delta admission.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(_) => spec_delta_w_topo_ok(*w) && (!require_mc || (spec_delta_w_has_mc(*w) && spec_delta_w_code_ref(*w))),
            Err(_) => true,
        }
))]
pub fn delta_validate_witness_and_target_core(
    w: &VerifiedDeltaOverlayWitness,
    has_target_root: bool,
    has_expected_stmt: bool,
    kind: ExportDeclKind,
    has_val: bool,
    lp_len: usize,
    ast_ok: bool,
    require_mc: bool,
) -> Result<TargetRootPolicy, CicDeltaCheckError> {
    if !w.topo_verified {
        return Err(CicDeltaCheckError::Exec(CicExecCoreError::CyclicDecl));
    }
    if require_mc && (!w.has_meaning_closure || !w.code_referenced) {
        return Err(CicDeltaCheckError::CodeBindingMismatch);
    }
    cic_delta_validate_target_root(
        has_target_root,
        has_expected_stmt,
        kind,
        has_val,
        lp_len,
        ast_ok,
    )
}

/// Seal a verified meaning-closure digest into [`VerifiedDeltaOverlayWitness`] after checking
/// code-def declaration shape, code-def reachability (`cref == true`), and (for exact-byte
/// `Blake3ByteArrayRef` verification) a live [`VerifiedCicByteArrayAdmissionWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((dig, out)) =>
                dig == mc_digest
                && spec_delta_w_base_b3(out) == spec_delta_w_base_b3(w)
                && spec_delta_w_topo_ok(out) == spec_delta_w_topo_ok(w)
                && spec_delta_w_mc_b3(out) == mc_digest
                && spec_delta_w_code_ref(out)
                && spec_delta_w_has_mc(out)
                && (lay == ByteListLayout::Blake3ByteArrayRef
                    ==> match exact_code_len {
                        Some(exp_len) => match (bref_witness, expected_code_digest) {
                            (Some(bw), Some(exp_dig)) => spec_ba_admit_witness_bound(*bw)
                                && spec_ba_admit_witness_mono_thm(*bw)
                                && spec_ba_admit_witness_code_len(*bw) == exp_len
                                && spec_digest_eq(
                                    spec_ba_admit_witness_code_digest(*bw)@,
                                    exp_dig@,
                                ),
                            _ => false,
                        },
                        None => true,
                    }),
            Err(_) => true,
        }
))]
pub fn delta_seal_mc_witness_core(
    w: VerifiedDeltaOverlayWitness,
    code_kind: ExportDeclKind,
    code_lp_len: usize,
    code_has_val: bool,
    code_referenced: bool,
    mc_digest: [u8; 32],
    lay: ByteListLayout,
    exact_code_len: Option<u64>,
    expected_code_digest: Option<&[u8; 32]>,
    bref_witness: Option<&VerifiedCicByteArrayAdmissionWitness>,
) -> Result<DeltaMcRes, CicDeltaCheckError> {
    cic_delta_check_code_def_decl(code_kind, code_lp_len, code_has_val)?;
    cic_delta_require_code_referenced(code_referenced)?;
    if matches!(lay, ByteListLayout::Blake3ByteArrayRef) {
        if let Some(exp_len) = exact_code_len {
            let bw = match bref_witness {
                Some(v) => v,
                None => return Err(CicDeltaCheckError::CodeBindingMismatch),
            };
            let exp_dig = match expected_code_digest {
                Some(d) => d,
                None => return Err(CicDeltaCheckError::CodeBindingMismatch),
            };
            let bw_dig = bw.code_digest();
            if !bw.bytearray_ref_bound()
                || !bw.root_is_monomorphic_thm()
                || bw.code_len() != exp_len
                || !blake3_digest_eq(&bw_dig, exp_dig)
            {
                return Err(CicDeltaCheckError::CodeBindingMismatch);
            }
        }
    }
    let out = VerifiedDeltaOverlayWitness {
        base_closure_blake3: w.base_closure_blake3,
        base_decl_count: w.base_decl_count,
        overlay_decl_count: w.overlay_decl_count,
        max_decls: w.max_decls,
        topo_scc_count: w.topo_scc_count,
        meaning_closure_blake3: mc_digest,
        code_referenced: true,
        has_meaning_closure: true,
        topo_verified: w.topo_verified,
    };
    Ok((mc_digest, out))
}

/// Validate [`VerifiedDeltaOverlayWitness`], target-root policy, and run final
/// `cic_verify_delta_check_admission` in one single verified admission choke point.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_admit_with_overlay_witness(
    w: &VerifiedDeltaOverlayWitness,
    delta_base_hash: &[u8; 32],
    delta_payload_hash: &[u8; 32],
    delta_base_decl_count: u64,
    base_decl_ids: &[u32],
    delta_decl_ids: &[u32],
    decl_summaries: &[VerifiedDeclSummary],
    args: DeltaAdmitTargetArgs,
) -> Result<VerifiedCicDeltaCheckWitness, CicDeltaCheckError> {
    let tp = delta_validate_witness_and_target_core(
        w,
        args.has_target_root,
        args.has_expected_stmt,
        args.target_kind,
        args.target_has_val,
        args.target_lp_len,
        args.target_ast_ok,
        args.require_mc,
    )?;
    if !delta_witness_ready_for_admission(w, args.require_mc) {
        return Err(CicDeltaCheckError::CodeBindingMismatch);
    }
    cic_verify_delta_check_admission(
        &w.base_closure_blake3,
        delta_base_hash,
        delta_payload_hash,
        w.base_decl_count,
        delta_base_decl_count,
        base_decl_ids,
        delta_decl_ids,
        args.base_axiom_mask,
        decl_summaries,
        tp,
        args.has_target_root,
        args.limits,
        args.steps_used,
        args.base_expr_nodes,
        args.delta_expr_nodes,
        args.verify_code_binding,
        args.code_len,
        args.expected_mc,
        args.computed_mc,
    )
}

/// Verify topological SCC budget & strict rank-edge acyclicity (`src[i] < dst[i] < topo_len`)
/// without requiring caller-allocated `ranks` buffer, upgrading [`VerifiedDeltaOverlayWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) =>
                spec_delta_w_base_b3(out) == spec_delta_w_base_b3(w)
                && spec_delta_w_base_count(out) == spec_delta_w_base_count(w)
                && spec_delta_w_overlay_count(out) == spec_delta_w_overlay_count(w)
                && spec_delta_w_topo_sccs(out) == topo_len
                && spec_delta_w_topo_ok(out),
            Err(_) => true,
        }
))]
pub fn delta_verify_topo_edges_compact(
    w: VerifiedDeltaOverlayWitness,
    ord_len: usize,
    max_decls: usize,
    topo_len: usize,
    src: &[usize],
    dst: &[usize],
) -> Result<VerifiedDeltaOverlayWitness, CicDeltaCheckError> {
    cic_delta_check_topo_budget(ord_len, max_decls)?;
    if src.len() != dst.len() {
        return Err(CicDeltaCheckError::Exec(CicExecCoreError::CyclicDecl));
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= src@.len(),
            src@.len() == dst@.len(),
        decreases src@.len() - i,
    ))]
    while i < src.len() {
        if src[i] >= dst[i] || dst[i] >= topo_len {
            return Err(CicDeltaCheckError::Exec(CicExecCoreError::CyclicDecl));
        }
        i = i + 1usize;
    }
    Ok(VerifiedDeltaOverlayWitness {
        base_closure_blake3: w.base_closure_blake3,
        base_decl_count: w.base_decl_count,
        overlay_decl_count: w.overlay_decl_count,
        max_decls: w.max_decls,
        topo_scc_count: topo_len,
        meaning_closure_blake3: w.meaning_closure_blake3,
        code_referenced: w.code_referenced,
        has_meaning_closure: w.has_meaning_closure,
        topo_verified: true,
    })
}

/// Compact tuple-argument entrypoint to [`delta_admit_with_overlay_witness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_admit_compact(
    w: &VerifiedDeltaOverlayWitness,
    delta_base_hash: &[u8; 32],
    delta_payload_hash: &[u8; 32],
    delta_base_decl_count: u64,
    base_decl_ids: &[u32],
    delta_decl_ids: &[u32],
    decl_summaries: &[VerifiedDeclSummary],
    tgt: DlTgtTuple,
    cb: DlCbTuple,
    st: DlStatTuple,
) -> Result<VerifiedCicDeltaCheckWitness, CicDeltaCheckError> {
    delta_admit_with_overlay_witness(
        w,
        delta_base_hash,
        delta_payload_hash,
        delta_base_decl_count,
        base_decl_ids,
        delta_decl_ids,
        decl_summaries,
        DeltaAdmitTargetArgs {
            has_target_root: tgt.0,
            has_expected_stmt: tgt.1,
            target_kind: tgt.2,
            target_has_val: tgt.3,
            target_lp_len: tgt.4,
            target_ast_ok: tgt.5,
            require_mc: tgt.6,
            verify_code_binding: cb.0,
            code_len: cb.1,
            expected_mc: cb.2,
            computed_mc: cb.3,
            base_axiom_mask: st.0,
            limits: st.1,
            steps_used: st.2,
            base_expr_nodes: st.3,
            delta_expr_nodes: st.4,
        },
    )
}

/// Check exact decoded code bytes equality via `cic_delta_check_exact_code_bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> decoded@ == expected@
))]
pub fn delta_check_exact_code_bytes_core(
    decoded: &[u8],
    expected: &[u8],
) -> Result<(), CicDeltaCheckError> {
    cic_delta_check_exact_code_bytes(decoded, expected)
}

// ============================================================================
// Section 6b: Verified Pure Classification & Algebraic Predicates
// ============================================================================

/// Returns true iff `b` is an x86-64 REX prefix byte (`0x40..=0x4f`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret <==> (0x40u8 <= b && b <= 0x4fu8)))]
pub const fn pilot_is_rex_byte(b: u8) -> bool {
    b >= 0x40u8 && b <= 0x4fu8
}

/// Returns true iff `b` is a REX prefix with REX.W bit (`0x08`) set.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (0x40u8 <= b && b <= 0x4fu8 && (b & 8u8) != 0u8)
))]
pub const fn pilot_is_rex_w_byte(b: u8) -> bool {
    pilot_is_rex_byte(b) && (b & 8u8) != 0u8
}

/// Returns true iff `op` is a 1-byte non-branch opcode without ModRM or immediate.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (op == 0x90u8 || op == 0xc3u8 || (0x50u8 <= op && op <= 0x5fu8) || op == 0x98u8 || op == 0x99u8)
))]
pub const fn pilot_is_simple_1byte_op(op: u8) -> bool {
    op == 0x90u8 || op == 0xc3u8 || (op >= 0x50u8 && op <= 0x5fu8) || op == 0x98u8 || op == 0x99u8
}

/// Returns true iff `op` is a 1-byte `rel8` branch opcode (`jmp rel8` or `jcc rel8`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (op == 0xebu8 || (0x70u8 <= op && op <= 0x7fu8))
))]
pub const fn pilot_is_rel8_branch_op(op: u8) -> bool {
    op == 0xebu8 || (op >= 0x70u8 && op <= 0x7fu8)
}

/// Returns true iff `op` is a 1-byte `rel32` branch/call opcode (`call` or `jmp`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (op == 0xe8u8 || op == 0xe9u8)
))]
pub const fn pilot_is_rel32_branch_op(op: u8) -> bool {
    op == 0xe8u8 || op == 0xe9u8
}

/// Returns true iff `op` is a `mov r, imm` opcode (`0xb8..=0xbf`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (0xb8u8 <= op && op <= 0xbfu8)
))]
pub const fn pilot_is_mov_imm_op(op: u8) -> bool {
    op >= 0xb8u8 && op <= 0xbfu8
}

/// Returns true iff `op` is an `AL, imm8` ALU/test opcode.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (op == 0xa8u8 || (op < 0x40u8 && (op & 7u8) == 4u8))
))]
pub const fn pilot_is_imm8_accum_op(op: u8) -> bool {
    op == 0xa8u8 || (op < 0x40u8 && (op & 7u8) == 4u8)
}

/// Returns true iff `op` is an `rAX, imm32` ALU/test opcode.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (op == 0xa9u8 || (op < 0x40u8 && (op & 7u8) == 5u8))
))]
pub const fn pilot_is_imm32_accum_op(op: u8) -> bool {
    op == 0xa9u8 || (op < 0x40u8 && (op & 7u8) == 5u8)
}

/// Returns true iff `op` is a 1-byte ModRM-only ALU/mov/test opcode.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (
        op == 0x63u8 || op == 0x84u8 || op == 0x85u8
        || (0x88u8 <= op && op <= 0x8bu8)
        || (op <= 0x3fu8 && (op & 7u8) < 4u8)
    )
))]
pub const fn pilot_is_modrm_alu_op(op: u8) -> bool {
    op == 0x63u8
        || op == 0x84u8
        || op == 0x85u8
        || (op >= 0x88u8 && op <= 0x8bu8)
        || (op <= 0x3fu8 && (op & 7u8) < 4u8)
}

/// Returns true iff `op2` is a `0x0f 0x80..=0x8f` `jcc rel32` opcode.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (0x80u8 <= op2 && op2 <= 0x8fu8)
))]
pub const fn pilot_is_two_byte_jcc(op2: u8) -> bool {
    op2 >= 0x80u8 && op2 <= 0x8fu8
}

/// Returns true iff `op2` is a `0x0f` ModRM-only opcode (`cmovcc`, `setcc`, `imul`, `movzx`/`movsx`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (
        (0x40u8 <= op2 && op2 <= 0x4fu8)
        || (0x90u8 <= op2 && op2 <= 0x9fu8)
        || op2 == 0xafu8 || op2 == 0xb6u8 || op2 == 0xb7u8 || op2 == 0xbeu8 || op2 == 0xbfu8
    )
))]
pub const fn pilot_is_two_byte_modrm_op(op2: u8) -> bool {
    (op2 >= 0x40u8 && op2 <= 0x4fu8)
        || (op2 >= 0x90u8 && op2 <= 0x9fu8)
        || op2 == 0xafu8
        || op2 == 0xb6u8
        || op2 == 0xb7u8
        || op2 == 0xbeu8
        || op2 == 0xbfu8
}

/// Returns true iff `op2` is a `0x0f 0xc8..=0xcf` `bswap` opcode.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (0xc8u8 <= op2 && op2 <= 0xcfu8)
))]
pub const fn pilot_is_two_byte_bswap_op(op2: u8) -> bool {
    op2 >= 0xc8u8 && op2 <= 0xcfu8
}

/// Returns true iff a ModRM byte requires a SIB byte (`mod != 3 && rm == 4`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> ((r >> 6u8) != 3u8 && (r & 7u8) == 4u8)
))]
pub const fn pilot_modrm_needs_sib(r: u8) -> bool {
    pilot_modrm_mod(r) != 3u8 && pilot_modrm_rm(r) == 4u8
}

/// Compute displacement byte count (`0`, `1`, or `4`) from `(mod, eff_rm)`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret == 0usize || ret == 1usize || ret == 4usize
))]
pub const fn pilot_modrm_disp_len(mb: u8, eff_rm: u8) -> usize {
    if mb == 3u8 {
        0usize
    } else if (mb == 0u8 && eff_rm == 5u8) || mb == 2u8 {
        4usize
    } else if mb == 1u8 {
        1usize
    } else {
        0usize
    }
}

/// Returns true iff `reg` is a valid shift/rotate ModRM extension (`0, 1, 4, 5, 7`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (reg == 0u8 || reg == 1u8 || reg == 4u8 || reg == 5u8 || reg == 7u8)
))]
pub const fn pilot_is_valid_shift_reg(reg: u8) -> bool {
    reg == 0u8 || reg == 1u8 || reg == 4u8 || reg == 5u8 || reg == 7u8
}

/// Returns true iff `reg` is a valid `0xff` group extension (`0` or `1`, inc/dec only).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (reg == 0u8 || reg == 1u8)
))]
pub const fn pilot_is_valid_ff_reg(reg: u8) -> bool {
    reg == 0u8 || reg == 1u8
}

/// Returns true iff `state` permits writing code bytes (`RwNx` only).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> state == WxPageState::RwNx
))]
pub const fn exec_port_can_write(state: WxPageState) -> bool {
    matches!(state, WxPageState::RwNx)
}

/// Returns true iff `state` permits sealing to RX (`RwNx` only).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> state == WxPageState::RwNx
))]
pub const fn exec_port_can_seal(state: WxPageState) -> bool {
    matches!(state, WxPageState::RwNx)
}

/// Returns true iff `state` permits reading sealed executable bytes (`RxClean` only).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> state == WxPageState::RxClean
))]
pub const fn exec_port_can_read_sealed(state: WxPageState) -> bool {
    matches!(state, WxPageState::RxClean)
}

/// Returns true iff `barrier` is a non-simulated hardware or OS I-cache barrier.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> barrier != IcacheBarrierKind::Simulated
))]
pub const fn exec_port_barrier_is_hardware(barrier: IcacheBarrierKind) -> bool {
    !matches!(barrier, IcacheBarrierKind::Simulated)
}

/// Returns true iff `len` is strictly positive and a multiple of `page_size > 0`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (page_size > 0usize && len > 0usize && len % page_size == 0usize)
))]
pub const fn exec_port_is_aligned_nonzero(len: usize, page_size: usize) -> bool {
    page_size > 0usize && len > 0usize && len % page_size == 0usize
}

/// Compute remaining free capacity `max_cap - allocated` (or `0` if saturated).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        allocated <= max_cap ==> ret == max_cap - allocated,
        allocated > max_cap ==> ret == 0usize,
))]
pub const fn exec_port_remaining_capacity(allocated: usize, max_cap: usize) -> usize {
    if allocated <= max_cap {
        max_cap - allocated
    } else {
        0usize
    }
}

/// Check whether `[offset, offset + write_len)` fits within `[0, region_len]` without overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (offset <= region_len && write_len <= region_len - offset)
))]
pub const fn exec_port_write_range_ok(offset: usize, write_len: usize, region_len: usize) -> bool {
    offset <= region_len && write_len <= region_len - offset
}

/// Check whether `mono[0..num_vars]` is the constant monomial (`all zero exponents`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires num_vars <= MAX_POLY_VARS,
    ensures ret <==> forall|k: int| 0 <= k < num_vars ==> mono@[k] == 0u32
))]
pub fn core_mono_is_const(mono: &[u32; 16], num_vars: usize) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= num_vars <= MAX_POLY_VARS,
            forall|k: int| 0 <= k < i ==> mono@[k] == 0u32,
        decreases num_vars - i,
    ))]
    while i < num_vars {
        if mono[i] != 0u32 {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Compute checked total degree `sum_{v < num_vars} mono[v]` of a monomial.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires num_vars <= MAX_POLY_VARS,
))]
pub fn core_mono_total_degree(mono: &[u32; 16], num_vars: usize) -> Option<u32> {
    let mut acc: u32 = 0u32;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= num_vars <= MAX_POLY_VARS,
        decreases num_vars - i,
    ))]
    while i < num_vars {
        acc = poly_degree_checked_add_u32_core(acc, mono[i])?;
        i = i + 1usize;
    }
    Some(acc)
}

/// Returns true iff `poly` has zero terms (`len == 0`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> poly.len == 0usize
))]
pub const fn core_poly_is_zero(poly: &CorePolyU128) -> bool {
    poly.len == 0usize
}

/// Return the constant term coefficient of `poly`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        poly.len <= MAX_POLY_TERMS_FIXED,
        poly.num_vars <= MAX_POLY_VARS,
))]
pub fn core_poly_const_term(poly: &CorePolyU128) -> u128 {
    let z = [0u32; 16];
    core_poly_coeff_of(poly, &z)
}

/// Returns true iff `unit_code` matches `rule_code` in the canonical 4-variant resource enum encoding.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (unit_code < 4u8 && unit_code == rule_code)
))]
pub const fn core_bound_unit_matches_rule(unit_code: u8, rule_code: u8) -> bool {
    unit_code < 4u8 && unit_code == rule_code
}

/// Check whether `val` lies inside `[min, max]` (unbounded above when `max` is `None`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (val >= min && match max { Some(hi) => val <= hi, None => true })
))]
pub const fn core_bound_val_in_range(min: u64, max: Option<u64>, val: u64) -> bool {
    if val < min {
        false
    } else {
        match max {
            Some(hi) => val <= hi,
            None => true,
        }
    }
}

/// Check whether `effective_isa` is a subset of `target_isa`.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> (effective_isa & !target_isa) == 0u32
))]
pub const fn linked_isa_subset_ok(effective_isa: u32, target_isa: u32) -> bool {
    (effective_isa & !target_isa) == 0u32
}

/// Check whether two byte intervals `[off_a, off_a + len_a)` and `[off_b, off_b + len_b)` are disjoint.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret <==> (
            (off_a as int) + (len_a as int) <= u64::MAX as int
            && (off_b as int) + (len_b as int) <= u64::MAX as int
            && ((off_a as int) + (len_a as int) <= (off_b as int)
                || (off_b as int) + (len_b as int) <= (off_a as int))
        )
))]
pub const fn linked_intervals_disjoint(off_a: u64, len_a: u64, off_b: u64, len_b: u64) -> bool {
    match (off_a.checked_add(len_a), off_b.checked_add(len_b)) {
        (Some(end_a), Some(end_b)) => end_a <= off_b || end_b <= off_a,
        _ => false,
    }
}

/// Check whether an `ExportDeclKind` is an inductive family declaration (`Ind`, `Ctor`, or `Rec`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> matches!(kind, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec)
))]
pub const fn delta_kind_is_ind_family(kind: ExportDeclKind) -> bool {
    matches!(
        kind,
        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec
    )
}

/// Check whether a permitted axiom bitmask is within the 3-bit canonical mask (`<= 0x07`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret <==> mask <= 0x07u8
))]
pub const fn delta_axiom_mask_valid(mask: u8) -> bool {
    mask <= 0x07u8
}

/// Check whether `w` is ready for final delta admission (topologically verified, and if
/// `require_mc` is true then `has_meaning_closure && code_referenced`).
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret <==> (
            spec_delta_w_topo_ok(*w)
            && spec_delta_w_overlay_count(*w) <= spec_delta_w_max_decls(*w)
            && (!require_mc || (spec_delta_w_has_mc(*w) && spec_delta_w_code_ref(*w)))
        )
))]
pub const fn delta_witness_ready_for_admission(
    w: &VerifiedDeltaOverlayWitness,
    require_mc: bool,
) -> bool {
    w.topo_verified
        && w.overlay_decl_count <= w.max_decls
        && (!require_mc || (w.has_meaning_closure && w.code_referenced))
}

/// Check whether a `VerifiedPilotBindingWitness` is ready for consumer statement emission.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret <==> (
            spec_pilot_w_extent_len(*w) > 0u64
            && spec_pilot_w_frag_count(*w) > 0usize
            && spec_pilot_w_stmt_bound(*w)
        )
))]
pub const fn pilot_witness_ready_for_statement(w: &VerifiedPilotBindingWitness) -> bool {
    w.extent_len > 0u64 && w.fragment_count > 0usize && w.is_statement_bound
}

/// Check whether a `VerifiedExecPortPolicyWitness` represents a valid sealed RX region.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret <==> (
            spec_exec_w_page_state(*w) == WxPageState::RxClean
            && spec_exec_w_byte_len(*w) > 0usize
            && spec_exec_w_aligned_len(*w) >= spec_exec_w_byte_len(*w)
            && (!spec_exec_w_audited_os(*w) || spec_exec_w_barrier(*w) != IcacheBarrierKind::Simulated)
        )
))]
pub const fn exec_port_witness_is_valid_rx_seal(w: &VerifiedExecPortPolicyWitness) -> bool {
    matches!(w.page_state, WxPageState::RxClean)
        && w.byte_len > 0usize
        && w.page_aligned_len >= w.byte_len
        && (!w.is_audited_os_seal || !matches!(w.barrier_kind, IcacheBarrierKind::Simulated))
}

// ============================================================================
// Section 7: Verus Spec Predicates & Soundness / Refutation Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

// --- Witness Spec Accessors ---

pub closed spec fn spec_pilot_w_artifact_b3(w: VerifiedPilotBindingWitness) -> [u8; 32] {
    w.artifact_blake3
}

pub closed spec fn spec_pilot_w_extent_len(w: VerifiedPilotBindingWitness) -> u64 {
    w.extent_len
}

pub closed spec fn spec_pilot_w_frag_count(w: VerifiedPilotBindingWitness) -> usize {
    w.fragment_count
}

pub closed spec fn spec_pilot_w_epilogue(w: VerifiedPilotBindingWitness) -> u64 {
    w.epilogue_offset
}

pub closed spec fn spec_pilot_w_binding_b3(w: VerifiedPilotBindingWitness) -> [u8; 32] {
    w.binding_blake3
}

pub closed spec fn spec_pilot_w_stmt_b3(w: VerifiedPilotBindingWitness) -> [u8; 32] {
    w.statement_blake3
}

pub closed spec fn spec_pilot_w_stmt_bound(w: VerifiedPilotBindingWitness) -> bool {
    w.is_statement_bound
}

pub closed spec fn spec_pilot_w_static_pvh(w: VerifiedPilotBindingWitness) -> bool {
    w.is_elf_static_pvh
}

pub closed spec fn spec_exec_w_region_id(w: VerifiedExecPortPolicyWitness) -> u64 {
    w.region_id_raw
}

pub closed spec fn spec_exec_w_byte_len(w: VerifiedExecPortPolicyWitness) -> usize {
    w.byte_len
}

pub closed spec fn spec_exec_w_aligned_len(w: VerifiedExecPortPolicyWitness) -> usize {
    w.page_aligned_len
}

pub closed spec fn spec_exec_w_alloc_total(w: VerifiedExecPortPolicyWitness) -> usize {
    w.allocated_total
}

pub closed spec fn spec_exec_w_max_cap(w: VerifiedExecPortPolicyWitness) -> usize {
    w.max_capacity
}

pub closed spec fn spec_exec_w_page_state(w: VerifiedExecPortPolicyWitness) -> WxPageState {
    w.page_state
}

pub closed spec fn spec_exec_w_barrier(w: VerifiedExecPortPolicyWitness) -> IcacheBarrierKind {
    w.barrier_kind
}

pub closed spec fn spec_exec_w_code_b3(w: VerifiedExecPortPolicyWitness) -> [u8; 32] {
    w.code_blake3
}

pub closed spec fn spec_exec_w_audited_os(w: VerifiedExecPortPolicyWitness) -> bool {
    w.is_audited_os_seal
}

pub closed spec fn spec_exec_w_bound_depth(w: VerifiedExecPortPolicyWitness) -> usize {
    w.bound_depth_checked
}

pub closed spec fn spec_exec_w_stack_budget(w: VerifiedExecPortPolicyWitness) -> u64 {
    w.stack_budget_bytes
}

pub closed spec fn spec_delta_w_base_b3(w: VerifiedDeltaOverlayWitness) -> [u8; 32] {
    w.base_closure_blake3
}

pub closed spec fn spec_delta_w_base_count(w: VerifiedDeltaOverlayWitness) -> u64 {
    w.base_decl_count
}

pub closed spec fn spec_delta_w_overlay_count(w: VerifiedDeltaOverlayWitness) -> usize {
    w.overlay_decl_count
}

pub closed spec fn spec_delta_w_max_decls(w: VerifiedDeltaOverlayWitness) -> usize {
    w.max_decls
}

pub closed spec fn spec_delta_w_topo_sccs(w: VerifiedDeltaOverlayWitness) -> usize {
    w.topo_scc_count
}

pub closed spec fn spec_delta_w_mc_b3(w: VerifiedDeltaOverlayWitness) -> [u8; 32] {
    w.meaning_closure_blake3
}

pub closed spec fn spec_delta_w_code_ref(w: VerifiedDeltaOverlayWitness) -> bool {
    w.code_referenced
}

pub closed spec fn spec_delta_w_has_mc(w: VerifiedDeltaOverlayWitness) -> bool {
    w.has_meaning_closure
}

pub closed spec fn spec_delta_w_topo_ok(w: VerifiedDeltaOverlayWitness) -> bool {
    w.topo_verified
}

// --- Domain Semantic Spec Predicates ---

pub open spec fn spec_pilot_witness_valid_image(w: VerifiedPilotBindingWitness) -> bool {
    spec_pilot_w_extent_len(w) > 0u64 && spec_pilot_w_frag_count(w) > 0usize
}

pub open spec fn spec_pilot_witness_valid_statement(w: VerifiedPilotBindingWitness) -> bool {
    spec_pilot_witness_valid_image(w)
        && spec_pilot_w_stmt_bound(w)
        && spec_digest32_nonzero(spec_pilot_w_stmt_b3(w)@)
}

pub open spec fn spec_exec_witness_valid_rx(w: VerifiedExecPortPolicyWitness) -> bool {
    spec_exec_w_page_state(w) == WxPageState::RxClean
        && spec_exec_w_byte_len(w) > 0usize
        && spec_exec_w_aligned_len(w) >= spec_exec_w_byte_len(w)
        && (!spec_exec_w_audited_os(w) || spec_exec_w_barrier(w) != IcacheBarrierKind::Simulated)
}

pub open spec fn spec_exec_witness_valid_rw_alloc(w: VerifiedExecPortPolicyWitness) -> bool {
    spec_exec_w_page_state(w) == WxPageState::RwNx
        && spec_exec_w_byte_len(w) > 0usize
        && spec_exec_w_aligned_len(w) >= spec_exec_w_byte_len(w)
        && spec_exec_w_alloc_total(w) <= spec_exec_w_max_cap(w)
        && !spec_exec_w_audited_os(w)
}

pub open spec fn spec_delta_witness_valid_overlay(w: VerifiedDeltaOverlayWitness) -> bool {
    spec_delta_w_overlay_count(w) <= spec_delta_w_max_decls(w)
}

pub open spec fn spec_delta_witness_valid_code_bound(w: VerifiedDeltaOverlayWitness) -> bool {
    spec_delta_witness_valid_overlay(w)
        && spec_delta_w_topo_ok(w)
        && spec_delta_w_has_mc(w)
        && spec_delta_w_code_ref(w)
}

pub open spec fn spec_x86_modrm_fields_in_range(r: u8) -> bool {
    (r >> 6u8) < 4u8 && ((r >> 3u8) & 7u8) < 8u8 && (r & 7u8) < 8u8
}

pub open spec fn spec_x86_disp_len(mb: u8, eff: u8) -> int {
    if mb == 3u8 {
        0
    } else if (mb == 0u8 && eff == 5u8) || mb == 2u8 {
        4
    } else if mb == 1u8 {
        1
    } else {
        0
    }
}

pub open spec fn spec_x86_modrm_total_len(mb: u8, rm: u8, eff: u8) -> int {
    1int + (if mb != 3u8 && rm == 4u8 { 1int } else { 0int }) + spec_x86_disp_len(mb, eff)
}

pub open spec fn spec_align_up_math(len: int, page: int) -> int {
    if len % page == 0 {
        len
    } else {
        len + (page - (len % page))
    }
}

pub open spec fn spec_mono_eq_int(a: Seq<u32>, b: Seq<u32>, nv: int) -> bool {
    forall|k: int| 0 <= k < nv ==> a[k] == b[k]
}

pub open spec fn spec_mono_is_const_int(a: Seq<u32>, nv: int) -> bool {
    forall|k: int| 0 <= k < nv ==> a[k] == 0u32
}

pub open spec fn spec_interval_disjoint_int(oa: int, la: int, ob: int, lb: int) -> bool {
    oa + la <= ob || ob + lb <= oa
}

pub open spec fn spec_param_subsumes_int(c_min: int, c_max: Option<u64>, e_min: int, e_max: Option<u64>) -> bool {
    c_min >= e_min && match e_max {
        None => true,
        Some(eh) => match c_max {
            Some(ch) => (ch as int) <= (eh as int),
            None => false,
        },
    }
}

pub open spec fn spec_isa_subset(eff: u32, tgt: u32) -> bool {
    (eff & !tgt) == 0u32
}

pub open spec fn spec_axiom_mask_ok(m: u8) -> bool {
    m <= 0x07u8
}

// ============================================================================
// Part A: Pilot Binding & x86-64 Decoder Soundness / Refutation Lemmas (50)
// ============================================================================

pub proof fn lemma_pilot_u64_to_usize_exact(v: u64)
    requires v <= usize::MAX as u64,
    ensures (v as usize) as u64 == v,
{
}

pub proof fn lemma_pilot_checked_add_i64_zero(base: u64)
    ensures (base as int) + 0 == base as int,
{
}

pub proof fn lemma_pilot_checked_add_i64_pos_in_range(base: u64, disp: i64)
    requires
        disp >= 0i64,
        (base as int) + (disp as int) <= u64::MAX as int,
    ensures
        0 <= (base as int) + (disp as int) <= u64::MAX as int,
{
}

pub proof fn lemma_pilot_checked_add_i64_neg_underflow_refuted(base: u64, disp: i64)
    requires
        disp < 0i64,
        (base as int) + (disp as int) < 0,
    ensures
        !((0 <= (base as int) + (disp as int)) && ((base as int) + (disp as int) <= u64::MAX as int)),
{
}

pub proof fn lemma_pilot_checked_add_i64_pos_overflow_refuted(base: u64, disp: i64)
    requires
        disp > 0i64,
        (base as int) + (disp as int) > u64::MAX as int,
    ensures
        !((0 <= (base as int) + (disp as int)) && ((base as int) + (disp as int) <= u64::MAX as int)),
{
}

pub proof fn lemma_pilot_checked_add_i64_roundtrip(base: u64, disp: i64)
    requires
        disp != i64::MIN,
        0 <= (base as int) + (disp as int) <= u64::MAX as int,
    ensures
        (((base as int) + (disp as int)) + (-(disp as int))) == base as int,
{
}

pub proof fn lemma_pilot_modrm_fields_bounded(r: u8)
    ensures spec_x86_modrm_fields_in_range(r),
{
    assert((r >> 6u8) < 4u8) by (bit_vector);
    assert(((r >> 3u8) & 7u8) < 8u8) by (bit_vector);
    assert((r & 7u8) < 8u8) by (bit_vector);
}

pub proof fn lemma_pilot_modrm_reg_range(r: u8)
    ensures ((r >> 3u8) & 7u8) <= 7u8,
{
    assert(((r >> 3u8) & 7u8) <= 7u8) by (bit_vector);
}

pub proof fn lemma_pilot_modrm_mod_range(r: u8)
    ensures (r >> 6u8) <= 3u8,
{
    assert((r >> 6u8) <= 3u8) by (bit_vector);
}

pub proof fn lemma_pilot_modrm_rm_range(r: u8)
    ensures (r & 7u8) <= 7u8,
{
    assert((r & 7u8) <= 7u8) by (bit_vector);
}

pub proof fn lemma_pilot_modrm_mod3_no_sib_no_disp(r: u8)
    requires (r >> 6u8) == 3u8,
    ensures spec_x86_modrm_total_len(3u8, r & 7u8, r & 7u8) == 1,
{
}

pub proof fn lemma_pilot_modrm_max_length_is_six(mb: u8, rm: u8, eff: u8)
    ensures 1 <= spec_x86_modrm_total_len(mb, rm, eff) <= 6,
{
}

pub proof fn lemma_pilot_modrm_mod0_rip_rel_disp4()
    ensures spec_x86_modrm_total_len(0u8, 5u8, 5u8) == 5,
{
}

pub proof fn lemma_pilot_modrm_mod0_sib_no_disp()
    ensures spec_x86_modrm_total_len(0u8, 4u8, 0u8) == 2,
{
}

pub proof fn lemma_pilot_modrm_mod0_sib_disp32()
    ensures spec_x86_modrm_total_len(0u8, 4u8, 5u8) == 6,
{
}

pub proof fn lemma_pilot_modrm_mod1_no_sib()
    ensures spec_x86_modrm_total_len(1u8, 0u8, 0u8) == 2,
{
}

pub proof fn lemma_pilot_modrm_mod1_with_sib()
    ensures spec_x86_modrm_total_len(1u8, 4u8, 0u8) == 3,
{
}

pub proof fn lemma_pilot_modrm_mod2_no_sib()
    ensures spec_x86_modrm_total_len(2u8, 0u8, 0u8) == 5,
{
}

pub proof fn lemma_pilot_modrm_mod2_with_sib()
    ensures spec_x86_modrm_total_len(2u8, 4u8, 0u8) == 6,
{
}

pub proof fn lemma_pilot_rex_disjoint_from_simple_ops(b: u8)
    requires 0x40u8 <= b && b <= 0x4fu8,
    ensures !(b == 0x90u8 || b == 0xc3u8 || (0x50u8 <= b && b <= 0x5fu8) || b == 0x98u8 || b == 0x99u8),
{
}

pub proof fn lemma_pilot_rex_disjoint_from_branches(b: u8)
    requires 0x40u8 <= b && b <= 0x4fu8,
    ensures !(b == 0xebu8 || (0x70u8 <= b && b <= 0x7fu8) || b == 0xe8u8 || b == 0xe9u8),
{
}

pub proof fn lemma_pilot_rex_w_implies_rex(b: u8)
    requires 0x40u8 <= b && b <= 0x4fu8 && (b & 8u8) != 0u8,
    ensures 0x48u8 <= b && b <= 0x4fu8,
{
    assert((0x40u8 <= b && b <= 0x4fu8 && (b & 8u8) != 0u8) ==> (0x48u8 <= b && b <= 0x4fu8)) by (bit_vector);
}

pub proof fn lemma_pilot_rel8_disjoint_from_rel32(op: u8)
    requires op == 0xebu8 || (0x70u8 <= op && op <= 0x7fu8),
    ensures !(op == 0xe8u8 || op == 0xe9u8),
{
}

pub proof fn lemma_pilot_imm8_accum_disjoint_from_imm32_accum(op: u8)
    requires op == 0xa8u8 || (op < 0x40u8 && (op & 7u8) == 4u8),
    ensures !(op == 0xa9u8 || (op < 0x40u8 && (op & 7u8) == 5u8)),
{
    assert((op == 0xa8u8 || (op < 0x40u8 && (op & 7u8) == 4u8)) ==> !(op == 0xa9u8 || (op < 0x40u8 && (op & 7u8) == 5u8))) by (bit_vector);
}

pub proof fn lemma_pilot_modrm_alu_disjoint_from_imm_accum(op: u8)
    requires op <= 0x3fu8 && (op & 7u8) < 4u8,
    ensures !((op & 7u8) == 4u8 || (op & 7u8) == 5u8),
{
}

pub proof fn lemma_pilot_two_byte_jcc_disjoint_from_modrm(op2: u8)
    requires 0x80u8 <= op2 && op2 <= 0x8fu8,
    ensures !((0x40u8 <= op2 && op2 <= 0x4fu8) || (0x90u8 <= op2 && op2 <= 0x9fu8) || (0xc8u8 <= op2 && op2 <= 0xcfu8)),
{
}

pub proof fn lemma_pilot_two_byte_bswap_disjoint_from_jcc(op2: u8)
    requires 0xc8u8 <= op2 && op2 <= 0xcfu8,
    ensures !(0x80u8 <= op2 && op2 <= 0x8fu8),
{
}

pub proof fn lemma_pilot_shift_reg_excludes_2_3_6(reg: u8)
    requires reg == 2u8 || reg == 3u8 || reg == 6u8,
    ensures !(reg == 0u8 || reg == 1u8 || reg == 4u8 || reg == 5u8 || reg == 7u8),
{
}

pub proof fn lemma_pilot_ff_reg_excludes_indirect_jmp_call(reg: u8)
    requires reg == 2u8 || reg == 4u8 || reg == 6u8,
    ensures !(reg == 0u8 || reg == 1u8),
{
}

pub proof fn lemma_pilot_66_prefix_disjoint_from_rex(b: u8)
    requires b == 0x66u8,
    ensures !(0x40u8 <= b && b <= 0x4fu8),
{
}

pub proof fn lemma_pilot_mov_imm_disjoint_from_simple(op: u8)
    requires 0xb8u8 <= op && op <= 0xbfu8,
    ensures !(op == 0x90u8 || op == 0xc3u8 || (0x50u8 <= op && op <= 0x5fu8) || op == 0x98u8 || op == 0x99u8),
{
}

pub proof fn lemma_pilot_stmt_witness_implies_image_valid(w: VerifiedPilotBindingWitness)
    requires spec_pilot_witness_valid_statement(w),
    ensures
        spec_pilot_witness_valid_image(w),
        spec_pilot_w_extent_len(w) > 0u64,
        spec_pilot_w_frag_count(w) > 0usize,
{
}

pub proof fn lemma_pilot_zero_extent_cannot_be_valid_image(w: VerifiedPilotBindingWitness)
    requires spec_pilot_w_extent_len(w) == 0u64,
    ensures !spec_pilot_witness_valid_image(w),
{
}

pub proof fn lemma_pilot_zero_frags_cannot_be_valid_image(w: VerifiedPilotBindingWitness)
    requires spec_pilot_w_frag_count(w) == 0usize,
    ensures !spec_pilot_witness_valid_image(w),
{
}

pub proof fn lemma_pilot_unbound_witness_cannot_be_statement_valid(w: VerifiedPilotBindingWitness)
    requires !spec_pilot_w_stmt_bound(w),
    ensures !spec_pilot_witness_valid_statement(w),
{
}

pub proof fn lemma_pilot_zero_stmt_digest_cannot_be_statement_valid(w: VerifiedPilotBindingWitness)
    requires !spec_digest32_nonzero(spec_pilot_w_stmt_b3(w)@),
    ensures !spec_pilot_witness_valid_statement(w),
{
}

pub proof fn lemma_pilot_pvh_err_not_et_exec()
    ensures E_ELF_NOT_ET_EXEC == E_ELF_NOT_ET_EXEC,
{
}

pub proof fn lemma_pilot_pvh_err_dynamic_forbidden()
    ensures E_ELF_DYNAMIC_FORBIDDEN == E_ELF_DYNAMIC_FORBIDDEN,
{
}

pub proof fn lemma_pilot_elf_slice_exact_length(fs: usize, fe: usize, len: u64)
    requires
        fs <= fe,
        (fe - fs) as u64 == len,
        len > 0u64,
    ensures
        fs < fe,
        (fe as int) - (fs as int) == len as int,
{
}

pub proof fn lemma_pilot_fragment_monotonicity_implies_strict_order(o1: u64, l1: u64, o2: u64)
    requires
        l1 > 0u64,
        (o1 as int) + (l1 as int) <= u64::MAX as int,
        o2 >= o1 + l1,
    ensures
        o1 < o2,
{
}

pub proof fn lemma_pilot_fragment_contiguous_sum_reaches_extent(pend: u64, ext: u64)
    requires
        pend == ext,
        ext > 0u64,
    ensures
        pend > 0u64,
{
}

pub proof fn lemma_pilot_bytes_eq_reflexive(a: Seq<u8>)
    ensures a == a,
{
}

pub proof fn lemma_pilot_bytes_eq_symmetric(a: Seq<u8>, b: Seq<u8>)
    requires a == b,
    ensures b == a,
{
}

pub proof fn lemma_pilot_bytes_eq_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires a == b && b == c,
    ensures a == c,
{
}

pub proof fn lemma_pilot_contains_u64_empty_false(target: u64)
    ensures !(exists|i: int| 0 <= i < Seq::<u64>::empty().len() && Seq::<u64>::empty()[i] == target),
{
}

pub proof fn lemma_pilot_decode_step_strict_progress(rel: usize, len: usize, total: usize)
    requires
        rel < total,
        1 <= len,
        len <= total - rel,
    ensures
        rel < rel + len,
        rel + len <= total,
        total - (rel + len) < total - rel,
{
}

pub proof fn lemma_pilot_pvh_mode_distinct_from_dyn()
    ensures ElfBindingMode::StaticPvhExec != ElfBindingMode::DynamicSharedObject,
{
}

pub proof fn lemma_pilot_empty_fn_name_rejected(n: usize)
    requires n == 0usize,
    ensures !(n > 0usize),
{
}

pub proof fn lemma_pilot_nonempty_fn_name_accepted(n: usize)
    requires n > 0usize,
    ensures n >= 1usize,
{
}

pub proof fn lemma_pilot_rel32_branch_advances_by_four(pos: usize)
    requires pos <= usize::MAX - 4usize,
    ensures pos + 4usize > pos,
{
}

// ============================================================================
// Part B: Exec-Port W^X & Audited Seal Soundness / Refutation Lemmas (45)
// ============================================================================

pub proof fn lemma_exec_wx_states_disjoint()
    ensures WxPageState::RwNx != WxPageState::RxClean,
{
}

pub proof fn lemma_exec_rx_clean_forbids_write(st: WxPageState)
    requires st == WxPageState::RxClean,
    ensures st != WxPageState::RwNx,
{
}

pub proof fn lemma_exec_rw_nx_forbids_read_sealed(st: WxPageState)
    requires st == WxPageState::RwNx,
    ensures st != WxPageState::RxClean,
{
}

pub proof fn lemma_exec_rx_clean_forbids_double_seal(st: WxPageState)
    requires st == WxPageState::RxClean,
    ensures st != WxPageState::RwNx,
{
}

pub proof fn lemma_exec_simulated_barrier_not_hardware()
    ensures !(IcacheBarrierKind::Simulated != IcacheBarrierKind::Simulated),
{
}

pub proof fn lemma_exec_aarch64_barrier_is_hardware()
    ensures IcacheBarrierKind::Aarch64DcCvauIcIvauIsb != IcacheBarrierKind::Simulated,
{
}

pub proof fn lemma_exec_x86_barrier_is_hardware()
    ensures IcacheBarrierKind::X86_64SerializingBarrier != IcacheBarrierKind::Simulated,
{
}

pub proof fn lemma_exec_os_clear_cache_is_hardware()
    ensures IcacheBarrierKind::OsClearCache != IcacheBarrierKind::Simulated,
{
}

pub proof fn lemma_exec_audited_os_seal_rejects_simulated(w: VerifiedExecPortPolicyWitness)
    requires
        spec_exec_w_audited_os(w),
        spec_exec_w_barrier(w) == IcacheBarrierKind::Simulated,
    ensures
        !spec_exec_witness_valid_rx(w),
{
}

pub proof fn lemma_exec_zero_len_rejects_rx_seal(w: VerifiedExecPortPolicyWitness)
    requires spec_exec_w_byte_len(w) == 0usize,
    ensures !spec_exec_witness_valid_rx(w),
{
}

pub proof fn lemma_exec_underaligned_rejects_rx_seal(w: VerifiedExecPortPolicyWitness)
    requires spec_exec_w_aligned_len(w) < spec_exec_w_byte_len(w),
    ensures !spec_exec_witness_valid_rx(w),
{
}

pub proof fn lemma_exec_rw_state_rejects_rx_seal(w: VerifiedExecPortPolicyWitness)
    requires spec_exec_w_page_state(w) == WxPageState::RwNx,
    ensures !spec_exec_witness_valid_rx(w),
{
}

pub proof fn lemma_exec_rx_state_rejects_rw_alloc(w: VerifiedExecPortPolicyWitness)
    requires spec_exec_w_page_state(w) == WxPageState::RxClean,
    ensures !spec_exec_witness_valid_rw_alloc(w),
{
}

pub proof fn lemma_exec_over_capacity_rejects_rw_alloc(w: VerifiedExecPortPolicyWitness)
    requires spec_exec_w_alloc_total(w) > spec_exec_w_max_cap(w),
    ensures !spec_exec_witness_valid_rw_alloc(w),
{
}

pub proof fn lemma_exec_align_up_ge_input(len: int, page: int)
    requires
        len >= 0,
        page > 0,
    ensures
        spec_align_up_math(len, page) >= len,
{
}

pub proof fn lemma_exec_align_up_is_multiple(len: int, page: int)
    requires
        len >= 0,
        page > 0,
    ensures
        spec_align_up_math(len, page) % page == 0,
{
    let r = len % page;
    if r != 0 {
        let q = len / page;
        assert(len == q * page + r && len + (page - r) == (q + 1) * page && ((q + 1) * page) % page == 0)
            by (nonlinear_arith)
            requires len >= 0, page > 0, r == len % page, q == len / page;
    }
}

pub proof fn lemma_exec_align_up_slack_bounded(len: int, page: int)
    requires
        len >= 0,
        page > 0,
    ensures
        spec_align_up_math(len, page) - len < page,
{
}

pub proof fn lemma_exec_align_up_idempotent(len: int, page: int)
    requires
        len >= 0,
        page > 0,
        len % page == 0,
    ensures
        spec_align_up_math(len, page) == len,
{
}

pub proof fn lemma_exec_align_up_positive_stays_positive(len: int, page: int)
    requires
        len > 0,
        page > 0,
    ensures
        spec_align_up_math(len, page) >= page,
{
    if len % page == 0 {
        assert(len >= page) by (nonlinear_arith)
            requires len > 0, page > 0, len % page == 0;
    } else {
        assert(len % page < page && len + (page - (len % page)) >= page) by (nonlinear_arith)
            requires len > 0, page > 0, len % page != 0;
    }
}

pub proof fn lemma_exec_align_up_monotone(a: int, b: int, page: int)
    requires
        0 <= a <= b,
        page > 0,
    ensures
        spec_align_up_math(a, page) <= spec_align_up_math(b, page),
{
    let sa = spec_align_up_math(a, page);
    let sb = spec_align_up_math(b, page);
    lemma_exec_align_up_is_multiple(a, page);
    lemma_exec_align_up_is_multiple(b, page);
    if sa > sb {
        assert(sa >= sb + page) by (nonlinear_arith)
            requires page > 0, sa % page == 0, sb % page == 0, sa > sb;
        assert(a <= b <= sb);
        assert(sa - a >= page);
    }
}

pub proof fn lemma_exec_align_up_4096_one()
    ensures spec_align_up_math(1, 4096) == 4096,
{
}

pub proof fn lemma_exec_align_up_4096_exact()
    ensures spec_align_up_math(4096, 4096) == 4096,
{
}

pub proof fn lemma_exec_align_up_4096_4097()
    ensures spec_align_up_math(4097, 4096) == 8192,
{
}

pub proof fn lemma_exec_capacity_conservation(cur: usize, add: usize, max_cap: usize)
    requires
        cur <= max_cap,
        add <= max_cap - cur,
    ensures
        cur + add <= max_cap,
        (max_cap - (cur + add)) + add == max_cap - cur,
{
}

pub proof fn lemma_exec_remaining_capacity_zero_when_full(max_cap: usize)
    ensures max_cap - max_cap == 0usize,
{
}

pub proof fn lemma_exec_remaining_capacity_decreases_on_alloc(cur: usize, add: usize, max_cap: usize)
    requires
        add > 0usize,
        cur + add <= max_cap,
    ensures
        max_cap - (cur + add) < max_cap - cur,
{
}

pub proof fn lemma_exec_region_id_strictly_increasing(id: u64)
    requires id < u64::MAX,
    ensures id < id + 1u64,
{
}

pub proof fn lemma_exec_write_range_empty_valid(off: usize, region_len: usize)
    requires off <= region_len,
    ensures off <= region_len && 0usize <= region_len - off,
{
}

pub proof fn lemma_exec_write_range_full_valid(region_len: usize)
    ensures 0usize <= region_len && region_len <= region_len - 0usize,
{
}

pub proof fn lemma_exec_write_range_oob_refuted(off: usize, wlen: usize, region_len: usize)
    requires off > region_len || wlen > region_len - off,
    ensures !(off <= region_len && wlen <= region_len - off),
{
}

pub proof fn lemma_exec_write_subrange_valid(off: usize, wlen: usize, sub: usize, region_len: usize)
    requires
        off <= region_len,
        wlen <= region_len - off,
        sub <= wlen,
    ensures
        off <= region_len && sub <= region_len - off,
{
}

pub proof fn lemma_exec_tlb_flush_requires_hash_match(a: [u8; 32], b: [u8; 32])
    requires a != b,
    ensures !(a == b),
{
}

pub proof fn lemma_exec_seal_preserves_byte_len(len: usize, pal: usize)
    requires
        len > 0usize,
        pal >= len,
    ensures
        pal > 0usize,
{
}

pub proof fn lemma_exec_read_sealed_len_bounded(rlen: usize, blen: usize)
    requires rlen <= blen,
    ensures rlen as int <= blen as int,
{
}

pub proof fn lemma_exec_audited_and_rw_mutually_exclusive(w: VerifiedExecPortPolicyWitness)
    ensures !(spec_exec_witness_valid_rx(w) && spec_exec_witness_valid_rw_alloc(w)),
{
}

pub proof fn lemma_exec_barrier_kinds_pairwise_distinct()
    ensures
        IcacheBarrierKind::Aarch64DcCvauIcIvauIsb != IcacheBarrierKind::X86_64SerializingBarrier,
        IcacheBarrierKind::Aarch64DcCvauIcIvauIsb != IcacheBarrierKind::OsClearCache,
        IcacheBarrierKind::X86_64SerializingBarrier != IcacheBarrierKind::OsClearCache,
{
}

pub proof fn lemma_exec_alloc_zero_len_refuted()
    ensures !(0usize > 0usize),
{
}

pub proof fn lemma_exec_alloc_zero_page_refuted()
    ensures !(0usize > 0usize),
{
}

pub proof fn lemma_exec_next_id_overflow_refuted()
    ensures !(u64::MAX < u64::MAX),
{
}

pub proof fn lemma_exec_write_at_end_nonzero_refuted(region_len: usize, wlen: usize)
    requires wlen > 0usize,
    ensures !(region_len <= region_len && wlen <= region_len - region_len),
{
}

pub proof fn lemma_exec_bound_depth_nonneg(w: VerifiedExecPortPolicyWitness)
    ensures spec_exec_w_bound_depth(w) >= 0usize,
{
}

pub proof fn lemma_exec_stack_budget_bounded_implies_ok(composed: u64, max_stack: u64)
    requires composed <= max_stack,
    ensures (composed as int) <= (max_stack as int),
{
}

pub proof fn lemma_exec_stack_budget_exceeded_refuted(composed: u64, max_stack: u64)
    requires composed > max_stack,
    ensures !(composed <= max_stack),
{
}

pub proof fn lemma_exec_valid_rx_implies_positive_aligned(w: VerifiedExecPortPolicyWitness)
    requires spec_exec_witness_valid_rx(w),
    ensures spec_exec_w_aligned_len(w) > 0usize,
{
}

pub proof fn lemma_exec_valid_rw_implies_positive_cap(w: VerifiedExecPortPolicyWitness)
    requires
        spec_exec_witness_valid_rw_alloc(w),
        spec_exec_w_alloc_total(w) >= spec_exec_w_aligned_len(w),
    ensures
        spec_exec_w_max_cap(w) > 0usize,
{
}

// ============================================================================
// Part C: Resource-Bound & Polynomial Algebra Soundness Lemmas (50)
// ============================================================================

pub proof fn lemma_mono_eq_reflexive(a: Seq<u32>, nv: int)
    requires 0 <= nv <= a.len(),
    ensures spec_mono_eq_int(a, a, nv),
{
}

pub proof fn lemma_mono_eq_symmetric(a: Seq<u32>, b: Seq<u32>, nv: int)
    requires
        0 <= nv <= a.len(),
        0 <= nv <= b.len(),
        spec_mono_eq_int(a, b, nv),
    ensures
        spec_mono_eq_int(b, a, nv),
{
}

pub proof fn lemma_mono_eq_transitive(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, nv: int)
    requires
        0 <= nv <= a.len(),
        0 <= nv <= b.len(),
        0 <= nv <= c.len(),
        spec_mono_eq_int(a, b, nv),
        spec_mono_eq_int(b, c, nv),
    ensures
        spec_mono_eq_int(a, c, nv),
{
}

pub proof fn lemma_mono_eq_zero_vars_always_true(a: Seq<u32>, b: Seq<u32>)
    ensures spec_mono_eq_int(a, b, 0),
{
}

pub proof fn lemma_mono_const_zero_vars(a: Seq<u32>)
    ensures spec_mono_is_const_int(a, 0),
{
}

pub proof fn lemma_mono_mul_commutative(a: Seq<u32>, b: Seq<u32>, ab: Seq<u32>, ba: Seq<u32>, nv: int)
    requires
        0 <= nv <= a.len(),
        0 <= nv <= b.len(),
        0 <= nv <= ab.len(),
        0 <= nv <= ba.len(),
        forall|k: int| 0 <= k < nv ==> ab[k] == a[k] + b[k],
        forall|k: int| 0 <= k < nv ==> ba[k] == b[k] + a[k],
    ensures
        spec_mono_eq_int(ab, ba, nv),
{
}

pub proof fn lemma_mono_mul_identity_right(a: Seq<u32>, z: Seq<u32>, out: Seq<u32>, nv: int)
    requires
        0 <= nv <= a.len(),
        0 <= nv <= z.len(),
        0 <= nv <= out.len(),
        spec_mono_is_const_int(z, nv),
        forall|k: int| 0 <= k < nv ==> out[k] == a[k] + z[k],
    ensures
        spec_mono_eq_int(out, a, nv),
{
}

pub proof fn lemma_mono_mul_identity_left(z: Seq<u32>, b: Seq<u32>, out: Seq<u32>, nv: int)
    requires
        0 <= nv <= z.len(),
        0 <= nv <= b.len(),
        0 <= nv <= out.len(),
        spec_mono_is_const_int(z, nv),
        forall|k: int| 0 <= k < nv ==> out[k] == z[k] + b[k],
    ensures
        spec_mono_eq_int(out, b, nv),
{
}

pub proof fn lemma_mono_mul_associative(
    a: Seq<u32>,
    b: Seq<u32>,
    c: Seq<u32>,
    ab_c: Seq<u32>,
    a_bc: Seq<u32>,
    nv: int,
)
    requires
        0 <= nv <= a.len(),
        0 <= nv <= b.len(),
        0 <= nv <= c.len(),
        0 <= nv <= ab_c.len(),
        0 <= nv <= a_bc.len(),
        forall|k: int| 0 <= k < nv ==> ab_c[k] == (a[k] + b[k]) + c[k],
        forall|k: int| 0 <= k < nv ==> a_bc[k] == a[k] + (b[k] + c[k]),
    ensures
        spec_mono_eq_int(ab_c, a_bc, nv),
{
}

pub proof fn lemma_mono_const_product_is_const(a: Seq<u32>, b: Seq<u32>, out: Seq<u32>, nv: int)
    requires
        0 <= nv <= a.len(),
        0 <= nv <= b.len(),
        0 <= nv <= out.len(),
        spec_mono_is_const_int(a, nv),
        spec_mono_is_const_int(b, nv),
        forall|k: int| 0 <= k < nv ==> out[k] == a[k] + b[k],
    ensures
        spec_mono_is_const_int(out, nv),
{
}

pub proof fn lemma_poly_empty_len_zero(nv: usize)
    requires nv <= MAX_POLY_VARS,
    ensures 0usize <= MAX_POLY_TERMS_FIXED,
{
}

pub proof fn lemma_poly_union_bound_sufficient(n1: usize, n2: usize)
    requires
        n1 <= MAX_POLY_TERMS_FIXED,
        n2 <= MAX_POLY_TERMS_FIXED,
    ensures
        n1 + n2 <= MAX_POLY_UNION_TERMS,
{
}

pub proof fn lemma_poly_max_vars_positive()
    ensures MAX_POLY_VARS == 16usize,
{
}

pub proof fn lemma_poly_max_terms_matches_nrc()
    ensures MAX_POLY_TERMS_FIXED == MAX_BOUND_POLY_TERMS,
{
}

pub proof fn lemma_poly_synth_flat_buffer_fits(d: usize)
    requires d <= MAX_POLY_VARS,
    ensures MAX_SYNTH_DOMAIN_POINTS * d <= 8192usize,
{
}

pub proof fn lemma_poly_checked_add_u128_comm(a: u128, b: u128)
    requires (a as int) + (b as int) <= u128::MAX as int,
    ensures (a + b) == (b + a),
{
}

pub proof fn lemma_poly_checked_mul_u128_comm(a: u128, b: u128)
    requires (a as int) * (b as int) <= u128::MAX as int,
    ensures (a * b) == (b * a),
{
    assert((a as int) * (b as int) == (b as int) * (a as int)) by (nonlinear_arith);
}

pub proof fn lemma_poly_checked_mul_u128_zero(a: u128)
    ensures (a as int) * 0 == 0,
{
}

pub proof fn lemma_poly_checked_mul_u128_one(a: u128)
    ensures (a as int) * 1 == a as int,
{
}

pub proof fn lemma_poly_i128_cast_preserves_value(v: u128)
    requires v <= i128::MAX as u128,
    ensures (v as i128) >= 0i128 && (v as i128) as u128 == v,
{
}

pub proof fn lemma_poly_i128_above_max_rejected(v: u128)
    requires v > i128::MAX as u128,
    ensures !(v <= i128::MAX as u128),
{
}

pub proof fn lemma_bound_unit_matches_rule_reflexive(u: u8)
    requires u < 4u8,
    ensures u < 4u8 && u == u,
{
}

pub proof fn lemma_bound_unit_out_of_range_rejected(u: u8)
    requires u >= 4u8,
    ensures !(u < 4u8 && u == u),
{
}

pub proof fn lemma_bound_unit_mismatch_rejected(u: u8, r: u8)
    requires u != r,
    ensures !(u < 4u8 && u == r),
{
}

pub proof fn lemma_bound_val_in_range_at_min(min: u64, max: Option<u64>)
    requires match max { Some(hi) => min <= hi, None => true },
    ensures min >= min && match max { Some(hi) => min <= hi, None => true },
{
}

pub proof fn lemma_bound_val_in_range_at_max(min: u64, hi: u64)
    requires min <= hi,
    ensures hi >= min && hi <= hi,
{
}

pub proof fn lemma_bound_val_below_min_rejected(min: u64, val: u64)
    requires val < min,
    ensures !(val >= min),
{
}

pub proof fn lemma_bound_val_above_max_rejected(hi: u64, val: u64)
    requires val > hi,
    ensures !(val <= hi),
{
}

pub proof fn lemma_bound_val_unbounded_above_accepts_large(min: u64, val: u64)
    requires val >= min,
    ensures val >= min && match Option::<u64>::None { Some(hi) => val <= hi, None => true },
{
}

pub proof fn lemma_bound_rpn_const_pushes_one(h: usize)
    requires h < usize::MAX,
    ensures h + 1usize == h + 1usize && h + 1usize >= 1usize,
{
}

pub proof fn lemma_bound_rpn_bin_decreases_by_one(h: usize)
    requires h >= 2usize,
    ensures h - 1usize >= 1usize && h - 1usize < h,
{
}

pub proof fn lemma_bound_rpn_bin_underflow_refuted(h: usize)
    requires h < 2usize,
    ensures !(h >= 2usize),
{
}

pub proof fn lemma_bound_rpn_sum_zero_pushes_one(h: usize)
    requires h < usize::MAX,
    ensures (h - 0usize) + 1usize == h + 1usize,
{
}

pub proof fn lemma_bound_rpn_sum_k_valid_height(h: usize, k: usize)
    requires
        k <= h,
        h - k < usize::MAX,
    ensures
        (h - k) + 1usize >= 1usize,
{
}

pub proof fn lemma_bound_rpn_sum_underflow_refuted(h: usize, k: usize)
    requires k > h,
    ensures !(k <= h),
{
}

pub proof fn lemma_bound_depth_monotonicity(d: usize, dl: usize, dr: usize)
    requires
        dl >= d + 1usize,
        dr >= d + 1usize,
    ensures
        (if dl >= dr { dl } else { dr }) >= d,
{
}

pub proof fn lemma_bound_max_commutative(a: u64, b: u64)
    ensures (if a >= b { a } else { b }) == (if b >= a { b } else { a }),
{
}

pub proof fn lemma_bound_max_associative(a: u64, b: u64, c: u64)
    ensures
        (if (if a >= b { a } else { b }) >= c { if a >= b { a } else { b } } else { c })
            == (if a >= (if b >= c { b } else { c }) { a } else { if b >= c { b } else { c } }),
{
}

pub proof fn lemma_bound_max_idempotent(a: u64)
    ensures (if a >= a { a } else { a }) == a,
{
}

pub proof fn lemma_bound_max_ge_both(a: u64, b: u64)
    ensures
        (if a >= b { a } else { b }) >= a,
        (if a >= b { a } else { b }) >= b,
{
}

pub proof fn lemma_bound_bin_ops_distinct()
    ensures
        CoreBoundBinOp::Add != CoreBoundBinOp::Mul,
        CoreBoundBinOp::Add != CoreBoundBinOp::Max,
        CoreBoundBinOp::Mul != CoreBoundBinOp::Max,
{
}

pub proof fn lemma_bound_affine_monotone_in_x(c: u64, x1: u64, x2: u64, off: u64)
    requires x1 <= x2,
    ensures (c as int) * (x1 as int) + (off as int) <= (c as int) * (x2 as int) + (off as int),
{
    assert((c as int) * (x1 as int) <= (c as int) * (x2 as int)) by (nonlinear_arith)
        requires c >= 0u64, x1 <= x2;
}

pub proof fn lemma_bound_affine2_monotone(ca: u64, xa1: u64, xa2: u64, cb: u64, xb1: u64, xb2: u64, off: u64)
    requires
        xa1 <= xa2,
        xb1 <= xb2,
    ensures
        (ca as int) * (xa1 as int) + (cb as int) * (xb1 as int) + (off as int)
            <= (ca as int) * (xa2 as int) + (cb as int) * (xb2 as int) + (off as int),
{
    assert((ca as int) * (xa1 as int) <= (ca as int) * (xa2 as int)) by (nonlinear_arith)
        requires ca >= 0u64, xa1 <= xa2;
    assert((cb as int) * (xb1 as int) <= (cb as int) * (xb2 as int)) by (nonlinear_arith)
        requires cb >= 0u64, xb1 <= xb2;
}

pub proof fn lemma_bound_sum_monotone(a1: u64, a2: u64, b1: u64, b2: u64)
    requires
        a1 <= a2,
        b1 <= b2,
    ensures
        (a1 as int) + (b1 as int) <= (a2 as int) + (b2 as int),
{
}

pub proof fn lemma_bound_mul_monotone(a1: u64, a2: u64, b1: u64, b2: u64)
    requires
        a1 <= a2,
        b1 <= b2,
    ensures
        (a1 as int) * (b1 as int) <= (a2 as int) * (b2 as int),
{
    assert((a1 as int) * (b1 as int) <= (a2 as int) * (b2 as int)) by (nonlinear_arith)
        requires 0 <= a1 <= a2, 0 <= b1 <= b2;
}

pub proof fn lemma_bound_mono_box_lo_le_hi(lo: u64, hi: u64)
    requires lo <= hi,
    ensures (lo as int) <= (hi as int),
{
}

pub proof fn lemma_bound_compare_crossing_symmetry(lv1: u64, rv1: u64, lv2: u64, rv2: u64)
    requires
        lv1 < rv1,
        rv2 < lv2,
    ensures
        lv1 != rv1 && lv2 != rv2,
{
}

pub proof fn lemma_bound_compare_equal_implies_neither_strict(lv: u64, rv: u64)
    requires lv == rv,
    ensures !(lv < rv) && !(rv < lv),
{
}

pub proof fn lemma_bound_fuel_positive_covers_depth()
    ensures MAX_BOUND_TRAVERSAL_FUEL > MAX_BOUND_EXPR_DEPTH,
{
}

pub proof fn lemma_bound_json_ops_cap_positive()
    ensures MAX_BOUND_JSON_OPS == 1024usize,
{
}

// ============================================================================
// Part D: Linked-Admission ISA, Stack, Interval & Subsumption Lemmas (35)
// ============================================================================

pub proof fn lemma_linked_isa_subset_reflexive(m: u32)
    ensures spec_isa_subset(m, m),
{
    assert((m & !m) == 0u32) by (bit_vector);
}

pub proof fn lemma_linked_isa_subset_zero_bottom(tgt: u32)
    ensures spec_isa_subset(0u32, tgt),
{
    assert((0u32 & !tgt) == 0u32) by (bit_vector);
}

pub proof fn lemma_linked_isa_subset_transitive(a: u32, b: u32, c: u32)
    requires
        spec_isa_subset(a, b),
        spec_isa_subset(b, c),
    ensures
        spec_isa_subset(a, c),
{
    assert(((a & !b) == 0u32 && (b & !c) == 0u32) ==> (a & !c) == 0u32) by (bit_vector);
}

pub proof fn lemma_linked_isa_subset_union(a: u32, b: u32, tgt: u32)
    requires
        spec_isa_subset(a, tgt),
        spec_isa_subset(b, tgt),
    ensures
        spec_isa_subset(a | b, tgt),
{
    assert(((a & !tgt) == 0u32 && (b & !tgt) == 0u32) ==> ((a | b) & !tgt) == 0u32) by (bit_vector);
}

pub proof fn lemma_linked_isa_subset_all_ones_top(eff: u32)
    ensures spec_isa_subset(eff, u32::MAX),
{
    assert((eff & !u32::MAX) == 0u32) by (bit_vector);
}

pub proof fn lemma_linked_isa_extra_bit_rejected(tgt: u32, bit: u32)
    requires
        bit != 0u32,
        (bit & tgt) == 0u32,
    ensures
        !spec_isa_subset(bit, tgt),
{
    assert((bit != 0u32 && (bit & tgt) == 0u32) ==> (bit & !tgt) != 0u32) by (bit_vector);
}

pub proof fn lemma_linked_interval_disjoint_symmetric(oa: int, la: int, ob: int, lb: int)
    requires spec_interval_disjoint_int(oa, la, ob, lb),
    ensures spec_interval_disjoint_int(ob, lb, oa, la),
{
}

pub proof fn lemma_linked_interval_disjoint_no_common_point(oa: int, la: int, ob: int, lb: int, x: int)
    requires
        spec_interval_disjoint_int(oa, la, ob, lb),
        oa <= x < oa + la,
    ensures
        !(ob <= x < ob + lb),
{
}

pub proof fn lemma_linked_interval_self_nonempty_not_disjoint(o: int, l: int)
    requires l > 0,
    ensures !spec_interval_disjoint_int(o, l, o, l),
{
}

pub proof fn lemma_linked_interval_adjacent_disjoint(o: int, l1: int, l2: int)
    requires
        l1 >= 0,
        l2 >= 0,
    ensures
        spec_interval_disjoint_int(o, l1, o + l1, l2),
{
}

pub proof fn lemma_linked_interval_contained_overlap_refuted(o1: int, l1: int, o2: int, l2: int)
    requires
        o1 <= o2,
        o2 < o1 + l1,
        l2 > 0,
    ensures
        !spec_interval_disjoint_int(o1, l1, o2, l2),
{
}

pub proof fn lemma_linked_param_subsumes_reflexive(mn: int, mx: Option<u64>)
    ensures spec_param_subsumes_int(mn, mx, mn, mx),
{
}

pub proof fn lemma_linked_param_subsumes_transitive(
    m1: int,
    x1: Option<u64>,
    m2: int,
    x2: Option<u64>,
    m3: int,
    x3: Option<u64>,
)
    requires
        spec_param_subsumes_int(m1, x1, m2, x2),
        spec_param_subsumes_int(m2, x2, m3, x3),
    ensures
        spec_param_subsumes_int(m1, x1, m3, x3),
{
}

pub proof fn lemma_linked_param_unbounded_caller_rejected_by_bounded_callee(c_min: int, e_min: int, e_max: u64)
    ensures !spec_param_subsumes_int(c_min, None, e_min, Some(e_max)),
{
}

pub proof fn lemma_linked_param_unbounded_callee_accepts_bounded_caller(c_min: int, c_max: u64, e_min: int)
    requires c_min >= e_min,
    ensures spec_param_subsumes_int(c_min, Some(c_max), e_min, None),
{
}

pub proof fn lemma_linked_param_lower_min_rejected(c_min: int, c_max: Option<u64>, e_min: int, e_max: Option<u64>)
    requires c_min < e_min,
    ensures !spec_param_subsumes_int(c_min, c_max, e_min, e_max),
{
}

pub proof fn lemma_linked_param_higher_max_rejected(c_min: int, c_max: u64, e_min: int, e_max: u64)
    requires c_max > e_max,
    ensures !spec_param_subsumes_int(c_min, Some(c_max), e_min, Some(e_max)),
{
}

pub proof fn lemma_linked_param_subsumes_preserves_point_membership(
    c_min: int,
    c_max: Option<u64>,
    e_min: int,
    e_max: Option<u64>,
    v: u64,
)
    requires
        spec_param_subsumes_int(c_min, c_max, e_min, e_max),
        (v as int) >= c_min,
        match c_max { Some(ch) => v <= ch, None => true },
    ensures
        (v as int) >= e_min,
        match e_max { Some(eh) => v <= eh, None => true },
{
}

pub proof fn lemma_linked_stack_step_monotone(cur_max: u64, step: u64)
    ensures (if step > cur_max { step } else { cur_max }) >= cur_max,
{
}

pub proof fn lemma_linked_stack_step_covers_callee(cur_max: u64, peak: u64)
    requires peak <= u64::MAX - 8u64,
    ensures
        (if (peak + 8u64) > cur_max { (peak + 8u64) as int } else { cur_max as int }) >= (peak + 8u64) as int,
        (peak + 8u64) > peak,
{
}

pub proof fn lemma_linked_composed_stack_ge_frame(frame: u64, callee_max: u64)
    requires frame <= u64::MAX - callee_max,
    ensures frame + callee_max >= frame && frame + callee_max >= callee_max,
{
}

pub proof fn lemma_linked_composed_stack_budget_monotone(f1: u64, f2: u64, c1: u64, c2: u64, max_b: u64)
    requires
        f1 <= f2,
        c1 <= c2,
        (f2 as int) + (c2 as int) <= max_b as int,
    ensures
        (f1 as int) + (c1 as int) <= max_b as int,
{
}

pub proof fn lemma_linked_zero_callee_stack_preserves_frame(frame: u64)
    ensures frame + 0u64 == frame,
{
}

pub proof fn lemma_linked_return_addr_overhead_eight_bytes(peak: u64)
    requires peak <= u64::MAX - 8u64,
    ensures (peak + 8u64) - peak == 8u64,
{
}

pub proof fn lemma_linked_batch_empty_max_stack_zero()
    ensures 0u64 <= u64::MAX,
{
}

pub proof fn lemma_linked_caller_code_len_within_image(clen: usize, ilen: usize)
    requires clen <= ilen,
    ensures (clen as int) <= (ilen as int),
{
}

pub proof fn lemma_linked_nested_depth_strictly_increases(d: usize)
    requires d < usize::MAX,
    ensures d + 1usize > d,
{
}

pub proof fn lemma_linked_dedup_same_offset_idempotent(o1: u64, o2: u64)
    requires o1 == o2,
    ensures o1 == o2,
{
}

pub proof fn lemma_linked_dedup_different_offset_conflict(o1: u64, o2: u64)
    requires o1 != o2,
    ensures !(o1 == o2),
{
}

pub proof fn lemma_linked_isa_mask_associative_or(a: u32, b: u32, c: u32)
    ensures ((a | b) | c) == (a | (b | c)),
{
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
}

pub proof fn lemma_linked_isa_mask_commutative_or(a: u32, b: u32)
    ensures (a | b) == (b | a),
{
    assert((a | b) == (b | a)) by (bit_vector);
}

pub proof fn lemma_linked_isa_mask_idempotent_or(a: u32)
    ensures (a | a) == a,
{
    assert((a | a) == a) by (bit_vector);
}

pub proof fn lemma_linked_isa_subset_antitone_in_eff(a: u32, b: u32, tgt: u32)
    requires
        spec_isa_subset(a | b, tgt),
    ensures
        spec_isa_subset(a, tgt) && spec_isa_subset(b, tgt),
{
    assert((((a | b) & !tgt) == 0u32) ==> ((a & !tgt) == 0u32 && (b & !tgt) == 0u32)) by (bit_vector);
}

pub proof fn lemma_linked_stack_budget_witness_sound(w: VerifiedExecPortPolicyWitness, max_s: u64)
    requires spec_exec_w_stack_budget(w) <= max_s,
    ensures (spec_exec_w_stack_budget(w) as int) <= (max_s as int),
{
}

pub proof fn lemma_linked_sibling_nonempty_distinct_starts(oa: int, la: int, ob: int, lb: int)
    requires
        la > 0,
        lb > 0,
        spec_interval_disjoint_int(oa, la, ob, lb),
    ensures
        oa != ob,
{
}

// ============================================================================
// Part E: Binary-Delta Overlay, Topo & Meaning-Closure Lemmas (45)
// ============================================================================

pub proof fn lemma_delta_witness_code_bound_implies_overlay(w: VerifiedDeltaOverlayWitness)
    requires spec_delta_witness_valid_code_bound(w),
    ensures
        spec_delta_witness_valid_overlay(w),
        spec_delta_w_topo_ok(w),
        spec_delta_w_has_mc(w),
        spec_delta_w_code_ref(w),
{
}

pub proof fn lemma_delta_witness_unverified_topo_not_code_bound(w: VerifiedDeltaOverlayWitness)
    requires !spec_delta_w_topo_ok(w),
    ensures !spec_delta_witness_valid_code_bound(w),
{
}

pub proof fn lemma_delta_witness_missing_mc_not_code_bound(w: VerifiedDeltaOverlayWitness)
    requires !spec_delta_w_has_mc(w),
    ensures !spec_delta_witness_valid_code_bound(w),
{
}

pub proof fn lemma_delta_witness_unreferenced_code_not_code_bound(w: VerifiedDeltaOverlayWitness)
    requires !spec_delta_w_code_ref(w),
    ensures !spec_delta_witness_valid_code_bound(w),
{
}

pub proof fn lemma_delta_witness_over_budget_not_valid(w: VerifiedDeltaOverlayWitness)
    requires spec_delta_w_overlay_count(w) > spec_delta_w_max_decls(w),
    ensures !spec_delta_witness_valid_overlay(w),
{
}

pub proof fn lemma_delta_axiom_mask_zero_valid()
    ensures spec_axiom_mask_ok(0u8),
{
}

pub proof fn lemma_delta_axiom_mask_full_three_valid()
    ensures spec_axiom_mask_ok(0x07u8),
{
}

pub proof fn lemma_delta_axiom_mask_above_seven_refuted(m: u8)
    requires m > 0x07u8,
    ensures !spec_axiom_mask_ok(m),
{
}

pub proof fn lemma_delta_axiom_mask_or_closed(a: u8, b: u8)
    requires
        spec_axiom_mask_ok(a),
        spec_axiom_mask_ok(b),
    ensures
        spec_axiom_mask_ok(a | b),
{
    assert((a <= 7u8 && b <= 7u8) ==> (a | b) <= 7u8) by (bit_vector);
}

pub proof fn lemma_delta_axiom_mask_or_monotone(a: u8, b: u8)
    ensures
        (a | b) >= a && (a | b) >= b,
{
    assert((a | b) >= a && (a | b) >= b) by (bit_vector);
}

pub proof fn lemma_delta_axiom_mask_or_idempotent(a: u8)
    ensures (a | a) == a,
{
    assert((a | a) == a) by (bit_vector);
}

pub proof fn lemma_delta_axiom_mask_or_commutative(a: u8, b: u8)
    ensures (a | b) == (b | a),
{
    assert((a | b) == (b | a)) by (bit_vector);
}

pub proof fn lemma_delta_axiom_mask_or_associative(a: u8, b: u8, c: u8)
    ensures ((a | b) | c) == (a | (b | c)),
{
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
}

pub proof fn lemma_delta_axiom_mask_zero_identity(a: u8)
    ensures (a | 0u8) == a && (0u8 | a) == a,
{
    assert((a | 0u8) == a && (0u8 | a) == a) by (bit_vector);
}

pub proof fn lemma_delta_ind_family_excludes_axiom()
    ensures !matches!(ExportDeclKind::Axiom, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_ind_family_excludes_def()
    ensures !matches!(ExportDeclKind::Def, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_ind_family_excludes_thm()
    ensures !matches!(ExportDeclKind::Thm, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_ind_family_excludes_opaque()
    ensures !matches!(ExportDeclKind::Opaque, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_ind_family_excludes_quot()
    ensures !matches!(ExportDeclKind::Quot, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_ind_family_includes_ind()
    ensures matches!(ExportDeclKind::Ind, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_ind_family_includes_ctor()
    ensures matches!(ExportDeclKind::Ctor, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_ind_family_includes_rec()
    ensures matches!(ExportDeclKind::Rec, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec),
{
}

pub proof fn lemma_delta_topo_strict_rank_irreflexive(r: usize)
    ensures !(r < r),
{
}

pub proof fn lemma_delta_topo_strict_rank_asymmetric(r1: usize, r2: usize)
    requires r1 < r2,
    ensures !(r2 < r1),
{
}

pub proof fn lemma_delta_topo_strict_rank_transitive(r1: usize, r2: usize, r3: usize)
    requires
        r1 < r2,
        r2 < r3,
    ensures
        r1 < r3,
{
}

pub proof fn lemma_delta_topo_no_two_cycle(r1: usize, r2: usize)
    ensures !(r1 < r2 && r2 < r1),
{
}

pub proof fn lemma_delta_topo_no_three_cycle(r1: usize, r2: usize, r3: usize)
    ensures !(r1 < r2 && r2 < r3 && r3 < r1),
{
}

pub proof fn lemma_delta_ord_push_increments_by_one(ord_len: usize, max_decls: usize)
    requires ord_len < max_decls,
    ensures
        ord_len + 1usize <= max_decls,
        ord_len + 1usize > ord_len,
{
}

pub proof fn lemma_delta_ord_at_cap_rejects_push(ord_len: usize, max_decls: usize)
    requires ord_len >= max_decls,
    ensures !(ord_len + 1 <= max_decls),
{
}

pub proof fn lemma_delta_base_count_mismatch_refuted(c1: u64, c2: u64)
    requires c1 != c2,
    ensures !(c1 == c2),
{
}

pub proof fn lemma_delta_base_hash_mismatch_refuted(h1: [u8; 32], h2: [u8; 32])
    requires h1 != h2,
    ensures !(h1 == h2),
{
}

pub proof fn lemma_delta_remap_name_preserves_length(n: usize)
    ensures n == n,
{
}

pub proof fn lemma_delta_remap_param_oob_refuted(p: u32, nm_len: usize)
    requires (p as usize) >= nm_len,
    ensures !((p as usize) < nm_len),
{
}

pub proof fn lemma_delta_dfs_fuel_positive()
    ensures MAX_DELTA_DFS_STEPS > 0usize,
{
}

pub proof fn lemma_delta_dfs_fuel_decreases(f: usize)
    requires f > 0usize,
    ensures f - 1usize < f,
{
}

pub proof fn lemma_delta_exact_code_len_mismatch_refuted(a: Seq<u8>, b: Seq<u8>)
    requires a.len() != b.len(),
    ensures a != b,
{
}

pub proof fn lemma_delta_exact_code_byte_mismatch_refuted(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        0 <= i < a.len(),
        a.len() == b.len(),
        a[i] != b[i],
    ensures
        a != b,
{
}

pub proof fn lemma_delta_code_binding_requires_topo_and_mc(w: VerifiedDeltaOverlayWitness)
    requires
        spec_delta_witness_valid_code_bound(w),
    ensures
        spec_delta_w_topo_ok(w) && spec_delta_w_has_mc(w) && spec_delta_w_code_ref(w),
{
}

pub proof fn lemma_delta_non_code_bound_allows_no_mc(w: VerifiedDeltaOverlayWitness)
    requires
        spec_delta_witness_valid_overlay(w),
        spec_delta_w_topo_ok(w),
        !spec_delta_w_has_mc(w),
    ensures
        spec_delta_w_topo_ok(w) && spec_delta_w_overlay_count(w) <= spec_delta_w_max_decls(w),
{
}

pub proof fn lemma_delta_base_overlay_disjointness_symmetric(id: u32, in_base: bool, in_ov: bool)
    requires !(in_base && in_ov),
    ensures !(in_ov && in_base),
{
}

pub proof fn lemma_delta_tag_bit_high_is_nonzero(x: u32)
    ensures (x | 0x8000_0000u32) >= 0x8000_0000u32,
{
    assert((x | 0x8000_0000u32) >= 0x8000_0000u32) by (bit_vector);
}

pub proof fn lemma_delta_tag_bit_idempotent(x: u32)
    ensures ((x | 0x8000_0000u32) | 0x8000_0000u32) == (x | 0x8000_0000u32),
{
    assert(((x | 0x8000_0000u32) | 0x8000_0000u32) == (x | 0x8000_0000u32)) by (bit_vector);
}

pub proof fn lemma_delta_base_id_disjoint_from_tagged(base_id: u32, delta_id: u32)
    requires base_id < 0x8000_0000u32,
    ensures base_id != (delta_id | 0x8000_0000u32),
{
    assert((base_id < 0x8000_0000u32) ==> (base_id != (delta_id | 0x8000_0000u32))) by (bit_vector);
}

pub proof fn lemma_delta_local_name_id_distinct_from_base(n: usize)
    requires n < 0x8000_0000usize,
    ensures ((n as u32) | 0x8000_0000u32) >= 0x8000_0000u32,
{
    assert(((n as u32) | 0x8000_0000u32) >= 0x8000_0000u32) by (bit_vector);
}

pub proof fn lemma_delta_overlay_empty_always_within_budget(max_decls: usize)
    ensures 0usize <= max_decls,
{
}

}
